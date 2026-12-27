import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s31496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 8707655926492527198244) (lf 90117)) (node (lf 95119232770189) (lf 963875879145439248) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 9298167925027583557696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436235950) (lf 1130533262130511942) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9195012228) (lf 136352529055760) (lf 1071965570348023878) (lf 9195012228)) (node (lf 131953275027628) (lf 1116998268757737500) (lf 131953275027628) (lf 131953275027628)) (node (lf 999917328870719638) (lf 1130493675550572552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114405) (lf 675614716802023432) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 9150593953745941037086) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 1130512367651176462) (lf 15101321375) (lf 15101321375)) (node (lf 1024065) (lf 7305703363693911605260) (lf 1024065) (lf 1024065))) (node (node (lf 15101075615) (lf 1135030259721961507) (lf 15101075615) (lf 15101075615)) (node (lf 12027736550504384708614) (lf 1116988373153202222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 90170356072484) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 6493992585651732906004) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3482023) (lf 9076689887159191650340) (lf 1335435)) (node (lf 61026184060967) (lf 138546787237904) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716473473078755344) (lf 9298122895628379537484) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584194641) (lf 138004547862616) (lf 7584194641) (lf 7584194641))) (node (node (lf 42334217707533) (lf 116553870237724) (lf 1108019656671527000) (lf 42334217707533)) (node (lf 2007229) (lf 1008923970718318620) (lf 2007229) (lf 2007229)) (node (lf 778323) (lf 1130533257969762312) (lf 778323) (lf 778323)) (node (lf 136905775538391) (lf 9002803816279254106120) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838659603) (lf 1116998271643877440) (lf 5838659603) (lf 5838659603)) (node (lf 4362592287) (lf 864785691690139692) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 1044912086343942156) (lf 3187075) (lf 3187075))) (node (node (lf 11611185285) (lf 112155286536208) (lf 11611185285) (lf 11611185285)) (node (lf 127557309087940) (lf 864791189248278582) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040943819) (lf 91269867700262) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 936830092259754004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7674638259462424887334) (lf 13221568645)) (node (lf 131403384971407) (lf 774706000279355420) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 1135030259721961550) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 1130538762238869612) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 43432789811215) (lf 918821190502998046) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 783713201815928862) (lf 12819292327) (lf 12819292327)) (node (lf 2056395) (lf 792718755963994124) (lf 2056395) (lf 2056395)) (node (lf 8121147481) (lf 6493893502061884063756) (lf 8121147481) (lf 8121147481))) (node (node (lf 963870385950048390) (lf 1135019264605519939) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 1116987273641574444) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1130537656821645332) (lf 7852630117) (lf 7852630117)) (node (lf 3211535) (lf 6493992582353198022670) (lf 3211535) (lf 3211535))) (node (node (lf 3288653861) (lf 1116979577059786768) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 9298113876334496874550) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 936845489918836784) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359055) (lf 7305703369191469744150) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 112163272884240) (lf 1044931877553242160) (lf 2617434119)) (node (lf 35737416622097) (lf 1116987273641295900) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364884) (lf 9150666042126304673878) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 6051171642093026263048) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 963877534184423468) (lf 9346855575561) (lf 9346855575561)) (node (lf 516147) (lf 918821190637289502) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 1098963530625744908) (lf 16980386013) (lf 16980386013)) (node (lf 8389566573) (lf 7674521151578461880332) (lf 8389566573) (lf 8389566573))) (node (node (lf 1302683) (lf 1080980471888609364) (lf 1302683) (lf 1302683)) (node (lf 11953868503918561476612) (lf 8264961095818015064110) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 1071941933532561430) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 7674737325460087685134) (lf 3522845) (lf 3522845))) (node (node (lf 11745468587) (lf 963865983540641808) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 954868679756595264) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 936856485035114564) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539287) (lf 9076870023447705403414) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 7305793448880598712356) (lf 155659)) (node (lf 103915728511117) (lf 112155421147152) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 954875276826361932) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211053) (lf 1130538759688732742) (lf 7584211053) (lf 7584211053))) (node (node (lf 9597722763) (lf 86865915133980) (lf 1044949469739286608) (lf 9597722763)) (node (lf 7717969971) (lf 963882476215304220) (lf 7717969971) (lf 7717969971)) (node (lf 9076798001593970114710) (lf 1130500272620437512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 7674584199774221926408) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013723795) (lf 918839888039215168) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 9298275992726942973982) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1044920335231418382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 925793) (lf 9002803818478277361676) (lf 925793) (lf 925793))) (node (node (lf 1835200) (lf 1117024657037197379) (lf 1835200) (lf 1835200)) (node (lf 15503777927) (lf 8855392014166615818286) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803303) (lf 1062939682415673380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 738671708655091732) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3309941) (lf 8781587017975575740452) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 1117009263874179088) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16175079633) (lf 9150666036628746534988) (lf 16175079633) (lf 16175079633)) (node (lf 7584161841) (lf 1062977065811017832) (lf 7584161841) (lf 7584161841))) (node (node (lf 112711552835723) (lf 131948912074780) (lf 9076870070726705397868) (lf 112711552835723)) (node (lf 16443023509) (lf 1080987063388209180) (lf 16443023509) (lf 16443023509)) (node (lf 1827037) (lf 1130537656016338952) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 936823495189987336) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838921751) (lf 112155421147203) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 9150449846254446313516) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9076861010750892507148) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 123151744991248) (lf 1368103) (lf 1368103)) (node (lf 127557309087880) (lf 9150449851752004452406) (lf 127557309087880) (lf 127557309087880)) (node (lf 68726792478797) (lf 1062940781927301158) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260741) (lf 6125057705276382412822) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 9076590809066900946982) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 1080950779503951900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610133) (lf 8265105231896812109908) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367919390896) (lf 5239505895649074839560) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370651179753903570950) (lf 1080971123556745246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16577388711) (lf 9150368773764572102686) (lf 16577388711) (lf 16577388711)) (node (lf 6510321749) (lf 891797947766325260) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077785) (lf 5534689831825006821388) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972877333) (lf 117653516173347) (lf 5972877333) (lf 5972877333)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 792718756635082774) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 738668410120208398) (lf 3457297) (lf 3457297))) (node (node (lf 7046832167) (lf 918828887084204048) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939109294114947140) (lf 8855446061760190873654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 1044931880975925296) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178833) (lf 7305793441184017317910) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 116561319460880) (lf 8781695110963702595632) (lf 10134560903)) (node (lf 7583703085) (lf 963865983540641820) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 639585919782993928) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44531361898505) (lf 1116987273641484332) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548467) (lf 9298077834343338311710) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 698139315632504846) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 6125057699778824273932) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164980977407000588) (lf 1135023662652096579) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14295867589) (lf 7896071250339426730030) (lf 14295867589) (lf 14295867589)) (node (lf 7449927719) (lf 1107970730551590934) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 8560226076996030562318) (lf 3473695) (lf 3473695))) (node (node (lf 15772016811) (lf 1135002771930857488) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 1116998268757852224) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 1130531062973005892) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359067) (lf 7674593222366639472676) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 8707745998485074772004) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1080976068271767568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434513) (lf 1117004865827618892) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 1062963871671484496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624270987) (lf 100060054863900) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 12282388627) (lf 1135019264605519900) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 1130512367248523272) (lf 8120901719) (lf 8120901719)) (node (lf 66528440377399) (lf 7674593206973476683784) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1946329107) (lf 954868679756505152) (lf 1946329107) (lf 1946329107)) (node (lf 1581245) (lf 7822203208151649861676) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 1071941932995690510) (lf 843877) (lf 843877)) (node (lf 8389599329) (lf 8560172032700990390284) (lf 8389599329) (lf 8389599329))) (node (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 13356277897) (lf 9298122879135705120814) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 792724804284579878) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 9002749779680795328532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3309943) (lf 1062939679261392932) (lf 1409392645)) (node (lf 97318524510351) (lf 1117010363385823248) (lf 97318524510351) (lf 97318524510351)) (node (lf 7718215763) (lf 1080980466318344270) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107217) (lf 1099005862830047336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 918828891447050372) (lf 138549404860444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437260579116744491030) (lf 1135039055815114780) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810587) (lf 1130481581190922252) (lf 1810587) (lf 1810587)) (node (lf 9150697582724241866934) (lf 9002947931467330224136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118208171532435) (lf 963882476215304259) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 7896125292435443646508) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 936833944576983060) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 8781316789903305113614) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 774706000279355408) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 9150503894947532996662) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1098969578946330662) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227975) (lf 7674584207470803320854) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 94568939094032) (lf 7674728336952530599984) (lf 1105927)) (node (lf 8781505959783715618958) (lf 819749693805658140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 8855446078252865290324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 6124949611188743929864) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 878297596391964716) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581239) (lf 8855256897381701435422) (lf 1581239) (lf 1581239)) (node (lf 6241820749) (lf 76971719745548) (lf 6241820749) (lf 6241820749)) (node (lf 16712130805) (lf 7674512144379207122956) (lf 16712130805) (lf 16712130805))) (node (node (lf 1261056275651919880) (lf 136347495546947) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1614019) (lf 9298122878036193493036) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 891797948437413910) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 9002749776382260445198) (lf 3424537) (lf 3424537))) (node (node (lf 7046733833) (lf 1008900880973791248) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939107644646129676) (lf 9298239977124063477814) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091565) (lf 1071953478740197424) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375445) (lf 7674737329858134196246) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208351879) (lf 123156241842192) (lf 936856480538820676) (lf 11208351879)) (node (lf 7583834161) (lf 918834384642424860) (lf 7583834161) (lf 7583834161)) (node (lf 65426915254295) (lf 698134917183275016) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936103172250566740) (lf 6493920521460625080328) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 44533509398541) (lf 864786796906020910) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564851) (lf 1134993975838097438) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1130493675953225742) (lf 6510338079) (lf 6510338079)) (node (lf 974959) (lf 7674584201973245181964) (lf 974959) (lf 974959))) (node (node (lf 1302559) (lf 1117010366271782998) (lf 1302559) (lf 1302559)) (node (lf 15369543813) (lf 9298023799943902789678) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 792723704772952100) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1071934784022446094) (lf 3195173) (lf 3195173))) (node (node (lf 59926672416805) (lf 963870381587218448) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806791) (lf 9150539929242110165056) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 1130534361507938372) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 8781397866791225835556) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 8560181053094384680996) (lf 1204359)) (node (lf 8707709974640019669132) (lf 117653516173328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078771788) (lf 9298113888429124780108) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856716849) (lf 1130538760359821392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944059559941) (lf 112155286855708) (lf 1071984262045827160) (lf 15944059559941)) (node (lf 2007219) (lf 136347495546908) (lf 2007219) (lf 2007219)) (node (lf 8120967257) (lf 137997836812296) (lf 8120967257) (lf 8120967257)) (node (lf 7986896983) (lf 792708307113869320) (lf 7986896983) (lf 7986896983))) (node (node (lf 116558232961156) (lf 1080969471201902627) (lf 116558232961156) (lf 116558232961156)) (node (lf 2072765) (lf 7527091331768779194412) (lf 2072765) (lf 2072765)) (node (lf 843811) (lf 698140415546802196) (lf 843811) (lf 843811)) (node (lf 8121098305) (lf 8560226075896518934540) (lf 8121098305) (lf 8121098305))) (node (node (lf 1466531) (lf 94560953008144) (lf 1466531) (lf 1466531)) (node (lf 15638077637) (lf 9150666020136072118318) (lf 15638077637) (lf 15638077637)) (node (lf 7449976939) (lf 891803996086911014) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 792714904183635988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 131403519221927) (lf 1135030259721961488) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 1080981565829988430) (lf 16309215443) (lf 16309215443)) (node (lf 132507191877809) (lf 1130534364192292972) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1171471) (lf 774706001822973982) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503480342) (lf 7822194193255813709854) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 8121147509) (lf 9076861008551869251592) (lf 8121147509) (lf 8121147509))) (node (node (lf 118209782210711) (lf 1080976073842098252) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 954857684640317484) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 1130531059751780372) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 7674521152677973508110) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652258) (lf 954849988058529808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921869) (lf 1116992771199713334) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 882802294390292528) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3375437) (lf 8781388851895389683734) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764803079) (lf 105557613084688) (lf 936845485422542896) (lf 4764803079)) (node (lf 26941189365777) (lf 954857684640038940) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330671253) (lf 9298276022413756923988) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 8559919828922833928200) (lf 16443662515) (lf 16443662515))) (node (node (lf 95667109314694) (lf 94568939372588) (lf 95667109314694) (lf 95667109314694)) (node (lf 16644571318) (lf 7822284265248361283614) (lf 16644571318) (lf 16644571318)) (node (lf 6241755165) (lf 1062934733606715404) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 6051207673089068548108) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 963886874261880899) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1044920335768289302) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 7305703364793423233038) (lf 3391773) (lf 3391773))) (node (node (lf 1400875) (lf 864786790262095888) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 7896125303430559924288) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1107982275759226928) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359063) (lf 1044917583902081046) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 131948912074768) (lf 9076861041537218084932) (lf 13356032135)) (node (lf 132503030849709) (lf 918839882200645660) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215052822) (lf 698139315229851656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549875) (lf 6051207670890045292552) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389090457605750796) (lf 1080959579020197934) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466539) (lf 9298113863140357341214) (lf 1466539) (lf 1466539)) (node (lf 778319) (lf 1130500273023090702) (lf 778319) (lf 778319)) (node (lf 1720439936224313406) (lf 8781388846397831544844) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10551960982613777399822) (lf 1117015860944044067) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 9150503890549486485550) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 891802896575283236) (lf 16577847527) (lf 16577847527)) (node (lf 3309863) (lf 6493929535256949604372) (lf 3309863) (lf 3309863))) (node (node (lf 90673421238059478307651596) (lf 1135007169977434128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 9150548936441364922432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957436268774) (lf 138001997561926) (lf 131957436268774) (lf 131957436268774)) (node (lf 3408225) (lf 7305703376888051138596) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 8781442902787499622436) (lf 155653)) (node (lf 130303739125925) (lf 1080969471201902608) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 9150666030031676768320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131407344877742) (lf 1071965573368102982) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1138699) (lf 138549404860432) (lf 1107994367903858758) (lf 1138699)) (node (lf 131954281685166) (lf 1135012667535654940) (lf 131954281685166) (lf 131954281685166)) (node (lf 1108007568553951382) (lf 747682759421771784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 9076473698983914684424) (lf 16712114389) (lf 16712114389))) (node (node (lf 10134659219) (lf 963870381587324982) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 9298167906335885885470) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 936833944174329870) (lf 14967038111) (lf 14967038111)) (node (lf 991345) (lf 7674638245168773726220) (lf 991345) (lf 991345))) (node (node (lf 1573022) (lf 1135030262339436640) (lf 1573022) (lf 1573022)) (node (lf 98531217821735768159698950) (lf 1135002771931119662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 137999715860516) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 7231862348601457147924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3506547) (lf 936838888352776228) (lf 1597579)) (node (lf 61026184060943) (lf 963886874261880848) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206733) (lf 8855446073854818779212) (lf 15101206733) (lf 15101206733)) (node (lf 7584194609) (lf 138004682096728) (lf 7584194609) (lf 7584194609))) (node (node (lf 42334217805837) (lf 116561319460892) (lf 8781713156148537688168) (lf 42334217805837)) (node (lf 1351829) (lf 1080981565829988380) (lf 1351829) (lf 1351829)) (node (lf 778315) (lf 1071941932593037320) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 9076590792574226530312) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3691241495) (lf 1135012670153392192) (lf 3691241495) (lf 3691241495)) (node (lf 532543) (lf 7822284272944942678060) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1062926485121859596) (lf 3195139) (lf 3195139))) (node (node (lf 15369347237) (lf 5234720784) (lf 15369347237) (lf 15369347237)) (node (lf 114362498449544) (lf 7822284278442500816950) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040943787) (lf 137999850078246) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 8707800032884510294036) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 792724799788285990) (lf 10000375941)) (node (lf 131404458746023) (lf 918821190502694940) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158341) (lf 1117024657037197390) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919587536) (lf 1130537662861443182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 43433863553039) (lf 86866653634590) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292311) (lf 7822203200455068467230) (lf 12819292311) (lf 12819292311)) (node (lf 1663131) (lf 1130500272888872972) (lf 1663131) (lf 1663131)) (node (lf 66528440295513) (lf 7305550241306580729868) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 963870386419851398) (lf 1135019269370642508) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581245) (lf 1135001672419491884) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 738675561106538518) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 7231862345302922264590) (lf 3244303) (lf 3244303))) (node (node (lf 2617548809) (lf 1134993975837704208) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162573) (lf 8855401025763917086774) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 1130517867491098672) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408207) (lf 7674638250666331865110) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 5235040272) (lf 1071953475720118320) (lf 4764917767)) (node (lf 62126769446959) (lf 1135001672419213340) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098995421161226388) (lf 9298239994716249522262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867123) (lf 6124958618387998687240) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175854093) (lf 1080958479508570156) (lf 26939175854093) (lf 26939175854093)) (node (lf 417835) (lf 7822338308443889827870) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1130537656284774412) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 675616915825278988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269907) (lf 1117009263874179139) (lf 1269907) (lf 1269907)) (node (lf 11953940561512599404548) (lf 7527136368864564609070) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1130534358420930582) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 891790797451083790) (lf 3359007) (lf 3359007))) (node (node (lf 11611234443) (lf 1008901980485435408) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 963875879145553984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130517868833275972) (lf 1957999) (lf 1957999)) (node (lf 3178841) (lf 6494001601647080685604) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 7674728330355460833316) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 954875276826345488) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523155985) (lf 963882476215320652) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946257) (lf 138002668650576) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476770955) (lf 94568939094044) (lf 1062963868517204048) (lf 11476770955)) (node (lf 1499315) (lf 1008918473160097820) (lf 1499315) (lf 1499315)) (node (lf 66526426882133) (lf 882790748243132424) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547861) (lf 738665111585325064) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 918839882200670272) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 7084333445201925619756) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 1130531059349127182) (lf 15101321425) (lf 15101321425)) (node (lf 925761) (lf 9076590794773249785868) (lf 925761) (lf 925761))) (node (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 9150539919346505515054) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 1071946881670430756) (lf 16175145191) (lf 16175145191)) (node (lf 3506479) (lf 8560027921910960783380) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3162487) (lf 9002947946860493013028) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 1135023662652096528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430988) (lf 9298239989218691383372) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129454063665) (lf 1130533264412213352) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552835717) (lf 131954482479132) (lf 9076897092324469669996) (lf 112711552835717)) (node (lf 1098981675118133396) (lf 1117015860944044060) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1810643) (lf 1107970729612066824) (lf 1810643) (lf 1810643)) (node (lf 1117028513516142806) (lf 8560226073697495678984) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 30238650327059) (lf 112163272900684) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243487) (lf 9298023798844391161900) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1130511268542185492) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 6051198666989325418510) (lf 3326211) (lf 3326211))) (node (node (lf 3691372583) (lf 131948911755280) (lf 3691372583) (lf 3691372583)) (node (lf 127557309071496) (lf 9298023804341949300790) (lf 127557309071496) (lf 127557309071496)) (node (lf 68726792478765) (lf 1130533259983028262) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 6493992586751244533782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 4496523280) (lf 8560226090190170095654) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 1116979577059786780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135043605) (lf 8855401042256591503444) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 5460866824533992112136) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 81605370723237347941498886) (lf 1116979577060089886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577388695) (lf 9297942726354516951070) (lf 16577388695) (lf 16577388695)) (node (lf 6510321741) (lf 1130512367516958732) (lf 6510321741) (lf 6510321741)) (node (lf 8121032793) (lf 6051198665889813790732) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972877321) (lf 117653516173379) (lf 5972877321) (lf 5972877321)) (node (lf 581699) (lf 9150539918246993887276) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1130500273559961622) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 8560027918612425900046) (lf 3490065) (lf 3490065))) (node (node (lf 7046750217) (lf 94563234840592) (lf 7046750217) (lf 7046750217)) (node (lf 100344237589254090412032012) (lf 9150593966940080570422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 1130531061630828592) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211601) (lf 882787996242837526) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208302727) (lf 117653516083216) (lf 9076861030542101807152) (lf 11208302727)) (node (lf 35737416605713) (lf 1008901980485435420) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587207) (lf 9298276029010826690656) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 8559928836122088685576) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398543) (lf 1116999921515298860) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548459) (lf 963857187447881758) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 698140415144149006) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 6493992581253686394892) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020038606868) (lf 1135023667417153620) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15369609413) (lf 8265006131814288850990) (lf 15369609413) (lf 15369609413)) (node (lf 7986798663) (lf 1130538756467507222) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 8781587005880947834894) (lf 3490079) (lf 3490079))) (node (node (lf 8633859947400709554314) (lf 864791188308672528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 1135012667535769664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 1062957274601717828) (lf 7449960527) (lf 7449960527)) (node (lf 3391835) (lf 747687704002871332) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 8781532974780047196196) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1117004865827602448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 1135019264605536332) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 1130533262801600592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7453250302387237781643) (lf 105564055535644) (lf 8781695128555888640080) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 116553870327836) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769429) (lf 936833943771676680) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 747672310840082440) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704491029) (lf 963877535526600768) (lf 5704491029) (lf 5704491029)) (node (lf 12953559213) (lf 7895990184446622285868) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1130534357884059662) (lf 876645) (lf 876645)) (node (lf 8389533793) (lf 7674737324360576057356) (lf 8389533793) (lf 8389533793))) (node (node (lf 1351843) (lf 1135043453861691459) (lf 1351843) (lf 1351843)) (node (lf 15638077639) (lf 8855446057362144362542) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 1130500274633703462) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 6494001592850987663380) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1071946878650351652) (lf 2483134469)) (node (lf 131403519221931) (lf 1135024762163740688) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 1117009263874179150) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 1130537662458789992) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112161729912970) (lf 138546787147804) (lf 112161729912970) (lf 112161729912970)) (node (lf 11437512784544503578662) (lf 1135043453861691420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 1117028512710705334) (lf 9076734907762302648328) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145171) (lf 963882483530252364) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 8265060173910305767468) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130517865612050452) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 6051207674188580175886) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 819741997224149008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053954476615417994) (lf 963870381587415094) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429645) (lf 1130537658029604902) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260743) (lf 738672808166719510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 107213926793232) (lf 7674737344151785357360) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 864785690750451740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 9150593983432754987092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103080490516530) (lf 6493884492663606050824) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 96217938911367) (lf 96217938911367)) (node (lf 2039991) (lf 9150404802561591132190) (lf 2039991) (lf 2039991)) (node (lf 8389369941) (lf 85221547114508) (lf 8389369941) (lf 8389369941)) (node (lf 16712130793) (lf 666609716570521612) (lf 16712130793) (lf 16712130793))) (node (node (lf 153937533648916) (lf 136352529055822) (lf 153937533648916) (lf 153937533648916)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933)) (node (lf 3473689) (lf 9076536752677232869390) (lf 3473689) (lf 3473689))) (node (node (lf 7046832137) (lf 1080958476085461008) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939109294114897932) (lf 9298276005921082507318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 1130534360165761072) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391829) (lf 8560181045397803286550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 123151745310736) (lf 1044942872669519940) (lf 13355835527)) (node (lf 7583703057) (lf 963870381587218460) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 7674512142180183867400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44533509398537) (lf 918841538044854318) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564843) (lf 8265096195010743402526) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 747682759824424974) (lf 6376054863) (lf 6376054863)) (node (lf 778303) (lf 738667310608580620) (lf 778303) (lf 778303))) (node (node (lf 10551816850382935736334) (lf 1117010368419266646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125908377247941) (lf 918829986730311726) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1130500274499485732) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1107963581578280974) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416781) (lf 1008906378532012048) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523106831) (lf 9298113881832055013440) (lf 44535523106831) (lf 44535523106831)) (node (lf 110620845065368920025317422) (lf 1130537660042870852) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539291) (lf 9002758795676143108132) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 8707755005684329529380) (lf 1335431)) (node (lf 8707709976289488437388) (lf 123151745400848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 8265105227498765598796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584194665) (lf 127553751547992) (lf 7584194665) (lf 7584194665))) (node (node (lf 42332338626565) (lf 112163272884252) (lf 1099005860212703320) (lf 42332338626565)) (node (lf 16443138197) (lf 138546787237916) (lf 16443138197) (lf 16443138197)) (node (lf 12691900407449987498068) (lf 1044920334828765192) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 7986798647) (lf 8560081958509419560968) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 7896026213243641315372) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130485979774369812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8120967233) (lf 8781587004781436207116) (lf 8120967233) (lf 8120967233))) (node (node (lf 1351717) (lf 95660598853648) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 9298239972726016966702) (lf 14027366537) (lf 14027366537)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 8781442893991406600212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9003074047650059616292) (lf 9463472261)) (node (lf 131404458762415) (lf 1117024657037197328) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1117010363385823310) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 1099008061853302892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43431850270731) (lf 878296495940796446) (lf 43431850270731) (lf 43431850270731)) (node (lf 12282388647) (lf 7895981169550786134046) (lf 12282388647) (lf 12282388647)) (node (lf 1728715) (lf 1130493675819008012) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 9076870015751124008968) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 819742003734659206) (lf 1117004865827602499) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226783) (lf 963864884029276204) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 1062934734143586324) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 675618015336906766) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583015338118) (lf 963857187447488528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 1135007169977630774) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 1130511270421233712) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391821) (lf 9002749780780306956310) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 112155286593552) (lf 8560226095687728234544) (lf 1543626759)) (node (lf 4362477615) (lf 963864884028997660) (lf 4362477615) (lf 4362477615)) (node (lf 134704470204565) (lf 8855446079352376918102) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 9076428662987640897544) (lf 16577880275) (lf 16577880275))) (node (node (lf 95668115988618) (lf 107213927071788) (lf 95668115988618) (lf 95668115988618)) (node (lf 516157) (lf 8855301933377975222302) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1130533258238197772) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 6124994649384040972300) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 963886881576763476) (lf 253979) (lf 253979)) (node (lf 55531042086981) (lf 9298276000423524368428) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1130531059885998102) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 792711605648752654) (lf 3440925) (lf 3440925))) (node (node (lf 3154485291) (lf 918829986595848208) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 8855355995265201438784) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 1130538758212337712) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408215) (lf 1107967979624792086) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7305658333200028598407) (lf 131954482479120) (lf 936857580050448454) (lf 7305658333200028598407)) (node (lf 132504104607919) (lf 105558351282204) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038389123694614) (lf 1130484879457419272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662549) (lf 6124994647185017716744) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750792) (lf 1135002774548742190) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466523) (lf 8855401012569777553438) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 882790748645785614) (lf 6375989279) (lf 6375989279)) (node (lf 1024121) (lf 9002749775282748817420) (lf 1024121) (lf 1024121))) (node (node (lf 10671546511) (lf 1117015863829921888) (lf 10671546511) (lf 10671546511)) (node (lf 12027736550504854511682) (lf 954858784151945262) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1130512369127571492) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 7674521155976508391444) (lf 3326247) (lf 3326247))) (node (node (lf 97318390292645) (lf 918839882200645648) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 9298122889031309770816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796782) (lf 1044943975603830854) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3440993) (lf 7674638258362913259556) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 9002803831672416895012) (lf 286725)) (node (lf 97318390243469) (lf 1116998268757737488) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9298239982621621616704) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 138546787147792) (lf 9076843028238220197958) (lf 1006739467)) (node (lf 131954281685164) (lf 112155421147164) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108003719927611542) (lf 1130494775062216712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 6125057697579801018376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 9150666011339979096094) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130517865209397262) (lf 1843297) (lf 1843297)) (node (lf 991329) (lf 792710506137124876) (lf 991329) (lf 991329))) (node (node (lf 1835166) (lf 1135030259721961539) (lf 1835166) (lf 1835166)) (node (lf 15503909063) (lf 7896161322331974303790) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1044925283906158628) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 7305649324896429572116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3195253) (lf 8560226089090658467876) (lf 1335443)) (node (lf 61026049777679) (lf 1008922871206674448) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 9150593979034708475980) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 138005084799064) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 81000833945388945089052676) (lf 117653516083228) (lf 9076861061328427384936) (lf 81000833945388945089052676)) (node (lf 2007205) (lf 1117010363385823260) (lf 2007205) (lf 2007205)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 7674737322161552801800) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5838725143) (lf 1135012667535679552) (lf 5838725143) (lf 5838725143)) (node (lf 4228309039) (lf 7896071249239915102252) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 792718756500865044) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1107962482066653196) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565637) (lf 116553869918224) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476048404616) (lf 8265006136212335362102) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 1107966880113164308) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 8560081975002093977638) (lf 11074117765)) (node (lf 131403384938639) (lf 86866653331484) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1135039055815114830) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587504) (lf 1130538762373087342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 43433863667727) (lf 954849988058832926) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577454263) (lf 7895990176750040891422) (lf 16577454263) (lf 16577454263)) (node (lf 9224371956932425629850) (lf 882790748511567884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121131113) (lf 7674485122781442850828) (lf 8121131113) (lf 8121131113))) (node (node (lf 7896026205551422750854) (lf 116553870327875) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559217) (lf 7896161321232462676012) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 7305649321597894688782) (lf 3375377) (lf 3375377))) (node (node (lf 7046750245) (lf 783720896249823248) (lf 7046750245) (lf 7046750245)) (node (lf 59929625468997) (lf 9150548930943806783542) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 96767425839152) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457359) (lf 792716003695263766) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 13086867472) (lf 1107982273275953200) (lf 4765048839)) (node (lf 4362477613) (lf 864786790262095900) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 9298276023513268551766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 6493893499862860808200) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 44531361898509) (lf 1080971124496269356) (lf 44531361898509) (lf 44531361898509)) (node (lf 11584834534455200006170) (lf 8855355976573503766558) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353237) (lf 1107970729880502284) (lf 16980353237) (lf 16980353237)) (node (lf 14020088509751603462204) (lf 8559964867118130970636) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1269899) (lf 1117009268907638868) (lf 1269899) (lf 1269899)) (node (lf 11953940565910645915652) (lf 864786791201767470) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1098963531296833558) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 9076689875064563744782) (lf 3408159) (lf 3408159))) (node (node (lf 15772000427) (lf 1080959575597105168) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 1008911876090347584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 138001863344196) (lf 7584211023) (lf 7584211023)) (node (lf 3211609) (lf 7231871364596804927524) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 882795692824231972) (lf 1106053)) (node (lf 130304007577741) (lf 963882476215304208) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1008918473160114252) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 1044949473161969744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624254603) (lf 94562496643100) (lf 1071971067906162768) (lf 13624254603)) (node (lf 1466515) (lf 1080976068271767580) (lf 1466515) (lf 1466515)) (node (lf 5973401685) (lf 1130511267736879112) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513108) (lf 8560027915313891016712) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 105564055650368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 1062934733740933134) (lf 15101305041) (lf 15101305041)) (node (lf 794689) (lf 7674728317161321299980) (lf 794689) (lf 794689))) (node (node (lf 319523) (lf 1135039058432458864) (lf 319523) (lf 319523)) (node (lf 14027382981) (lf 9298113871936450363438) (lf 14027382981) (lf 14027382981)) (node (lf 16712016103) (lf 1107975678689460260) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 8707601874500905631764) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 9076734923155465437220) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 1008923970718318608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 9298276018015710412876) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 1071984265065775208) (lf 7583965233) (lf 7583965233))) (node (node (lf 94567463469188) (lf 136347495456796) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499191) (lf 1135030259721961500) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 1130538755527983112) (lf 1810635) (lf 1810635)) (node (lf 1117028513516142774) (lf 8707800026287440527368) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 47832447049751) (lf 954875276826345507) (lf 47832447049751) (lf 47832447049751)) (node (lf 516143) (lf 918828887218683948) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 891797948303196180) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 6493920524759159963662) (lf 3449251) (lf 3449251))) (node (node (lf 30239724199943) (lf 136347495137296) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302231115) (lf 7896125297933001785398) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 1071947981182058534) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 7231862349700968775702) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 13086457872) (lf 1044926379995103270) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 1134993975837704220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632900) (lf 9150548947436481200212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 5534653800828964536328) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81605370723245044590043142) (lf 1134993975838007326) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135801968320663) (lf 819741998834958366) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 936833944040112140) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164312) (lf 6124985642184786214924) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972860937) (lf 131948912164931) (lf 5972860937) (lf 5972860937)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 882790749182656534) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 8707601871202370748430) (lf 3522833) (lf 3522833))) (node (node (lf 3288637449) (lf 954857684640038928) (lf 3288637449) (lf 3288637449)) (node (lf 100344827885064449117683724) (lf 9298167919530025418806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 1062946279485440048) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244369) (lf 8560172038198548529174) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 117660831105040) (lf 891820484265033796) (lf 13355786375)) (node (lf 62125695672337) (lf 1080959575597105180) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254343) (lf 9298276037806919712880) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250681428) (lf 8781289765007005958152) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 26939175837705) (lf 1135001675037114412) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548443) (lf 1080950779504345118) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 1130485979371716622) (lf 6510338127) (lf 6510338127)) (node (lf 1139548160517701820) (lf 7231862344203410636812) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478164998020038606860) (lf 1080981565829988419) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13758931077) (lf 8855301942174068244526) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 9076734911060837531662) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 918834384642424848) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8265096213702441074752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076637231) (lf 1130533261996294212) (lf 61030076637231) (lf 61030076637231)) (node (lf 3440987) (lf 8560036937906308562980) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 7674737337554715590692) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1135019264605519888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418129) (lf 8855392030659290234956) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211025) (lf 1130534362313244752) (lf 7584211025) (lf 7584211025))) (node (node (lf 1155085) (lf 105557613084700) (lf 8781713142954398154832) (lf 1155085)) (node (lf 1466533) (lf 117653516173340) (lf 1466533) (lf 1466533)) (node (lf 6510288981) (lf 1130517864806744072) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 8560036922513145774088) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 16980123837) (lf 8264925065921484406828) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1130537656418992142) (lf 942181) (lf 942181)) (node (lf 8389533761) (lf 891789697939456012) (lf 8389533761) (lf 8389533761))) (node (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 14027382921) (lf 9150593962542034059310) (lf 14027382921) (lf 14027382921)) (node (lf 16712081641) (lf 882796796832153638) (lf 16712081641) (lf 16712081641)) (node (lf 3359035) (lf 9076545763175022510100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1098968476817227812) (lf 4630618117)) (node (lf 105015240155303) (lf 1080987063388209168) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 1135023662652096590) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 1130538761970434152) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 918828891447050372) (lf 138551552344092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 6420241643651337650206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 1112522164304265398) (lf 1044909887320686600) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 1008918479804039244) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 9150503889449974857772) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 137998642118676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3358987) (lf 6493929531958414721038) (lf 3358987) (lf 3358987))) (node (node (lf 127005338427527) (lf 918821190502694928) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 1008906378532208694) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 1107976778201088038) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293511) (lf 8560027923010472411158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 95668450738192) (lf 891809489148756016) (lf 1543577607)) (node (lf 1450033) (lf 918828887084204060) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 9150666041026793046100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 7674476113383164837896) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 918828892922937388) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711688375) (lf 9297978755151535980574) (lf 16711688375) (lf 16711688375)) (node (lf 6241820701) (lf 1044920335097200652) (lf 6241820701) (lf 6241820701)) (node (lf 16712114409) (lf 8559955859918876213260) (lf 16712114409) (lf 16712114409))) (node (node (lf 153937533648904) (lf 138546787237955) (lf 153937533648904) (lf 153937533648904)) (node (lf 1663171) (lf 9150593961442522431532) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130517865746268182) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 6494001589552452780046) (lf 3522841) (lf 3522841))) (node (node (lf 1333091880531165192) (lf 1116987273641295888) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 130305886871749) (lf 918839882334961728) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1098975076504469552) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424597) (lf 936831191771381782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 123158389325840) (lf 1062957271447437380) (lf 11208417415)) (node (lf 62126769446929) (lf 1008906378532012060) (lf 62126769446929) (lf 62126769446929)) (node (lf 103366625961301253300994070) (lf 698136016694919176) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114419) (lf 666607517547266056) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035244958226898321416) (lf 954870335063883822) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1564827) (lf 8855392005370522796062) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 1130494775464869902) (lf 778327) (lf 778327)) (node (lf 7986864223) (lf 8560027917512914272268) (lf 7986864223) (lf 7986864223))) (node (node (lf 10551960965571011592206) (lf 1135024764781297750) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 7822338317239982850094) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 882795697320525860) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 9076861011850404134926) (lf 3162407) (lf 3162407))) (node (node (lf 59926403915789) (lf 1080963973643681808) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 8265105220901695832128) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 1130538759554515012) (lf 132507192090799) (lf 132507192090799)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 8781541981979301953572) (lf 1597575)) (node (lf 1433647) (lf 131948912164880) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 8855401037858544992332) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722695761) (lf 138004279394392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 10939383836) (lf 1108013059601662040) (lf 24740957921293)) (node (lf 1548453) (lf 1117009263874179100) (lf 1548453) (lf 1548453)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 7986667575) (lf 8707655911099364409352) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563219) (lf 1080969471201927232) (lf 2080563219) (lf 2080563219)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 7584096321) (lf 9002947933666353479692) (lf 7584096321) (lf 7584096321))) (node (node (lf 3020201989) (lf 100059182235664) (lf 3020201989) (lf 3020201989)) (node (lf 15637979273) (lf 9298276001523035996206) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 936839992360697894) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 7674728321559367811092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 9076861023945032040484) (lf 10000343173)) (node (lf 131403519221903) (lf 1135039055815114768) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 1135024762163740750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856689) (lf 1130537662727225452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 43431850270727) (lf 864780749256523806) (lf 43431850270727) (lf 43431850270727)) (node (lf 12282388631) (lf 9150359766565317345310) (lf 12282388631) (lf 12282388631)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 66528440393817) (lf 5534662810227242549260) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963857191810515078) (lf 1117004870861127756) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 1008900880974069804) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130533258775068692) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9076473702282449567758) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981061849222) (lf 1008893184392282128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 891809493645049904) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457357) (lf 9076536757075279380502) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 112161125400592) (lf 8707800048277673082928) (lf 2617368583)) (node (lf 3288719377) (lf 1008900880973791260) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 5460875831733246869512) (lf 16577880243) (lf 16577880243))) (node (node (lf 95668115988614) (lf 954870334929666092) (lf 95668115988614) (lf 95668115988614)) (node (lf 499763) (lf 9150449838557864919070) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 1071941932861472780) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 6493929530858903093260) (lf 2056427) (lf 2056427))) (node (node (lf 221203) (lf 1008922877850550356) (lf 221203) (lf 221203)) (node (lf 46734412128261) (lf 819750794927980590) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 1062934734277804054) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8560081961807954444302) (lf 3473693) (lf 3473693))) (node (node (lf 3020251147) (lf 95662746484752) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 9150503900445091135552) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 891820488761327684) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424599) (lf 9076843001849941131286) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 136350381572112) (lf 9076734941847163109446) (lf 1122313)) (node (lf 132504104607917) (lf 963875879145439260) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116066455) (lf 698140414741495816) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 6493929528659879837704) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389090457605734408) (lf 1135014320159031342) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 2056371) (lf 9150548917749667250206) (lf 2056371) (lf 2056371)) (node (lf 778271) (lf 1130511268139532302) (lf 778271) (lf 778271)) (node (lf 1024113) (lf 6494001588452941152268) (lf 1024113) (lf 1024113))) (node (node (lf 12819095703) (lf 1117015860944044099) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 963865983540903982) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 936838892849070116) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 9076473705580984451092) (lf 3424553) (lf 3424553))) (node (node (lf 97318390292621) (lf 105558351282192) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364581849158054887438) (lf 8855446067257749012544) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3473761) (lf 792723700276658212) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 9076590807967389319204) (lf 90119)) (node (lf 130304007577765) (lf 1135012667535654928) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 9298276011418640646208) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 1130537660177088582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 80396297311661228071944203) (lf 138551552344080) (lf 9076861042636729712710) (lf 80396297311661228071944203)) (node (lf 3691405331) (lf 954875276826345500) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553853078) (lf 792718755695558664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 6493992579054663139336) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 85221681332238) (lf 6510288977) (lf 6510288977)) (node (lf 991297) (lf 8560081960708442816524) (lf 991297) (lf 991297))) (node (node (lf 15033958558) (lf 1135030264486920288) (lf 15033958558) (lf 15033958558)) (node (lf 14430036103) (lf 8265096203806836424750) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044900) (lf 1130531060825522212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440943) (lf 7674584206371291693076) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 8707800041680603316260) (lf 7158066364012550996100)) (node (lf 91276186993368266130636814) (lf 1080980466318344208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132506252353741) (lf 9298167931624653324364) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161873) (lf 138005219033176) (lf 7584161873) (lf 7584161873))) (node (node (lf 81000834017446539126980612) (lf 123151745310748) (lf 9076897090125446414440) (lf 81000834017446539126980612)) (node (lf 2007189) (lf 1135024762163740700) (lf 2007189) (lf 2007189)) (node (lf 12765570287955020955674) (lf 1098963530357309448) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 135805995245751) (lf 891787498916200456) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3691175943) (lf 112161125417036) (lf 3691175943) (lf 3691175943)) (node (lf 4228309023) (lf 8855301941074556616748) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1130500273425743892) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 9003056020057410568204) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 117653515763728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127556637982856) (lf 8855301946572114755638) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 9076861015148939018260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 9002803832771928522790) (lf 13221601413)) (node (lf 131404458745999) (lf 954849988058529820) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 1135043453861691470) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 1130538762775740532) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81604190059559036492267526) (lf 1080950779504255006) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282290327) (lf 8855220868584682405918) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 1130511268005314572) (lf 1810525) (lf 1810525)) (node (lf 8121131097) (lf 639588118806249484) (lf 8121131097) (lf 8121131097))) (node (node (lf 1543675913) (lf 116561319460942) (lf 1543675913) (lf 1543675913)) (node (lf 1581233) (lf 8265096202707324796972) (lf 1581233) (lf 1581233)) (node (lf 6778560549) (lf 1130494776001740822) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 7674584203072756809742) (lf 3408145) (lf 3408145))) (node (node (lf 3288653833) (lf 864785690750451728) (lf 3288653833) (lf 3288653833)) (node (lf 59928551661581) (lf 9298122883533751631926) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 138000521166896) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539279) (lf 9076590800270807924758) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 116553870237712) (lf 8707908134668730171440) (lf 9597689991)) (node (lf 3288702993) (lf 95662746484764) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269653250196) (lf 9150666047623862812768) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867093) (lf 7674485120582419595272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854089) (lf 1116987276527599660) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564861) (lf 9150503881753393463326) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130538755796418572) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 9076473701182937939980) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478020865789331144716) (lf 1135023665269669972) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115943859833552900) (lf 7822284274044454305838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1130537656955863062) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 936826793724870670) (lf 3440927) (lf 3440927))) (node (node (lf 11745452171) (lf 1116988373152940048) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1080969471202017344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 1044942876092203076) (lf 7584210991) (lf 7584210991)) (node (lf 3277145) (lf 7305658340891777351716) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 8560172045895129923620) (lf 1138821)) (node (lf 130303739076749) (lf 1008918473160097808) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 1080976068271784012) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211049) (lf 1130531063778312272) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476787339) (lf 107213926793244) (lf 1107999865461997648) (lf 11476787339)) (node (lf 1990835) (lf 1117004865827602460) (lf 1990835) (lf 1990835)) (node (lf 6510288983) (lf 891797947497889800) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 105558351306816) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 783720898397323308) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095056) (lf 1130533258372415502) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389599345) (lf 882782498684698636) (lf 8389599345) (lf 8389599345))) (node (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 15637995717) (lf 9150548926545760272430) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 1130538757407031332) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 8781388850795878055956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3277175) (lf 1044925280483475492) (lf 4630585349)) (node (lf 97318524510375) (lf 1080981565829988368) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 963886874261880910) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1130534363923857512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112159649513604) (lf 136352529055772) (lf 112159649513604) (lf 112159649513604)) (node (lf 65424633159703) (lf 1117024657037197340) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 698136016963354636) (lf 2056413) (lf 2056413)) (node (lf 1117028513516011702) (lf 8781587002582412951560) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100615985488019) (lf 954875276826345539) (lf 100615985488019) (lf 100615985488019)) (node (lf 516127) (lf 7822338316140471222316) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 7674512145478718750734) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 138546786828304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 8855355989767643299894) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1130534359494672422) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 7305649325995941199894) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 86865915133968) (lf 9076861025044543668262) (lf 7231862348606289805445)) (node (lf 8781505959783715651726) (lf 783720896249823260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 9298122900026426048596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 6051162634893771505672) (lf 1990771) (lf 1990771))) (node (node (lf 81605370723245044522893318) (lf 783720904101576748) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9076653868811560468630) (lf 7896026205547059920926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1130517865075179532) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554793) (lf 6493920523659648335884) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 153933104447496) (lf 131954482479182) (lf 153933104447496) (lf 153933104447496)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130511268676403222) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 8781388847497343172622) (lf 3408153) (lf 3408153))) (node (node (lf 7046832165) (lf 963864884028997648) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114947084) (lf 9150666024534118629430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 1130533260654116912) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293521) (lf 9076680872263355498518) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134610055) (lf 123151745048592) (lf 9076689904751377694788) (lf 10134610055)) (node (lf 4362477585) (lf 1116988373152940060) (lf 4362477585) (lf 4362477585)) (node (lf 48934106488855) (lf 138002668584987) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724918087124272316500) (lf 9076437670186895654920) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 44531361882121) (lf 1135014320024813612) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056381) (lf 1116979577060179998) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 738675560569667598) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 7305649320498383061004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663780156267462668) (lf 1080981571400237142) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295801989) (lf 9150449847353957941294) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 1130494776941264932) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1044913185855569934) (lf 3178789) (lf 3178789))) (node (node (lf 26941055082509) (lf 100060793061392) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806795) (lf 8855392024062220468288) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927759) (lf 1071964473856475204) (lf 7449927759) (lf 7449927759)) (node (lf 3473755) (lf 8707610890496253411364) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 891802892078989348) (lf 1138823)) (node (lf 8707709976289488486540) (lf 116553870327824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192721) (lf 9150539935839179931724) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210993) (lf 1130537660848177232) (lf 7584210993) (lf 7584210993))) (node (node (lf 15944059559947) (lf 112161125400604) (lf 9076861048134287851600) (lf 15944059559947)) (node (lf 1466517) (lf 131948912164892) (lf 1466517) (lf 1466517)) (node (lf 8120901717) (lf 85221278679048) (lf 8120901717) (lf 8120901717)) (node (lf 66528440148023) (lf 7674638242969750470664) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408773) (lf 1008913531800387648) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 8855220876281263800364) (lf 1548461) (lf 1548461)) (node (lf 942183) (lf 1130538755930636302) (lf 942183) (lf 942183)) (node (lf 8121098337) (lf 936825694213242892) (lf 8121098337) (lf 8121098337))) (node (node (lf 1400995) (lf 86863432089616) (lf 1400995) (lf 1400995)) (node (lf 15637995657) (lf 9298167915131978907694) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 1130511269750145062) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 7674638249566820237332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1107975676206186532) (lf 4630683653)) (node (lf 97318524477583) (lf 1117015860944044048) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1008923970718318670) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 1071986464089030764) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112161729912964) (lf 774708756708950046) (lf 112161729912964) (lf 112161729912964)) (node (lf 11437512780695877238806) (lf 7527046288075924013086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056415) (lf 698140415009931276) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 1107960283043397640) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532423) (lf 1080976068271767619) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1044920335634071572) (lf 1876069) (lf 1876069)) (node (lf 3457291) (lf 7305586271203111387150) (lf 3457291) (lf 3457291))) (node (node (lf 819750800901554310) (lf 86866653331472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1080963973643878454) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 1130538757541249062) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342663) (lf 8707601875600417259542) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 105564055535632) (lf 9076689893756261417008) (lf 2617319431)) (node (lf 3288719405) (lf 94563234840604) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 9298239993616737894484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 630578720528236552) (lf 16443662547) (lf 16443662547))) (node (node (lf 86871016292486) (lf 918841537910636588) (lf 86871016292486) (lf 86871016292486)) (node (lf 2040001) (lf 864777995108745246) (lf 2040001) (lf 2040001)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 136905708437736) (lf 9076464693983683182604) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 153937533632520) (lf 138551552344142) (lf 153937533632520) (lf 153937533632520)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 137998776336406) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 8560036925811680657422) (lf 3375389) (lf 3375389))) (node (node (lf 1333122667527847944) (lf 1135001672419213328) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 112713566560397) (lf 7822338327135587500096) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1130537658700693552) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539285) (lf 9076734915458884042774) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 131952334995472) (lf 1107993268392230980) (lf 13355901063)) (node (lf 106114751783085) (lf 1116992771199516700) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1130481580922486792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 9076464691784659927048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389073414974177288) (lf 963865983540813870) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2056383) (lf 9150539910550412492830) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 792718756098211854) (lf 6376054815) (lf 6376054815)) (node (lf 7986864191) (lf 8707601870102859120652) (lf 7986864191) (lf 7986864191))) (node (node (lf 10551960982613777399830) (lf 1135024762163740739) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 8855355985369596788782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1130511269615927332) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 6051207677487115059220) (lf 3227943) (lf 3227943))) (node (node (lf 90671650296583557193433100) (lf 1116992771199516688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197523471) (lf 8855401031261475225664) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 1130517868967493702) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375457) (lf 7231916400593078714404) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 9002902910864219226148) (lf 1204363)) (node (lf 26941189316623) (lf 136347495546896) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078771728) (lf 9150548943038434689100) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695729) (lf 129752774836312) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42333143965709) (lf 5235040284) (lf 1108015258624950360) (lf 42333143965709)) (node (lf 1548437) (lf 1135023662652096540) (lf 1548437) (lf 1548437)) (node (lf 761931) (lf 1062934733338279944) (lf 761931) (lf 761931)) (node (lf 113038991888536552793096246) (lf 8781442887394336833544) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691175955) (lf 1080971125838446656) (lf 3691175955) (lf 3691175955)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 9076734909961325903884) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923200854310916) (lf 105557411463184) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638077577) (lf 7527136373262611120182) (lf 15638077577) (lf 15638077577)) (node (lf 15906726059) (lf 1130517866820010022) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 8560172037099036901396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 7231916401692590342182) (lf 11074084997)) (node (lf 131403384971431) (lf 1135043453861691408) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1117015860944044110) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 1108015261108060268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 25840603766799) (lf 864777994370547742) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388723) (lf 7527055295275178770462) (lf 16577388723) (lf 16577388723)) (node (lf 1728667) (lf 1130494775330652172) (lf 1728667) (lf 1728667)) (node (lf 8121147497) (lf 6051171644292049518604) (lf 8121147497) (lf 8121147497))) (node (node (lf 963870386419851410) (lf 1135019267223158860) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1441187619047702576) (lf 1080958476085739564) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 1130534358286712852) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 6125057700878335901710) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 1080950779503951888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 9150539923744552026166) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 1130512369932877872) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539277) (lf 6494001593950499291158) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764852231) (lf 112155286855696) (lf 8781587024572645507120) (lf 4764852231)) (node (lf 7583703087) (lf 1080958476085461020) (lf 7583703087) (lf 7583703087)) (node (lf 990909030104334484) (lf 9298167937122211463254) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 5534662808028219293704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 963864884029186092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499755) (lf 9298023791147809767454) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 7231799293808627335180) (lf 2072701) (lf 2072701))) (node (node (lf 221195) (lf 1080980466318344259) (lf 221195) (lf 221195)) (node (lf 11953940565911115702338) (lf 7896026214343152943150) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 1130533258909286422) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 8781442890692871716878) (lf 3490077) (lf 3490077))) (node (node (lf 90068884478223274941366282) (lf 954858784151683088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629957) (lf 9298077853035035983936) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1130512371275055172) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490135) (lf 9076861016248450646038) (lf 3490135) (lf 3490135)))) (node (node (node (lf 139273) (lf 136347495456784) (lf 1044943972181147718) (lf 139273)) (node (lf 105564995961004) (lf 1080969471201902620) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951430) (lf 738675560167014408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 7674521149379438624776) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 9298122870339612098590) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431)) (node (lf 1024097) (lf 747674509863337996) (lf 1024097) (lf 1024097))) (node (node (lf 8191210140077751713934) (lf 1117015865977405536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736546106338197510) (lf 1080959575597367342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1130517866685792292) (lf 16577781959) (lf 16577781959)) (node (lf 3457321) (lf 6125057704176870785044) (lf 3457321) (lf 3457321))) (node (node (lf 130304007577771) (lf 954868679756480528) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 9150593972437638709312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268718) (lf 1062958374113345606) (lf 131957436268718) (lf 131957436268718)) (node (lf 3514795) (lf 8560081973902582349860) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p31496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466a8f0d02323ab1b0434f51b58a2215cc8da90270a82150c815900b0caa0e3c811901523aa1ab28efc5410daa40aa8ebc0592349196632c8304a34f40948eb86d3205a469c8ecc57123a1469e8d391d70da646fc81651d7a34e46d48eb857123b1201641c88050a35475e8da902d0a92165c31791d0a36b15242b985970c7a3fec0e391df1fd1469e81391d7234e1adc369902d0daa408c81586510dc246d48e9c02f088a460433487298e521eaa415c8371055469e8eb8575204e0e3c805802f23c2469c7f48057038e3fec8e981c723363fea8e9d02d0ada06341a49023055a474c2cb851f0a9640ac32891810f561fd440387790a3606bc2cc821d0bf640a28e9d1d32059469e8eb90230aea469a8f0d02323c23fa40e38ffb02963ec4165919aa3c315d48efc1952385475e813901523ae1adc02c90230da61b54816902b234a194437087af1072209433551dd8f6a17cc3fa881ea3af475c80a51db8ae6476681486f12059475e8e68fe9038e3fec2b790232336475602c82ad029605347d88f87059640b48d2846d054e1ed481587f50d7a1944418869ea3a718dc8e8c6f12051473e021808b03fa02b28e6c577223e472e7d8814b204547262a48596a38f166c2ef51c5844217ca8e1c2c90379470631785710bf946fe3789029237b18bc87f51bb8caa1ab28dcc74b0ec946de0f48304a36b0e3c80551b3805e46028d8c577223d46be8d58fe8a35b20ec3fc8508a35715dc8d4c1950379469e88f814b1f6146961a5856b08da0e028d1c23922394686328869ea33f08240fe8304a33b43943d7519b868e0b628ccc7f50ef146263da91890b0d465e25a83e2a32b1fd43bc8811035e464e2c39191843a1814141518f841a0f84058518d8af21ad48c5c52d0c0546263fa8810a30f44c44055185859640b28c1c52d0d1946061a48545088a0d928bfc17b027d121e50f85e51475121624284b3090d45f62198482a2f719542ab8534a2f3111c1b251778086454a8bac347030545ce2b58473070145c602d8085001545be147868ca2db20b43a1516b8022003409d51698caa1b4435850e380f2438a0a1c03b0102005c058413f8286006409f51678846137c1f6483d907a1e0e4108782a2cb166c2fd5163811202b28b0c2bf0609457e081813c8bd310442f44f6b8f7620ec3e145e9818617a47b54c0d8822105c20a8c0ca2bb0284545515b8b361782359c08901611abe35785270d65417682e905f0c0e416a1e9c33307a545661a884dd09be0dda3c8c8350f21455e109821b03c602ba8aac6ad0d560b342405153811202ba8a8c165015d10d621a865ea29f1ebc41c8824a29b022406b514b832e078c0135149803614d28a3c56f06ff0d2c1bf5145869601941c04827903a209a8a1c28b060945060258118a27f06542be8534a27b15f403581baa277087c4ee47cf8fea1f3a89cd1310f91446600c9118a26f1aec70c513583c209223eac8350fa9196e29a86db0cb61312899c18b006614fc0cf48338ae2165a3b7c00b0ede20dc38f472d8e5a20ca1b1c34906c50dee1a5837aa26320dc3d6512f8962130c1f2512b8db644aa896c3490a7a0d8a895c657098944a634486ea816f040c08c40b38166003c05b512789c60da41f2512582b60c9c0918176a247056c19580c502f144862ca84250c991a1634286770a690f4e0f08277049d0f361e6849f07a511de23b87dd0ecd2ff637e86fb18cd1bb63768bfd0dfa3002376c70b0e0231a2052c4e70dd9002636c86eb0dda19542a885348007002400183c101491c9600587250e450e2e03b838a8ea320d43a8438b86a611f42bf838aa23f065416381bca23b06542bb81baa23704f488cc01f01ad445e1498304a22b2cd454780a114c1444e0818140a2230d440c9804d004d443e2a983df06ed206641b88188e531ca4414510d9a26344426247718ee22032885c7f50f551dc641c8770a21305ec06d4105820a0c12880c17b2201024e0b28092845f08d41178304a20f027c0508a5e8fcf20743f351058af6160c12551038e5e1da2880c0d7003e04ea87fc59b0bf143f62c081bca1f7042409d50f9820604ea87bc4e308bd43d62bf90f386a60e2a878c3530b060e2a0dfc1950b0606fa877c4df08460f92876c7a70e7b20b439e47c190861f0240ac82d102943ae26f83e4a1d3138418c90e78db21bb2872c8390f49438e2c181bc8fbf205441687a68fb3210c3ec47c58e961fe2397c72f0f891f7639687dc8f271f7c3ff8792a1c31eac3fa8772a1bf0c4c86647e58f4a20e43f250b58a3642d43d150dd8f4a20e440650db82c2059406b50d98af217e286bc1e104954356293852d0bf1434e28e851f0bf143462bc86aca19f065c0cc8304a19b078410b50cb87621312864c00f01ad431e05c90c58e5e1d2407c47598f3a1d2e41d87588e631cc43a550c386aa0d5c26250c1885e11da401c2950ee91e36145877583c20c5c182460182b2136c0b545ff906e1dd206ec5ff0a4a180206dc0db002e0372399c7330f191c8639088030a3542fe11590bd908e1e2641087888f0b210c3c250bb8866118285cc06701ad1d8e42187628ed71ffc3b548419086210285bc317042542d641b88028ebf1cc43af50b382b202740b690b181f242be3ac883b0e8d2cd68578b35013e2752857c09d0146284a856c3af07c5) (ReplayFast.packedGroup 6 0x14f42b2818d20521eac1a3919488fb11f48114f878a2617ca23ec06108ce1b0c364902d205611f42bf821b859645a210ac21505d6086a030d0230106018403591f71f6101867d88fe9204605247c38061019e020c01e87f180da02023cbc6070b0d0b9625382e50f2e1fc2902c085019540a601b9178819f033c9028466a04f166c2ed4ef1a33a0dfa067c08308ce16140678fb10ef301a43a1c08100820e8214bc17d027508d601e913c819f119c80a90230ac60d2c237814907023e1c3da87f51022033c2c3853b054e40aa067c083204605247c3803d242202040338f4708ce40542b1834b08de0e043d8882d0e861ed43fa8779068e08d40c68d7f1afa181430d8283050a409c10e820d035e3bc40918085019e0a5c90683f7047640a2908c23508ce07247fd520d85061dd4142513d80d202023ffc283050a1e3619b878c8f2f1ffc3cb42359fd208d490641bd80d6065489e857d047e090c0de520d81063e1c905c03d104b01ac040423581063fa4035819523b640b48118825046948163659022a3b701ac8e1477b8f321dea8e8c3b107d106f60de91cb85760c128cfc041010143f603390fb8102003c06c50c980d24322412c2c7104908d611a81bca19305040088080859b065416690fc9d13432404041098e4a1eba041ce890106016490290148107119c74481cb1fd2020c87191ca8107119c74481cb1fd206549058ffb202a0d2c2b1810908d20e043d8882d0e86020c7c3902302963ec41638075223e43e40db857d02e2087411b90291e8e0fdc03f80cc846b15f48e840839d12119c80a85630696042423483810f6220b43a181cb1fd206549058ffb1afe35f49088fb1058e01d488f81b70afa087411a823720523d1c1fb807f019a032c0b88083010a45ac87d919e8213119c744901503963fa40ca920b1ff6476c1638075037a06dc2be8237241a40a47a387b107ee20b43a1920b1ff6119c74481cb1fd201d40ca82c7036e08dc7a38235043a35fc6be813f028205c400f801102120334070919f9de2467c0565217832a0b242c081b8a42b04740645213832a06f40dd82bb045d48460a38e88a38706548e147d390761f4a8bcc3490a7a45e23acc759067d481e1a59206a25744ac262810b08790d961a48364a41f0c64182520d846e08e47a387e32051482e74481d308cd438e0ca90e2a4131374287520788de0e02902c057240a06547f4520580ae01547f48fb121c70b1c871520380e643ca8d6d1ad0fa5470e2c091c2a403167426251ff80f243c28fec6e118d947ee19e8182902720e440951d98a8a112c33751cd82e204f239fc8370e7d206e416881aa33707cc2a183c723c140960bd813c8f4b003c8e6479590861e54172446788ce1e940368e8900ee472a418c34705091e962339025202a20c40358fe900a201a47d8856f0696003400b902308de0e043d788390f4a0e7480581491f0e0a9c8159181088a151401a835f1de20ed40574831a04a119c6bf8d7d1d12466c7f488310da6408c81686f12052071c7fd8637029a3e1c1a38297053e0a0c11d8233060920c68128467202a466c7f4856f1d1201448ed806f1e8e071c7fd902323b205343da8f870fea0d1c41882d923ca0a9c156902d205611b432886bd0d3d477e18b82aaa3b3408c80a91a50fc640b481485730c6e47628edd1cb1d1147560c682ad23be0b440d7821d04fd46be32a86aaa3373a2403a91caa3330fdc8f987e2a30b04641b480aea23715242cd862f0bbd1f8e2b383f706fd119e812919b1d120e5c233919b1d12409480a834b0102408c1ce8011005200f401d900b1f0e3bc4223911b236246147f480650ade1f8c1c08ffb0f5e20e43d291af06c20d9481583c70a6e1b54813863d0b2e20cc8ed511ba3363a24040803d1f0e408c412c1491f611f8e2b78065031a003c008803b1de2038c7a3817b01aa04ec88d821d055a46643da4467a3363a24812839708cd1eb60ca90e288cf466c7449025202a475435b86d30daa408c816902b08da19442338fb123623fa403291a50f5e1eb441c8837104a1f8c1ce900b0a8a111433491f98dfe126a8d7c0290082460480544678ad60d2c03191730f6a1fd4418869f055a0abc8d7446388c612ac23351d5a02a0d2c8cd8e89204a47e47d891b11fd201942b7839d2046402c0408011005200f401d91851f0e3bc41c084470f5e1ed43d888390fea20b43d288310e860d9428a91d522d60b640b8817b068e3d1c7fd8085043e031a8eac2ad0596475481651f9a04647de0a491eca2e345c43d8518588d211b48c28140a3eb46748c05171905a1d0c06347238ade01940c6834b010a087c8b8872b0e4e1c8c3cc87f510721edc3bc8741070206bc09680c6a3e7032c8f8d16d0f6146668cc81aea3df15cc2cb51ed9f0e47ae01e8080a3d3165c29a81e90bea093a8f3c03b0101479616582d8a39f0d1c8e7818305b20ce48f1c29f052e0c128f0c5990b7942d62cc90b4a3bf0afc162919ea3b3165c2a683a2a39b05ec06b51bf846e44728dac5290a56009a88dc34b070211a488d51a7808602ba8cdd025234e46d4816919b204e47648df519ba3be466a8dac6d3233714dc8e68fe9038e3fec8cd8575071e165c805863d0a86409a8cdd1b5239a3fa40e38ffb202a40b402b85150a22408c8d2846d0f6a1fd441891e1055a)) (q (ReplayFast.packedGroup 6 0x28bc1418285025240840f0823b041645844fa477780c21ddc0729249232205249268fe908de1ecc89887e71016126c21f923d0232491a926ceef230a3e128c8cfaf23223fa4925c5390c3a4622924c50700c1491e7c6918f1d951dde1a3805d00c21ddc7f487b10f6e45b43e6877b0a0e107c302861d0506087406580cd035e021409191919db2463c7db4777868e01847d7850702923e143bb91851ddd1dde030808514320174094812501921cfc8b687c90eee107c8c881ae8f9f1f3c2105245887e0dda921c53b0b0d48f629c861d0b0d48e6034915ea42b11bc50c400380c201b41c880031e7e3fb47f88feb232b479c77480e50a0e3f94774902d2329000e1c8806d00c2000c7a58f430aca14f48f38ebf1ff6439440685870c223d3c808c57b21e5000e0c6839100da018402e8003205e40341a48fb923ce3bcc07280851ff600d480987a31f661cfc90a800a9f730fd4879857b2065000e03680612022000c8f5806d23ce01740c68fb924723ed47c592431de948e602e85652472039476c923b82923b2a91cd2390a7a0d1c91d5239a05248e291dc7a321ca1cfc40685870c0a0a0c10e80cd232705c40c1400380da47ac0014f8f854e1172001c06d23ce0d2402e818d23260fd408890f30af63e3c77c8037205203940428002a327479c02e818d245e159429e923b01ca02047658347002240a40a087a321ca0ab42ff880d232606ba91dc53d23ce404c1a380811d960044814813d0f4643940b8873f101a464c066522fa48a3bd2809c349010a3fec01a923b0f453ee61fa90f30af63e3c0a48fb8a0230e440368061201e48f4036922f00da479c77680e500da479c77680850aca01740408011027a05040b882ad01921cfc8b6880b0eee06bc10e822520260d1c14186050c66161c29c9010a48b00d491f843f088e3e2c01e80b6a47f0d240728085078248ec91f5243806e02141e0924186920404223800b247f1e8c1b0523da3d648ac7d6523b8e7e002c06491cd81fe473291ccffb1d9548de26e845ea46b137c1f14ff187ea43cc2bd8ff0a4670ed41df80b124630834818503982e20322088c3f521e615ec81c40038f461e9c005873d0222000a917c3f521e615ec809511f810a00d488f4829819620a41b0522d9f5e3eb476c83f300be02141e09129a252032a915cf8302924032914c11502193fee01a8ffaa3431adc3698f53055e4682913c54506c9489608e80c6a447141c20d52218c4e161a90fcffd02923e0290ecffd08e2401a90dc2e7059d486632e82aaa42315942b79018a3ef3ea47da81c91f5547b6259850ea37f15cc36791aea23f447c7fd51b18a220d8a8ced19d0701466e035882ca04311bc2389020a32b00d47fd841b22f71f343d351739db211bc779501d87ea0fcc80e43b18762024a8aacd791af613128a3c3c106c544ae02f83f31dd23f948168085019244a63a0916d21ca1ec4859c3630a220dfa2b6cff91e8a3bbc04282ad1fce017410f82cb018e40848b6856d2165448e07580e51dd5447e00587a2a21f20a4064510180be3fa43d8916d01920334042821f1dd5435680c8fe703923fe2859c777035d40b677483c11fc9405680a8f46a057158c1bf47cf8f9e2042811c5630c560dfc80ad139083d402e315861920713fee1e0912c908700c422383c106c120ee018872490730b347a94837a1aa1aaa41ac57121fd20be1f983f11e9d20b611c88238afa06ea410c2ad027d2076861912a8e47038c39148098b024552403c30b21651fd603791008fe7019c04047ef8c1a466a3d0c35122f51e661a59172833f1b64894416b82b205aa0b9c15b02e505e60ad81788317062c0cf416d82b205b20b7c15902dd059e0ac816682d305640b4435f86920d7a1b0c34906c10d9e1a4836682ef056c0bb417582b605d20d7c18d035d0e061a5838086fb0d2c1be438386960e0a3b6c7a10ed91d863d087608eab1e843aa474d8f421d320efc79903bd1cae3cc872a8e4f1fd439347b58fea1ed238fc8210e3d1ef641087bc8eff20843bf474990421d223bec8350ef91cd641d87348f7720ec3dd473790861cda043c843010d1e3e421878e8fdb207441747cd905a1f3239dc8390e75002e41b800a8ca7208c329451b9012146a3f5c8070a35129e3f984a68fd31fb425347818fde129a39bc7e9094d1cd63f584a683bf1e040ef40878e6a021a38fc737010d002e38f800a8e4f1c9c005472b8e56002a7f4c56f00ca0fcc1bf47e380be1f8a7d8c06923cd10d636d84349e8f01948a340a58db202926bfc4fb224535f61a8910e8f4b01d488f410d82c6043232fc6db0cbd07ae0cb81ea837706540dd41b9832a06e21d9c3550765069e0c981a6836f06540db437786a20dda2d2c6dd0b491bae36c86ea8dd31b6437446e78db21b9a21ec357087905fe0b0817e8ddf1b6437742cd80ea0b3223ec0752361119e03891be837f01e40df40cf80be019479f408386220b62030c467202a033c041806100d2017c3d2446788fa018487184668f5718142fc44678106018403484670f4b3d1c3d2808088cf01841c5902d1fd2119c0e48ffb01060e44805902300d201743d591ec90531cfc3d147ab88ce14f42b2808300c201a46be8d7f2052111c7d887ab055a02041a387f522d62044414817d0b0e18149068299205619443374fb188ce) (ReplayFast.packedGroup 6 0x152e3658f4a841b0e5c0368f491e961b0c87a8f52824301840908397073a152c7f38feb1fca0fcc02f87cf1f5211bc1be87af0f6243948b687cd20763ba401d91e7002e00640a48f7f015e046405683b5087e08341af85431fdd152e090839d072e000c030805d0a96405c80683f31fd21ebc3d890e522da1f3481d8ef30076479c00b8019246618cc9108f888c67439401b83630a8640c431e820d1061152e1ce86b700c218cc1f98fe90f621f346bd80e51aee152c01e8081002e00643ff86050c7a126420c83b5077e02bc77b47ff8d6e1ffc05780ad0232083427183e3098613048e747ff997632e43ff454b8d6e15bc7f487af21ca1edc3bd80e50a961ec43e683f31086181431e850708320efc7c681491f6d210e2b78fe90f5e43943db877b01ca152c4218f770292347c68e87ff868e1ffc16c484381ca3fa43d790e51085152e02e80691f6244f40088029028246041568efb035e152c11292231df135de6bb8d751dda3ec47d691cf02923e0a6bdc05d0c6601841f98fe90f5e43943d887cd22da40e48c28d7b0932082c1da922b1b0700ec8f38017015d35ee02e80691f6244f40088029027a05c40668225242118ce1cb86b700c235e46bd834705b20a2c6c18633203a18dc141823b2419360e6bd8d7901ca3bbc7d891cf1f5e05247c2463389222862090c003024218cc7f58fed0d6e1b0c3648ff51fe60d1c15391e51efe05247d446339f1640bc0308fe90f6e1dec2b7805f06f21adc1a382d9055a06bc10e8225050609fc1d0831706a201040408d811b0640cc00d86330d8a1afc81a90370caa155c8ea85790432168c29a4f8b80c20fcc1bc86b70742010489e86cb1b0e36147da846f143203940a48ef5239e3e2a090c06102423fb47f38feb00da0e447f891948243018400190191f2240bc090901700da3ee2090c1211f66405c03691e71de603948874f919f623e440728ef2a03301740c680610d96406403683910222479c040900f1dea48bc014803d010a0f047da92411f15404e8bd841c9f233fac090806900ba06348178ef3202e3ee48094121a02e0e44806400380c2000c1cb839d024233bc6788f3f1e923d147a180cf0ade0a04799846f07021ebc3d990e50fda052479583451d7e473c2fed1a10daa3d421a2c03523020a9c7a842818ade01a47d8913d1d7e0044014803d0782050479582ad088e0d843d185ff226206bc7a3821d105e15c431b85fd22ca0a0c14085a3068a0862105cf472272106a090c003073a0e5c03081211fce3fac7f283f300be1f3c7d4846f06fa1ec48b687cd20763ba401d91e7002e0d1c0c48183041602ba3e7c0691f6244f477480110052039409e817122550486001806100ba04841f98fe90f5e1ec4872916d0f9a1f3c7c8903b1de600ec8f38017003248cc8c89221823202b421f820d24420d7a8c8cf89232200dc31e83632443150c81851919f1200dc1a38363050a150c918503b81ca46127c8c0610f9e3fa43d987e70f621f348b687af21ca15bc1f9805d232248840728f91007a020400b8019248e046405780ad087e0ed4106835f0a8615147db903b08de1a0c61d5247a2e6141c24d844524770a9c77d4f9180c201747f487af21ca1ec48b687cd0f661f9c3e783f30ade464491080e510863ddc23781490a0e126c2228f910daa30ea911c6371065488603083f3230a488401e8081002e48ac05783b5244548ae8b98a18a443018442192151eef3ddc01b844706c20ed41df8143041a3eda421d23b108546463db877b0f621f348b687af21ca01740348fb1227a0044014814123020ab40d78225242203948c85211a30246148c8cefb1df2152c31b86d51065210e76c88431eed1f3e0308fe90f661f9c3d8916d00ba0e74806903901ca3bb401d91e71f6200647d6846f2322126c3e7922aa323141c8065039873a403403083f3207248547d6503980d23ec489e8eed0022021481c813ca2c3152c2b986cf0b2d04860018397202e048401d8fb11f5e479c00b8019068e05247c28119015e06240c184e30a02143a105c50109be143a090c003072e0e748048349202e01740c680611dde039404280350782082c7d783470242407431b8285050607b410e80a70e721cfc912800a82433ebc0308a190a0e106c3e581210e49082e1e08035010a039402e818d00d244f4008803d027a3e140b8844706c248fc3d187a7203a1cfc39e8637018e029c10e81ed0501000e1058f490416000c03091610741463e898880b2441461604283c10192106c0b8911f8a0a0612887c05d221e047488f516180823fac8179017242201741f98fe90f6244c41a3808122da202c00b923d2062463c77980e5010a032c10e8225050618cc819511f869201740c6911ea21f02148878ffa8417000c1d0804104163cfc7a29211019e44f4799808100323d1423783810f661f9c03081491e56141c810c49b0f9f10fc08c477795d6048c5d9420b80060e84020806104163fb47f383f300be158c1bf9131101648f47f7913d1f521ddc0728ee9041a0f840a14777a42a3f9a105c003074201040309211041640641f98081002e00640348fb508de28640728ef5029246147c5420b808201840408017003201a43bb83f3203a3ebc10580e502924932105cd7b1af20d1c0a4924d0a0e189c105901b247a0f0c3e7420b8c66))) (q (q (ReplayFast.packedGroup 6 0x20be01e8825209e15bc09587b70ef61ecc3f3808100320d1c08d8379090a11bc3198f7500b620a441781af043a089414190a9085218dc84b90a507e607143658c3b207a0a9436b482f8a0a00f415682d90d6e4082414c347031118ce033863300ce0204414904f00ce003c014803f007a40f47d38547038a42941cb839f213e421c84b844706ca1e8c8988f4707e2036411e90a89053019c11b90fa9047019c1f34633a33e41e22b6c23d01b114668f38f2887db071481e83e7807e02020dec3e7095a0fb2041c5d30c8d000e12288228003000c0358001010643c47a2408381060004001806b00c202040148041007600f47a18ebf1e560f040788f41105a3d3c41785671e92111c1b087a322620dec095846d10723cca095c063240d020e000800302563d142b68f331e9211bc0418cf119de06f40a4829f1e55083632891810d3e1fb43d4408380c220bc50c4001800601ac0308519072e15dc1ce81bb043a479c00080e5224647ac0408eef1dda3bcc1068ecb00520fcc2b387e3088e1ebc3d890e510360d841b284151f0d0006001851900d6479c2bb81bb043a0e741cb806101060fcc02f856d0c6600047798085078200d4894400180d615dc0dd821d23ce0fcc319805f105245cc76c837d0f5e1ec4872916d019605240008ecb230248ea414c05f07e6021401a80cb245a45b423787b106f918ce02f88370c6647c41be456d800611f428c40838006146403591e70aee0e741cb806120123bbc1e080830ada468c7fc80c7237a406a041c39d072e40242c2808300d6479c777803500c215dc0dd821d08fa3ebc02d8829088e482c7c24837a01a11bc7d640cd8b3e0332414c085078220a2410c035078210743e587c921ca44c4859480f80be1f8c11191f28fff18ac30890028f9f0e8439fc041104918ce7d68eed00b648122fec1e90a69033e067841c8adb43c480e454b901a161a28cc00300d604ac3a145138d061a041bb4511a3120dfa22dc45b06ed0d1629285da841b01ac41691e71df104ae001806b21e1033e2af87c90f9a206440785f30a26161a066c08b03d5020e80b8397205d017686e8586800701747a4805d00063d04030808301e23afc7d88f331e7e03347a2856f019e11bc1c087b30f6e1fb43bd812b1e9617f412e81af055a0abc3578f528257017479f800303923d02041c05d1e92017479f8061000603347a2856f019e3d0431681c91e960e747a1812b105e141c04186b702423d341df854308421f2c3e490e522620d7c2458380810718b40e48f4b073a3d0c095882f0a0e15c42b7808307021ec43d987cd0fce108424d83bf088a3d347a886d50241020e237846d1e663d4c03486d30596020c358916922264862095c507202903fe2bc8836819b3d041cb81c91e9501760668feb00c2000c0668fe301d601741f980ff242a3ea2088c68308b903fe07580691f6204441ce80ff1fd90446774805f07e63f948168035225605c48af8f7f088e48fc1b085191de103fe075805f07e6158c315837f0f621f34283841e819b017402f806107e615bc7f487b10f6e45b43bd80ff01d6087c06681af022204ac0918fb2825701740308fe901fe1ec43e6812b01d60fcc24c862d083d04ae02e805f00c23fa43db877b0ade03fc10f81af07e603ac3d8916d019a048c02e805f00c23fa43db877b0ade03fc10f83f301d61ec48b680cb00020444095839d0f5e43947d691811f761b5450f40ff82560e7402e80611fd21ebc872800301fe3ff47fb8fab041a448c0a4803b23ce3e0400b8019015e04641da82a7087e40142a2835e841b0174001806101fe3eac7fe846f04170fcc50c412b80ba01847f487b70ef61ec48b6856f00be0fcc001812b01d6087c06681af0222048c8fb412b80ba01847f49131101615bc00180ff23ee04ac891803b23ce005c7fe8fff06f201841d0820b247a40041f080ae8257000c7fe800300ba01847ff837901fe47dc1d0812b04171b2480282a7243d04ae020846f1fd244c440587b30fce15bc1f9923d2002154c283820b09360ed492240ff9fd21ebc0c6805f07e60d2c0348fb1224644047758171010a457c09e8f8101fe20ea088c20d01990176001806100ba3f8c7f380eb072e01b41c88ff11fda479c7f2862b205a3ba420e917b1ff5031e2a18085006a07cc05390ed06c501760308003022243541ce9009202e3fe410f80eb00ba06340638017003200340348faf0c5a05242838f8502563bbc0578119076a0a9c21f8421203e1f2c2a290e506bd04ae1a48085006a0f042a540c7822243541ce90090692405c7fc821f01d601740c691e71dde021401a83c1068a3ebc316850708421f2c3e490e50e4a1cfc2ff8363018e144409581ae8a9710843e587c90e4a1cfc91243459dde0f0401a808506923fe407583451f0a111c1b087a30e7e002c8e680c6868b457c08181710ada0502088c39700da0e448f38111205e07247fe4111a24601b41a281c9043e0174088900f1dea021401a83c101961d0439f873b0f92029c134841c868b01b47ff8ff71dd615943658fff1ff64394406853d0b0e184480890028503434c419420d82e220840d741218ae2152431785968007000c0908f3f041a3d140678f49041a3d142b78cf119de1adc030854b073a3d0c1408f3308de0e043d790e502923cac8e783451d7d) (ReplayFast.packedGroup 6 0x42a61cc9087a10e073c0e48d6ca10f36140e08da491cb0bb417f821710a6058c0b28da911ca009c0c9908691cb0bb417f821710a636a4472908783823622472c523034d214e2618163096205940ca802706a2148c1f5885319b223940d38d8891cb07bc85248538962130c1a883eb210e07c446b885311ca073c66a48e58962130c1a883eb03e2235c4298cc5077e2394666485383e2223c04f885291cb18d431188e490a707c442950878a46421c0f990a591ae427e4479097813e214a468c2ed05fe085c660816302ca23440ca8027039e148c843c1a71971234666081c91979233e0b1816511a2233c013507983e232e2835d0db195d05d60928174833f139418c819e8c67160c03c86328b97028c0b645c18b82172c29a504f86ae0d4c2405031880e132c051816d1e8a40c281ec5530aa2117281dc5030d4a04e424145a18dba16842625039822e1a0c2315037826204dc01350358866117a819c1e7049d40c62658fb8a05b17242df8534a04719e43438534a043099c03f80fca03f0eac1d1857521e52006267901a8e9b1d34400501d897612d4241501b861602740b650198c62471a1dbc42f091a1142128c4a5076e113a126c25105e6093280bc5a721cd404e2178736a01f17c4115500d89c2439a804c5f1217e1be27fac58103713fce18a90e69fe312ac2414fef80e206da7f3c555034d1cce115873307fd3f96163807521f13f7e115876b0f153eee2df80089f730eb41e74fb78cfe1baa7dac7270fd53ece2e68faf8b8614d27d6c1b504953e9e18d8fa69f5312d41f44fa789c23dfa7c8c57d03713e36038824e9f17070c8224f898ec21f5a7c2c43309010ace0d582b29f0701c40134f7f8ba2439a7bbd10307fd3dd62bc86aa9ea71a5434e8c609ea31f5422642b582520ad27a7cf4507951cce39987c69e9b3d0c0a74f49879e3d163de875c9e871d2c3a74f33842207942ed4f2b967e303c0518a969ddb1d243b44eb98a9e33c2720c107004d38fe346828b241d0b9621782e49aef112c91343ed8e5e1e02001c0710005002e0058eb903f6413c6bb81c307d935de7768fa683f7002c75c81fb1aee42920fdc1fb1c7d18ce2ad804d0c6538fe0058eb903a641aa117c55b009a0dda0fdc22f0afa002c75c8e411c7e08e40dd81b9002e3cac31b90a503a240f416082bb053a0c140fd85a303d53cae117823901ba08ba794c3cf1df71ef43c04ef98a8e0d8a77bc547228d3bc61d785a49ddf05ec037914c845f42a41178ef1214a002c75c8ef7209e070c81e80491ddd3bb60058eed1d713bde0058d771d713bc6006800b1d72072c0e981d1209e41ac81e8049008a3e9c7948ef1210e016477b8fdf058e06dc10e82371eea021407091989def002c0a38eb89de3002c75c81cb209e438c0a38fde845f002c75c822f214a3bc481e81c3209e35de23e8d771fbd3bc60058eb905463bbe7d38eed829a427a117c00b1d72390471f81cb03a60744827906b207a08bc03a8fdf028e0a8c7d3422f853a484c28e81a7052a07ec1178305058206da774c583037535ee0fd83049aef052c84f4d1f8a0a06224f7c12313dd33c601f81a699771f543f4485b80d60f9a421c4a9090520de18b90cc8e7f153c0d3403187e6408a005c0310015016e2238364806300c4835805b207a146601f913c80b7073c0e090a508fa413a005c05b210e01b4005851880b71cfc84f8379090a00c48358843214a016c0e4904e80b73f7c2378f7500b6210c852856307021ebc872806b106e425c1cd9079205247ac7d348379fbe11bc7ba8031106e41aa421cfdf08de3dd4018906b073e425c41bc3f301d6286239fc00b1e521c8e01d87f2821300fc10a400b80163dd403380951fbe427c018906b02121c8c8438391072e0e5483c90a5212e06f431583c11422191c0e48003209d1c8e84f8fdf00163dd4033810906f2018c23784850e7e42942b18723230e0e0239fc095073a0e7c83c9097037a0f04506472380ce00c483581c9039e413c81e8003054a42a485586130d92490a084c03120d603c484b839507360e7c8f5908720f242947d3806308de00d42b1919d22f1002e7ef909f006241ac04280e3001605c408491eb00b600c4835806d00d6421c827846f0ade087c8b88380821304247ef4633a35206ec3c681a6801700c483580e3010a3f7c02d909f0016421c242846f1376052408e8fa70c661c8c905904e8c6700cc1f6c2a32079002e04a8391072e0e5483c90a5212e06f41a4803507823fec42d89b50f460474005410982923e9a018c109209e466c854806b0c663dd441b908700be1f8c1fb87af0f6243948b688431e520214018909701ca032c10e911d214a3fec39f90788063427c084904f073641e41f68fa710863ca401886331eea466c8548837210e1f8c3d790e522f20e7c85248438212413c41dc06b23cd20e62ad81a6906f0424827806b0a320e54084904f233642a41f68fa70c663dd484b83f501ca0e441cb9079213e429481483c10c22404a084d09f07da3e9c3198f75021242941ce9079006e111c1cf8397212e421c7f487af21ca0d941b085370a8e0f0481e8f29007e20be10281a68213427c1f68fa7038a40f401f913d02923f7a080c101010a00c41a5810902550fb684f803d07da44f47ef43ed807a2094827882f210e01b41cb83ed2149)) (q (ReplayFast.packedGroup 6 0x33dc04280e121fe33dc17f82f51ba2093c8cc81bb044a364206ac2ff05ea15c42bb85751ba236441258dbd00ae03548358cf70ce702141129198818f031c6dc81f5190e37140098015009e15246608dc1225e0f046598db10c5e166c09085350bb61adc32786df0ce637542a291d29b6337446d88dc11b8a12e4258850f0a0e18546114db19ba237046e282ed097212c42ca850f0a0e309437886fb1bb23eec6134cb383ea031c46bc575074507d606381f51b890d9e29285e083eb36e401f8d710a8e00f469282ed05fe084466084b1097e111c22f839f1b8244bc1e08367150e027450540c7809a01040258d71190e031c69240d582ca058407088d6818f070c6c8847d1a9205246e2404f81aa031c0278db90082321c0258cb2809f031c6608dcd01aa013c0fa8d71007e01246438cb39a4a05346e2404f8962130c1ac83eb018e33046e683c701aa0bb417f8217009e01241528d2506b212c425f8dd508ca4352027c4b109860d641f580c7198237341e3854301aa0bb417f82171ae20d9c643804f02c2070c6c88fe511b735240a58dc486cf35c4014803d1a4a062c3b9910b1b620d9a063c0d505da0bfc10b84c30962031c66c88db07d637ac6598c9f007e41e46c48de11c220e7c0e78e289bc303c41e089c899c3436c6864cb3818e035400a80131966074c7144cb3839a36242a784c305fe0bd40e38da90aee06ec67291a90a6a0b4c2d2800323d1236e02680411b12073464f41f1829a387a063c0d505da0bfc10b84c3096212fc06381f103e632cc020803d07d6117c6f08ce111b60e7c0e78de69bc307cc1e38b2f139236c407190db19d136c60898a54998b021407180a69967035406382ed05fe085c0f88cb3098612c46d88359078e0fac6624db199c2322c1cc81cf1935331606a80c705da0bfc10b81f103e6436c63a80e3139132ce64b81f305da0bfc10b84c3097212c41f48c930786143c2838b3291b7236c6f080f1139107c626184b118e2010401f803d07d641e465c81cf19aa0e7c46d8cb3198a12c425f8cd308be111c59740c7818e07c486d81d319aa15c466a80d50026005417a81c7039a32f465c8def037646a42a790be818f03546d880c703a6436c68440c783a6031c6f3804d21db07346c240c781da031a84bc3c706c536c60e6909700fa42ac0f980d505da0bfc10b84c302c612c425f8165222201241f582a508ca071c6ca8d211b620f1c86ac44b165d425e0f8857101aa004c00a82f5000606ec8d4909f0a9e425c85fc52d05a647a284fc47d1a86052c6c05097802a153c672913e818f0f1c0634ce585f612fc8e18ce49bdf0bec25f8cb919aa153c2bb91c31bdd205e40b910b06c537be29a8ce5854a197a670cce1009a010463f4ce1991600fc6ba41f185fe0bd40f88b0da1b6093a467c2c722d5214e0b18161028e350c163813a83e307c442988cf11a123ce0258d1c91a331fc85581d3037615dc6c248cf90a607c485581cd039e06ec2bb8c9a917732cc0a38cb690a707c44298cb9039e070466a911d1979214e25884c301aa01041f582ed05fe085c0f888bb20f2010446788531ae9233e02081cf0382233c1e38de7223a3652467cb0d04ba272245dcd8b039e070445d41f181aa0bb417f82170986058c2588165222200fc1f581f11bde337465183c703e603b44e448bb9b5a447471641f18962130c0b2816322220fac06a803f05da0bfc10b81f118e2071c65e81bb0aee074c66a41f183e607c4429c3c7161a17c459641f19916071c6ca81bb0aee074c6f340d585da0bfc10b88b710a60bb417f821702c60bd4258816511e607c483c90bf01aa092c0ca80271176427c66e88d119aa439c47786f10df61b8467288eb0d9e338245dd079111e425c66c40d5a0f205940b088cf117638dc11180d51a1922ee467816502c2037c0b18165215206540138351117541e686a907919b107c6479885305da0bfc10b84c302c60bd4258816507d60d440138195049641ac85488cf21aa07c466c50d583de07cc6c450a9a152088c10f8daca153130c25c84b1097e33cc110910ca0d705940b080de91e7214c17682ff042e130c0b182f5096205940b08dcd198237446b8906b03ea0fac1a88027032a092c6c888cf044a235e06f8cf690a70bb417f82170986058c258816510a6373466088d71ae241ac1f488f307d541ae6b881f502c6059485f83c3078e37046dc88f386a2009c0ca8d91073623960e18c8691af33046e682ed05fe085c2618163096205940c99111004e0fac6dc83c711ae226c04e886083e332f46578cb9043e07c446748b782c60594854485391ca0bb417f821710a6058c0b288b703e207cc65c819311e6009a47ec3f320d523ce0f9816502c607c465c91110962130c1f58cbd05fe0bd486d8249195e23f410f85b711e523f665e82ff05da0bd42588249195e087c87388fca153069c0c98523004d22de17682ff042e214c47290a90962130c1f590db116d42fe0b1816511aa235c01348db91b60f0c1df8cc491b733341e38de0916f0bfc0b182f502ca058412488cf1176009c46c88b7217e235245dc16111b6235c45d90bf818a33ec1e38caea1530bb417f821710a6130c0b184b102ca0d44888802711b2222c85483e911aa2144205809f199942ce843839d215742ac0e081cd190542ae6b681c718fd) (ReplayFast.packedGroup 6 0x2ce40e68b3d0926360202bc055076a031c6f78531116e244c02782ff02c60bb40b28c71191e03c41e08c8b2222084463f911b03de238a02ac04f018e37bc29888b71226130c0b184b102ca0154638819b18fe44441f28c8b01be015a003c035083a20843e580070e76029a06fc5710c5e064c31689391619015e647803501e205940b08ca30c320fc42b3880f00ae31d43e587c901be439440c821d1f0e0d8a0cdc05505da0bfc0cd821118e2031c0f780f1116e323c42988e399460fc44e5485385da0bfc0cd821118e2031c0f7804f1bde14c445b891302c60594317911b225e0d441b68853004d23860e6915480ab031c29888b702c6059402a81cd11a232e202ac0c7039a0152429c62d11c5015602a80c70a6237bc45b891309860bfc0b182ed097212c425f816516ea08448aa90ab032a11f48e18d430912363423988e11662214c01388f3225d2dd629888b716e933be2cd85710c5e17e2666d0f11a512dd60b2816311a344441d140578c320fc420e4055818e14c46f788b71226234402c805700aa366423e8d5091a3031c0f785311bde22dc48981c711a236646bc847d054635440a38d2c91a3031c13481c703de14c46668def116e244c027816302ca234420e87c922620dfc2ae856720320d448888d6d16ea362a468c0c7038e07bc0b1816507e20fcc80c91111ada362c468824519dd406629888b70745244e64d816302ca07346c29111074922de0638def1226326c0b2816306a622dc0ca8027039a36140248d3721c62e160a38d5896eb06545864913916e14c425c84bf071e438c8e18483203d22de4898c830a62324c63888b70aea013c1a980c709860bfc0b182f5096212fc0b290ab0326444415183e5191631e422f8c970782111c586824b194608845ba4b0d8a920bec25f859b024214d436a86d30cbd244e06381c721560a8c690814d1b4122de6f789128a6337bc0638531193622dc586912906a6058c0b28195004e01248764b0d9bde14c464d8d37029a386a45bcdef0a6222dc17f82f51bf62c346f78531116e38b466a80c702ca058440780df1a11244e64d9129018d14c645b80c7009e0bfc17685490c7614c4108901918e22e141c98c8f1946159c0b281632222322c01a82ff05ea165c4078c9718ea41ac12591a9055a244c3698caa9227165c35b846d041a244c6534b85994605940b1911105fe0bd42bb85750ae60354641824b0092088463c8cab191e322c25c84b1097e325c23f845f088e11b45c25019818e436c45b90f90aee15d480c50f9818e436c17f88b705ea093c1c981bb2033071c588ccbd1b5a36644078cf28a6322dc1cc853121b6031c80c82ff05ea093c027863b162244748544b11938a09a44f249138daa165a298c8b718e2013c31d8549018e058c0b289130bba14bc2988525004e2c4487c82a5215543e606388b7009e152431d89130bba149417f82f521f12c4617f82f5162243e686d824f03752c4665182ff05ea320c125822120d631d407190ab194e322c25884bf009231e4232844b13bd244e6458ca30c76152417f82f5096212fc48990f91906092c11082a50546329c63c846508962c441348b88a1f315dc87c50fb85a646a2489c63b0a920bb425889130aee42aa489c5970daa1baa45bc04f0b3618c4887804f122637bc06388b71935339681186ea916f166c0e381cd1b4a36140ca857d0aaa22dc67280150a69244e0278def018e244c88090fb0afa44a60e38da4a22718c48b25101a202013a887c5710bf144062b890fb8c6243fa489c0c71bde013c17682ff042205940b181931936244c0d0802692270e4c48950f9a3520b4c2cb4913992e323c2b885550c6212e425f85970da632ac23f846d12de09c416b8912a1eb028c4e250f1828e35326f7c0c703a637ba86ac57b0bf13eee2a98fba99f70fcc86d8cfaa17f14b42f04ccd81e603b4666501981ce03b46574def9bde325a407c08501c60fdc4074def818e058c0b28def2032322c8889079839e31fa80cc1d3018d3eee1ed90189bdf031c36581d31bdd3bde0b18049023137be29e8c71006a073c0e48c7f190637bc814918118f20aa46534defa38632ac2b084b9097e1e8c8729131101a161c3098ca30afa1e9463e8483025643cc6474de18b3644fa6eac35106a60e9a063c0c71b92058c0b08dd5027a04ec16382cb1b2237bc25f84b908fe0d4c0b18165004e064c77b4dd59b8a058c0b28d491baa37841a88fbb004e06546c84de19bc23e3e0b184b1097e3e3c08c4fbb818e37240b1816522223bde0e28d709bab37546e24def838a072c6b8803f190d37566a48dd5007a37860a48d249bab35240a58c869b630684108497383a20a8c6b8493588e625ca0a2cd71038a3642063ccc10986058c2588165018e051401383511b7236c46e083e5078237146e084b90962143c28389349b6305940b180c7028a009c06a804f0a9218ec2cb8cb39b8a0d4c6de83511b7212e425884bf0daa1b4c6ea845d1bb211fc222846d12b505160a28dc483eb19f4375414583ea321c0a283971b7905160fa8c871982064c6b88033028a1e8c1ce8db91dee0e7c6e04145832a3644032856f02c60584898812b234a0e046a48dd908d20b2c0a241f5832635c40ca81c31b2103560b181652369031e0278cc103ea031c643863b01aa0e4c6de90db00b2)))) (q (q (q (ReplayFast.packedGroup 6 0xfa40ca806b01be013c6f5919b078238dc1fa8a088057039420284c3096202541f482ff05da07c40158055042e01e440c8dfe80a7052c6ae402b83e200ac0728085019604746c4805304721d04434834b1bfd014e0f8802b01ca021471b81d11c5207ec6ff834b00a507ee23e8577097212fc03c873a823b025404280e503e2032c0158405098612c41f484b9097e2cf43a08e3700a6032687180790b061cea029c3f500a637fc8cc87e3043a1ec490b916d03f6032408e8d5d0e4b01d416381b6823b12e425f811b08e6047424489490e491d0602984b9097e05842be82390f4a21a490b8d5d091237fc0fd83f30f3211cc3db8aeb1292047439540cb80a61ebc0658e370afa08e43d28869242e35746ff879903f5032e3d7874100a60fd4065821d10d21f8c6ff4b3d869237ac25884bf045e29a615282a308c107c66d481c31b120a8c0f88d3a90330fcc40c49e1838a3622489c4fd02f123f639f81ee91e745ec1b148e38b0e43747fd48e180ce436a46dc24b01b52346096869d1ad122ee6e881c71b591ce639c88b787ea0fcc701486980f23ba2429d1c3090520664d189cb014628223bdcb3513591ce626184b9096212fc681910d07e233fa134c2691b3207246fd45319a12072467942698a6238341f982688a6307240188d9c84d314c469b8a6702262dea0f9c161030507be0f78d9103a636920f7c1c7039637220ddc1610309026602a800d190e026463a807103760bb417f81ef190e07cc1348617194509a60dd820b00a907ce0dd8055013231d4039807100de015c2a48c83191e321c00682ff05ea42ac0d3820b1946092c11081f30ae61b4c2cb863b0ba2324c1f890150dfe2e0a105c01b003a15c458641bb80aa026463a8c870376326a0f9cc7d1906323c25c82f505f612fc65582cf091211cc1578b5e837701c40e48c828133321c02a8099191e01e464181bb0392326a0ddcc8700aa0264647807900ee0bfc63e800d05da06ec10882a3192e052463c41ef842e06ee39f90aa8133026464b41b5877a1cda04cc37900ae015425c84bf0132320c03a8c7d090211bc0da820b192506d602a8099190601d463e846f097212fc1bc848118e2321c17f82ed02c206d410e8223194606ec10b8c9f03e62aec0628b3a837715f488941b580aa0264641807518fa12e425f8379090206ec0da846f18e2321c02b82ff05da085c64f81f3139d06d617f80b905ea093c02a807518e2321c028800d036a09a40f78fe718fd09a67dd8c7d08de0de4134911b074d06d617f80b905ea093c318859b00aa06d403a8c7d08de31c464380510036007417684b103da08442aa826919ca176a134c3b507b6322c01a8cc50e721cf489887a723620e020ddc05500ea31f423784b9097e0de4240805713c1026605c8c8700ae0bfc17a84b1097e06a410f824921560a8c63c82a5194e118422489de80af015c04c81bb01c6039c63841bb813201540dd8c71195e01bc65b814b19a506ee04c805700aa014407880ed192631d4039807100de323c6418c7d0ade325c23782690f6e1dec12e81bb035e0abc6554269990615bc1c041bb8132320c02b8055001a0bfc17690ab0392326c2a7873f0da615cc10b863b0b2d026602b805500d201b403381bb013233240718cfe837732dc0718cea8133015c02a806704d211bc02b805500ce09a425c8161030a01ac00684b10a1e06ec04c83838292348204cc055001a05840c18185096212e428781bb00ae019c1348069097e01b424082f505fe01ac1248099029233a2134ccd301c6341a0ddc39b1f1d02660b0821f158a048c1688b5e80af015402882ff09720bd425f81611982015c67b80e1190e01a4035806d1a9236441248dbd1b8a12040c6856f08de0264063cac501862baa04cc34b010a030405f838314d21ebc08e80990e49015e033806f11b6321a02ac055037600f401f80571032031c0b081cf210e34746c088cf0292350a0ddc08100a9015e02a81bb01be015a0ddc819018e064c0ca908680af20646f381bb19aa031c02a805721b63424071804f0c620bfc0b182ed096212fc0b291eb1c36117c69b8447144e21a41348027139a00fc10841bb90320154063885321b6206471680c705fe0bd41278d09044620647168cd500aa031c17f82ed20d63ba40dd8d091bf603541fb803f042236140f78b0e90a738b46f382ff02c60bd425884bf02ca36941258221210e00fc01382a5054638c42328d37089623d240cc057073e01523e5c43f02263bdc69847c9839e018239dd1c3090643ca003c3c1000d14c6684821f1b49066e2cd91c081bf058c0b283510082009a02bc4b909620584287818480ab14c402a8c93018e22dc0b18165039a2344030405580aa22dc06f805703360f0447e8cc8833733ec6ee405780aa015c06f80c70a620ed46f788b71226013c26182ff02c60bb425c84b1097e05948888211223623841f8819a81bf015c45b80df018e14c46f78913038e073465e8cb9054611f445d40df80ae01540638def0a6222dc48983c101be071c0e68d951aea0a8c23e8ccc81bf015c063853100aa0ed46f788b71226013c17f816305da059488882112236037c7958619033707346c540df876a446c0b281632222037c0f78d8b0de242ac8e18d8c81bf05940b1911106a212e425888d9004e16541b7850f1682) (ReplayFast.packedGroup 6 0x3d740e38f5690bb398c73281c91cd520667a08f55038639923e5c12502522b4a105c16302ca082a3dbc59b21a91d061ed85da8ce7174c05742fb80e2453217ac01d229108962ed80ab0bb9082e0c98045004d01ee015804983f601ec0248225028a015415181ef00ea082c0e98b851a6d082e03d804903de08940a2805500ea082a112c2251b9207446b8422583a643b2024c07b009202646438c9b028a41e2105c07b1a9237244b981471a4901ee03d82250ce6051402a84b9097e1b4c0f982d10d5e0e1c240407b844a19cc0a28055001a1cfc00e80490132064c17d84bf00f637640e38db504160a942bb87cb0cbe0b4c17a4225809219cc0a2809900aa01d403b806f041622ec02a805100ae1d040e38cc119ee089404291991b791d065888d9085eb15243a0407b8ce6051402a804905fe0bd40b087b70aea15dc2b888db00f51ede339814500aa003439f8549003a012404c819305f612fc10582a50cbe14d42e1859705a61edc3e5c2ff05ea01c412781b88f6f1bc445d47419f5e165a0a2c045028919ce024873b0e82321c63f847d0ce6048465187cb0de232aa339c04918fa12e425f86d50da6120c6538cab0f6e18bc33947b78092325c23884b9096220643db8c9290330e4c1cc8c8f1916018c3cc803923e91d06024873b0e82427a3dbc50f0c5a141c62d4741839a1d043db87cb85fe0bd490b8f8d23851ede3a08dd10de237623a0c577032a04846598b0c8e7742ac6c888e51ae1014e02680528e7330cc2f28c548ce71bc4651453197ce1c1c62142698e0a310a10fc269043e326a1c1c72923b109a61348da503863612134c1cb03a235b210fcc83038a31fa0a2c555041e069a024c2ff05ea12c425f804903f60514033806b00da01a41248d451a9233ac6a881c90382087c6ac8d4304160a8c1528d61073a34646b2846507ee35340f8c44b16f505160fd91e700a9047636991ee820300fc02940df872e11fa024c049007600340f9834700a901260fd81f10202037c040806700d601b40a2811d023612e425f84811f1e01240e08000823b082c2a4806d00d6019c0b2811d07061b4c2b9859722a2174c05640df83e214c406f819504d114c60358268870712e408d84bf09120bd417f82491b8233dc6de8d911ba2376445b822508e62df20a2d087028909a61ce90b3028b05146e441f182020bfc17a8555054a014c0d382a3041e0154033806b049207c41ce82690706174c06e4383896212fc230822e84d30154033806b070609a403682f505fe092402b88b70a6242a44ee453180aa014402b8cc11b7a36443398dd0870714c467b42699b8236740e48e0c83e3083c02a806700da0bd417f806b0492015c15182a5096212fc232811d03e2082c854899b13be277439c87ca83e3047402a806700da0bd417f806b0492014402b81610a6207c40c2411d898612c41f2805500ce01b402b8dc119ee33046dc8dbd07e604720f8c50504d104061cd8081073e0e54028806700d63e3c02481f10aaa014c0d3820f020234dc0a48e1a820306342b281c919ee33046e28dbd020234920f8c1f1029236040e28e1a83e334dc0e28d1c80a7081c7f3404987063682015c161005638440f88deb0092362401c854700a6327c1cf83951c3e38a46ff8563038a36a439d8d5d02561ebc872805b1a7600f47c7473b919e44f2065c03d0231014e70f805300fa032c0f883a7009236240e1847d1b51032e06580499c3e1d0401f8c9f00921cea3a0c2a30e8238a40158e111c3e0e7c39d8c9e8e8307c425884bf054a117477b802b1c221d0464f8e1f054a38ec36481f11bd6111425f84b108ba0e546ff85630a7a064c0b1816502c234ec01b805b0f4644c40958d5d00d2009c4b282d302751d060c9816302ca1d046ff8353004e387c03b80528e8301f42c281f106f20e9a0f8c02b1c220e6c64f8e1f03e21cee0a68d3a83e307c41518d8883e300ac708839b193e0e640f840b585fe0bb40b280af01660114109404f82c605940ca8079004d00ae027802b19b2101417f82ed03f602d2233c03b015d07ee0b09174819736240e181d11b5207ec71440b58426130c2588165016602b402383e2809f00ac66c84050986058c2588165008a013c05a8dff019636a40158cd905fe0bd42338d0d07e61cec6e6824901d644ea39dc04502ca1cea233c02b19b201140b284671b9a1cee10280ac88cf019c64f80cb038e36a205ac06d193e032c6d4802b19b2101405a8205038e3732065c0cb00e201e403a8d0d1bfe0fcc6ae8dff097212c425f82a3054a34ec71d84611c3e12042378449185d02d602284c30962059405a883907c5032e0158cd902ca011420284b10986058c027d11107c64542015c04f193e032c0158d0d054634ec233806f028e3572233c02b19c1032e0278c9f1b12032c0f8c1d11c51032e0158d0d012a032c6d4846700e20152065cd89009e070c64f404f80562384686402b880a130c258809507d2058c0b280e50056327c0278da901960fcc6ff835300da0e446f58397078238a40f8885d004d07c601f89e0819700ac64f80e5097212fc065806d00d237fc6ae8481242a387a065c02b193e039420284c3096202541f480cb1bd604761e08a088197025417f816305da059406f9111113a249c10c80a311b1013e0158c9f01ca101426184b1012a)) (q (ReplayFast.packedGroup 6 0x5c18b81a3042608442eb80ae8353021c13b803305ae058486b8bfd0df625ec4bf85f4812f0c5c04b40879b9200cc414808703ae0b5c16881b71fde01d40d48dbd04ba1bec5e58cd91602048c79a41a9836e01d47f781a902fe140c6de825d0df60cb45e58c3f0efa3172043c0871b62061a6fdc75102a9021e6e48db116d620a4019873103da0b4c5d2807f186e37ac04387729b6320a401982d705a236c46ff8dfb00fe1bec7014e0d84ba06ac82386c72085380e5ca8cd904ba06ac6f580671ea937fe16882d71bf636f461bc07f04ba06ac6f5806900ce3efc0bf8f550252140c0618c369b6300cc4148db1030937be03f87729b630b4416b8db11bde37ee37d8bca9bdf07b403f8dbd0ee709740d58deb1fc647ac0408f930052010481f854703161dcc885805b208537ae12e81ab1d1d379e31a83a29b8b20fc3724db182c20c5c0d082a5052a02046d8825d1b7936c603f8db09b7b1bec5ca4db1991231a468cc203060931a675086e11d3919ce3398210984f399472980e51d2d2ffe034813a97cb3a3c7aa80e11df9075e0eb8b0385a61cc20ebcfef19663e445b5807f03ae2f923a9c0fb0e921d4a4c3c5730d5926168b5913c930310f4262478b913a42bc07a47878a42165a3bfc30f1e9a18023bec69d04591cc637d8bfe845b17c427c822d217a1be20ebc5f1018639b20eac069028100ce6e48c01068206146e48c0105a20d1c01981e100fe261c4c18161155a07541398c690bea310412583d31a0602e42bb864b0c8a101421285a7184e136404f8c7d1a3203da0eac161062e07841688bcd05ae31ac4c3898303aa1c0c34a8c691b8a17d410883d301a633cc8f38ea283ab058463589871306435c2fa870318d105ce01d8210812f36c404040339b92300416882d718d601fc5e68b971aee09741928033160605cc09187690ece1dfc3c881d70d7e0ada019cdc918022e5c12e82d105ae31ac1a3807f179a1a540198cb31fea3a8a019cdc918020b4416b8c6b068e35dc5cb825d0e0631a45e68695155a05844c28981062e07b46c990491bce0c140ec8dbd064a097403f82271eaa1e1c3c5817b0efa1cc47df81d503ae03d4093811f012e00ca6f3c28f05321ab4823858b0d8a41126eec24f049215f46ecc06b235136c68f38db08beb2cf42fa85f713c2374636d8d289b9b3c1474c80e11eb5372619e81889b8b2cf413c81e103420a543ba86db0dba32244f085351f5a02026e0c33b0ee92cf62e68b3c8edf12348604033a26600cc3b7422d8be208b26dec0c3188136e627e9124845b030c116469b8d363ed26dac1290d3a0ada0b3c10f02cd36b606084fb119d05ce5cb8b0302e62f326bbcd77179936a615282129b4b0c646c04da18ba219fa0b3c09502cd3676383870b18cd36662bc86b49b2b1c1c63545ed882217b26c8c415183517b664f80c10bd936368dc82e09b17430c0044d89970e06ac5de4d85813e42c210cc2f3043136062e780a49af7174c1094d7986120b826bbc1ab172d35d61908c9e9adb06646964d6989523ea26b0c6dd03ca0c1269bc6fb16a905e627e81788bdb43143b443ef82c60a343ba422b81a634da0d6cfb102fd021e0d08080805b030c19281db04b20c340ac84db013a201c5ba87570eba1e143ca87490f06089c1158287051203d40fc81f70ad206b42f683ef0b6a00b40438fb49abb1e0c3ae4d51884a020a6a6c1a122a5352632886bb07051f7e3ef85bc9a8b1e143ab4c7f89ae16dc63f4d43812a227269dc2f905d60bfc2fe4d3781a2009a698c28f0cbd0e0e1c185f29517135c26d8a8a9a5b0a340134d29862e1dd4867828f0a6934766bf832b1fbd34663dd87469a1b25ec4bf85c09a1332dc006804121e60ea2683c0450555340e1258ceb049d33fe0f3825299f7011c1d545fda19e17f41824cf7808a1cfa5b0cbb501862d82679c071238533ae03891a899d316543254ce585ea14d401180d899c30a3c1824179817e05e266ccb95017e2c0266ac28f0555334e18290cf03ca14d2649c3171925333661f840b184933263bc83a89983010489e4cbd862e0a546bd4cb9808e0dda65bc3ab074201b48794cb380d606da401c1e1062e01ec401821099570b8c1144c9f818213ec0bc4c9783420852649c213191f0a541824c8b852a086263fc0a118fb102c7dc4b5f8b6e2d7a638c1e51de105ce05f812302e52e1619c8304905f01144174b7b825a13dc0bb4b7589b6406a5afc0a103f12cf618b8279034607841094b1180fe03ea586c0a1204127862fa85f70a69127e137833e806303ac0184251893e09424b9c30b20611e5e2af879682eb13dc0ba415f80de409202dc03700b5021e0af80868e3f057c38f41df831e077a2e5c30b0b9519fe18c867e913b0c3c44e479980723be22f9c0371aed018e031879884470fdc3068567044616642f9445b8aae116a027c353009d20e6026883892930c5480645cb89b2172a493c4d90eb2172a472c4d302260c3c0b548e189be109c28748db89aa406a170c4d905c12366341846088ef11dc0bb48cf82f23bb407d48bb89ee04940bb467f8cfe1ba245bc24b049e02247c1489d89b605b22ecc46d1e750f7e2ec80a485c3027c0b642b987aa0f7c26242b785720b8415b405d8a7a46cc364805c88b7012c22d47978a721e5a42ec85d113a074c0e58f54913b) (ReplayFast.packedGroup 6 0x261e3b087e092fb14a42bc8cff004d25e665486e119411e561c283a8833b06241a3819c8f171d248104731817237ea0cec19d05a20b4c116419d833a0622147c24b049a079c85c428784ce2d520cec19d05320a3c16b8d3700660a1c5e68aad00fe31ac34a869b0d8a195474d89871d4519560f586548d373c240f58ea0850f0d040ce82f905320a3c16b8d3700662d5c01680330e622ff403f86fb15562dd43c5875d01721d2458a8249049e03f42be806b199a3434634419d86860b5c1a08d37005a00cc0ce8bcd155a01fc63586950b6a0a1c78486558d8e3c122dac2a50b6a394c7858eeb23b6195477e86ad038a15cc78345b5963a07ac0068ea3238619544c38b60833b0d0c16b8341037634dc0ce4287963a010c68341f9886607de1b490f6833b00cc5ab873100fe310418281d9061a1bec0ce8aab0dc235745ba419d861a1bec4bc897d17962aac5f2815916ea136c3c587570eba07e461f88410f2a1d243c185ab0b6a13e405e80bb050e0a2407e81f707ea067434d86f8988331046444d3784ce34da545c07f1515365638089149b13065c0ca824a85f7093c17d824a9aef019c8a64ce18aaa1772629c69d0df1312636e91b6988307ac6614c378866138c1b4845c825f04d40978026984f2c5403a824898030c9c64f4be586522f2a5cac6db19c129d6555869514e92e1e133827316a52c5658a824e963b458c056801703ce40cc58ac24914d715f48d4497b96aa027455548db86323eda3b9ca6b14ba027c599473196ae02746e48aac845b1cc45ca41eba3ce00ec00b80ac819b125c624402d831200cc16b802d033e236c03f8185045a067c62981bb068e0d0416882d706321b643b984e71b02029437585c505320c140f580cd001e005c04781b701022f940d5897a8ee7314c059877314d702748ae47739ca632cc48b8efd1d9e06ac6c4811314e908b6629834706820b4416b8b55163a1dcc34a81ab00fe32cc11648db94d62c545c3807f0226236c7a18c26972f198c390415d82ba0a1c3ca4b959b2a30023b9cb1516aa2c7403f8c371c1a0a943b9422d9d1e485c751402d8066062416b82d116ae00b45ca832d172e314c37d86951aee08b46204b978df62f325cac6fb172d00b65ca8c6b155625e44be8bcb005a30fa15ac697056938b621d84c4907b1d9c0a9c75102a51cce19680c30be213e420583ad0e651cc6380873083f30c340fc883d0dc92e161458b8492ff13dc246897e9c5313e48044e1f90921be270dceed01e935766ae81f89c2301bc09d4e0380fe055a6ffc04722c537ee281817e9a6f00cc5abcd3716ad37be19680c3201d374603f80f49b931bec5554dc58a0604e40bf4dbd8afe1ab26d8c5810d5936a63b08dc49a3302743c54aad96ae02745564c67897a12bc22f4c5384ba099c58a4c27970e2e5424b8156806700cc0c4447789ee11da606d0af01f92f263008bb59e86055a5b5c4d516d52d865b08fff1f163a6a5b0cb61039607447f14b9389aa0c245b5c11302d51dd6033806b049117d6137825d16d5075e6338c511552125c26a81571e8605a2019c03303ae17d2343c6d9062e324c10984b1054a1bba0ebc27703c20ccc36c831707be2e4c0dd85a70ba21dd4401828f05321bac25584a9030a09dc19982d105ae2ed486886870afa075a343c1e10492034c0bd91e708561edc2448686976b09dc0f0833305a20b5c12583d30f5a01c4679817b23ce1224215868780fe25ec3438273181a3a5a343ca8b18b517d61a38c5301ba0c5c01983df18a60b443438fef036e32cc00b800d0bea02bc215881980fe309a343c341062e06ec01983df033e314c16882d70db207b440c8cd90bea0614343807f1a32245c5da800d0ee62f2453a8bbd0bce044c7cd4d199bd63a7c2f38bc8976b02040338c3717922ed421585e899b30c5c14a8d18903300cc18b83df18a60b4416b81ed0dd22e4c34382a503c608548ab803b001a20625b0ce87038a3a3a40cc5f501b220646f78b6098a70b4416b8033062e17446c0819f0baa1ba45c982a70cf20a940cb81e303ca08548ab803b002a003429a81b703da314c2b890d101b221745b08cd91bde2e5403f86951d45336612e80e7172a2e1c53581130d2a39da629c58b0ef9309608983b6974b0ddc117804704212e4e18b8da90dd12c0e294852f0bf105ce18b81a102e52c0662981131555245e8f5803d00320462343c917172517ee2be85fa8bab0c5c34385d50dd125ee5e487031795245e3818b948f0f15dc2cb477d8ba21912376c5730f0e1ab2300c09f02d117d612e8273172506a618782e0830f37ec3b34097861e1802019c0330311024e06d809280670d04019408788721a8433a8d30806737240d480331606021c0d48186810f25ec3768dc90352245448b808703c2058404b857d0efa17d42fc4097835237245d2897b0dda021c0f0824f00e21eb467981e1049e025c03f817b151612145fa4a8b8d3a04a4741497f885e11da376c1a9030e37240d48917122a021c4bd90d702c217d4376497b8352021c13c86ec8efb1b744bd41a9830a021c13b81a905a20b5c01981d70afa15dc5fe86450c96169c2e984050df62a2c61f8aab184a0eb4187809f1e920b820ebc16103c21e9467591a91a0605fc00e81d70efa12dc4bdc59b19251df66e8913e835306a40c241d7801a))) (q (q (ReplayFast.packedGroup 6 0x40ca843c07f10f541e62f2807f10c933960e38dae8c6b0e7c31a863b0c7e051436e8c73221e32242a786dd06021b6c17b8193194a203c63b90790b2e33941698d02a0f315cc334c6f1195918d61cf8ca10a9e0de425b84af097a32342a1863520f232a433485970ae6117464c847f195a25e622286bd08da3132334cca9191a153c36e86db095e1b6425e81930cd232b42b9853508ba32644bc844512d519a66548c8d0ca219a463dc2a318f519a635b8ca90be6112c3d4882712f219a283cc54f0d9f1b6c36c82a918ce1b5434646358a9e1b7436d84af0db2064c31a8ca50de232b42b9853520f20aa48df86cf206a1a3283cc6d9195225e42ca89950d8e32627ccc6dd0db218ec2ed43eb87c61304257863f1f320faa1f1c4c1095e0f940a283e2a07f2ab40c9855b1e0e40fc6d3506b898212bc0298f9b07d1412e35d82a51be5412672286bb1c8516f62cc86070b79411e6f6863f1b75411664281c919112ab60c9854f155940fe0e38dcaa07b18e42fc50338bf238e2783c6dd0db60d4c78350318c5618446e94dbd8db636f23a0c6dd0db21814315861f192a1d046504ce18dba1b640058ce7041e3382812ce070d76382280cc76102d1405688c815e955b1b7436d83531559403e02282050d6518fe31f86dd0db2081c670500d9b3e01946fb50098dba1b6c0c983510ab614d21afc541088a0efc1af4ff58ac615946cd4fe78a7a14ec6f94fdf884608ba479c3bf0a8623cc2104fbf888a15143374fbb88da15ac34f4fb789fa0cb46bf85f10ed6387a0a9c11302a62daa7dac31909c23eda7d7c02f0a860d927d6c3af07d13e6e10288389f33081467b48178ade45123f7c3c7006a205c3f7418b8072062a278c32b017e13c44674f9389fe3e127c7c4dd23da1172271c4e308b91f160b487c50a113e3626f91970a1d3e2e18a86e89f0f132427591ad076d322e26e90ba85f30c5c17c8c8a9de340f42ed86dd2401269604b91b902ed1c6e18a8d80899b133c26489a5099a1c6c4d58ef1135a07d438e899e9de3133c38d871713551c6e26784cd0992269477885cf155626b42638ff30e36267a23cc69308f11df613e877c8c0313643004d9d8e1a3672018c05f00613e0e17f807b0b4e0bb410b48b79b1222da106c6bd04190dbe1b7828d004d3a3e0e781c1209539067448e8e83af1a0c0eb9039022239042314f4d803e04627a4ce970386410279dc55706ed0c8619088ba9e57206407380e301d63952724c0f301e23922784c017001a02b2783c5830a6939a678490589b9b37347838e6901da3b1a65cc3e119710b36166847e9e1707440e1904a9a6f34dc78480f31cd13c2669b8f669e0f038c0738e569dfb07040e68e909dd3064c7744d4d862e084c6a682169df32d846478dcb19123bde0e58d92811f023c18244cd899a133c4d7443785f20a2c681428d886e0a32778c4cf099626825c2c1611709201e26788069dd3065c1094eb58aaa1782750c4cb0992282a74dc5512306178234bc6971fb53a4e26784cb09922a1a539c69514e5249e1858265124d3a3e7fe904303863a62745c521217d3a267448e9303823a2a744c1cd038e3faa73bc09f14810a36146922899e3155467843678a3a0d9a71dc4cd099e132c5484cd3862e334a71bc74b0b9532e62a98cb89c630bc417382aa9487028404e8a42991f0a746474e0d9c1a38c40e281d11d2538c674581cb1fd538368178eb5038641326e4c2f905d60aaa6c6c09f14a52c2e6c68b0a9a5b433c69683049a6f039c0758ea8961734dc585826713b136361378d8c9b8b149c28e868c9b533f1474c81471f3136562478499092a31326c6c25b04ca271269bc25d04ae271a555c4e515552c562588b1500f5346627286850dd534362488125107a22ea15dc30505760922683c125030d33362378f589957395478b814d1da131a60338e889553003c5544c53801e003406b4c519ffa1b2c7ff478b8f161d725e6c4f901862f32159ccab0565310689e8faa987f07147554b5386522d4a0bcc32d02f1306e88183fe83eb0c540fa4bfd887211fa5f2c6a10d463eca32dc57f0cb52f362f883fe9797149c8c54bc99b1a327a5dec31b06092e1e2aa85da81b3007c00c80d896f7306c04f8aa096af007c00880ae96ab007c0574b5389ea314a372c6610dc90f7e18d83de968f085c0f28602966736544c141f589ca07d21ffc3ad08160ffa58ec4d918f92c562d38ff296030c543754aad8aea14d2555c67d0dcd2aa600680d894eb0ce46e2497b818205d20a9c1530eb51dce1338d188ce3153c10a466d864e2dea2dac0110032020228ac4db061e36a444e42878042004c05741d786ae0d4422e419d8ce21454336402d805a0622019ce970c4e3a6a016c033050e0b4416b819d033e2e1c1a3802d06660c640eb86eb09ce02cc3b985b483af00cc14382d7033a067c0eb8b87068e0a9c4bd834705ae06740cf8033050e2e1c15381eb14ea1c0c0eb4a7580fe2c04738497b8e0625ec5808ece83af2d4c554809d03ad244e09087b70749075e554807f18a2044c0eb469b89fa0cbc0bb4655865e244a143c02d0666067418c827b05ae0b446c0819f006602cc3b982870b6b01fc72989171d9e2c0432a869b0b6a1a5453a811317790a1e019828700fe099c5a38b3314ba044c26a849717910dd61ba811721ed) (ReplayFast.packedGroup 6 0x4041f8814500b60f8c10386dd0db215542f081ed1a7a14f41bc83a5196a0d8c87280509a7b335c6e580f1000d32d60a28037006a0a8c65a405187e2159c3d7837f00a20f9a69ac05b07c604043218d2b87e21b7436d86d90326153c695853512560efc1e0881f0dba1b642ed894f19b618644178dce9a57153c1f886dd0db61b642bb858b0bb6331c6d58f470f5e088c872882f19b600d41e0836106c6163421f85450d1a38f2111c30105ee092c1114cc7877e182c60742239b56373c30c822116fd040602d83e30dba1b6c36c81931bc604046f4854f044637b42ed862f1be20fc440d881f9a56255a111c1011bd2016c6f186dd04461814305910f1be1088e02d8de3044637c41f882231be2159c69a881f0f6a0dfc02880591a79088e11185a7020237a42a7805b1bc60f8c36e83010db60bbc0c985710a6a00540d38d41198e085c1e18637127135060808de90a9e1b6c36e85710006365c17a882f1b76071c69ec3e7191934d60808de90a9e016c6f183e30dba1b6c0c98cfd0786331c4178dbb1a6a15742b885771be2365c2cc91c49a6b1b7436d86d90a6a255c4a78d2b8b2a1bec4a94cfd981e24ac40dc58b0a69088e0808de90a9e016c6f1819319fa0fcc40d87b10f9a088c20e8dbb105e331a40dc05f0dba1b6c1bf837d0fc615742b584691be237d42fc85950d55088e07583f30dba1b6c36c87cd1036107c1118df10ae214d468dc6ff12ad040602d8de307c6158c68d8cfd189a1ed44088d2b1b76081c6f6923d0d6e412c6fa81010bfe32340e58d96883b0f0c072841c840f1b7436c8555040e1782080c101054a37b46f986c5247934ae0e981c90c5632346cb82a500d6470c7f38df52096161a68dc58500b60de4633c8230749313602f83f320552e5e36e86db0db2064c2a785350ae6162c2ed800a92f314f42a28e3292b708140a1486d806a425a404c42f19760eda157c3bf078234f40a28cb483af156463340ff9942074c6e7405b83ae0de41d382a501fe075c02d82a31a7214640a48d5a80b703fc01f85631fce0abc6f9805b025644f46b3405b8f5e439402d82a31a810abe7f3856301fe12f4257845d06f212dc36482af023611bc09584810f661ed43f388110b0e202431486d91b7611148fc8c4e90133f9c2b180ff02561ed440885870c7e0a8c30d81491a790abe157885b01fe1b247f38563007e03fc36e886d0a32351c0e488090546346c81490e5101a161c3cb860521b2358a436d13d1a9d0abe07f82af088a112443642af90b60abc25b837901fe12f423f86c9095e117401f81d712f211b44ad4979a27a35aa3f6c46d1b6d0abe25b837901fe12f423f86c90ac612bc22e81d708de04ac3d987ed055e11144ad42af9bea365c32882af1f75256e36b8c4c9013352c31f8d5e8c8318e42a041af835e37a22ffc6db0b020b2435643eb9fce158c3da88110f0d06be2f987a30bfe44c41f5855d0b0215e46d38e2f00ca205c7a38469035e1aba1f5c6db0d561ab423482c9102e369a07fc3eb03ae38746f28e270ac60a9471289790c82256c1bc86db097a12dc4048da300ca17cc3d185ff22623d1c40b846901fe1abc71181af855a17c40d74641854a38946f28e1d0a7a1adc1518d350be6439440685870c3618a432049798c0a379470e853d054a38941518d350be6439440687878d8a161a1f5c1d707d618143c38e1c92df074c6dd47879bca14f42b582a51c4a1aec2c3880d21ca17cc4ad43eb83ae0fac70e45fb8dc238ca1f5c6f107d6388a288cd0f1bda017c29e85108a831b7411c85fa87d71afc2b586dd01ba17e410e857d07d6202c2a08d970a7a161c30d86291b5618fc6c945418d7e15ac0e485410b0e186c320cdc70c7e388231acca10c7e32222a0c53d0a72411a1f5d1310bfe15ac6d18065035e1a7440b42a98d7e1ae471941d78c6a153c1f5854103ae319c15486411bca38943c3895b854634d23c3c5f30f4644c403187868c83150431a91d70f5e439432091b3029a21b61518d2a8c8318d42a0868f07d6075c2a78c6723ae1ebc8728df30c820a8c2238d408c8300bc7d78361210e0ed47cc42a9897a12bc22e84b706f21a3c23f8dbb1b8e25e46eb41d7896e0de425e868f08fe153c36e86db095e064c2ca858d0a6a0bd401181d70c8236ec6e3846d12b6111c2228d270552375a320c4b706f212f4347847f0c8211b423987879aae071c23e8da28c8325bc139886c8a830fac31a854f0dba1b6c320858d05ea1b4c87d85411bb519061f586350c820de436d84b7097a36ec6fa8809038e365a320c54f07d61b7436d84b7032619042b986ad0d5614d4165904e8c8312f4257854f18ce117431a81931bb6389c72384450c821b7436d85350d8e2592320c5770a83071c6db43eb8c6a153c1a584af0db212f431f864107d620cc2cb87870aba15cc8198c6708ba421c2cc90790a821bc46fa8e471c4e36dc22291b3031a315462b8b970f4515062a185411be5421e25e84af08ba12dc1bc847f1c7a37b47108979001541e62a786350c7e190441985970ae618248194c678db61b641548c670d1940ce6f88e231c723914017854323ae1ebc872918100b6390c1548d3e87d70fac320863f0c6a153c36e86db0db2064c2c68535210e41e4819807f10c115b61e380e11be215b467e4861910e16b443050338dba)) (q (ReplayFast.packedGroup 6 0x385c0f88e1300c608146678045034e0a8c69985f30f464394898880d0446370c0e981c90c3e32546cf858723b644da111c563201e34143f18e1521a618143c3420580b60f8c0808007010a383c1528e1703e2018c709856306960a8c29e886d21ca203488583c71c2e12bc36c84bd1a6611942258b2f125a30642d587eb0b5e198c2c341f1840e370c0e981c9192a367c8ed82a31c323524699406383da040402d8007010a383c29e8e1300c638542cc860703e2333c1e387df10d907c6003805b010a383c02282051b86074c0e48c95104a367a031c00700b6384c08080851c1e0a9470b853d0ac607c466782051b86074c0e4861f192a367c8ed857d1c321e9435d8d550b0e461c03141f1800e016c0428e0f0dba0c0417784b705ee025410b82391b3e072c64a803f104644f40bf9174810b153c367805b000e0f8c2a781f1010a38541038dc3028a333c4078d050dba0de436d84b7097a064c70b82230aee01c48d4853519e611f41698e191aaa122435c89348447001c02d8e1707c6153c0f880851c2a081c6e185a702020c0417b84af097a367c1258221054634cc232844b11ea1bc45cb41f18a9e001c080805b0dba0c0436d82f7095e12f40c98e1305ea38542b38599044614d42b985771c32367c1f58ccf19ee08146e1824b0442071c64a8823054a0a8c6828e171a6611941fb81f087d706342a1834b10da1e8c89887210d32205a111c00700b6088c70942f5800e016c709854f0dba1b6c0c985710a6a088e003810100b612bc36c84bd05460a9469984651c2e112c028c6e112d5001e080805b07c61b7436d8193000e01442a7857105ea14d400a873f010a17e418082ef0db218dc10b8223077e20ea111c6371b9e088c0018dab038e479c65042238db2343c1f9881e810b1b7436c862f0bb501460808051077e0f040428e2b028a335a042c3eb000e040402883c10dba1b6c36c87b1010a05142aa8cc30d6632c489f803107e6346a042c00707d6040402883c10f62158c1df82230c0a373c07f808503920fcc6d5851123b60a9400586bb1c790fae003810100a20efc1e082230c0a016c1f182071c56336c417900f0ab2343c71e83eb1899088e02d83e3055e38ac66d85e121a620ba028c0070202016c1f186d900a20abc1118e2b0a82372c3128c2b054a17ea2a0c2af1c56150411e80dc8a8315046d385431a16434c7f4882f0f5e335c872886c8447016c1bc83a5007e1fcc02d805107c6189c00387b521a6303c41783f3044632c23dac051000e17863d884198dba0c0417b85f901ba15f41244051800e040402d83e30c0a01442f08145040e335c20c87b1196102162b18d0f010a33e42be81d318ee476c15287a51a2e345467686bb2496018a3d8c0030f62364c0e9882319091ec60e581c910463222359ccc3039232fa2f0c0510c0a001c080805b07c61b7432682390bc21064359900f197e072c4118c728d6733d465881cb12b631da20cc53d0ac60fcc62687b10f6a1f3440884190e0a161a2f0c6d91c56335c0228205105e1acc2ac8d0b1c660fcc3708c1280a31814080805b06f2029c028864d0446319c68542238dba001c11c8101014e3fec11190e5101a178211cc2390afa180a2f0c5e10396040429e8563054a20844118787195120863628d1480a30404302803500b60f8c10380510446372c078810100b60f8c25786d9097a0a9415189791c66119469c836308961e9c60c87cd0dfe1082111c563035f14f4471405180b60f8c1038555000e01442f081af044517866d386c5054a36ca0d7c6b703920a941518e33055234e40d78e348447372c36282a51bad029e02f83f301ca2082042cd0b19f2072467a40518db61b646f086fb1285001e080805b07c61b7436c819300a2021430280a71c7205142aa85e1040e337c0f68dd3078203c400383f31a26088c65288f31c5e158c29e8ffb039243946d7880d054a476c824858691e71b6c36c883b0b163eca41dc9430b2a1bec49e422386f21b6c25b84bd03a6071c7178daf08fa15dc67984891ac63ecc72284731265029e042805100b604040538ca5044620ec6e981c71b5e0a8c23e8d3f028e358a41dc54f005e18144178cdf01de23cc2838e2284470de41d240a782020efc2a185a7010a014402d83e3098212dc25784bd014e38bc3238823221a31343d790e510da256c66f40a78c0a1b7436d81930a9e33f41f98222810b01441bc805b02020f8c36e86db096e12f40c982af1c720efc41d8e2f0a9e02146e98625127214d42b9858d1c8a30a4349847f183902162a782af1c720efc2a186d9105e337c01a886d0f4e1cf44958ca501de021468982a31a7e051c6b1817b22e902161f98085181e304c2d780a69257153c4178cdf098212dc25784bd1d7207b4411910d01ca0214053483b8202014402d83e3055e38e41df83790b0a187460783f3074a088e4118d1280a3016c08083e307e234ac0288cc7055e38ac3088c0f00b60f8c08083791a560fc40288cc7055e0e941e08cdb12b620ec11142af8dba1b645c3405180b60f8c0808d2b07e21b7436d84af0db212f40c986051a6a05142aa85e100a23ecc49583c105460a9423282af19c6112c4a3405182020fc40a2805b07c6081c36e86d90aaa17840f68d3d00a20f0466181c9197e0a8c1528581055e338c6a48ce680a3) (ReplayFast.packedGroup 6 0x14402d8e01077e01ac7028cfd10460432035c6dd0db615c429a89390db220ea02dc007155a377c2a78005080a0f8c36e86db0db2064c0a282af19960f0441d881a80a3001c01f8aad00a236fc002840507c6181431282af1c01014601f8007155a324475c81ed1bbe153c002840507c61b740c98207105e38046658543077e21b43d3881500a21814305810080a31b7436d91e11c0a15c431b89390a6900fe0038051192237f401f80c919960204003805b1c0201ac7fa818e819303240c6418f800a001c6ef8ffb21ca203491e82a50d8a381a0c6c0071bfa36fc42d8204821b0fd468040638c9a106202dc0071bbe14f4002840507c6051410382af03e2332c6df860503da00d41e08ffb0f4e439439e880d198a340410280031c0a157c2c382a523b64092028c005080a0f8c0c9805100c6016c6508555040e3c1c82240ff8392321202dc06d021a063c02d80fe8193001420283e312b5016e086818d031e1b7471c857b019214f40028ffb21ca20343d5806d0b0e159402d8daa831f0d4c002840507c61b7436d81930aaa081c78385350af6374c0e48dae831b0d4c36e86db032637b46f885550af614d2086c005080a0f8c0c9810d1bda15541038f071b7607246cb410d8abe0014308853d0192161c40690e51ff601b420283e3032603fc0a28555040e3c1c35940ffa3ce336a064c353000a10141f186db03261adc0eb80c90d921b0c71e8e47055e07c42bf8fb281930d4c36e84c1060612dc25781931c4238942aa86bb0cb6389a031c05106a6001420283e30dba0c0436d82f7032638ac6f481450aaa081c66b8f070a6a372c1e08da70af603c4717824b0442276a028c05d00a1016e2c190f3096e12f4871885280a301441a980050dba1b6c0c98c9d194a32342bd85350ab232a402d8063247a2034872835f1931018e64e85650ac2321465680792385016e3648c9880a300142cc860b00ba327464685390abe0efc0318c8900a231cc7fd87a30f4e439440a87cd101a16e491e805b18ee0324642823710d103266468349031a1c8433182a51951016e305805a80a30014646882f0ab232a40288c9880c7001402e8c8d077e327429c860b0bc6169c1a9840507c60c0417b82fd097a09540d287ef0c8e2ddc639824b008a438c45b82a30219017601f87f080b70fd420e4051841a0d7a002c007000a016c028805d01fe37f202ecaad073e3242028c05b000a018c00386dd0db612bc36c84bd032601746ef8dfd0692150c2a782a3054a34bc2328e070be6112c3d1808500a214d2042c55d0ae215cc2bb8e051c12366c2cc8651031a1c8202ec00500c62ab402d8de9054a38cc70e91b3088a1ea441386e10d8e067202dc005000e021402d8ddf1be20e5411c896f1919016e042800500ba018c30d818f072a329411c8c890192016a0c7c2a500c614e40038c911c0e063c872880d1bf21b242c385611fea476c704405d810a0014003805d1c0a074c0e58dbf0c82366a02ec085000a018c15282a91c86186c02e81cb1b5d01763d682c91c8a158402e8e22855308e406481d31ded08e636e857b2079021600280850472157c03186070552203487282a501920ab46468ca90be631ea156c2a521ca072c6cb8db30be60a8c69142a980c614e42c386b7054a0aa43628ca91c8e072c2ff8db285530a942c282a8810b08e42af80630c0e14e40038ddf19220214872880d0396161c6cd86b70bfe0a948124239800e0e546fc8063000e0a940c78e07041b4394364880d0f2d032625b84bd0191069610e822110d232120c7c0071bbe02161528e070be60a8c6974063800e02146ef8e010c7e36fc0c78dfd034a32441068e050c2607246cd91db054a0a8c7048e071a5e1aec03142238fe63402106c1a5192233c40f68145199600d40c78dfd0c7e36fc31882af076a44b43d3873d198a340400182058392366a0d2c18f1bfa18fc0c8c1d31b7d063e31f8dbf028a332c2aa86dd0db6064c31d839f192203b40e38d9b0aee14d4581886510f617947024101a21e3812042c193155a021471585550c7e3c1c6e58da7038e03fe1ca8c9c810b0d4c36e86db032602142bd85350bf2155431c80fe810b021431f8ded1c72157c31f8395194200bc0e58dab0b061eb43d282a5055a0b246af8e3d00163884238820c810b064c0428f070aaa03fe1ca80fe810b016c6c981cb072a18d202dc1c903a60e546424005800e064c1f18df7155a383c0028e130aaa081c7838dc30392367a002c0071bee2ab470782a51c2e016c04281ed1bc614f463781011b3e1eb403c90e3055a0b246aa8e190ca215840028e15105a370c30f8587101620ac34f84711c1500162b086510a7a0d242cc86070f2e203440586f70dea204c8728805105616f42dd818f000a064434f83bb078a1b8c17283648203001c6fb82a51c2e02146f18101034a2ab470781cb0fe23252080caad1c1e15940c6853d06920d4c36e84c10db60c0c25b84af0326196c15185351c3234cc2bd86510be642d470a408587c6021466781f11c2604041528e1683e31b7436c8eb48203378c1e386e10cc2378c25786d9097a382c22e8445183102160038df7155a383c6f18145008a384c0d385591c2e016c1518d330c36018e29e85f30706439428b854a80b71b24705400780b60f8c0808007010a383c2b1853d054a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc45580c1013e32c2160c01d002a0d4401185e5194a38e431186fd1ba6250c2b680af19bd0abe211852f0a5217e4432887b10c2179471c42ad86a20d4c1d382a9803a0054040423989fe11fa11bc0c1129d088e0e781c12099020e0419054844313fc240420d866644d2103c4e1040b13fc28741f18dfe26520ebc7090dfe263a0d6c9610e1225720c8c35506ae143428584c4831f09e441b410d81821952080c353003a00541a8842901020e8a07fc09f1e9d033e0168874810b00ec67d4083a0ca11cc7e2406b8582472a031c59b0b3e093a02ec51d0a4a177a02dcde71065013e2708b00800f0134002804f0c65001602e800700b6382c0029009107212bc25e82a50546385c2308d33045e11248358dc300d6383c29d80631c2a184c0418dc30db2021416b80c998ae1c045f740638af615f42bc8df7201a018c70c408598aa184c0e48e150afa367a035c00700b6382c00282a51c2e0a8c6998449095e12f4230805d201215c42c5858d0e72385202ec00700b6382c0029009054a385c36486bd1c3215cc707405b854a016a028c6c500a1016e0028839054612bc25e84611fbe08bc1ee83db06020bbc414821680a3186c8fe403f870a11fa003c05b096e00142ad8007072212f4804805d0b0211fc41c80510b0a1014117906b0dba0d4436d913f1aa240c4026803f00d6312c0428e23054a0a8c72184491a7d0216003803f07e2075a035c06b07e237e47048471227a354a01fc4b7000a156c0038391097a402402e858108fe20e40288585080a08bc83586dd06a21b6c89f8d51206230e401f806b9c0a39142368e22807f0144002855b000e0e44202822f20d6402402e85810dba0d4436d913f096e12f423f9031107216146a88c3900d630c41da803f010a08740d98bb70d3a338471380f10916033a042cb7f04ba2872035cdbf1bb611b46e3405d880a0014117906b000e0e440288585107201748188d5100d636fc6e98dc707e230c415282a31bae1124693406b800a20e40288585080a08bc835805d1aa240c400383910392366c6d18daf054a0a8c1f88db3040a348a02ec405000a08bc835805100ba371c0e48da280bb0014202822f20d6014402e806b0546021202ec4b7000a001c1c884bd201215e423f8405045e41ac028803f0aba20e4152805c80d70014202822f20d6014422482a500d5021669381c91a4501ae6eb81c91b6501760358e3d1bae174c02e406b8a761b24035862b00ba161c2e9880b1c0236ac005913100ca4692035cdbf1b26376c03280638ca246948a7866e80bb18ac62581c90fda366a028c007007e0014804855b10720d4425b84af097a01741ce8e2b1bfa38740a2805319ae372c07882a5054638cc2308d39045e11242e9805100c615e471a847f08da288a031cda71b960c0417b824b1c5e18641108b8880a338746fe86dd0db612dc25e913f0b0238bc71a847f07e211b46174007807e0014003806300a201ac556903f00a638aa035c005201238046fe80530aee063a028c063000a001c01f80511c02014c0c84051880a00140358193000a156c783858500a2018e0028007007e156c0c98ca11922014c5568084800f032403186dd000a0d4436d855b000e44fc80485810aee03fc0e98e2f0de238d207fcdd30de2376a031c6dd000a0d4436d855b000e44fc0319008800f0014804855b01fe001c64487410c3232742b88ca4800f03fc080862b0c32043400280072011040607f8005201204040288dca820315c430a8dd281ff001480480ff020206b41518d27029a371a0d6c005201203fc0d68100800f15c400341ad838e0a8c691814d1b45040618082f71912321464e8571049632941f882210b162dfa07fc58500a24112042cc89193a3c1c07f403f81920214080803f193a322407f8085007e0014804855b06a21b7436d913f00c716043348ca4807f00fc2d380c9020210144118062807f001441c85a706020bbc06482170202101425b82f7007e191c1038823049e07c45bf8a1d04ba33e405f81ad15d9081e02e8e050192040420285a70c8e00fc00284af097a0e446fc81d7054a0a8c7038d2f08c208162248c3083af00141c8804d07ea088a080c00501920214804855d0b0a2ab42b8857702020e740eb41f187e60fc468941d7992232246528c850b320fc411091dd1e8d06962098c28833b1204357418d9426103c60840858b4e1014002808500d60014804858b0319063e6df81c71b350636202864c810b01f4202800520120214064903f02020ea425b84bd0ae215cc2bb847f021a06340e38dc71b7e376c1f8846d1871063625b84bd08fe366c6d183f10fda30e2086cce51ba50406312860b1b9615c46e940c9880a0014035d06b00d502162c2807d080a00142ad819307523c1c0428f9b00a1021600284af098210142d383e900d708bc02dc4af097a29a2028c07d06020c0c17b81d31df100fe30e860b1c5d001e0e38da6800b00fc03e8007155a001420283aa800f001c0028405007e01f41d24007807e001c6ef802f000a10141f181930a9e016c7008543077e0d8c3d3881500a207b40428e050c4201aa042c60b23c101460038ddf000a016c70083bf007e00bc2a183630f46153c1a486dd0db6064c39f80150a6a02141528e06807f001420283e3000e1b7436d8193007e153c5568ddf1922) (ReplayFast.packedGroup 6 0xbc617884368def001466c430d861a2d7a37ac00519790cb61968e288b330014647430186021662320c31b0c811b8e36c8bbc8cd323ec37e88f88ca319a4328404980920082367c71d0e3221c47da887c8c83174477446358c6a190232dc2590186201a31ac6350cb60612361c26f04ce234a320c1890c6b1b3c7da819712421904381891a832f18d40cb46419f4e1b3c31a84e10632439c6c085a70c82065c4698893121213642e5875d0f7a31f44864197868e065a320c6c30c811b3e18c833d1f6a1b640f990cf067a060c19c82d88d7b36146bc4673866e0b3a0cbc19703260c5410880208cb7058436c86728c3b14ac4c1430386260654015827706663ba40248121060514ae380865b0d66187418482d3120e0c74295833f04de220a35dcff10a1d14ae29584ff0c3a1e743cf874b0ea21b8c21986831916120c087811b029e01fc441465b8d660b4c3688701120e0c7432d852b09fe1874009802511c21b3c35e81190d751b8e5c989668d9f137421482048d87027404f88d48d7706640c991de8a67180c321452b8d6614ac29986bb05a61ad235dc6b3004a006c16981410d76004c00d80810e02241c54588828d7b23b4493893e8d771c044ba46b38e0e1c044c8469f838a321225ec49702a5112637f892286af121421e40df881e1122010c34105ae0d5c2958021096e12f40ca853305a21ab434f86b311ce241434e89710d76037c0d646bb84ce21f2359c0210a6614ac356869f0db21bec34a89068d3f06540c98ddb1b1e07046db435780420c0e0ca81930606372c6b981c51b250c0e0ca819306ae0c0c6c340218622065c0cc802106091a160e48e8c8cff3fac0e4902e80ab004c00d80808043004c00d8021015a0152024c19703320c4c7748049060919ce19a8315219d19be1898013032e064c010827d0ce63ba2334c7010cb5194632889228cc710a4674465b8e162632328c6fd12350d7e246835e8c83222c05088968c7f10a428746398846143a31ac013004202b41ef82868b9f138447084270b9e3ea2319c11b0d35187638088b08c3715d4901461190323cac7248e6701da3b12305ca370d2a27ca2b3c24f0ace0922303c24f1b1208aa00bc017001a02ba2ffc4dd06d243bc25d845e8bfb134c39a42ad855a0b822fdc09d1aba20022edc3b70bb622ea2f9c83d02ed178618c86ea8bbb04944bf45db8faa1d9a0dec83919e206f20b6c59b0af6144207ac0f5215e05b21b7c5950dad02362ce808d0765005600a836e8b83005466945bd802a35b22ddc0151a5916e600a8d18825f005409745af802a2f92115c015045516ae00a8d288b3f00542fe4599802a34ea2b6c015116d159e00a8de08acb00547d94561802a27822afc015206d156e00a902c8ab300542e04539802a408a29ac015229514be00a8684801300540044511802a14d2013c015004d13062608f7107e64202260c3f107ea3d8a0cec4b7097a36f40ce44198dba1b642a485da87d715dc6ec4357800a073c0e48d6e86ab00140e581d11add0c0e0e781c11b4d082e58789c501822ad20ebc1c1039a32120d6c0051b2635cc0e18c888323044c0b440cf802a082c02a40238e0a1c345ee401d803a008c78b83bf1e1d008e1e183c720e100768458f23078241d200ac0230312064400a801d0046033c0eb852f03ea0f7c1ab8419035a1d2c24a87f909de14220c8c0150046064406741f184e62c42015c33304ee435a00ac2d70046033c0f8801d04fa00542e8871b1f160c4c1529156803b008c067801d0a720074426888f0a220fac38d889b0142008c06784ef06ae00ac20281f511461254080d0210e9a142200ec3eb003a005418180230a220fac38d83150982008c067802b080a14441f5871b06ae15641aa85090ff21d2c80d90a50202067c46e455989de033a260c0cf093212544b284c109ca405a1f5c023019e14bc288867f07d6236a288c02b080a008c06785110ab222d4477854b899e152a2acc0230dfe033a2a5d01b013a1e2a2a1c30b16d5150619788ba8a7b01fc13388ce8a731c14457452f8e0a1c244c5441d86021072294c0611dfa3d22292c1cd0382073c74a4523800a084228bc0c509f6306c6bf4251885e044c12887368a231bfc44344c1927a22bc475897312a5122e04f8465892a0402181c081060507c638281f087d714bc29183eb0bbd11262768508883b00141094419819e06b43848939115621ec206c1130c010fde002830105de09dc109420d84ee08321f5c4e70bb906460c8840d082e21921f1cb6b02262ed21edce370ff10f1618d90e687770cf468f438381860ffa1afc12902a50d5e26784cb11350d56382888086a70c6c2e886e886a30c6c7bf43038b2a375217ec1db018a347217ac4091f710b9627282c98ba23fca160c4e711b50abe2ca864c855b0ffc3e0875685531d2407b419190f6103c4a7410182261f12011c101004600ac270819105da012487341918db2064211bc27721bd008e156802300570d4c1a882a90745008e29785230046108c2ed40238a5e14a42fc801d002a008c0c8816121b600ac2119151073e0abc43d8939119222ac04f8237195d0abe00a9151003a436c430860919ba34440708ca28047108c1cf8023129e1bf44ab4023855e14bc29485f90582263c0118701123d008e49c801d002a008c0c080d71192)) (q (ReplayFast.packedGroup 6 0x3dac1fc43fb92aa1bf44a643218026060444440ff86920d346bc84d901fd004e2dc84fd06960d340098405084624a4337885e8027100c27085b90a1e13fc00983fb064224c21fdc01308ae100c270850f09fe05c4190894b0bfa0fea190c4fd065e0c821fdc4fd065e0d2c1a680c1193e1da43b3872f0fba0fec208896d091a11d2009c4570806138428784ff0b72004a23dcf09203d004e27e832f02e20d2c1a6847b0182327c3b487670e5e1f741fd84110c6a24c4497801308ea07d4248893a8c6b067c4af85fd8e36060a23dc19f12890c8645d848d0cd1004e27e834f069624c4485892f024a0c84385847b127624dc347801288af100c270850f09fe16e4435885f08ae21643858da510f1115e2dc885f09fa0cbc20186df0e3621e442581250e0619f443f84d508ad16e620184e10b72143c27f86408b7319443818605080616e427e86df06920d3420288630bfa21fc4a4863508ae169c3e184d10f760f22320c5b90c81194620185b90c66138428784ff0c8313f4197886b024a19f426c884a8c6710a443c45fd90b21c2c43c45b9880613842dc84290a1e13fc2fe80c1129613f419781250cfa136444f45fd89fa056c32a87650ed2157c39784d9113e0d2c1a6840b07f516e61da84fd06960d3432c85fd0ca216e22fec0c10b7316e44a645c99df60f2a2dcc40309c21c0c46d895089a70d3c1a684d9013e3ca2201c40309a61014211842909fa1902269c5c90806056c1a7834d09fa134c09285b912b217f43b2865510d603044a545b98b92134c0918125120613f4201815b09ba143c4a585b911ee229425c84b7069e0d3426d830f0e6e1d5c0b389310f1a172c46f461d80da479a269c40309fa0cbc33e84c70a1e12cc26b84db09a6226437d8369022222b2269c40309fa0cbc33e84d30c39172627f850f098e12ac10284030c6613f40ad85c90df6258a2e4c34f069a1cdc3ab88e5115a125c2e4463389fe100c0ad834f069a13f439b84a70eae1db489286c30d4a18cc24146c391222394480467d82b60d3c1a684a70eda05da201c40312ee13fc33e850f040a137c4b489411166221433fc113098e0d241a6809f0c021d743de83cb0816255233ec34b069a10144aa888509f619be060865187f61f1c3b686548807049427b834f06960d3419788bb0ed21d9c39787dd08f61bc44aa865108050c8627b8321092219a63b387dd08e9199e48885ff1215196632c8667126e104442f46678816102443c46599252253420a88628c73137c31c465181822212320c64109b6135c44c464182b60d3c1a684a70f021d8439786351252218c0d4889e8c6b0d2c1a683f907f603042f288788c3b136c45045c986920d3c1a686671ea21fa223ac34f0696049423a45b9869a13ec062834b1afe1da439785f10805115e44281f510cd114e229849d08ad15862b080c3017e2bb22b0cb7f01822b1a116c22d0e1a08b437f85608447088c33f45af840216622c0c22b02fd15960168a388ac31c14603429183c20ba414882130e820114012455f869a0d3c39a455b8b2a10941d5455994fe1bf454145398daa15cc16591ba8a5f010c5aa81188a57174c11b45118aa216740134013802617220b6c01302d900560098014886f004c2dc412f802604ba181c0130b5d0bf600984368457004c115428780261602132c0130ac9070600985608333004c2af41978026156a0cac0130ab1064e009853880ab004c3d04049802614ba004c0130011009e0098510804b004c013401b8cb21baa009c02500261b3c00d80130c6a21da012c0130c6a215c0cb8012804317c417e401b80aa0a1c0098641004218d40ca819300362d842ca86350cf9006e143802110ae09944284013850e004c010801b05ae0c0c337866904ba097c43b401b850e004c0ca8055035a0d0402440138a561e5c30e86510036009416988ff002622f409d81230381004e0ca80130036066404088570d8601fc1ec81d70e4107060ca80130036064c040885700fe39ec0e08e788f2f19443cb826f04b621523cbc65111e2097442b4651850e06540c9865100aa2d82328c61d0b2a194236bc149029a39f2359c4ff21e518763d186b31245112627f88e0850f1124143879704f61b5c295c52b0f55112630e82870f2e09e413d885711a62434224891511262dd43ab875d0ec61ef40868c7f117a24243d3c50111c11126143879704f61b5c224461d850e1e5c36b827b1246112430e47978dae0d1c3284287868e0a0c3d3827d0dae0a1c3cb8882850f1eac22481950026006c3d8892311e21e8c44981830a020b4c04088ff00fe23840d58909050e027c72847b18e0218723d5c44916651e9e1a3827e8f471acc37d89208f3f137431f47978e02215a367c6350d9d1b5e1a386d70f173ed40c446d78c6a0d1c33ec8570e0e21f2224c70d08910b363d682cc8b37192c2cd864c8b7b06842de4167896a12cc893816703ed1726272867d155617242df86eb0dae0ba42c484350a211e1e26b83ad094d1d3628081828e8309e48664141802200340a0447989ea11e232dc40f0cb5064626a819087b305846e0420589ba08120c5c54703150c061798300811b0f64046441d85de107239fc1951e0d1cf62e38c708e7300146b74721800a320238ec0051b0d1c660028d728b031b646c542bb866e0aea21bc58112f9) (ReplayFast.packedGroup 6 0x9ec2138181154e2bfc61e832f09fa030408687690ed61d2442482d718ca0c7c2f186d50df10c7e32485d316a202746e8417982ce318c38182d718c900860b38b910692008418f84a715fe05e43b487630f121e6c61e8def05be0cfa253c16700421964264850111c21c2c631402182ce2e4432c8bfb0c6a2bfc2f48c3d00423edc5a884a718ca1b5634a82d1178d17a60b38bfb0c6a2e441a486590992318c61e80db01ba108c2f4465982ce0d2432c8bfb04de059c1a4865917f6308455383091af21d2c3ce8323067d19660b38c21069218d457f8659154d1b3e1338b508cb3027c61e840b018201fc33345a39ed631f228dc6db222d004e009872a87df004c3f5434d8026146a1a5c0130e4d059e38084c906920fbc36787810cb206040b3834b05ae1e5c2d18b750f421d5a1a5c52b05ae025444e87970eae0b443b186d482cf1e04264865903020d24367830f09b6059c1a587970b461db404e874086970d240b3842703020d2a0b3c42703020c3c25388e1069a19a432a87650e962dd4472816716890d365628aeb15760d340ed8b751a8a37ba2d1c6fb169d0d2e189827d0ba6192432685710f2e180c33485a30caa085c1a58764894f09f4253465989921e0436784df06920c3c0c084230a1e196437e8c39021a1d943a588e502ce312a3c0c2d70f02132436782d7069206a43ab81810f2e1e863b1810d0df630ea2e1c5a700f6152418981e107a600ac2e1857719d6009c36d806a8f2f1bec57e47818df6307a3b6c6fb171d1d0605f807f04ba03d236acdb9021a2eca367c6fb05ae2a9231ac18109910fbe264863507de2f6426f842708051b0e19d817e87df0d2453e81a90eba1ef404f84db07de2da437d8bf90d862c9463f8be28d8709e45f18c7d0b4e19be21482ae861b09640ed830c856706ac15943ef8cde2f8a0c7c33b02c2174c18b81e104f22cf40c78b95083a02ac0e083ef0c0d19be061809f08160974337467f864e048c33ec113134919be858889c8cd302fc0608b7c8ccf195477680f68cb31bf457d4651874219062bf8cb68c6b1bf45fb455b86d2156a264c63518be13243808bf48c6b1bfc264870d17f51326264802d069118ce2fb8cb68a0f1c1460f44d3882e104c60e44c985ae115a253c5d322410cae05f832b00fe097446742b183560ac2249c7090dfe318a23ac1231789115e38286ff18c9113657e8695159d0fee12e826716250d3655d825915890a46132829086930d34519834907f63e9c517870308990fee1a68a33139e0fec1a48a010e0e11367da8a3087f70d345198349030226ec27e83fb14621c0c517871b141a269c2e587570ec6449416889f087f70d345198fb506910d363808a010df60b5c5184349869a28cc51687090e0a28bc51883491b42273a1a4ca2d0e0a28c43868a010e1228bc1a68a33134e1c6c0fa8ea11446283427780a3069211921a7c3ad1afe03142f88f76869b1bfc5164349880e2862009c4570026133c1a6834f09a618d427781590e6e1f44253876108ea18cc264871b12760d242e588e905920d4c272866112c6113428383fb092518d638280128993134c26480128927004c433849310fd18ce26980130c661c144c946338dfe004a21bc315086d17f62c8864c89a70b5c23a44a788ae004c2678159069e0d3427784a688eb17f400984ef0dfe249422b801302b2067c48884d3022611d2269c4d3002517f6386801287930f243ae45b98d461a840134013802600b4439455f8b3a439a22bc01308ae229a276c47120dd0666281819902fd115e22b8499115a1254450870d0dfe22540fa88b289a7125448844c98e0a1c244c444578026229c22b8013114e227c2768349069e0d3438286ff0e1222b445988a903ea0c5438d88a11d262264203884b0992113433083530dd2223405985a70142334479444c9802646b4453447586920d3c1a684c902d5115e3868894856f06ac15b43fb86920d3c1a68159013e17221f6c4ff22f905ae65d844e81ff05c48fd4013802610a41f6816b080a18cc211893701fe22a21f6c70b02d5004e009845711120fec22b83ed1165115e1fd816b067a004c22b88cd09c2100a22bc3fb0a02115c1e6888488af14041e6850107f6143c26f84dd128219fc4b444038e9a143a1fdc70102d50d2e3a58d4282d70d2c0c0816b0026213a1e4c7bd07a10d2e0b5885886433e245b5416b8696004c1e4816b0642060446643218642060400983fb118a1374287830f09b605641a7834d09d21cdc3ab8167035223021fdc01309b605641a7834d11ca1d5c39b84f9118505ae1e48925121e225427c8349069e0d340ac84db0e6e1ee40b5890b08160fea0b5c4db069e0d340ac87370eae0ed418784db113a05ac04a810f0226199a1fdc09f07950f261a583c9002622fc1f6c501079b138428743c980260d244a481810b4e230c1e48fa70e3622e446080a108160f343df87610b9622221e4c1810026231c270870311b6232a1a5c013080a108c21483c9069625242d381811182230c27c832102b2134a1a5c34b069a242c487891d09f217941fc87c307da136444a43ed8abe056444a43c986920d2c1a683ed124a242c48783c912390fb61a7834b069a0fec2018941126e13e42f2889907f2056426d83ec880706041a4834b069a233446383c989ae16b42f284f90792))) (q (q (ReplayFast.packedGroup 6 0x1d4a318c1090fde0f7c4108d1f0a0a18c4008c5d300220612318c19b04ba01fc73280c3102913c60cd869505f2097427840118a060cd40bf8011026e1e6c0558c9689173d6c0748e98837306e47c885770c8910e661b82a703f10be62078417188a1c4462141b7988617c45cc41098a0a04240c241a18dfe2e720cdc7170e2504263f782931a3e066c4108503066a0684084817b05a2122c7f790fd042e104c0db8aa922a618c431d83930b22162c17c8481087210742e046318d0a1bdc32242178e0a21420dbc6490dee14a2084c1a11a3e0c4c3f783350a060a4c0cd882114ea05fc09b81b70c6244f41f391eb021205cc24581d9042e088c24c884f0dfe2e74616825d0e65085e2c5839704ca085c5fe46319a3e0cd4281817f026e29d40db87ef10420a4c0cd848b00fe1c1437f8b9d1bd62f4a245c6d906a61df42ea86790532162c2e041a19a3e0c4c3f783350526208428281a10856122c87e82d11fde14a415286f70dd201fc74b8ead1d6209cc12e86e11735122e4108d1f0a0a10ac0d083130fde0cd4281829314ea05fc09b81b70c62479c1f38061034a19c4408819f091518c630885af0a510afe35386a9057d14d63f58b8101822b22245c1a10915085e35691bb19a9066e4108d1f0626066c55487ed22a6085c2b88121168d085e68f82d10a0a347c18988210336036c3f68aa922a6187c06e90fd0a06036442987790c62085c29a807309092056382884e8ef30374326880f0b9a15ec244881707490696747884a83431c140d2419b834215c40cd87ed0526180c0f285191a3e0cd488f4519883a324a0d0c505102a1fb44108d1f0a0a037442981a110ae360c3bc8631042a14642424779830a0d04281877902fd068628281850fda347c1498f91066a068437b86848343347c19a850302fe04dc00887ed05263e4420e8c930a6a06843424857872a21562bd880e90a743442bc918a90a31bfc616484f8dfe311a245c7050e12122a426cf411eba07147aa484ba082071482d48438662146a41ec7050dfe125462c47178e221c5c5cd448b9d2630a4557848b18a91fb668f827d01b90a4614887110e2e315a389cb9d0e262e62148cc590e2631520d8c1b10522033c182404584ee07841898044852701ec02b80b58b4e02d2148c29303660a4215fc2bf0fd920ee139825d1731122e277848a906f133c23246718a9219c2417c3a90746153441941099f62042489e482d81823dba415d05b1d56039c7b4445f808200f422f482980d201b47c24823a2d6005c411481382fe17dc3d24045846e0114109422384463ff482181c520c1066605f88128023007c00880d9033103b67548f1701da4162411cb550275208616b8d1e903f0e841d4881b80823cea40cc3e70421205e2198376868b14741a2481594ea061230fc17b0309184e82e860d2122184c84a460d8c1a187c849481381822e0a082c1630209204679982148d0b01fc342480f8c96166c301468596c214943428e84901b05347cb80e71e5d202e7d08ea9028e3f52402c77523cd1fc610b855504211fbe1a38d1e8fdb358401347eb818602fc57747e98dfe2f7a3f1c70d0dfe1c2460247df8e0a1c2460147d1886604423e6c3a100820ea22c4c64b0c921624132468b8afe15cc1d443738d160dca2afc70518a90a1e2af82868f8f10cc81d47c597ba027c5404045808a454a3dac1631c591e6e3cd80a90049038678f8eb301c23db20d2c41703491ec65c180c115951eae2038a1e8f4f12ac42142cf85160b3a3d1c5d70b8e009a3cdc79b00491e8636882aa8b27105c2078413181d16062c68593004d138e19d8580890710e4241437386e6138a3cdc53507611e5e0f0827904211e2e207841317a90fde13283f68d2b1a545848717160d1a5638987111609141e37f8705147d119e37f8709147905e638686ff140d059e0398024819b447c010863f02ce09f42e88335019a078434340cd8c7e0b440b3850502f2008431f82c909ca033418a827d066a12a41a985d107be1a541a4878b0a0e104c04f8687054a078c10a915709de119c00b81410a1206dc0bf87fd1d12431a0bcc0211b42059e3a080210c7e07d41a483df0bd214140bc869502ce1c2462584ef08c91e2e3828aa482cf2dec0b3809f0f131c2460e478180d6146c0e0824a8edb1c2462547418e0a1c2463044d39e2e41640718f6682f305e42698c5a819b36540668c5c8d9f0704324463f8306062428086cf0042138431f46f19e361bc478f444b9e3a3c342258ed08ce706cc33945ed813a17b2395c42306d20e8a367c6cf0e821cac3838c608e831e2c010472b8e161b3a393c74916191b5606084fb021a179460d46cf97ee06240108fb50e062fe234ac4cf09962a22334c70d0e122fda32ccf53178518d6139826716990fbe00b914c86970d2c1f745e98e122a8a264cb4f0d2a2c6a253ca731549031e33480c682cf059c5514435983e1a545d6431f863e028404f8a5a863f2cc404e8a8882f3105c6c841678e122a82010c3490992059c32c802102f209bc5fd417984e6318c12e8b91084e09540c08aa715fe30f408687650e960b5c367831303c2174c29582130c9a192404a8591054a07040c882d1052a313c3578434804300840c18167099205e463187a70cb105e60b380210e162fea010c3490992059c010865902f2) (ReplayFast.packedGroup 6 0x40416981ba816f040430140238e1a06d42758101016e1fa40118a791b42067c1698b1f17ae2e7c2a181290d3a04243ab40b785ae02da10bc07f0c0d02de0c68101042e067c318848f0e0a305c08982d10d5e2ec4094869d1fb63e940a080b684a327b404e8b18836b04040c68bd90e0a0b5c60f4101877604020b5c21503220f041dc816a8203040468f41098fb21dba080c18d021209441a881b505aa1c240fa835109960edc27583a51356297c209910702010e9627584cb074a104c28483db0f6d0e9627584cb0f02289c244821507490ede1a884cb0bd20d242eb876c85ab132c3a0879b0d5213ac2e5874b0ff21424209819a836b063408482510e120d4416b81b4842b1d5c10a875a836b033427584cb0336104c28487f70ff21d2c3e986a9036a067c2af42518e120424128818d0926123c27586950996119c20985090ff21fec3a58751035217ec16a8bd086a3123c24a86690e8207d43b642518dfe2ac2114c1290d3a1dba10ac7d5042904264108108842b05641284109831a042411484ef076e101c247870509de063411484cb0166067c24c835119a2085424784cb0b961d5c3ad874b0faa1fe4284841304a228a210ac21513590ede3828b4f154a172c1a4875d08261c9a1a8c0a10ef508a63c58457091e13ac114431b8dfe1c42114c4cb0a0e085620987ea821304246d0818d02120b5c10a84ef0dfe123c38b8a07082608a43fd875105a617ec5d542158dfe2fea084d11f019a20441a884e506a6198408484eb09961c145408bf102b2044c40483f5076e0ee480c87d6821320440b08335063609f42e8818d06a213946ca82d10d0e04240f082150372360c72048118996063401085070826123c27585070a121fec3a88505045a1c1437f82d10bf62f4a402c76b10922d4a131c26304c228f23fec31717091fbe1368b288fdb0b6c17047df825204944d942b1864a0ac20dac159085e064408981b48f57079c3bc4523862e078429183d88bf704a40aa41b5836a113a1dec3bd089d06360c68d1e82ab01fc0aa41bb8e0a1c24614418d85ae17ec0dd8705031917ee16b8011037613bc37f8705185a067c5478c17166a20da0ddc7ab0bf61c340dd47ab85ae17ec38287aa874b13bc3848a27074a26aa2fdcd1f0fbe13bc38285fb033e0b5c26587ed135a2a7424a87ea8fdb172c1d2875d0e4e28a22fdc2d70bf51fae28487270ff917ee37f85070bf61c423efc0110dfe1c143ef819f05ae126626589d5169612642eb8a608fbf004416b8b5a8f57104c3d547b794be441c41b8b488f371c143848b588f171bfc3828b5a8f031c244e94779866e450a3bac997014626c23a9c99d01422942266c5f70999069600281a48e2f1bfc54147138a0a36743ef4407833e1c343828b2915022fa45f8840707491c463828ab28d0f174434346e983c21e5c7c187f1000a1e02356c7b500491aa63828709155d1a5638286ff0e1231b2338ceff038a3c82322c6ff0e122e6a31dc7050e122e620d0c705034118c63828a8e8baf104c04f8113106e064425184a10eba1d6c3de87d5079e175c22845f3824617ca2ebc5a70bad187e2e580a31ab9183608d89a48c0f0c2c1f146038e0a1bfc68f82d7185917ee5868e370e8d06160b8818488a70f0422945c78b8e304a2c9c5931c75175e3308f8a8b8f07d4604459383ea3a4a24cc499092a2d2a278c0a11ced13362c5864a891326ac2e589d288cb268c2e589ca887710ec04f80a1149d10ee87a899a88731794560442b8c4a1832066c01101990fd62478f8686bb0cec303435b861617ea114c4cf0a11089e11483f5044d06ee3c581ba83270c640c986ea86970d741ad834a874b132c1d244198dfe2faa1d2c0a308c90be63848bda85cb28742f389dc8523179c5f341bb93f6101c4fe41b1810e1a0401341a583c206c205ac07b016a3e0a008cd1f034a0b5c00881bb05ca141a0ddc505030a00444108d1f034a09f428281bb06260cd426685070db20f7c2e883530baa042414c867922ae08542e080951b06011c2778705145226b423284050b160e141d2422593ce031450f41a5802220840cdc7050e1228ea084c6f7054a1ba2057c1a500c101ae0208376808b20a422f808080231414008806b008a063c0c24045a23e347c0088277052601ac19981e10626140c057817b008a17345ca826503820e140158cf3090902be19983d310260832035c505030a141468f8821002201ac08482d102f6140c0b083df066609dc0f083130a321bdc5ca85c70bae08443d18225015e08ac21d83850911042619983d3041a15f43d28dfb030902be8688db1005501ae28281851a3e0c4c00882770666036408485930a0a10ac14981e110420114057819b005601ac20c8c951b86074c707419b82421edc1d440af9a3e0044189827706660364084804501a21414215829303c2208437b8211015e011c489802b1a061eb42bb83a481b307843ba80d88213347c0088333041a0f4c2be87a51bf6447a06cc1e1100a2062008cd1f02121fbc00880d90ba6109432686490b16036c0b083350c06079428c40d9802243f4410810907be066c12e80110fde141455480d90c3e10e41488119092a36a2008c7ef0212347c28280110c6201f408483df1042347c0cd82f909e20974281833502fe046c11a81f90e0a20f442781550186)) (q (ReplayFast.packedGroup 6 0x175c03d85a705fe058c1768333013202d47c1821301561c8c067856d00de01c403982d105ae068c15180511a4234940e38c7880a30a9403d85a700b60f740f7864d00f6169c25882ed0dde17a40a38d6500a235622f4c5a709620bb43778c9b00a2329a0f7c4b9097e20cc0e084810d5e34c202dc05b03dd02660b2816101ae175c006807100ce3c2404c88fd0e75175e13b827b106107be0f78c9b1906072464345c5862609f46bd45c38a9a154c326442b8856184c30c862b214516f67f681c71d1900c627b81250cf9004600880308b63004430545a5802217d22d1c01110dd164e00889f28b1f00444f1441b8022106a2b2c0111469157e0088c6a8a97004450744218022108220fc011083d126e008849a8a430044512451b80222bca284c01117d9141e00889bc8a0b00444e8450380222972278c011135113be0088a1a89d7004451b44e78022308a272ca83013e2f7a267ccb7070e0e82233c48d07c510e623386fb087106ce3808ab282d7169c2e6807b0365056e08984d5091a10bc27b815b02d5132e0e0824f8602093a22bc4970be5114e22b845289771dac27e8e1e894f1524813449995be1bf456d44958db61b74013448f86121d645c9425b84be096c501446588ca2822245c5a31799109621287ef1805098e13189e888ff1b1484e446788ce1c0437e8c0288cf31b43858c0688731c0c3838c04884b09d41358b58881f00442b2402d802200b2148c291081d10660f083170a4616f41084265955e179454c41b383c20cdc28d81c104f2078419b851b06b606cc0d282650425103e5b685e516c90a264e1840f159506660cc8288882f1ec4207c0c3017e2bc2062c9a3018a266a1f4c195084a0fa21d8cd8d163d05e60bc84a685130a244f443a79eda3d9c2368f60863701a409e418f831e0c6a1adc27921ad0b06160835b158d0dd603983a2850f12d4143437389aa3092162c62f0b85078e05481e2857f0b1415f4287895a0a1a00dc6db00350d6e160843886371d4c5384311821e269210bc071042d0bf688a877a85cb3f0c82c846f20a50b8e7eb908f08de41f2140c2e50be217944f2426986021692128d0e308fa0e9a0bcc69d02f108b62788a43156d085e3d691a90aee0ea20fcc1650f55066e1b38642832712ec2d2418f813e0942008c011223d063685685f8826f261424240118a0a062416b801081bf441490140a59d6e3a042398ea6804734dc2458e688023037c2828011014a04dc0cf822d091e008c28382d10636063c23f878b093217ea09bc02301be02940c78da5026d04c621284cd032a0ec436740cd9faa11cc83d40a59a3e1a5401186d90622037c19d816109ce02941ef86eb0b4e0a6418281d903361e6c133835a807f41dc2398fca8023347c06682e31a3e037c188818d002200fc06880d30261004668f80cd031a1c6c00881378a0e1e2c18d8467107a085a066c023019a1d02098c1f906ea0a02066c0cd0d2900fe219833b1bf604c409b850302c2106461b837506e6312433d802705fa00fa066cd1f019a12540c980b904d2066c354879b04ce201a140c1150049064e2738ff30b8a064c06f833b1bf604dc168838519920d1c140435b83361aa41ad879a84d3066c20b840f04d112667a18800892b0334202819b0d52152c3cd4281850246ac126437588660dd2096c12d0d2d1226290851d0d690b8e171802088ff1c1437f8bd288cf1bfc3828c58883307e414d8c36858317c416043bb832a42b2160c5e715d90a2606280bf1441068633284310d220a2432940dfa23e068406f80230c760b0432241a181be0eec011871b05ae06821ddc0df0776008c20c870516dd106616086ff16e10b8e38d802285630b8c15843b1884a17f2148c5f1052105e63498a7681bf037c0bc831100460ec42738d8111b61aa21d8c7050dfe0b5c55941798046106418c84e71b020ec40bc44198776037c38b432d8d261a744fb417988fe008a06fc3bb0832008c06f81790632139c6c088db033505e60bc82d70a0d037e32d84890be21bfc32d84cf08ce0cb416b8b2b019a123c06f87f7092721045a982d317550cb637f870501860584282822d0f160cd4066827d0ba60b4428c825d17a6076434e832c89130c641ef82c11b021e6a233c69505ae1f8a20cc3bb00461c1438484190632139c1ef80a51b02236c5ac85a7033609642334419902a0b5c20c43b191b61f8a0f1c1e3076111fe6c0871288cf076c1ad445789fa0cbc35c86f88397072c79f42e985d2486a209cd091e75101e03b813c8063420483190991ee200c484643f9820645021fbcda90dae3de40a58e70845313d411443f5865e1a4c2ee43db8616187a1a7c4fd069d0ee602e91c8876f1b0480343a5824612f21a8c1e921b10be61d684f320250aee13e80b503c20ccc18986e910860fbc17d82bb0bee0fda17ac32909f20fe45a986f906f218fc347847e85ab137423041f5900a19b20ddc58f0b9a19320cbc679032d06d60f0833304fa0b242e884b10a31054626c85b10146172c7a282f48213013c199827703c202d414c86e282031de416c40b791ae0eaa011c023020202dc38682f8816f06340808023016e04243c481b503ea1c242c9848f09de2ebc5468c1502521a74089876f0fb61f843ee874b0eaa1fec0c881510a1203bc50841b58202008c0dd41098046) (ReplayFast.packedGroup 6 0xb0c8f1451b98d237721edc429040d09ee37d89ae83bb07741d541db936227541fa89cc83b31bec11240f5907248d40a290ea8037006c56c80f50e022be207ac0f500362b6408f870715ed03d600d8ad90e162bd200dc5fb15f20b5c57b89b900fe1a5c55c8267162a006c3818af48037146c02789490aa2169c18a84e1157226e438d8ae309e2291c1ed84d9061603d40ec81db01722b0c199827b0036159a34bc69715ea0b5c3818af68d2f146c7d38af90bf70b5c2fd46958dfa061a348c74d03710f3e05185b7079d1a2618784d7075a1e1c2e4876106b205bc087923680ab48dc16a857900a90fee1fd831f1d811a1e3808ab08cfb027c060840b01ee1d143a387630e9619b63f68c9e8c5f3c4c78b846f1dc117f67828edd08de3c0201fc03f20d9096e2f3825b13b115965b3825d13fd069613c81a4851b159414645eba20a17aa272d00b0bf9055613c815489871394503425b84ba096a143c4c3050d129e31784a68a07140c01644d19f6a00b210ac4d10429069619b81a48b8312542e045ab892a16aa334c6fb17d1128e3838701185910063838701188d0ef67d183bd1da10a267ad8ccd1e6906660cc828887fb100425183fc8ccb18fc7f9802089071a842414083810611bc2368fc68acb15947ec84732139196e7e0808308e2415a329c1e106260ccc182428d9fa641fc238908482c7058c26f84c50a024462099c13305190d4e3238353030d01e62c180790d6519160758e5e8c771c043838c13023e3042318ce711ce603ac72e45e784de179a29ac26704de2c7a112c535044a27022f3c27304ba2db224fc5e7093d02de05b83aa8c27202c3098149029a39fa309cfa11ef6052c73945f58e162b721e4c4d9079205a22f5d1ff240609220b5c1e10b9a05ac068856685bf13e4061825d0be21ccc16f82ac8bab16542fa45d1892212345f845b1865a0d222d1c1810059164e470802c8b1f00b40c082d88b130cec3fa8c268a97152c51f8707140d152e37d87011409132e34086750995059e03b9010812302440b345439e2e14bc7d044278ba6109c7c64057868e015a290c09f1639016e2e9805a88ff148436386b908fd148629090a70d82426a290c6bf0d96428228bc8d9095712ac8f6450789fe1aea278c22d0eea26d2277ce5b08e23932275c68b1a1110ae1928a87013a2cba209c5f91da5047e36f860505a63ed408f440f9d863af42378ec6878f104c65b43bd878e0f0c7ce43358be2145a13ec2c700ea46a419a827d08fa1e521a9c6130856189c3109066866b438c23e87ce84fb47fc23e83a9058e43220eec08100da0e82016c02d0371074e08d8730837306240dc84eb0df606e427582d10e06047a0dcc2d7031106d626c87d30226123421783bd0e6906ae039901083431c0462c4185a0021b8480241278356049a0aac1bb0382162208fc11f0311049e11487931b69047e20781850c621c6c0cf802d0a42168c2c9854b0a0e134419a84f102260ca40da81550166028c18585430eae1d743ad875f10821f643de872d04520d2416b84eb0b6213bc24b84bd03420eb427c83e30236049c08f86f91bf617bc2f580b9068e06e47c585a707a20d2c0ee871e8373198415386cd03a63b3a0dac33502c200b42c9827d06a60b5c2e885d5036a146433c85b10b1e079415380270372162c0d5877d0af23e52318c02d030d187e08d877e87970eb420583ca8c173d4c5e74607824a04a456646038dfa1c0c58445fd8ffe3ffa1a8c24906a209322cfc4950b3d071e39c8719038e1c822fdc6fb15ed10861e08ffb22f610822fcc5f9029a052472645f99d92052c72545f5903e0dba2f0c1870e1617822ebc1870bae1c2c50245f38df62f7a2f4cf051d9e052476e43b1864a0ec404e8a788bc31bf450345d78e06061a192c09f0142033a05bc0b70b2d07463808c448397072c7358f5703863d2a0e5c1cb1cc6071473041cb83a2072a158c0611e1630fc748422783560c943c2878f0562089a2b6c2ab05160b622b2c46d08de3f7210cc2e7043114161c78077203d139e3808b06893f17945c042ff893e30a417f82d717b5127e24f84e705fe2f6c27088db0302067c6148ae5182a0cbc27e8a8d092e044c2f982d1175d127e37d8c2a85ff0bfc3838c291f6a139a17fc7011855063618e849e830f15940c689bf0ada28f40c08a030e0e061a0c6c56505fe28ec27e832f031a280c28289f50ada28f40278689144e26ac08984568adb0bfc37d8a3a8a0b06341688a028a0713842f042ff85ae063450142ed85a204fa0f7c683191506362b287010e0e28f40c3cfb5147505560168504819f033c52085030302294c280870114c60f340f7818c819f0bb4530815514a6033c3818a5e82ef13f4197818702ed0bb60aa8a53019e297c17686fd14c50bb67da850282ab1c2c0aa8a5e831b1c2c52f4155a326033e0b8818d02aa0634067415582aa2662067ca5b09ee033c2818a57133225ec06087690e5e0bfc52a842705d90bfe2818bcd07fe293c2f1827b0cc505565208a5b024a295c4bd87670ea22984248815485db0da426f855b11c2165465b84b30742117c1c48080819f140c0678a59031a296c16b83f514c106360c681ef8852140a0c6c18d14c61bec16b8a60831b081c28140cf8302290205ad0ff03190266092812915a1016e213864c80a3)))) (q (q (q (ReplayFast.packedGroup 6 0x45340388073011a146410982470346037c31f8221090a064c2dc40df801a0624214815f017210140ba876900fe0aa2046c4d1062e0d140a2808d21fe435c17882f71c621e8426286750d060d5a052c00d032e0622033c27314fd00360c48255014a037c006808123ce003c02082d900ce43f46298185083201620c2c5950c66198a033c0df014a00348f383e70b6a07540c182550a0205fc17382f306760844585400d814a16d406f81d50c7e0034033806d05b205b424486d30ca245642014173830a3d9a0b6c11501d6033617180cd08e211b47e84115852e045423884731ec504562ec8f3681bf13fc052825501be01642f381e102e6020489e806d0956120206fc0df05b2021c05285b504aa1124331866f040a060c0658115060606ec0b685d4822b134412a8b0b19e20d9c19d82450996372206fc2d9014a095487e80670fe61c8c1f3800f18a6106402c84490b2a198c29a800301be102c12840df84aa02ba052c2550486029416c80df00b2179c27f92090fea078418b82d909fe141c369863907562e941b891530fe1037e27f85950cde1fd410285070b36143c1d585b906e235f2052c24304aa18fc16c81ab0bce01640f087f5042e03cc07882a7022a029472b80df00e60b1a08ac0f101e613bc246811500790a9e34586d324060ea210bc2550486085c3fa85290546184a0d5c5950cc606ac1d4419788460fbc0cb42979eca3dcc2378f3c822b10141218089005a095416c829700b2179c0f082a70546045c08a90b722a600941f08374854f137428b42978d0602241538595234e3e3c14b83a8854f156c1b483a300e60224153432787b2060a163c33b22990b0e19d8c2702fd0a9e2c780d682bf09bc0af425184de099c59042438486094412a82a70c9a0954075882b0c2205143e442a784a2165416c42978c96193425585c3197205b433d82d484870b64128825519d201fc63a825104aa165442e8e6b1f22073c11f82430b323982128c5e700b207840c1824584aa0cec2c4821b82fe079e280802c835f191473f419784aa108c21480590bce09bc139814b15b629fc5d382ff064e30045e48765060e1eec86685a70a4106167b0846f1e71057e1398ada829709cc5f3412b832e140a08ec25d14c9040e5948fa71805029e0f381e1015902461378564811713742198f850122131203bc09f098601d637e82fe80cb09cc12e8267162d017e349860a80b309bc1398267164d00f6137827317dd00be0178ffd076e00f47438ffd029a3e04017805900ca3ffa02cc03d1d0e3ff40a58fab00b214e48024059805e1b1c7fe402f807a3a1c0178fab02963ff2017c03d1d0e3ff40a68f8100b200f4743802f1ff201d47fb805f1ffe3ff4234846d200e15cc369821b200a46cc3d488270d421ac43278fbe80b300bc7fc805f1ffe11f47f1856f007a3a1c02c8ffd00ea3fdc1c087af21ca46cc272402f9ffa00f474380751fee017c7ff87191ae201dc1c98061029a3e040458eeb078200ba045c1030086009404591e305860a5a017c03d00ea017c7ff839300ee407c01e8e871ffa05347c080751fee00bc23486bb014d01d602f8fff0a9a00f47438ffd00ea0e3c1cc8ff9029a01fc7c0810308b6012c13e83771fc610fc22c856f0256047480391d708da1ecc3f3849a825700f4743805900c2017c7ff86050b2a04ac1f983f11e82400c0af8121040a1b9c0c2855e8257107c1bf407586d200f47438ffd029a0fe47c0405f80be00f42c2825116c1017e01e8e871ffa16140a68f810096040c5b08075058e1c947f28a6b004a079c1ae403d80be01047fe803d1f020524620403d80be0e747ff8ffd007a019636484e4807b017c1c88ff9073a3ffc2b1803d00c23ff415390050a7601947d5918f02550196660805f80be01941cb8c5080cb3fe4032856b0ade401c8ed8fe280cb00f47fc805f1fee01847fe837d1dd600d41e080651f5606bc09540659fee00f40308eeb078200d402f8ffd00ca06be3d790e5092e0d82032c1af007a01841bd838107e60fc40328f4120063f8c122910886fb00ec620803d1ffa05247c091e7122e1c8c000802d09fe20a202fcff7035e3ff402f8eeb0c3a3fe41be839b0f661f9c24d843f088e245c7c0439b835e00f40308ffd02560dec7d583f31dde3d021bec05f1dd618747fc803b0ade20947f1405f9fee06bc01e80611ffa00d41e0805f1e82019c053844723d63e02053c39b0935017e01e8061078202540d79123014e017c7fc83970d2d017e02f83f308360df2053c03d00c2029c2108ff9072e3ffa1cdc7e506c106be2fd803d07363eac13e8fe308d2000435c81af1ff215a40d590028bf70e6c7d5803d08d200041c88ff90d4245fa0d7c6b3007a11a400080611fee17ec77586b91ff20e5c0d581af1ffd17ee01e84690bf50e6e7fe846f1ff20e5c1c8921d007a11a4320403d872a3fe41cf86b918a20e547fc86cf1f0200f44128fe300ca0e7c7ff856307021ecc3f3839b1fee1b347fe46cf873e3ffc1ca8ff907363fdc7fe844720521ea43f38c510d72126a366c49b0d77111427246b99ffa11a423786b90d433ff4236846f0d42401a35cd0c91f5513961539004835f13940d746b389223ff2354c4ab0441107e89c841e8d430b2c7d546978c4e3ffa2fdc7230001159e2058409030d106e89c841a8587) (ReplayFast.packedGroup 6 0x7841088005046e169c1998802807f0b4416382f709fe0f7c1da81ed0b460edc1ba8021027e12d42a491c906ae1bb405b8575041e00fc6bb80010a031e64870818a89ff0d1417844ef873a1634276c7a306e9139e3808bc089cb1c6c16480b289c31bf462344df935a060451f44dd868e192a26dc7fd0305132e4e18181132d130e37e8a20880310043348bea89570cdc1a842cf859e0b6202ac0550471128e59087011685127e18387d08933046c1cd44738df62b52236c70317d100fe01f847308da11bc7e7447389da3f22233c2c707cb0f9425a82f088b30bc4227c1e722e911262b0818684d3009c0e08268837306e417f443f8036305c5148a9d0cfa30ca0dcc6fd037110a65e7870b1751109e593809d14fd02fe06080bf16e5031606289968847104417f4165858e059486544218a421ee43df87630ec219b2204c40903ae0bfc2088bd4881310840c3840913f9108620a840b17cd107e38083b0883b10cc1e9441b8c22152a20cc2b1039603940748e591c9e071472842679616099a0d5c04b1af900b60d5802c8347068c0164103820600b220bd0e90059015602a802c88073e4c01643f98d5200b207ac0f500590fc6213802c87b70f6c01643ed8d1200b2110c22100590f4e91b802c8117022c016407980f200b20b1c163005907be0f7802c879f112401643cda1d600b216ac2d500590ede31c802c80b7016c01643a5895600b21cdc50700590e66904802c840f081c0164393879a00b2084c10900590e061f6802c86ff1e7c016437d8bfe00b21bdc5cf00590dd67c6802c809f013c0164371929200b21b1cfa700590d868ac802c86bb459c0164357a1de00b21a2c4ff00590c1e26e802c85ef108c01642f18a1e00b2177c50d00590b8e285802c859b138401642c789be00b2102c205005902d601684df0ae202d2161cebb0c323a8a11cc23900590ade051899e855f3e7c7e6814920e50aa60369010852f05b4066862b030d04ce099849884eb43841b242718e5600b2133c3ab10722d82131ccb3099a3762130c067055d096e74180eb01e23cf46bb8ee684a3180c58286fb160d091603e861301e60fda121c24301ce03a47cb42439e5e03cc796422b8046203407480f3029a3cb20d7c1af1cf908a62a9806a842714247d3821317dd085e70d8654842713443818bf082ff1424280811b025205fc19c8ba28417098c1308275173506e63858bde836f128c2f98bdc8313127c0db418185a21bf40c382d703ae062437d81b905ae06020c4c1b902e2019c27e86fb13ee19fc6dc812314521d943b382050e961e441a4813f0b621abc2e5889d11a2075404a8189056e279a0c0c1811381075e0eb89fb1342076c4da81b90416284c37d8703142a061c0cf8fa714162724168830b074a27b2105c1d705ae27ea0edc1b9030227ec0ebc701142a1c2c3838187023e284a0eac1b903ae275c0ea834913aa1c0c1ed818683af1bec4ea41d583aa271c0eb81b90302076a0ebc9d5033e1bec4eb41d58e0e27520e3c9fd03771c043838a21023e287a0dac11f0e0e2a620d6c325165a027454241ab818202fc0b88a6716e62d746dc809f0eca1d2c2e5889d04163e9c20b41a39f4e047c17e4147828e3b8a0cbc9e7069e287a0c9ca15135e028c4eb4177824a05da0c4c31303c20ccc2cc879681a3034467f4035891a1354089842f09ea056419785410bba176c3b286990e961f4c0c8844f036a151401a83630e5219aa018c32f0061061624684911451041613f833b020a08c40bf416f993a1a7c39040838106196a093c9e913f2049c515416b84b609c40c3413d802e2d5c09e415f8df6105a0a5c70f143d04e6548848f183104ce38584e6823b1c0c2fa41178cc2140a081c4ff0f5a0b3411040df822608a44c3816e80bf017c32c40d380ce33a2052c4d90b963d141e74091838e075c0d6408d84ee0ccc0f0831307a60bec02885990421019e214802c80b313e40608f77021900f60c18015801a00540c4826f04e6099c03f803d00b2019c595811f019e040c08984971c060f8c3a783070e963604300853480cf1bec1698b28807b01c40b0800d04aa019c01e827304de01c40b0800d014a301201ec07102c2003412a86df05a61e340468438802b0624038800d02c209540698015007a019e046878c802b01c4006801504aa0034038809101a61374280827304de18fc08b84f301be019c28784db02b2137436f850102c2108c17f81a9075a1d5c39b842d1de210743c6408d86720bbc36d808c822f1404137879f0295034e280826704de034a06fc5010f3d0246280826704de0244069c0590f3e2c8a048c27304de01c4006833902c209540f080d301223012069c071001a0584052c6d90f19005609c8a7501a2034c26e8133002a08ac08b903481231e3418b8b95011b05ac20e407184de16940068b0b023a179c7d3850104ba01fc5b8807116c6027c0d4875d0e92029431f808d0f3e0242052ca75017203dc2058b64811b0c3c23340718b4a140447085e6801b00340c484290bce01640f0825500e2060c28082c280e300340c484290bce01640f08255062e01c410882950a460292038c2d909a2062400684290bce01640f0842304aa01c419d8d4d068a43fc6814071801a06242118255085201642f381e105b23bbc8bb850d0a16025418b82932232)) (q (ReplayFast.packedGroup 6 0xb5c074826101a613340e0915b092a197419340e98b2a019c026806d0ca212241d2811f04f203a48b484950d6a3424745836106ee190c1788461047608cc25c91e281d317dc0cd406d8b2a019c1b7806d0aae03a4684836105e212d428980e906de155c33a814082db05b40414141832a09a2074c595023e019c29385f702aa137432183670b2603860f3818280db165408f806707560e8465b806d0552149c321815523ce0d9c2c984b506ad021e026859500ce021c0a0813f03ce164c1cc80e106de3cec0ee40e1891203a432840878b2a019c043838b1991021e03383a50b2a0dbc11c838501c20eac4c2806709fe12c404340e180ce0e9411c838506de13fc2588205079e3cec8b58087867606c41508299189101362ca806704320dbc0bf855703f60ea413a8347009a03a427f83850962060c0be80870532170413f404d80ce05fc10c836f0aae03841cd804c81c3036c55480e081d3050409f80e186c2079c178404d823e00842ca8067043205fc0fd83a904ea06fc11780850096013407480e084eb1654033885501a508be033821906de05fc2ab836108b107ee1b7855700ce0e9408f8391008208e41b0802105e2079c09f80db02da45d4041417f84320dbc2ca811f0d6e019c30283ab074201b415281bf03f615741c2857b0042137406991e7010243f48f5827f219200a481c800103da060c117848d03160abc159817f1dbd062e2a38275031508be338822f056714fc89987710b0d08be1579089078214020fdc59500ce0e841d5806d04320dbc40790f3068e07ec1cd818304fe05f404386810532170210cc59500ce0acc351880f068e060c11783ab0742133c8f3838b07ce43f413f8dfb06060862117c2b30d461654033822f0a3e154c299422f85660f3c0338205045e1654351880f068e060c368806b06ee0ea4554804b071638c46fd41478bf2051a159c59500ce122432882b303ce164c1cc806b09d60dda159d18d00ce165426e818282731c0409c41478826051c72b417f8252139c0bf40e983963834158847101d20394726425995de102c57342158df62ba20e8ca6f1592279c5bc867d1701071e4f5870113f106ee15b89c681872b840618abe836b27fc3808a2a831b1c044d740ef8816152a070c18d01c203940778e6e831b396c76b814d1e49056e0c6815b029606d40dd81d303a2085456b81e717d21bec0e38bea842b168c5708aef013e064437d875b15e21f5402783db0cc20dcc57541d3936e168c4fe41d1831a056c0a581d115ae2f840f3837e83a306ec0ad85a3003607440cf8af083a31bec57741bb85ae10141d281b5031a06ec0a5811f02b62f5456b8beb03ce06a41bf8be103a6128c0e883290de62e8481d863f091a08520e9c113023e2fac0d4875d0f060c3c04f84d9061a2d9419d82d31742037c03f877317c6074c3bf41d183ce0dfc5f0811f17d60c3c04f81d10b4e1454330836f05a60c0c5d0835f0c7d0746202811f17d606a43ad87d50eae1e3c3c2884103ce0dfc5f08595013e1934321825504f2178c5b2807f03a21454330836f05a61a3c1598ba083a3044c26c8405077e1b841b9845517c6128437c868f0c3e0e6a0ddc2d713f906360a581bb0296074408f818c83a30cf40ad870715de079c0e38400831b06d4184833d029610141d2818303ce0dfc12c8021207607445b5874b0f3a1c040c68bba84b3074427a830916d6123410a863a838f10141c941b582b6052c52281c71536168c0da8a7a838f168c3808a7a825704ac20b415b82e2060c0e3825902b60ad401082d7080a081419784fd05ba311c61a811308ae0bea16ec6fb09fa30cc33f82d117710ad619788bb0eca1d9c3a5879105ae0ad40d486fb18210ad66098c4705c20b7415a82fb85a22eea12cc15b04b1085e10b8a9a84b32a6c16b82178df62a620adc1c7065e052c20282cd023e0b241b881ad0b4e16fc0ad8a8515320f6c54a81250a82124434983f50eca1d9c23b8a930f761f74252849d086e11e41e8858b06f20d641d0415b859a052c1648217165a0f6c59d815b033e2ce210bc14b038e0dc41a38405005a052c20284cd025500b616684e5059206b41a3817101b6184403e821705a200b210bc30b0caa085c3b282590e960b845b941c78296071c13bc9a304220b3416484650eae1d8c34d82d113dd08460c08a20838f071c0a541d18e0230d20a5c23703a22a5c0e88237080a052c166821109fe30e2108c1d105fe08dc0a582fb15da056c0cf8c3083a308dc17d821104ee10540a5840503a2081c1a4815b033e285a17dc14b080a0bea13bc2370296101413b8ae105f7079c1c94277846e052c2028a8502e20b3436f84ff18161c0c01a8c110b8e060a11bc5670846075a108c9b7082a2b820e8c9a3082a2a120a5c2770ace074420a8a210e2a102416b814a83a3074413b8567030e31145768a97061e0b843ab876304221504010421184ee159c6228a97061e061c17087570ec6074457684051b721a6c1088bb702361a941cd41d18b46102413b856703a2168c20482770ace08da108c2770ace084462286fb188509de17f81d708221bf46094237882a1c545104211882a130a091c6fd17d5026604c8bc302462bea063c0c70691083e06d8121841e0ccc028827703c20bec0f0827706660b5c0908518841f036c05bc31304ee) (ReplayFast.packedGroup 6 0x2ba20dac2ff0e061bf461641b18d5e017c7414019858e1254879802700320ebc4c041ab8356185431390688357416c307905e83372a6404b8c46831f10446d6417f84e605fa0c6c68714fd05fe20a809f181a1802053c333014e094a096c12d13f1056e349815a82fb066437e844882b71a745d841578c0e1dda016c06702fa00b410381570df62a6a0abc17d00ce00b41028207036a05f4033802d040e1adc24b840100ce06340168205040e055a016c06702fe0e4c0f382cd031a05f40c1815b0922125c016415b80ce05fc1c981e7030606340ad82cd0356066c4d1417f831a05f4010817f09220c1c1bf81e70df606ac54d417f804206c42d1817e831b0634033817d058e164c1b484ff03ce063c38d8021036306c40dac6fb186906c637d83f515e1063e0be86b71b4a10020c6c18d02fa1adc0c18193031e125c248802d059a0c1c61a8a9305ba006a016c34700ce13fc010866506922a546178aeb059216fc21b8b3b099a00b20c9c067058e164c1f884ff096a0d5c78491e7203d063e033818d074a063c183820508ba0f4c0c981ab830605f40ad86fb03562bc40cd89b68357056c13b819b056a00820cdc067059213940d68f16832705f435b8067148a2a540ad81250d263f5484792390d1646ba0c7c067031a05f435b818f148a2a4c10b83f5040e2a520c7c067031a060c0ad8157059a0b242728f17035a09dc278415782fa019c0ad86fb042230d40ab81130a850636033817d0d6e079c2d18393080105fe35b840082fb00bc54c818d031e287c0bf817d0eca043c3a582e1033e3044623889d012a0df20bec18d02fa2fa40bf87650e960b8404b8c110e36311a0bfc067031e081461d817f0a822bba0c7c17d17d205fc619818d16d61d5c3b182d115de36e45dc418d82fa2fa4187830b188e2d0416682c882ff05f42d18be882fb1c04623836316820c8c50f826b1532067c2478c3282e3079c1db415f8b4604fa0abcc13013e2a6a0aac19302aa0c9404e8a9082ab064c1928b3682833c8435f8f24827300f42a5412982be0892082c12908e503a608e8ada81bf1f2c23a8afc81a701fc0d7402f85a600ba026c0e1073100e619784bb0a8100be2ca811f00ce00bc01c804d05ae037c2d382610c86178c069811f038e0954102811f01d2281c515831d091d03a612a83cf03ae0d141d2830f113a16dc3ab874b10821f043ce80e313fa271c19484f9075a09e437c82f513b21a3c24c822681c70c7419f40df805e0134033820505ae047c06980df022606d206fc067009a13fc2638039023e00bc1e781d7040a0b5c06981690eb61d443ab81590b2a037c5158a2109f20eb439b83c908820d640ab807d0755037e033804d09fe131c01c811f005e0f3c0eb820505ae034c0b4875702b2145438089ff13fa13e41d6873708860f22069c18d133d013601c802f023e019c01080d3009a0e6417884c705ae27ac503899f13fe0c3c06f404d80ce00bc08f8021009a00e42ca84b70972079c348813f0fbe0d1c26e85791b3246341a083431a12197418280a7047e3b9476d81c91db9034e19e811f004200bc033818303ce0e64069404d805e047c033804d03ce168c1cc802101a627ac4cf8a0713fe0c3c1af40d38e0226bc4fc8a2b06120d7a026c36f0cc200e4017811f0042060c2ca811f00ce0d1c26e82610bc6169c026851513f207d44e1404d932e07d44ce4039805e019c1d2811f007201340f385a30732034c4d78a0713f228ac184832306be123c010825504c20c0c11c839b04ea1fd40be827d2269034e01c804d005e1c040f3859303ae019c1cc85a302e227ac4cf89ff061e2dac3ab876110821f0441f81d301c6178c2f880d304f22762071c4f9075a0ca403382f1098e0e9437c82f50d1e0f0c372836e810f0c1c46c4039805e047c043804d03b6168c01c8192810f164c036c1e7009b0b5c0c140398e0206ea017c595023e019c026808700da0d141e7820509060554059802f075600e4309814701e20c940c783f706520d1c09c83b08073019c27f84af040a0d148a0829f03560b5c1308105030500be03683cf009a019c1a280870906055405983f9070e08142ca811f005e00e412a834723d603a47728f2102923b5201cc02f010e019c03683f907220f3c026834509060554059837907361a3c10284690b2a047c35b826101a6178c0e086d10a6e155401c81ad031e13e419486f9108e2124397876b224a08b42d180e901c606c201ccf111dea3c847938039088a126c3f28364805f021c033806d07f20f3c02683450906055427f80b3070e0e6c35184b1095e047c0a0826101a607042aa819b005e018489180f11d7e05fc120824723c5066e033811f009a021c03683cf07361a8c1fc8387068a120c0aa814101a6178c3478205033606b40c784f906521be4424876b224a08b42d181cf01d106c607883fc8337019c1fc83cf068a120c0aa80b3070e47ac0e785e8828302cc1028255068e0f9c6ec91eb01d205040bfcecb1de6052476c4141816607140748ecd1dfe052476d40e987620c94191813880db013404380e900da113c2c9406d8b26079c2ca806700da194408f802104c2034c1f081410482091c28d82a6828318440a0839102fe18bc075840e82ff038c0788172828318441c882e50bfa039414440e980ce01340368489023e))) (q (q (ReplayFast.packedGroup 6 0x92000c001001a0104002800705ee209404087f306d6093403481c1005618fc00f8027010500ae16384fe803f093431f801f004f12ac6cc401f852e0a32000c00d0082001400382f70666007c41280810fe60dac098820d00d2069c1a884850002073c14686350691007e199800d0082001400382f7058e16d441280810fe60da41b58131041a01a40d380af109a0d4424280830692199407283e1019617a200cc33306260362006c00505ee0e84003c2f7073a00340038019049a0fac2bb8337049d00663918466801b15241ba4007838202d2002c03b06d6001c00c801f000a0bdc00680530722009c17b8089072200f2013c2f7076e0d1403c92030832061c1a38090801b00ec1c880070032007c00282f70b060034012c1710305007e2ba838f06ae0d741d785812391006600382f700320e3c2334019800e00ec1b5801f070a160c00c401f858e009c1d783e8803300bc05f803b0722001416c821f06d20dac003836d05ee0b1c00f8d6923a200642bf8183067204bc167401f805e02fc01d8391000a0b64145802b043e0da41b5800706f61a341b683d5032a15fc1c48025003e10f415c81e7080e0b3c33982f301250096015821f004a021407082b8810b0b64085810705d215b201dc00702760d5a003c61d0076029c047800705ee021413f83ab06d60f840e08642818700bc2a540858076029c047800705ee0eac1b583e10c8e0704434826680770bdc0478005000e029c01d83ab07ae0dac04282c7007a01e48ff858310d21cfc3d287b509c6060a01ec285007a2d8201dc2f7072200ec0ee40a78c3a023c05f8007000a0bdc16385a3075602141db84ff07c23c246ff807906e240440e580a702f900361a3800c817f0bdc26e83470af604c4407408f800e0bdc1638397071e023a055c2c7004e0eec2cb408f89fe11ea044c079076d001e17b8007011215d427640898c3a001c17b83aa801b02440474007815202ac17b82c707220dac1c783d7000e47fc006802b82de0d5438e81c31b4d00361c88005071e0b1c17b80ab01520dac1eb800723fe087c1b4800d00e60e24013801903ca1cf4070820d0b8a0372006c391000a0f841c782c705ee02ac054836b07ae001c8ff802520220edc25981e702c6072c8ba80c2800f0d143ca8387092a1ab2002c2c7000a02241b6883900560f5c0548007068a0e1c3564007811220e401582011f360f841eb8145053a0a54151836d06d60e440038005001a035c90180d5017e00bc19380dc81ab016c10680dc801b02a417b82c70af60e2406a8353004a16ec1a080bf05a6003409e83f6817f136c16c402b811220e41b582f700a60e141c4802a80a70b1c01387a31f5900ae044836d0722001c879901101aa0bdc075883905460a541b68369000a014c1ea86f70406174c05f801f03c610f40b281e701b600ac0c140bf804a02fc19884da817f0b1c05f813d821604fc0f384c4817f0d040c183d9017e0fda044c14505ee02241c483e70755022617b813d028a009c2aa835d099e022209ec2c70279051617b82c70aea0e3c2a78027027b0ebc8568145079904ee25a83b681d735a41db40d7804e1cf40d340d380ce1372061cb61056203ac1a9403d807a02440c340bf8bce05aa048c2b116c2149431585bc811f1a140c34089a3ce0eaa03dc099036101d605f80c280df06e416b8003036900ce0eb800305fe01d4019807f00de3a5c30a86211d3e129c74e406f8c5a188c30b8ead094e3aba019c00305fe01d4139807f0065000e0dc8075068e02c404484dd0c9a075c03f80030c22168c0698145042a04ec342808f0afa04943d281ae8007168c1a384dd0006024432685a700f61a140a282a300dd034e058802f03720d1c03a85a315ce075c03f861102760084092813d035d02260dc85a30112075a047c6fb184102262c8858b092a02c40dc834700ea0a4c0698089037601be1a38341068607143fa806f057a023c06b41c587ee184c07881468377034c03a81bb040a06fe88c8c53023106ee058807503720d1c06982930b22162c24a802f074a036c901833307460b4422d86af1a620c048f140d3816206e403a813b00420d1c308802f0046124409e82d101be034a0a4c2430c6104ee1a38611040a14bc00b8b57004608ac3188149035e0b4409d40b1837201d42d181bb072e16d41d280b1068a12041688bfe816301d40dc83470162168c0eb81bb072e16d41d2816d005e0b44357416d8472008418d816c837706e41a381d7052600bc03a84dd0c9a07140dd855122b606fc8b7868d0db6194c5e541bf837e06e403a84dd038a075c05885a3005e0c1c1028021074a00b4154845f038e2b9c060913d0229071e0dc85a3042a1b0435f882c838b1a3c0dfc1b90b4601d426e85e3037e08540eb832f09fa1be4424876b021a00b20dfc1b90b4600bc03a8c2d15ce0cbc27e86f900722114010874b151e08144728c16837706e42d1802f00ea11fc6168ae7065e13f454781bb040a00841d2812506220b520ddc02f182e2b9c27e832f185a01d40dd8a8f0736044c30641bb985a2a3c60b8ae70062307a058c1b90fe6168c62940898112314c10780b0837306dc01781b882ab107c0aa407580ce06e4033807505fe1bf40dd407580ea0cbc0eb806705fe101460980c1193e1da43a481f080eb019c03a41bb8b46) (ReplayFast.packedGroup 6 0xcdc0c18161004a019c00e86431d36169c3258255016600b42a5802700de055403f8f191e3a03f472a86c50e8e245c11487bb0896148454e401d80520024007802f05b20cdc0c18161004a019c00e802d027202cc2a5802702aa3c0a00ec009005e0b6419b8183047a29d410d8167026a0072014c009005e0b6419b80670db2067c09584171b4a140c18c85bf099a07e40f983b3020208c407083db059a1b6440e821b030500960338279167a13342cd85aa803b003c03387430751003e007801d0c360d1403985910b1600bc004806703060bc419d817b095a1e9c16c91c30d4e0c040e082690c7a092a00ec00f0012060c017839700ce0cec10d850514ea163a007c183001e079c017802d00ce05ec1fc863f003a0e4c012854b004e0054172401d83ce019c1c9802f0012003c0bd827900ce00b42a583f90c7e009401380b302aa18ba007c0090676086c033800f1f620e74233801d00120cec10d913d005201a41f382351f62079c0338393005e00b4058854b004e0054269905100c23e5c78184470142062a00ec00f073a019c004833b04363ec423381e7072600bc31e82d906fe29d431f805300ce0074058400f80120cec10d847d00ce079c1c98009067600bc0078637049200940f080b30835003e03383a303ce0e4c004833b043600bc01680d106b60b640978025008e012c01380030a960c9465540098012079c0338393006e1adc1cc800f1b8a14742c9802d010601d487e806b0b1629d4328847e801f002402280370d6e079c03383930a9601c42c98003005a009c03a8d8321fa020c19c8a75043618fc89e8491001e010482c4083808a00dc35b82d88083019c19c8a75043618fc09784911a12010431e801c80eb011400481e700ce0e4c01b86b70b26009c2a5807f00e2058474b8ea905b209fc36584910d820c5c755863f01063aca01bc037008a01d41b180c280eb01145858037008a00240f3802f06fe28144d68a290646123a01bc0370012079c0338392806f00240f38593005e0024022807103ce01fc01b80751b060dfc29780a31ce101d601b8009008a000c03a807f00e2079c729837f0b6a032c76780a3814602ac089870117e102ae3808a8081472acc0898c58806f01140018075014602b400481e706fe16d4065804504fe07b40b082d906720a2c18b86f50556371440d80370b9a07fc24a8b84806f000c03380ab1e1a0ef403080370316111c00e40ad8006011403a806700fe028c72a80ab804e00b2051c04504fe08240fe82d90012079c0338b85095e0bc203ac09f03661f12022c5a3001100fe1838433008900260048182804f03bc0db40098012001c01f802700120f6c017802d02521bec06485f100ea2a3c19a8a4a80eb13e418782ad00dd00fe013800907b600bc033820501b600b40cc8007015e00fc24b8b09156630b403f867c807f2e3454f82df1831009e00483db005e019c102802d000e132c26f802704f6075c32a81810eca1dac4f48a2b0e961f4c424834f0be2125c08984530321009e0cc8181018900261a380db005a019c05582cd06c6047c38d84e50012009c0d1822501920974760402781b6184403e802707f6124401f84f11d8d009e06d80c700ea124420584d2801302ac1b885bf059a139418a871b023e0d8c1a380db005a019c1a481d503ae02b424880bf018a009c0518f171e4a0fcc004857f1e2902fe7ad8ec704ae10ea056c363023e075416684e50e360d1c06d81a3044a279c12b8ec0815702b4010802d005e02ac05a84cb09be1a4c7db86fb13d102b601780db015a04a405740ad815a00840168491044a02d406480bf14960b7c57340bf82ea1da439780be819301fc0e840bf979a01ba05ac369032502b6016802101b604a40578491091a2bdc5c58fb70d3a02b2057c347005a019c7ad80231ece03c42058ec700de07ac0c9839d00b502b61688bbe81570b4401080db0d5e04fc19687df024e076479e40a7824a04143e540938ab21c2c0c6409181921c2c047c6fd17e5022608781ee810b049424881131a1a0b6c0a940838b220afa040cc43092230e203dc491211d01e62d78cf680770c2401d4065805a2f9a029c48d092206842e8404380863d34056403f9a0e05d2015c99d030227e200fc32106e5004608e8b050e0e03a2002c4bf0cbd00060128005058e004417b85a3000200b4017858b0e360d1c27f813100421aac06d82ed003d000616b80050002004417b8271000e0bb41d1854d0b2e1a2c417834705a200ac03f8349007b16c40c287df1fb500ae03d802b01be055c01e8ea90d823aca01ec2c3082216c2015ce7d0c5a39fa008c001000a0bdc1d4400d80fe061a000c171000e004401585b50636000487e802f005a0bdc002800d1eea007a015c63f0e36008200fc0cd022a08941f980270922420a006c011001a034c0c1400d85ee0e740064011800e000417b8005003e0e841b4802b21fa037401e81ab04e6097c140834913be1234008403b861e3012015c007000a0bdc00f83a106d21f3400085b521fa20940c384490636037401e802b00760f7c12e802117122dfc0b9848d098100f61a3828280773d6c79a8f59013211bc168863e805720e4032884c804f1a4c112401f873a0bdc16383e503d60e7417b84ef007e060a006c02f0b1616440554007868a0eda000c001068e)) (q (ReplayFast.packedGroup 6 0xd206fc6d500690376195803481b3199c01a40d780061122049c003012503565e4803481a7380c01a40d1821a00d202ec00300b9033e6bc8034819b373401a40cb87fe00d2064c6110069031e0d48034818b180401a40c3993e00d2060c2e1006902fe00285a0817b03ec01a409d813a00d205dc0c1006902de1378034813f027c01a40b580062462058c00318d902be0018c60815b03f401a40ab81ee00d2054c0f90069029e00185de80ff01fc01a40a381ce00d2050c00317a1026e0018ba68133000c5f7409580063152046c00315b502160018b048107000c5b6407b8006300a03cc005098901de0018b2680eb000c53f4073800629b2038c003156101b60018a4880d7000c557406984e600d2033c4110069018600180dc80bf000c17f405980063012029c00505e1004e01a80bb03be057401a80bb017a0d2c009809b079500d600180350bae13442f040358006061c16b85a300c2019c3818053138200d402f8348806b0b5c01a805880bf0b5c4e0805b03ae081c2028a1f032e00ac02f40678006061c16b870313590186001869480bf000c02d81d7030e26b40a881d480b700141db4059833e28a2029c003030e1bf43818a3e809b0014361404b80ee024a016c02d0a6100d6042803480170b5c0054049800620ea023c00307710116183811080870b5c3574041805a30c201ec02d167d00e60168b7e806f00b454b4033805a3112018c02d188500be16683c480570f7c084402780064582012c07f02fd008e7368f71029a3cc2002c02300060d140128021000a30e438184d1187500161a280250042134400183450952009433285a70692008407081e70016017c0bc844d08420cbc002801d07be1322012c00300da00940c3834503ce009c38189c10072008c2d84027804a061c3818486804b0b8c03681e7004a009c0158c4315da0fd461886fb033e3112015c14b0e06079c5778a990a821d943a5802b186600c401a402b896607dc087819f0335009e01280270e062a640f380270e062bbc37e8c47005300d40cf8c32804f0d1407081e70102310c57686930056049400582cb1fa9009601280e1068a079c0138345005100ae349807a8053008c02f4025868a079c20885e5004a043406080390ed21a3c39783fd06f2033480a83a6804b0d1407081e7004a009e011800a804b079c349869d15a6008e16880e0803b09b42f640118006004200cc0030871003e08b84508017002c06f870300060262005c3470d5e04fc0078fd71f8e002c079825a80171abc09f800f1f8e3f5c00181870c5618643128fdd1fc220d4005400f827e1abc7e38067001e3f7400c8629030d006609f86af1f8e0bdc0078fdd00ce01fc7ed862905fe1b2c0408b0518c200e433e8264801f0e7c7418fdb029a3df415180228013000c0a5400582b610d2001c0670012003c1a3833300060b1c2d180190626016c29581e105ae048405482490b8a04c427f81a5054a0a5403c86af000900660018007001e006401780030e36168c00e802102be1abc01e800f00060d1c00480250262007400c8333005e245c2d1851b00ce07ac0de8dc90cae098c14782a918d216d4357871b02d9009600783470032168c00e8067004e010c1518025037e1842013c00f068e0064017815f00061c6c01085a300ce164c25a80a701ea00940e28245032637fc0d74025805e1abc007834702be000c38d80210b4616c43ef8fc71d06008e0e68fbc80330b440074003801e168c00782d100460064001800f005e00b401981d503ae132c01584fb224a1d943a585cb0049008e00c8009016e003a00cc009001e0ccc1a380b3002e07842d182bb011a29ac8a682488007002400780b70032008c19280028047008c00e800f06c6168c116842b07ea0f6c18f4019801e168c0138009001e0d1c03384cd003a00bc01485b518d200640198e9b05a219348dd8397074a05b2019c009001e0d1c03384cd025500a60138009001e0d1c03384cd003a00bc199802d06860a943cb812b00ce18441498e9b00660a64324840b0482333c1824027801e013c011802d00ce01bc2058f1d0d8e3c5a011c00f0b46003c1a38009003a00bc01680670046009c36f82cd06e2013c27281a3099a13fc8d783c719de1bc42058259183e00d45474027805a003c1a3806f08160a4c004802300fe009c52580c10cce025405b8324804f01fc004800f005a102c1d68333068e019c089867d1612029455e801903c232548f18e728047007403f843e803b00bc011800f00ce0e6427485a300120d1c016801d016a01bc1d680250816009c52580c100b20cbc2f1853d0c96192416280ce804f003c0178023003a02d40128067040a00842d184910df6293403f8176804b09ec26f401d803a008e0078067068e00241b8804f0b7e1334024401d82b2003c033839909d208141d285a300120ccc1a3802d0042007424880b509be01bc205809f075a008c33e8b09014a0fb455e846b003207842f58ea48047003c0338205004202d4248807f09bd00760078067040a168c00e807d016a0d1c016806700de0094011840b07de03b2012c4df09960b44010815f03021abc096401d801e019c10280210b46007405a81770995007605a800f068e00b4004806700de102c04f8ea91e2e00640a1400f80ce0134070859300520024007802f05b2) (q (ReplayFast.packedGroup 6 0x3200ac00f0076000c3a7874b16d60242007c003001e002404c80150e9e1d2c04083df00bd0056006800900060264009c113092e034a007c001001a1b6416680030012023404c812700ee058426a84970226064418583e30eb612f403e87d50236003c216842f00f218fc80e8221000e0e140598287028e0b9c17591e2800700440cf8018800301fc00a80010006042c00f40098e0e0032000c00d002a000402f80030242464c05d84fb00fe037403986fb01b201c40158106800300348c980150df601c402786790001000e001800d0e0600da001c00300260032001c05b2326002400e804f0cee0dc436c83070166043402e8511000610cc03c834701c9000e006801100ba1aac00180470281000e008800d0e06000a00ec00d0012008400e809d0e0600f200ec00d0322125c00e4021801a1c0c020401d8eb61d4408980d2801303fc006800900271c0c00686fb006500260098009002a0194015803909fa037200ac7030019004e00686fb001a1c0c1ef803280231adc006c00d0022004c00e86df0b460054577802915310056009801d06e2169c2d18011002a292c01083df00562b9c56484d9013e03d2010c0110026168c00a808500b6018a00ac00d017603bc3b48749002a004c00e83710b4e00440358125003f016c02f401d803a004c00880a8803b004400e84e10061007600684f701de1da439780bb003e032c00e401f802204b400f830f0bca02c200fc011025a003407787650e96030400ec05b00dd005603380ea8027004400c8011023e005400e819f0e16004c1858b2907be0122009c01d0022004c016401d802202ba009c01305ee038a009c01107be00bc0098bdc802b004400a819f01290056008807b00d60c240068117003d004e2d3803480231344009805b00de0b5c00883ad001a13cc0498159013e136406787570eba0be439b87bd012210b408083590089004e16b809300b601bc16b80110012027c009889d0eae1d743b1874901a2047400a807f0159004e16b801d0122016c0378011001a13cc00480590bca004c249875680271364062810f0d06021c231842d06b2004a00ec05b00de13640ac800d05ae004404082f90ead004e1d6809f02b21722008c0110e160072008cbeb0dfa0192006c01109a2004416b863f001a004c0108067009a024c02d806f00960eb401284330f8e022401a8105061e1ee45d585e501050226219806f09b20eb403382d70c1216b45d580830eae02240b4408385ae21043e080f0804b0b5c049806f011e0092026c05b05ae047406f806e80271c2c006c05b00220b5c31f8013003a00240378083009a003404980150229013605c80bb023a29d402680930142046c04f84d9019e1d743ad874b0f7a1d443ce810101c20d64051814f021e044c20e8090801b004c00882d7023a002432a87690e9202dc00640838026004416b80830125003600680bc8107004416b863f01ee01bc00480cf022a1d2c05c812b0f3a29d407080a08027004416b806500b213e402d806f0026020c07e80ed012e1f0a009c05b00de002400882d70c7e0164032821d002604740688765012f1d2c063809280270b5c02c806f09ae0eb427c80b50126012c0ac803b012e029401a87570eba16a42d988410f821cdc3a487bd085a040481d835901360ca407885ef093e0244218834d00260034055409785ae239404b80890121008600882d702450076380803280230044010801d014e00c4058806b061e168c088832f01aa001c03740a7814e02a62d18110814f01a403f86fd065e04bc623401d8032004600e863f033e00b40578011000e02a401785a7009201ec02f83090069012601785a7005a03a40538035020a0c243df82130ec20642016c049005902a600480f905fa030c0c8875d0e961d243ce80a90172038c53a80e10261038e5f4807b17ba054459440e18612038a061cc33012a305c0a88b4a815f04cc540401180220214003807b006203843b2874b00be033c0354011800e00240088049065e02ec06187690e9203aa053c70b17b9018e5778ae7157a054452540498e1611b200ec5a306e2169c00e8031015e01ac0428125000e017a00ec5a300920f7c0038c3b154a2bf45a7832f003901261b8804f0aa2169c2d183150db20b3407d8049066600ac05982fd00ba029c296859d03d2039c0318c5300a2167c03c829b086638fc70887f3028d018e199834700c503ee61d8aa515fa049460f404980c203ec2d1822501b60d1c0248f5e81d31c2c07441338e1601aa050c70b0e02028207bc70101ed023e089808f013100d60608f450209009601280348103103401a401d803a00d2002c005073100fe002803e8007000c0404131800610a2097c18f0069024600180908077000c01d412d80060992095c00302f904a60e28034801b000c00641278006109c01a4125884200d2090c003046d047e0028392823b000c09941158d7a00d2088c00304a104360d68034821719f401a404b8006012c01a408b800a022a024c0490069005600a80348213052401a405780ae00d2083c32500690416290803482030f2c01a40fd80060a4207dc003031103e601a8003084903de001820a81eb122c01a40f380060b02078c00505e903be4bd803481db0e0c01a40eb83e200d2074c7c50069039e00287b481cb0a4c01a40e19aea) (ReplayFast.packedGroup 4 0x3000e004c2d18005001e002c20e800900020f741c6882308050026008800b001e000c2d180130fea036c88c8c53070201440ce808a8003000c02b800f001610cc003841d000a0bbc0008009017e0e3402a40098006003c005843300260d1c081824c8003000400680030b46001c004806101e6008c38180d6801f000400185a3003601fc006800100060d1c24b85a3000e002474c8e750226003a002c015000a000c0098009068e1fd40644015800a001c0048003068e04a2002c0010006168c00a80050035005600185a30032005c8a68347002900661638052802b003400080030b46001c004810902261c0c036400f80d201b2003c0070017000c16885a30015001e003819f0029001e000800d000e14bc00480030b46006c24b801918a6003a00cc001001a000c2d1801b092e001c297800902324464007c3470199002600880010012000c007800d0002002400e803f0036125c00c802700060d1c15291db04450076001801905a2010a00cc00300120064168800a803300240098015040e0e5409b401580020044004811080270b44001400f809e0442005c00b000200340088693089900262d18003801a0024001870300e9000e00687030006003c00a80910026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31496 : (runProg 6 (evenMask 217) (s31496,get4 s31496 0) p31496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h72 h76 h78 h80 h84 h90 h92 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7507,(R u1 Z4 1)⟩,⟨Z1127,(R Z4853 u72 72),Z1127,Z1127⟩,⟨Z2002,Z5745,Z2002,Z2002⟩,⟨(R (R Z2838 u103 103) u127 127),Z6584,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4040 u72 72),(R Z7778 u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5145 u78 78),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2237 u108 108),Z5976,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z2987 90),(R Z6772 u108 108),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5304,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z6136,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6973,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4701,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1789 u36 36),(R Z5563 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2616 113),(R Z6374 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3525,Z7203,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7537,(R u65 Z29 65)⟩,⟨Z1155,(R (R Z4881 u72 72) u103 103),Z1155,Z1155⟩,⟨(R Z2056 u36 36),Z5805,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u64 Z2854 64),(R Z6636 u108 108),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z263,(R Z4163 u78 78),(R Z7830 u108 108),Z263⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z5178 u78 78),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u45 Z2302 45),Z6012,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3028,Z6826,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z516 12),Z4542,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1556 29),(R Z5456 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R Z7016 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4759 u72 72) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5655 u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2719 113),(R Z6422 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3620,(R Z7265 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7570,(R u65 Z65 65)⟩,⟨Z1190,(R Z5058 u78 78),Z1190,Z1190⟩,⟨Z2138,(R Z5830 u103 103),Z2138,Z2138⟩,⟨Z2885,Z6684,Z2885,Z2885⟩⟩,⟨⟨Z309,Z4219,Z309,Z309⟩,⟨(R u92 Z1391 92),(R Z5227 u103 103),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2325 109),Z6054,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3058 64),Z6889,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4615,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5485 u103 103),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2527 49),Z6224,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3384,Z7083,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z990 20),(R Z4781 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨Z2763,Z6462,Z2763,Z2763⟩,⟨Z3680,Z7334,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4016 u72 72),(R Z7667 u108 108),(R u1 Z102 1)⟩,⟨Z1209,(R Z5099 u78 78),Z1209,Z1209⟩,⟨(R Z2185 u108 108),Z5857,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,Z6734,Z2946,Z2946⟩⟩,⟨⟨Z354,Z4348,Z354,Z354⟩,⟨(R u29 Z1473 29),(R Z5277 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6090,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3169 64),Z6924,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4660,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u36 36),Z5527,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2577 49),Z6278,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3458,Z7137,Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4820 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R Z5725 u103 103),Z1969,Z1969⟩,⟨Z2785,Z6538,Z2785,Z2785⟩,⟨Z3724,Z7393,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,Z7522,(R u1 Z12 1)⟩,⟨Z1135,(R (R Z4868 u72 72) u103 103),Z1135,Z1135⟩,⟨Z2033,(R Z5789 u103 103),Z2033,Z2033⟩,⟨(R u64 Z2842 64),Z6596,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4123 u78 78),(R Z7797 u108 108),(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),(R Z5159 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨(R u90 Z2991 90),Z6798,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z5310,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z6146,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6979,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4711,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u100 Z1801 100),Z5568,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2659,Z6382,Z2659,Z2659⟩,⟨Z3540,(R Z7208 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7542,Z35⟩,⟨Z1170,(R Z4886 u72 72),Z1170,Z1170⟩,⟨(R u100 Z2073 100),Z5811,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2858 64),Z6654,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z283,(R Z4175 u78 78),Z7844,Z283⟩,⟨(R u90 Z1353 90),(R Z5183 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,(R Z6856 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z522 12),(R Z4591 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5461,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,Z7029,Z3326,Z3326⟩⟩,⟨⟨Z936,(R (R Z4763 u72 72) u78 78),Z936,Z936⟩,⟨(R (R u100 Z1869 100) u108 108),Z5660,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2742,Z6430,Z2742,Z2742⟩,⟨Z3637,Z7307,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7576,(R u65 Z69 65)⟩,⟨Z1195,(R Z5069 u78 78),Z1195,Z1195⟩,⟨Z2152,Z5838,Z2152,Z2152⟩,⟨(R Z2890 u128 128),Z6713,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z322,Z4240,Z322,Z322⟩,⟨(R u92 Z1395 92),Z5232,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2330 45),Z6066,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3066,Z6901,Z3066,Z3066⟩⟩,⟨⟨(R u12 Z569 12),(R Z4625 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5490,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6246,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R Z7088 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u20 Z996 20),(R Z4804 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1945,Z5698,Z1945,Z1945⟩,⟨Z2771,Z6470,Z2771,Z2771⟩,⟨Z3689,Z7353,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u72 72),Z7674,(R u65 Z116 65)⟩,⟨(R u20 Z1214 20),(R Z5109 u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨Z2967,(R Z6741 u108 108),Z2967,Z2967⟩⟩,⟨⟨Z360,Z4359,Z360,Z360⟩,⟨(R u93 Z1485 93),Z5283,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6102,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z6946,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4667,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u100 Z1749 100),Z5536,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2588 49),Z6286,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,Z7146,Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4824 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,(R Z5729 u103 103),Z1974,Z1974⟩,⟨Z2797,Z6548,Z2797,Z2797⟩,⟨Z3733,Z7493,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7526,(R u65 Z21 65)⟩,⟨Z1142,(R Z4872 u72 72),Z1142,Z1142⟩,⟨Z2040,(R Z5793 u103 103),Z2040,Z2040⟩,⟨Z2846,Z6610,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z233 65),(R Z4143 u78 78),Z7803,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z5163 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2252 12),Z5996,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3003,Z6810,Z3003,Z3003⟩⟩,⟨⟨(R u12 Z460 12),Z4527,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 (R u90 Z1527 90) 93),Z5424,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u49 Z2490 49),Z6154,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3276 64),Z6995,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4722,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1848 100),Z5575,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2666 100),Z6402,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3575,Z7212,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3856,(R Z7547 u108 108),(R u1 Z40 1)⟩,⟨Z1177,(R Z4891 u72 72),Z1177,Z1177⟩,⟨(R u45 Z2089 45),(R Z5819 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2869,Z6662,Z2869,Z2869⟩⟩,⟨⟨(R Z296 u72 72),(R Z4182 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1381 u28 28),(R Z5188 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2317 109),Z6032,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3049,Z6860,Z3049,Z3049⟩⟩,⟨⟨Z551,Z4599,Z551,Z551⟩,⟨(R u93 Z1580 93),Z5475,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6202,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z7049,Z3337,Z3337⟩⟩,⟨⟨Z979,(R Z4769 u72 72),Z979,Z979⟩,⟨(R u109 Z1906 109),Z5677,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6438,Z2750,Z2750⟩,⟨Z3645,Z7312,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z3990 u72 72),Z7644,Z88⟩,⟨Z1199,(R Z5090 u78 78),Z1199,Z1199⟩,⟨Z2159,Z5843,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z6718,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4316,Z340,Z340⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5254,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2334 45),(R Z6073 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u92 Z3082 92),Z6909,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4639 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6258,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,Z7092,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4808 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1949,Z5703,Z1949,Z1949⟩,⟨Z2775,Z6478,Z2775,Z2775⟩,⟨Z3707,Z7362,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u72 72),(R Z7741 u108 108),(R u65 Z126 65)⟩,⟨(R u20 Z1219 20),(R Z5129 u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2199,Z5954,Z2199,Z2199⟩,⟨(R Z2972 u26 26),Z6752,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z369,Z4378,Z369,Z369⟩,⟨(R u93 Z1489 93),(R Z5290 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6116,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6951,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z724,Z4682,Z724,Z724⟩,⟨(R u100 Z1754 100),Z5540,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2602 113),Z6354,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R Z7154 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z1108,(R Z4843 u72 72),Z1108,Z1108⟩,⟨Z1983,Z5735,Z1983,Z1983⟩,⟨(R u63 Z2807 63),Z6556,(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3739,Z7497,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,Z7533,(R u65 Z25 65)⟩,⟨Z1146,(R (R Z4877 u72 72) u103 103),Z1146,Z1146⟩,⟨(R Z2051 u36 36),Z5800,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2850,Z6624,Z2850,Z2850⟩⟩,⟨⟨Z258,(R Z4155 u78 78),(R Z7819 u108 108),Z258⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5169 u78 78) u103 103),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u12 Z2261 12),(R Z6004 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3011 63),(R Z6822 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4537,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 (R u90 Z1533 90) 93),Z5445,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨(R u49 Z2498 49),Z6170,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3282 64),Z7010,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4753 u72 72) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1856 100),Z5581,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2682 49),Z6414,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,(R Z7231 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,Z7553,(R u1 Z45 1)⟩,⟨Z1181,(R Z4896 u72 72),Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R Z5824 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2876,Z6676,Z2876,Z2876⟩⟩,⟨⟨Z300,Z4195,Z300,Z300⟩,⟨(R Z1385 u28 28),Z5215,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3053 64),Z6876,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z557,Z4608,Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z5481 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z6212,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7060,Z3372,Z3372⟩⟩,⟨⟨(R Z984 u84 84),(R Z4777 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1928,(R Z5684 u103 103),Z1928,Z1928⟩,⟨Z2755,Z6454,Z2755,Z2755⟩,⟨Z3671,Z7316,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4007 u72 72),(R Z7660 u108 108),(R u1 Z92 1)⟩,⟨Z1204,(R Z5095 u78 78),Z1204,Z1204⟩,⟨Z2180,Z5850,Z2180,Z2180⟩,⟨(R u113 Z2928 113),Z6725,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4338 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u92 (R (R Z1464 u76 76) u84 84) 92),Z5261,(R u92 (R (R Z1464 u76 76) u84 84) 92),(R u92 (R (R Z1464 u76 76) u84 84) 92)⟩,⟨(R u45 Z2338 45),Z6082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6918,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4651,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6270,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,Z7109,Z3452,Z3452⟩⟩,⟨⟨Z1042,(R Z4815 u72 72),Z1042,Z1042⟩,⟨Z1960,Z5719,Z1960,Z1960⟩,⟨Z2780,Z6486,Z2780,Z2780⟩,⟨Z3716,(R Z7377 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4035 u72 72),Z7761,(R u65 Z130 65)⟩,⟨Z1231,(R Z5139 u78 78),Z1231,Z1231⟩,⟨Z2214,Z5962,Z2214,Z2214⟩,⟨(R u90 Z2979 90),Z6765,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z377 u16 16),Z4406,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1493 93),Z5296,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6124,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6955,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z748 u16 16),Z4697,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,Z5556,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6366,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3505,Z7176,Z3505,Z3505⟩⟩,⟨⟨Z1119,(R Z4847 u72 72),Z1119,Z1119⟩,⟨Z1998,Z5740,Z1998,Z1998⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6576 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3759,Z7503,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7508,(R u1 Z5 1)⟩,⟨Z1128,(R Z4855 u72 72),Z1128,Z1128⟩,⟨Z2003,Z5747,Z2003,Z2003⟩,⟨(R (R Z2839 u103 103) u127 127),Z6586,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z194,(R Z4042 u72 72),(R Z7780 u108 108),Z194⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5146 u78 78),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z2988 90),Z6777,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4491,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5305,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6138,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6974,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4702,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1791,(R Z5564 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2617 113),(R Z6376 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3531,Z7205,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R Z7539 u108 108),(R u65 Z30 65)⟩,⟨Z1158,(R Z4883 u72 72),Z1158,Z1158⟩,⟨(R u100 Z2067 100),Z5807,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 Z2855 64),(R Z6640 u108 108),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z267,(R Z4164 u78 78),Z7833,Z267⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5179 u78 78),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2303 45),Z6014,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,Z6827,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z518 12),Z4546,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5457,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R Z7017 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z927 90),(R (R (R Z4760 u72 72) u78 78) u103 103),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5656,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2720 113),(R Z6424 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7571 u108 108),(R u65 Z66 65)⟩,⟨Z1192,(R Z5064 u78 78),Z1192,Z1192⟩,⟨Z2144,(R Z5832 u103 103),Z2144,Z2144⟩,⟨(R Z2887 u128 128),Z6692,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z310,(R Z4223 u103 103),Z310,Z310⟩,⟨(R u92 Z1392 92),Z5228,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2326 109),Z6056,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3060,Z6892,Z3060,Z3060⟩⟩,⟨⟨(R Z563 u76 76),Z4616,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5486 u103 103),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2528 49),Z6238,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,Z7085,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z992 20),(R Z4782 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2764,Z6464,Z2764,Z2764⟩,⟨Z3682,Z7335,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4019 u72 72) u103 103),(R Z7669 u108 108),(R u1 Z103 1)⟩,⟨Z1210,(R Z5100 u78 78),Z1210,Z1210⟩,⟨(R Z2186 u108 108),Z5858,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2947,Z6735,Z2947,Z2947⟩⟩,⟨⟨Z356,Z4354,Z356,Z356⟩,⟨(R u29 Z1477 29),Z5278,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6092,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3176,(R Z6925 u108 108),Z3176,Z3176⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4663,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u36 36),Z5533,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2578 49),Z6280,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,(R Z7138 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4821 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,(R Z5726 u103 103),Z1971,Z1971⟩,⟨Z2787,Z6540,Z2787,Z2787⟩,⟨Z3725,Z7489,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7523,(R u1 Z18 1)⟩,⟨Z1136,(R Z4869 u72 72),Z1136,Z1136⟩,⟨Z2034,(R Z5790 u103 103),Z2034,Z2034⟩,⟨Z2843,(R Z6604 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z226 65),(R Z4130 u78 78),(R Z7798 u108 108),(R u65 Z226 65)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z5160 u78 78),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2245,Z5990,Z2245,Z2245⟩,⟨(R u90 Z2992 90),(R Z6799 u108 108),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4519,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1508 29),Z5420,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),Z6148,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6980,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4712,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z5569,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2660 100),Z6386,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3542,Z7209,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,Z7543,(R u1 Z36 1)⟩,⟨Z1172,(R Z4887 u72 72),Z1172,Z1172⟩,⟨(R (R Z2080 u72 72) u103 103),Z5812,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2859,Z6656,Z2859,Z2859⟩⟩,⟨⟨Z292,(R Z4176 u78 78),Z7846,Z292⟩,⟨(R u90 Z1358 90),(R Z5184 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2314 109),Z6022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3046 u127 127),Z6857,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z524,(R Z4592 u103 103),Z524,Z524⟩,⟨(R u29 Z1567 29),Z5462,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6196,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,Z7039,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4764 u72 72) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5661,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2743,Z6432,Z2743,Z2743⟩,⟨Z3639,Z7308,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3979 u72 72) u78 78),Z7606,(R u65 Z70 65)⟩,⟨Z1196,(R Z5070 u78 78),Z1196,Z1196⟩,⟨Z2156,Z5839,Z2156,Z2156⟩,⟨(R Z2891 u128 128),Z6714,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z323,Z4243,Z323,Z323⟩,⟨(R u92 Z1396 92),Z5233,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2331 45),Z6068,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3069 64),Z6903,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4627 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5491,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6248,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,Z7089,Z3397,Z3397⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4805 u72 72) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1946,Z5699,Z1946,Z1946⟩,⟨Z2772,Z6472,Z2772,Z2772⟩,⟨Z3690,(R Z7355 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4027 u72 72),Z7680,(R u65 Z117 65)⟩,⟨Z1215,(R Z5110 u78 78),Z1215,Z1215⟩,⟨Z2191,Z5866,Z2191,Z2191⟩,⟨(R Z2968 u26 26),Z6742,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z363,Z4360,Z363,Z363⟩,⟨(R u93 Z1486 93),(R Z5286 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6106,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),Z6947,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4668,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u100 Z1750 100),Z5537,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2589 49),Z6288,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,Z7148,Z3465,Z3465⟩⟩,⟨⟨Z1091,(R Z4838 u72 72),Z1091,Z1091⟩,⟨Z1975,(R Z5730 u103 103),Z1975,Z1975⟩,⟨(R u63 Z2801 63),Z6550,(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨Z3735,(R Z7494 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7527,(R u65 Z22 65)⟩,⟨Z1143,(R Z4873 u72 72),Z1143,Z1143⟩,⟨Z2045,(R Z5794 u103 103),Z2045,Z2045⟩,⟨Z2847,Z6612,Z2847,Z2847⟩⟩,⟨⟨Z244,(R Z4146 u78 78),Z7804,Z244⟩,⟨(R u93 Z1293 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,⟨(R u63 Z3005 63),(R Z6811 u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u12 Z472 12),Z4532,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1528 93),Z5425,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6156,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3278 64),Z7001,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4723,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1850 100),Z5577,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2668 100),Z6404,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3578,Z7215,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7548 u108 108),(R u1 Z41 1)⟩,⟨Z1178,(R Z4892 u72 72),Z1178,Z1178⟩,⟨(R u109 Z2110 109),(R Z5820 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2870,Z6664,Z2870,Z2870⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4183 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1382 u28 28),(R Z5190 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u127 127),Z6861,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z554,Z4600,Z554,Z554⟩,⟨(R u93 Z1581 93),Z5476,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6204,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩,⟨⟨Z980,(R Z4772 u72 72),Z980,Z980⟩,⟨(R Z1920 u103 103),(R Z5681 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2751,Z6440,Z2751,Z2751⟩,⟨Z3647,(R Z7313 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u72 72),Z7652,(R u1 Z89 1)⟩,⟨Z1200,(R Z5091 u78 78),Z1200,Z1200⟩,⟨Z2160,Z5844,Z2160,Z2160⟩,⟨(R Z2916 u61 61),Z6719,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z343,Z4326,Z343,Z343⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5255,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2335 45),(R Z6074 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u92 Z3087 92),(R Z6910 u108 108),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4640 u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6260,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3436,Z7093,Z3436,Z3436⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4809 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1950,Z5705,Z1950,Z1950⟩,⟨Z2776,Z6480,Z2776,Z2776⟩,⟨Z3708,Z7364,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u72 72),(R Z7748 u108 108),(R u65 Z127 65)⟩,⟨(R u20 Z1220 20),(R Z5132 u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨Z2973,Z6756,Z2973,Z2973⟩⟩,⟨⟨Z372,Z4388,Z372,Z372⟩,⟨(R u93 Z1490 93),Z5293,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),Z6118,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z6952 u108 108),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4684,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1755,(R Z5551 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6356,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R Z7156 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1111,(R Z4844 u72 72),Z1111,Z1111⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨Z2810,Z6560,Z2810,Z2810⟩,⟨Z3741,Z7498,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,Z7534,(R u65 Z26 65)⟩,⟨Z1147,(R (R Z4878 u72 72) u103 103),Z1147,Z1147⟩,⟨(R Z2052 u36 36),Z5802,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u64 Z2851 64),(R Z6630 u108 108),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z260,(R Z4156 u78 78),(R Z7820 u108 108),Z260⟩,⟨(R u90 Z1343 90),(R (R Z5170 u78 78) u103 103),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2263 u36 36),Z6006,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3017 63),Z6823,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z512,Z4538,Z512,Z512⟩,⟨(R u93 Z1535 93),Z5448,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6172,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3283 64),Z7012,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z883,(R (R Z4754 u72 72) u78 78),Z883,Z883⟩,⟨(R u100 Z1857 100),Z5582,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3614,Z7234,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7558,(R u65 Z62 65)⟩,⟨Z1183,(R Z4898 u72 72),Z1183,Z1183⟩,⟨(R u109 Z2122 109),(R Z5825 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z6678,Z2878,Z2878⟩⟩,⟨⟨Z304,Z4196,Z304,Z304⟩,⟨(R u92 Z1388 92),Z5216,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2322 109),Z6048,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,Z6879,Z3054,Z3054⟩⟩,⟨⟨(R Z559 u76 76),Z4611,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5482 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6214,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z7061 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z985 u84 84),(R Z4778 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1930,(R Z5685 u103 103),Z1930,Z1930⟩,⟨Z2756,Z6456,Z2756,Z2756⟩,⟨Z3672,Z7317,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4013 u72 72),Z7661,(R u1 Z99 1)⟩,⟨(R u20 Z1206 20),(R Z5096 u78 78),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2182,Z5853,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6729,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4340 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),Z5264,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),Z6084,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6919,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4652,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1729,Z5506,Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z6272,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,(R Z7111 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4817 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z5721,Z1962,Z1962⟩,⟨Z2781,Z6488,Z2781,Z2781⟩,⟨Z3718,(R Z7381 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,(R Z4036 u72 72),(R Z7769 u108 108),Z139⟩,⟨Z1236,(R (R Z5140 u78 78) u103 103),Z1236,Z1236⟩,⟨Z2215,Z5964,Z2215,Z2215⟩,⟨(R u90 Z2982 90),Z6766,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z378 u16 16),Z4414,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1494 93),Z5299,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),Z6130,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6956,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4698,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1786 u36 36),(R Z5559 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2613 113),Z6368,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3506,Z7180,Z3506,Z3506⟩⟩,⟨⟨Z1122,(R Z4850 u72 72),Z1122,Z1122⟩,⟨Z1999,Z5741,Z1999,Z1999⟩,⟨(R Z2835 u127 127),Z6578,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3760,Z7504,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,Z7509,(R u1 Z6 1)⟩,⟨Z1133,(R Z4856 u72 72),Z1133,Z1133⟩,⟨Z2030,Z5748,Z2030,Z2030⟩,⟨Z2840,Z6588,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z195 1),(R Z4043 u72 72),Z7785,(R u1 Z195 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5157 u78 78) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2239 u108 108),Z5980,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2989,Z6793,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5307,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6140,Z2435,Z2435⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z6975 u108 108),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4703,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u100 Z1799 100),Z5566,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2628,Z6378,Z2628,Z2628⟩,⟨Z3536,Z7206,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,Z7540,(R u65 Z31 65)⟩,⟨Z1167,(R Z4884 u72 72),Z1167,Z1167⟩,⟨(R u100 Z2068 100),Z5808,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2856,(R Z6644 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z269,(R Z4167 u78 78),Z7835,Z269⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5180 u78 78),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,Z6848,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z519 12),Z4547,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1564 29),Z5458,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6186,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,(R Z7020 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z928,(R (R Z4761 u72 72) u78 78),Z928,Z928⟩,⟨(R u100 Z1867 100),Z5658,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩,⟨Z3633,(R Z7276 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7572,(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5065 u78 78) u103 103),Z1193,Z1193⟩,⟨Z2150,(R Z5833 u103 103),Z2150,Z2150⟩,⟨(R Z2888 u128 128),Z6696,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z320,Z4227,Z320,Z320⟩,⟨(R u92 Z1393 92),Z5229,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2328 109),Z6062,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3063 64),Z6893,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z564,(R Z4623 u103 103),Z564,Z564⟩,⟨(R u80 Z1646 80),Z5488,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7086,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z993 20),(R Z4799 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1941,Z5695,Z1941,Z1941⟩,⟨Z2768,(R Z6466 u108 108),Z2768,Z2768⟩,⟨Z3684,(R Z7336 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4020 u72 72) u103 103),(R Z7671 u108 108),(R u1 Z104 1)⟩,⟨(R u20 Z1212 20),(R Z5104 u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2187,Z5860,Z2187,Z2187⟩,⟨Z2949,Z6736,Z2949,Z2949⟩⟩,⟨⟨Z357,Z4356,Z357,Z357⟩,⟨(R (R u29 Z1483 29) u61 61),Z5281,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2361 109),Z6094,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3183 u61 61),Z6926,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4664,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u36 36),(R Z5534 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2579 49),Z6282,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,Z7143,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4822 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,(R Z5727 u103 103),Z1972,Z1972⟩,⟨(R u63 Z2795 63),(R Z6544 u108 108),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3726,Z7491,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z7524 u108 108),(R u65 Z19 65)⟩,⟨Z1137,(R Z4870 u72 72),Z1137,Z1137⟩,⟨Z2038,(R Z5791 u103 103),Z2038,Z2038⟩,⟨Z2844,Z6606,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z227 65),(R Z4131 u78 78),(R Z7799 u108 108),(R u65 Z227 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5161 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u12 Z2246 12),Z5992,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2993,Z6800,Z2993,Z2993⟩⟩,⟨⟨Z455,(R Z4522 u103 103),Z455,Z455⟩,⟨(R u29 Z1509 29),Z5422,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z6150,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6993,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4714,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1845 100),Z5570,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2662 100),Z6394,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3543,Z7210,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7544,(R u1 Z38 1)⟩,⟨Z1173,(R Z4889 u72 72),Z1173,Z1173⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨(R u64 Z2860 64),Z6658,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4179 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1360,(R Z5185 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u127 127),Z6858,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z531,Z4593,Z531,Z531⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5473 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),Z6198,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z7041,Z3333,Z3333⟩⟩,⟨⟨Z953,(R (R Z4765 u72 72) u78 78),Z953,Z953⟩,⟨(R u45 Z1873 45),Z5674,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,Z6434,Z2748,Z2748⟩,⟨Z3642,Z7310,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3980 u72 72) u78 78),(R Z7612 u108 108),(R u65 Z71 65)⟩,⟨Z1197,(R Z5071 u78 78),Z1197,Z1197⟩,⟨Z2157,Z5840,Z2157,Z2157⟩,⟨(R Z2892 u128 128),Z6715,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z325,Z4247,Z325,Z325⟩,⟨Z1406,(R Z5250 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6070,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3076 u28 28),Z6904,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4635 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6254,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,Z7090,Z3399,Z3399⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4806 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1947,Z5700,Z1947,Z1947⟩,⟨Z2773,Z6474,Z2773,Z2773⟩,⟨Z3691,Z7356,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u72 72),(R Z7734 u108 108),(R u65 Z118 65)⟩,⟨Z1217,(R Z5111 u78 78),Z1217,Z1217⟩,⟨Z2197,Z5869,Z2197,Z2197⟩,⟨(R Z2969 u26 26),Z6744,(R Z2969 u26 26),(R Z2969 u26 26)⟩⟩,⟨⟨Z365,Z4362,Z365,Z365⟩,⟨(R u93 Z1487 93),(R Z5288 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z6108,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3208 u128 128),Z6949,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4679,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u100 Z1751 100),Z5538,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3467,Z7150,Z3467,Z3467⟩⟩,⟨⟨Z1095,(R Z4840 u72 72),Z1095,Z1095⟩,⟨Z1976,Z5733,Z1976,Z1976⟩,⟨Z2803,Z6552,Z2803,Z2803⟩,⟨Z3737,Z7495,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7531,(R u65 Z23 65)⟩,⟨Z1144,(R Z4874 u72 72),Z1144,Z1144⟩,⟨Z2046,Z5798,Z2046,Z2046⟩,⟨(R u64 Z2848 64),Z6616,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z247,(R Z4147 u78 78),Z7808,Z247⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5166 u78 78) u103 103),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u12 Z2255 12),Z6000,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u63 Z3006 63),Z6812,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4534,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 Z1530 93),Z5426,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6160,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3279 64),(R Z7002 u108 108),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4724,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1851 100),Z5578,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2671 100),Z6410,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3589,Z7225,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7549 u108 108),(R u1 Z42 1)⟩,⟨Z1179,(R Z4894 u72 72),Z1179,Z1179⟩,⟨(R u109 Z2115 109),(R Z5821 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z6668,Z2872,Z2872⟩⟩,⟨⟨(R Z298 u78 78),(R Z4184 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1383 u28 28),Z5208,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3051 u127 127),(R Z6863 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z555,Z4604,Z555,Z555⟩,⟨(R u93 Z1582 93),Z5478,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z6208 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3361,Z7056,Z3361,Z3361⟩⟩,⟨⟨Z981,(R Z4775 u72 72),Z981,Z981⟩,⟨Z1924,(R Z5682 u103 103),Z1924,Z1924⟩,⟨Z2752,Z6442,Z2752,Z2752⟩,⟨Z3649,Z7314,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u72 72),(R Z7653 u108 108),(R u1 Z90 1)⟩,⟨Z1201,(R Z5093 u78 78),Z1201,Z1201⟩,⟨Z2161,Z5847,Z2161,Z2161⟩,⟨(R u113 Z2921 113),Z6723,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4334,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u92 Z1446 92),Z5256,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2336 45),Z6078,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u92 Z3093 92),Z6911,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4643 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5500,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6264,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z7095,Z3439,Z3439⟩⟩,⟨⟨(R (R u20 Z1010 20) u28 28),(R Z4810 u72 72),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1956,(R Z5717 u103 103),Z1956,Z1956⟩,⟨Z2778,Z6482,Z2778,Z2778⟩,⟨Z3710,(R Z7370 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u72 72),(R Z7749 u108 108),(R u65 Z128 65)⟩,⟨Z1221,(R Z5133 u78 78),Z1221,Z1221⟩,⟨Z2211,Z5958,Z2211,Z2211⟩,⟨(R u90 Z2976 90),(R Z6757 u108 108),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z374 u16 16),Z4396,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1491 93),Z5294,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6120,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u63 Z3228 63),Z6953,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z746 u16 16),Z4686,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5552,Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6362,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,Z7165,Z3498,Z3498⟩⟩,⟨⟨Z1114,(R Z4845 u72 72),Z1114,Z1114⟩,⟨Z1987,Z5738,Z1987,Z1987⟩,⟨Z2817,Z6564,Z2817,Z2817⟩,⟨Z3756,Z7499,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7535,(R u65 Z27 65)⟩,⟨Z1148,(R (R Z4879 u72 72) u103 103),Z1148,Z1148⟩,⟨(R Z2053 u36 36),Z5803,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2852,(R Z6632 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z261,(R (R Z4158 u78 78) u103 103),(R Z7821 u108 108),Z261⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5175 u78 78),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 Z3018 63),Z6824,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z513 12),Z4539,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1554 29),Z5449,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3284 64),Z7013,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4756 u72 72) u78 78),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u100 Z1860 100),Z5584,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3615,Z7249,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7559,(R u65 Z63 65)⟩,⟨Z1184,(R Z4899 u72 72),Z1184,Z1184⟩,⟨Z2133,(R Z5826 u103 103),Z2133,Z2133⟩,⟨Z2879,Z6680,Z2879,Z2879⟩⟩,⟨⟨Z307,Z4210,Z307,Z307⟩,⟨(R u92 Z1389 92),Z5219,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3055,Z6885,Z3055,Z3055⟩⟩,⟨⟨(R Z560 u76 76),Z4612,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1606,(R Z5483 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6216,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩,⟨⟨(R Z986 u84 84),(R Z4779 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨Z2757,Z6458,Z2757,Z2757⟩,⟨Z3675,Z7318,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4014 u72 72),Z7662,(R u1 Z100 1)⟩,⟨(R u20 Z1207 20),(R Z5097 u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z2183 u108 108),Z5854,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),Z6731,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4344,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1469 29),Z5265,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6920,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4656,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1730,(R Z5524 u103 103),Z1730,Z1730⟩,⟨Z2575,Z6274,Z2575,Z2575⟩,⟨Z3455,Z7112,Z3455,Z3455⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4818 u72 72) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,Z5722,Z1963,Z1963⟩,⟨Z2782,Z6534,Z2782,Z2782⟩,⟨Z3719,Z7386,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4038 u72 72),Z7774,Z141⟩,⟨Z1242,(R Z5142 u78 78),Z1242,Z1242⟩,⟨Z2235,Z5966,Z2235,Z2235⟩,⟨Z2984,Z6767,Z2984,Z2984⟩⟩,⟨⟨(R Z379 u16 16),Z4416,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1495 93),Z5300,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6132,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6959,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4699,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1787 u36 36),(R Z5560 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2614 113),Z6370,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3510,Z7186,Z3510,Z3510⟩⟩,⟨⟨Z1124,(R (R Z4851 u72 72) u103 103),Z1124,Z1124⟩,⟨Z2000,Z5743,Z2000,Z2000⟩,⟨(R Z2836 u103 103),Z6580,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3761,(R Z7505 u108 108),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7510,(R u1 Z8 1)⟩,⟨Z1134,(R Z4857 u72 72),Z1134,Z1134⟩,⟨Z2032,Z5750,Z2032,Z2032⟩,⟨Z2841,Z6592,Z2841,Z2841⟩⟩,⟨⟨Z218,(R Z4044 u72 72),Z7789,Z218⟩,⟨(R u29 Z1266 29),(R Z5158 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2240 u108 108),Z5982,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z2990 90),Z6794,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u64 Z2452 64),(R Z6142 u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6976,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4704,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u100 Z1800 100),Z5567,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2649 u36 36),Z6380,(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3539,Z7207,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,Z7541,(R u65 Z34 65)⟩,⟨Z1169,(R Z4885 u72 72),Z1169,Z1169⟩,⟨Z2070,Z5809,Z2070,Z2070⟩,⟨(R u64 Z2857 64),(R Z6648 u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z270,(R Z4171 u78 78),Z7840,Z270⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5181 u78 78),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6018,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3041,(R Z6849 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z520 12),(R Z4590 u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1565 29),Z5460,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6188,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7024,Z3325,Z3325⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4762 u72 72) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5659,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2734,Z6428,Z2734,Z2734⟩,⟨Z3635,Z7285,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,Z7575,(R u65 Z68 65)⟩,⟨Z1194,(R Z5066 u78 78),Z1194,Z1194⟩,⟨Z2151,(R Z5835 u103 103),Z2151,Z2151⟩,⟨Z2889,Z6704,Z2889,Z2889⟩⟩,⟨⟨Z321,Z4239,Z321,Z321⟩,⟨(R u92 Z1394 92),Z5231,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R u64 Z3064 64),(R Z6894 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4624 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5489,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u49 Z2532 49),Z6244,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3393,Z7087,Z3393,Z3393⟩⟩,⟨⟨(R u20 Z995 20),(R Z4802 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨Z2770,(R Z6468 u108 108),Z2770,Z2770⟩,⟨Z3688,Z7341,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4023 u72 72),Z7673,(R u65 Z115 65)⟩,⟨(R u20 Z1213 20),(R (R Z5107 u78 78) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2188 u108 108),Z5863,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2958,Z6740,Z2958,Z2958⟩⟩,⟨⟨Z359,Z4358,Z359,Z359⟩,⟨(R u93 Z1484 93),Z5282,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z6930,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4666,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1737,Z5535,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6284,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,(R Z7145 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4823 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,(R Z5728 u103 103),Z1973,Z1973⟩,⟨(R u63 Z2796 63),Z6546,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3729,Z7492,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7525,(R u65 Z20 65)⟩,⟨Z1140,(R Z4871 u72 72),Z1140,Z1140⟩,⟨Z2039,(R Z5792 u103 103),Z2039,Z2039⟩,⟨(R u64 Z2845 64),Z6608,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4132 u78 78),(R Z7801 u108 108),(R u65 Z232 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5162 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u12 Z2249 12),Z5994,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z6806,Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4523 u103 103),Z459,Z459⟩,⟨(R u29 Z1510 29),(R Z5423 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6152,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3275 64),(R Z6994 u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4716,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1847 100),Z5574,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2665,Z6396,Z2665,Z2665⟩,⟨Z3572,Z7211,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R Z7546 u108 108),(R u1 Z39 1)⟩,⟨Z1175,(R Z4890 u72 72),Z1175,Z1175⟩,⟨(R u45 Z2084 45),(R Z5817 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6660,Z2867,Z2867⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4180 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1380,(R Z5187 u78 78),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6030,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3048 u127 127),Z6859,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z550,Z4595,Z550,Z550⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5474,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,Z7045,Z3335,Z3335⟩⟩,⟨⟨Z962,(R (R Z4766 u72 72) u78 78),Z962,Z962⟩,⟨(R u109 Z1905 109),Z5676,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6436,Z2749,Z2749⟩,⟨Z3644,Z7311,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,(R Z3983 u72 72),Z7625,Z87⟩,⟨Z1198,(R Z5088 u78 78),Z1198,Z1198⟩,⟨Z2158,Z5841,Z2158,Z2158⟩,⟨Z2893,Z6717,Z2893,Z2893⟩⟩,⟨⟨Z326,Z4314,Z326,Z326⟩,⟨Z1412,Z5252,Z1412,Z1412⟩,⟨(R u45 Z2333 45),Z6072,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3080,Z6905,Z3080,Z3080⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4636 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6256,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,Z7091,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4807 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1948,Z5702,Z1948,Z1948⟩,⟨Z2774,Z6476,Z2774,Z2774⟩,⟨Z3694,Z7360,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4029 u72 72),Z7739,(R u65 Z125 65)⟩,⟨(R u20 Z1218 20),(R Z5112 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2198,Z5922,Z2198,Z2198⟩,⟨(R Z2970 u26 26),Z6746,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z366,Z4364,Z366,Z366⟩,⟨(R u93 Z1488 93),(R Z5289 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6114,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3209,Z6950,Z3209,Z3209⟩⟩,⟨⟨Z696,Z4680,Z696,Z696⟩,⟨(R u100 Z1753 100),Z5539,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2591 49),Z6352,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R Z7152 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z1107,(R (R Z4841 u72 72) u103 103),Z1107,Z1107⟩,⟨Z1980,Z5734,Z1980,Z1980⟩,⟨(R u63 Z2804 63),Z6554,(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨Z3738,Z7496,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R Z7532 u108 108),(R u65 Z24 65)⟩,⟨Z1145,(R (R Z4876 u72 72) u103 103),Z1145,Z1145⟩,⟨Z2050,Z5799,Z2050,Z2050⟩,⟨(R u64 Z2849 64),Z6620,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z249,(R Z4154 u78 78),Z7810,Z249⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5168 u78 78) u103 103),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u12 Z2258 12),(R Z6002 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3009,Z6821,Z3009,Z3009⟩⟩,⟨⟨(R u90 Z505 90),Z4536,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 (R u90 Z1531 90) 93),Z5427,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R u49 Z2496 49),Z6164,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3281 64),(R Z7009 u108 108),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4751 u72 72) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1854 100),Z5579,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2676 u84 84),Z6412,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3595,Z7230,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7550 u108 108),(R u1 Z44 1)⟩,⟨Z1180,(R Z4895 u72 72),Z1180,Z1180⟩,⟨(R u109 Z2116 109),(R Z5823 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2873,Z6674,Z2873,Z2873⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4194,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1384 u28 28),Z5213,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2320 109),Z6038,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z6867 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z556,Z4607,Z556,Z556⟩,⟨(R u93 Z1590 93),Z5479,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6210,Z2522,Z2522⟩,⟨Z3366,Z7059,Z3366,Z3366⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4776 u72 72) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1925,(R Z5683 u103 103),Z1925,Z1925⟩,⟨Z2754,Z6444,Z2754,Z2754⟩,⟨Z3651,Z7315,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u72 72),Z7658,(R u1 Z91 1)⟩,⟨(R u20 Z1202 20),(R (R Z5094 u78 78) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2162,Z5848,Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R Z6724 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4336,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z5260 u103 103),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6915,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4644 u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6268 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,Z7101,Z3451,Z3451⟩⟩,⟨⟨(R (R u20 Z1014 20) u28 28),(R Z4811 u72 72),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1957,Z5718,Z1957,Z1957⟩,⟨Z2779,Z6484,Z2779,Z2779⟩,⟨Z3715,Z7375,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u72 72),(R Z7752 u108 108),(R u65 Z129 65)⟩,⟨Z1229,(R Z5135 u78 78),Z1229,Z1229⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨Z2978,Z6762,Z2978,Z2978⟩⟩,⟨⟨(R Z375 u16 16),Z4399,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1492 93),Z5295,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z6122,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u63 Z3229 63),Z6954,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z747 u16 16),Z4687,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1763,Z5555,Z1763,Z1763⟩,⟨(R u113 Z2605 113),Z6364,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,Z7174,Z3501,Z3501⟩⟩,⟨⟨Z1116,(R Z4846 u72 72),Z1116,Z1116⟩,⟨Z1996,Z5739,Z1996,Z1996⟩,⟨Z2820,Z6572,Z2820,Z2820⟩,⟨Z3758,Z7502,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,Z7536,(R u65 Z28 65)⟩,⟨Z1154,(R (R Z4880 u72 72) u103 103),Z1154,Z1154⟩,⟨(R Z2055 u36 36),Z5804,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2853,(R Z6634 u108 108),Z2853,Z2853⟩⟩,⟨⟨Z262,(R (R Z4159 u78 78) u103 103),(R Z7825 u108 108),Z262⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z5176 u78 78),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u45 Z2299 45),Z6010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3023,Z6825,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z515 12),Z4540,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7014,Z3317,Z3317⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4757 u72 72) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u100 Z1863 100),Z5654,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2714 113),Z6420,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3616,Z7251,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7568,(R u65 Z64 65)⟩,⟨Z1187,(R Z4901 u72 72),Z1187,Z1187⟩,⟨Z2136,(R Z5829 u103 103),Z2136,Z2136⟩,⟨Z2882,Z6682,Z2882,Z2882⟩⟩,⟨⟨Z308,Z4211,Z308,Z308⟩,⟨(R u92 Z1390 92),Z5226,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2324 109),Z6052,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3057 64),Z6887,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4614,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5484 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2526 49),Z6220,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩,⟨⟨Z988,(R Z4780 u72 72),Z988,Z988⟩,⟨Z1936,Z5690,Z1936,Z1936⟩,⟨Z2762,Z6460,Z2762,Z2762⟩,⟨Z3679,Z7320,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4015 u72 72),Z7663,(R u1 Z101 1)⟩,⟨(R u20 Z1208 20),(R Z5098 u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2184 u108 108),Z5855,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,Z6732,Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),Z4347,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1470 29),Z5266,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z6922,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4659,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1733 u36 36),Z5526,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2576 49),Z6276,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,Z7114,Z3456,Z3456⟩⟩,⟨⟨Z1065,(R Z4819 u72 72),Z1065,Z1065⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨Z2783,Z6536,Z2783,Z2783⟩,⟨Z3722,Z7390,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4039 u72 72),(R Z7776 u108 108),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5144 u78 78),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2236 u108 108),Z5974,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z2985 90),Z6771,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨(R u93 Z1496 93),Z5301,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z6964 u108 108),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨(R Z1788 u36 36),(R Z5562 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2615 113),Z6372,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3512,Z7202,Z3512,Z3512⟩⟩,⟨⟨Z1125,(R Z4852 u72 72),Z1125,Z1125⟩,⟨Z2001,Z5744,Z2001,Z2001⟩,⟨(R (R Z2837 u103 103) u127 127),Z6582,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z3763,Z7506,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31496 ok31496)
