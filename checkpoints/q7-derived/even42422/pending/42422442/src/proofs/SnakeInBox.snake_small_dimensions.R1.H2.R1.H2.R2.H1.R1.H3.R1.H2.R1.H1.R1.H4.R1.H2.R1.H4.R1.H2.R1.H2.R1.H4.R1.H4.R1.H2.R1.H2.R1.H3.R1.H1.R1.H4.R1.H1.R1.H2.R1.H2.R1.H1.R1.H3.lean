import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s22850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354475524126) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 738675560167014408) (lf 16308953267) (lf 16308953267)) (node (lf 1876131) (lf 7231862344203410636812) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 1006739467) (lf 1116998272247398444) (lf 1006739467) (lf 1006739467)) (node (lf 2056383) (lf 1130512367651176462) (lf 2056383) (lf 2056383)) (node (lf 1080992019110461640) (lf 828752501456273430) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 864780749256523806)) (node (node (lf 819742003734659206) (lf 1080969475765305396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940561512599404548) (lf 1130511269750145062) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16309182643) (lf 1062963873617641552) (lf 16309182643) (lf 16309182643)) (lf 123156980588590)) (node (node (lf 26940786647049) (lf 1144031965982212160) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178579145) (lf 1130534361642156102) (lf 132505178579145) (lf 132505178579145)) (lf 14093884496544902398014) (lf 139654084190334))) (node (node (node (lf 1597579) (lf 918829986595848232) (lf 1597579) (lf 1597579)) (node (lf 134702322458773) (lf 1071941932593037320) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315693605) (lf 828752500919402510) (lf 7315693605) (lf 7315693605)) (lf 3227975)) (node (node (lf 43432789794827) (lf 131952938696748) (lf 43432789794827) (lf 43432789794827)) (node (lf 499757) (lf 137999850569766) (lf 499757) (lf 499757)) (node (lf 139104127639725) (lf 8781397866791225835556) (lf 139104127639725) (lf 139104127639725)) (lf 95662008287272)) (node (node (lf 1288081174635470870) (lf 1144046258828066868) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1035945575395639430) (lf 12349300784) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135041812513980596) (lf 109963377926198)) (node (node (lf 59926672416805) (lf 15034024014) (lf 59926672416805) (lf 59926672416805)) (node (lf 999917328870719638) (lf 15570526312) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761) (lf 900814494077648926))) (node (node (node (lf 11074117765) (lf 15034023976) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 85221546786828) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274567) (lf 1098960782383546390) (lf 7047274567) (lf 7047274567)) (lf 3260777)) (node (node (lf 1171597) (lf 9297978763947629002798) (lf 1171597) (lf 1171597)) (node (lf 8523341879) (lf 130852286791790) (lf 8523341879) (lf 8523341879)) (node (lf 1957999) (lf 8781541981979301953572) (lf 1957999) (lf 1957999)) (lf 16644595752)) (node (node (lf 1466531) (lf 9371864823832450269238) (lf 1466531) (lf 1466531)) (node (lf 1044949476249731208) (lf 107764488822852) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204310323383) (lf 112163609403468)) (node (node (lf 1433647) (lf 1135039061183922252) (lf 1433647) (lf 1433647)) (node (lf 1728667) (lf 828740405888663560) (lf 1728667) (lf 1728667)) (lf 3440925) (lf 7084369466302363254814))) (node (node (node (lf 9597689991) (lf 138554572242984) (lf 9597689991) (lf 9597689991)) (node (lf 136352328261814) (lf 1130537656284774412) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870068535266164902) (lf 127553281785904) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375485)) (node (node (lf 10000416900) (lf 123156979892270) (lf 10000416900) (lf 10000416900)) (node (lf 1441187619047702576) (lf 90170355744804) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132507192107241) (lf 107764488110128) (lf 132507192107241) (lf 132507192107241)) (lf 123158389948460)) (node (node (lf 88859811084653856798556166) (lf 123158725656640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 1044942876092203076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905574121656) (lf 14362632270)) (node (node (lf 1071961176664260750) (lf 138553499238524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14967038111) (lf 882806691161735176) (lf 14967038111) (lf 14967038111)) (lf 3326247) (lf 123158725378078)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135039058096914462) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387141674136125476) (lf 137997836484616) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1892515) (lf 9076536751577721241612) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 1155085) (lf 117661167353900) (lf 1155085) (lf 1155085)) (node (lf 1400987) (lf 1062934733740933134) (lf 1400987) (lf 1400987)) (node (lf 7449976939) (lf 828753600967917590) (lf 7449976939) (lf 7449976939)) (lf 117658684211230)) (node (node (lf 963870386419851398) (lf 1008918478797242420) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1026930679425286276) (lf 1044926383417786406) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389566517) (lf 1135014320159031342)) (node (node (lf 10920940892388331929608) (lf 1144037463540351040) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16174948557) (lf 1044949473161969744) (lf 16174948557) (lf 16174948557)) (lf 1148555360443678942) (lf 1144052854756982908))) (node (node (node (lf 1089541) (lf 123157382332456) (lf 1089541) (lf 1089541)) (node (lf 9002839869819446395028) (lf 1107970729612066824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443580645) (lf 8781388847497343172622) (lf 16443580645) (lf 16443580645)) (lf 3178833)) (node (node (lf 9961593105863866925062) (lf 1144031964640034860) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953559213) (lf 12349300884) (lf 12953559213) (lf 12953559213)) (node (lf 139104396091597) (lf 891802890870849572) (lf 139104396091597) (lf 139104396091597)) (lf 105564055535656)) (node (node (lf 14966579351) (lf 963875885587890230) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035271) (lf 108862053597232) (lf 128107132035271) (lf 128107132035271)) (lf 140204444672243) (lf 131953610481718)) (node (node (lf 90673421238059478307651596) (lf 16644751560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798001593970114710) (lf 1130537662727225452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217) (lf 9297933719155262193694))) (node (node (node (lf 13221798021) (lf 131955086164008) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 882790748511567884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 101166076821540) (lf 7986798663) (lf 7986798663)) (lf 3195245)) (node (node (lf 1712271) (lf 9298023799943902789678) (lf 1712271) (lf 1712271)) (node (lf 12953575607) (lf 747682760361295894) (lf 12953575607) (lf 12953575607)) (node (lf 140203907735787) (lf 8781695104366632828964) (lf 140203907735787) (lf 140203907735787)) (lf 139651063988264)) (node (node (lf 88255274414891845003001860) (lf 123159665098806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053954476615417994) (lf 114361558589520) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 9150697582724241866934) (lf 14362935491)) (node (node (lf 61026184060967) (lf 16107880526) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101305037) (lf 101165002981384) (lf 15101305037) (lf 15101305037)) (lf 3359007) (lf 9297978755151535980574))) (node (node (node (lf 10134610055) (lf 7527055302971760164908) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 85222084427790) (lf 516147) (lf 516147)) (node (lf 1621353597059760168) (lf 108864000393286) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3506557)) (node (node (lf 12080816260) (lf 123159665033262) (lf 12080816260) (lf 12080816260)) (node (lf 175926223011888) (lf 1130512369127571492) (lf 175926223011888) (lf 175926223011888)) (node (lf 132507124990184) (lf 129754720993328) (lf 132507124990184) (lf 132507124990184)) (lf 1135001675037114412)) (node (node (lf 127005875364007) (lf 1144024269400817728) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 1071964473856475204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089211) (lf 16107880643)) (node (node (lf 35737416622121) (lf 1144052858179534972) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101305041) (lf 1062950676256882696) (lf 15101305041) (lf 15101305041)) (lf 3457327) (lf 963882481047142430)))) (node (node (node (node (lf 1335429) (lf 9372080983420424912926) (lf 1335429) (lf 1335429)) (node (lf 99517816152213) (lf 1130511267736879112) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990851) (lf 936849886958714892) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 11610988683) (lf 1135017068803883052) (lf 11610988683) (lf 11610988683)) (node (lf 1548349) (lf 1130537656418992142) (lf 1548349) (lf 1548349)) (node (lf 9224444023324234301610) (lf 936849887629803542) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 136352529367070)) (node (node (lf 1269907) (lf 1144013269854961716) (lf 1269907) (lf 1269907)) (node (lf 12027736546106338197510) (lf 1071947981182058534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104933028069) (lf 98966985883700)) (node (node (lf 11611234443) (lf 1135043458425126976) (lf 11611234443) (lf 11611234443)) (node (lf 16175079633) (lf 16846028880) (lf 16175079633) (lf 16175079633)) (lf 9408965512754617893054) (lf 864777994169024542))) (node (node (node (lf 2483134469) (lf 131953609588776) (lf 2483134469) (lf 2483134469)) (node (lf 65424633159703) (lf 1130481581190922252) (lf 65424633159703) (lf 65424633159703)) (node (lf 15906676933) (lf 101164599607310) (lf 15906676933) (lf 15906676933)) (lf 3539291)) (node (node (lf 11745222795) (lf 1144037462198173740) (lf 11745222795) (lf 11745222795)) (node (lf 16980091053) (lf 108862054236230) (lf 16980091053) (lf 16980091053)) (node (lf 139104127590573) (lf 1044936279626416164) (lf 139104127590573) (lf 139104127590573)) (lf 13086867496)) (node (node (lf 1843393) (lf 9298023804341949300790) (lf 1843393) (lf 1843393)) (node (lf 114912455598217) (lf 138004279394352) (lf 114912455598217) (lf 114912455598217)) (lf 140204444672215) (lf 117660831973440)) (node (node (lf 103915460010125) (lf 139654084493438) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810635) (lf 1108016360619688046) (lf 1810635) (lf 1810635)) (lf 3211535) (lf 1080959578684112926))) (node (node (node (lf 2617319431) (lf 15034138664) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 936833944040112140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257863) (lf 1098968478964940836) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 114358739894408) (lf 123158725509166) (lf 114358739894408) (lf 114358739894408)) (node (lf 12819292335) (lf 882790749182656534) (lf 12819292335) (lf 12819292335)) (node (lf 140203907735727) (lf 1044926379994775590) (lf 140203907735727) (lf 140203907735727)) (lf 864785697394393132)) (node (node (lf 810742502000967812) (lf 131956429209654) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162573) (lf 138004548485228) (lf 59928820162573) (lf 59928820162573)) (lf 136905775554745) (lf 112163272900684)) (node (node (lf 91277957943850287122169894) (lf 16644833358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1826911) (lf 90169080578056) (lf 1826911) (lf 1826911)) (lf 3490079) (lf 864777995108745246))) (node (node (node (lf 13355901063) (lf 900818893063749676) (lf 13355901063) (lf 13355901063)) (node (lf 1564861) (lf 1130494775464869902) (lf 1564861) (lf 1564861)) (node (lf 132506789404873) (lf 134152767832180) (lf 132506789404873) (lf 132506789404873)) (lf 3408255)) (node (node (lf 30238650327059) (lf 1135030263077634094) (lf 30238650327059) (lf 30238650327059)) (node (lf 1597507) (lf 1107975678689460260) (lf 1597507) (lf 1597507)) (node (lf 132506990739664) (lf 13959299120) (lf 132506990739664) (lf 132506990739664)) (lf 864786796906020910)) (node (node (lf 1035927981061849222) (lf 123158187851840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806735) (lf 13154607172) (lf 61028331806735) (lf 61028331806735)) (lf 1711436586065756220) (lf 16107962531)) (node (node (lf 1369129474381414440) (lf 138555109933180) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 942181) (lf 81373256089612) (lf 942181) (lf 942181)) (lf 3244337) (lf 9298077834343338311710)))) (node (node (node (node (lf 1335431) (lf 94563234840616) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 1044920334828765192) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852597349) (lf 6051207674188580175886) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 13758734477) (lf 1080976072298299436) (lf 13758734477) (lf 13758734477)) (node (lf 8389140541) (lf 85222218694678) (lf 8389140541) (lf 8389140541)) (node (lf 139104396091627) (lf 7231871364596804927524) (lf 139104396091627) (lf 139104396091627)) (lf 94568939094056)) (node (node (lf 19059408908) (lf 131956429193268) (lf 19059408908) (lf 19059408908)) (node (lf 1035945575462789314) (lf 1107976778201088038) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1135043461982863588) (lf 123158390014004)) (node (node (lf 8633859947400709554314) (lf 117661436018764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 958547) (lf 1130534363923857512) (lf 958547) (lf 958547)) (lf 3219847) (lf 1134993975837786142))) (node (node (node (lf 10000343173) (lf 123158187737128) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503480342) (lf 738675560435449868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369543845) (lf 747680011448008726) (lf 15369543845) (lf 15369543845)) (lf 3195235)) (node (node (lf 96217938911371) (lf 7084369475098456277038) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592287) (lf 127553751908456) (lf 4362592287) (lf 4362592287)) (node (lf 8855504637150434525356) (lf 8781532974780047196196) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 16106455075)) (node (node (lf 417827) (lf 131954818596918) (lf 417827) (lf 417827)) (node (lf 936859236700815496) (lf 138004682096688) (lf 936859236700815496) (lf 936859236700815496)) (lf 136905775308983) (lf 136352328081472)) (node (node (lf 1062944631225090188) (lf 131956429389900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827019) (lf 16375832692) (lf 1827019) (lf 1827019)) (lf 3408153) (lf 1008905283181117470))) (node (node (node (lf 4764852231) (lf 16644833320) (lf 4764852231) (lf 4764852231)) (node (lf 136902151184565) (lf 1130533258238197772) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040911015) (lf 1044926382948024358) (lf 16040911015) (lf 16040911015)) (lf 3277175)) (node (node (lf 12013723795) (lf 963882482120884270) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 1071941933532561430) (lf 17114325167) (lf 17114325167)) (node (lf 1080995317913796782) (lf 1044936279760633894) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 94568939372588)) (node (node (lf 8412526040113556504708) (lf 1135039059707527222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 1507483) (lf 114912724033677) (lf 114912724033677)) (lf 1121531563521933496) (lf 1135019267223158860)) (node (node (lf 131403384938639) (lf 139654620758094) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101321431) (lf 91268592222216) (lf 15101321431) (lf 15101321431)) (lf 3309861) (lf 1116998271307874334))) (node (node (node (lf 1188972292462395396) (lf 9297978762848117375020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2056381) (lf 138001058480142) (lf 2056381) (lf 2056381)) (node (lf 136904835899593) (lf 13959856208) (lf 136904835899593) (lf 136904835899593)) (lf 774708756708950046)) (node (node (lf 100615985488007) (lf 1008906384169156660) (lf 100615985488007) (lf 100615985488007)) (node (lf 1630403) (lf 137999849750566) (lf 1630403) (lf 1630403)) (node (lf 16577896691) (lf 1044942878038360132) (lf 16577896691) (lf 16577896691)) (lf 918829992434565166)) (node (node (lf 57727112241189) (lf 123159665180736) (lf 57727112241189) (lf 57727112241189)) (node (lf 184723389923404) (lf 1130531063107223622) (lf 184723389923404) (lf 184723389923404)) (lf 1139548161054703804) (lf 138553499082876)) (node (node (lf 12282405043) (lf 1130480481410842632) (lf 12282405043) (lf 12282405043)) (node (lf 1892581) (lf 828744804203675660) (lf 1892581) (lf 1892581)) (lf 3424565) (lf 136353804435486))))) (node (node (node (node (node (lf 90117) (lf 1135030262003892254) (lf 90117) (lf 90117)) (node (lf 16308920467) (lf 747682759421771784) (lf 16308920467) (lf 16308920467)) (node (lf 1925351) (lf 7305649320498383061004) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 9597722763) (lf 9298023798844391161900) (lf 9597722763) (lf 9597722763)) (node (lf 1466539) (lf 936833944174329870) (lf 1466539) (lf 1466539)) (node (lf 1117020816129425608) (lf 7231862349700968775702) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 878307491057238046)) (node (node (lf 963857191810515078) (lf 9298023803242437673012) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 112713432342661) (lf 891803996086911014) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224480056519836713138) (lf 1062977067757174888) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123158389964846)) (node (node (lf 57727649128485) (lf 131956429291584) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432137) (lf 1107994370387132486) (lf 14027432137) (lf 14027432137)) (lf 14093884496544365527102) (lf 138555109433468))) (node (node (node (lf 1335443) (lf 95662746484776) (lf 1335443) (lf 1335443)) (node (lf 6936804533563976614036) (lf 1130534357481406472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852564549) (lf 7231862345302922264590) (lf 7852564549) (lf 7852564549)) (lf 3260743)) (node (node (lf 43433863667727) (lf 136350985207852) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 10403086384) (lf 8389107757) (lf 8389107757)) (node (lf 139104396091621) (lf 91270471270436) (lf 139104396091621) (lf 139104396091621)) (lf 107214061027368)) (node (node (lf 1288081174635470862) (lf 9372080995515052818484) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 114912455614661) (lf 16845832240) (lf 114912455614661) (lf 114912455614661)) (lf 1135043461982748852) (lf 918834390481076278)) (node (node (lf 59926672416781) (lf 16107765838) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951382) (lf 16846225512) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529) (lf 7527046288075924013086))) (node (node (node (lf 13221601413) (lf 16107765800) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 137998104920076) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274535) (lf 10067542038) (lf 7047274535) (lf 7047274535)) (lf 3309929)) (node (node (lf 14026924173) (lf 864786791201767470) (lf 14026924173) (lf 14026924173)) (node (lf 4228243487) (lf 138004682408046) (lf 4228243487) (lf 4228243487)) (node (lf 69826438324303) (lf 9076689887159191650340) (lf 69826438324303) (lf 69826438324303)) (lf 138549404860456)) (node (node (lf 1351717) (lf 123157516763190) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 138001864130628) (lf 5302231115) (lf 5302231115)) (lf 140204310192311) (lf 13423108174)) (node (node (lf 26941189349415) (lf 1144046260438679628) (lf 26941189349415) (lf 26941189349415)) (node (lf 2056395) (lf 738671711876317192) (lf 2056395) (lf 2056395)) (lf 3473693) (lf 900819991635869726))) (node (node (node (lf 10134560903) (lf 139654083887144) (lf 10134560903) (lf 10134560903)) (node (lf 136352328261812) (lf 1107970729880502284) (lf 136352328261812) (lf 136352328261812)) (node (lf 1908841) (lf 129752305074224) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 12080816274) (lf 131953072914478) (lf 12080816274) (lf 12080816274)) (node (lf 175926223028284) (lf 101166076878884) (lf 175926223028284) (lf 175926223028284)) (node (lf 132507192107217) (lf 108863999754288) (lf 132507192107217) (lf 132507192107217)) (lf 131952939393068)) (node (node (lf 88859811120682653817520134) (lf 131954818678848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1130531062973005892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024123) (lf 16107724878)) (node (node (lf 1071961176664227982) (lf 139653010866302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 17114587295) (lf 891813890416492552) (lf 17114587295) (lf 17114587295)) (lf 3457321) (lf 131954818400286)))) (node (node (node (node (lf 1106053) (lf 1144046257351671838) (lf 1106053) (lf 1106053)) (node (lf 1387172460931489842) (lf 101165472743432) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 5167489035) (lf 123158725492780) (lf 5167489035) (lf 5167489035)) (node (lf 2056363) (lf 1130533258372415502) (lf 2056363) (lf 2056363)) (node (lf 16040960235) (lf 101165136478230) (lf 16040960235) (lf 16040960235)) (lf 123158389833758)) (node (node (lf 188425) (lf 1080976072835170356) (lf 188425) (lf 188425)) (node (lf 1026932878448541828) (lf 1130531060959739942) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 139104933028083) (lf 819754099167117364)) (node (node (lf 1400875) (lf 136355549544512) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 1062963871671484496) (lf 132506252353737) (lf 132506252353737)) (lf 1148555360443678910) (lf 1144052856904466556))) (node (node (node (lf 872488965) (lf 136351521865768) (lf 872488965) (lf 872488965)) (node (lf 9002857884217955877012) (lf 10402988040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15638241477) (lf 9002749776382260445198) (lf 15638241477) (lf 15638241477)) (lf 3211601)) (node (node (lf 9961593105864873598986) (lf 131956429127724) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16980123837) (lf 12349243515) (lf 16980123837) (lf 16980123837)) (node (lf 139104396091565) (lf 1044925280483147812) (lf 139104396091565) (lf 139104396091565)) (lf 112161125400616)) (node (node (lf 8191210140077751713934) (lf 1008911881861595190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 138001997414448) (lf 114912455614601) (lf 114912455614601)) (lf 136905775538391) (lf 1135007172595253302)) (node (node (lf 90673421238057828838834188) (lf 16644833480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1558312547588390986) (lf 15838961772) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 3195149) (lf 9371720695450234617886))) (node (node (node (lf 1105927) (lf 136353132675112) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 1130511268005314572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 882795696850763812) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 1155209) (lf 918844286823923758) (lf 1155209) (lf 1155209)) (node (lf 12953575599) (lf 1130494776001740822) (lf 12953575599) (lf 12953575599)) (node (lf 132507192090799) (lf 127554355527716) (lf 132507192090799) (lf 132507192090799)) (lf 783720904101576748)) (node (node (lf 99517413499013) (lf 136353804632118) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 138002669437008) (lf 1679437) (lf 1679437)) (lf 9372063017957162926262) (lf 15034024131)) (node (node (lf 61026184060943) (lf 16644751438) (lf 61026184060943) (lf 61026184060943)) (node (lf 16980386013) (lf 828744803935240200) (lf 16980386013) (lf 16980386013)) (lf 3408159) (lf 9371765731446508404766))) (node (node (node (lf 11208351879) (lf 783720898397323308) (lf 11208351879) (lf 11208351879)) (node (lf 516139) (lf 1130485979371716622) (lf 516139) (lf 516139)) (node (lf 197919140266024) (lf 114361558532176) (lf 197919140266024) (lf 197919140266024)) (lf 3539325)) (node (node (lf 1237015) (lf 136353804566574) (lf 1237015) (lf 1237015)) (node (lf 12953575609) (lf 1044925283906158628) (lf 12953575609) (lf 12953575609)) (node (lf 1085498367919587536) (lf 1507376) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1135014320024813612)) (node (node (lf 819750800901554310) (lf 1008918479602548800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898083468) (lf 1130534361507938372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056435) (lf 16644751523)) (node (node (lf 35737416605737) (lf 16644964576) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709958095056) (lf 12349145096) (lf 123709958095056) (lf 123709958095056)) (lf 3506479) (lf 1008918477320847390)))) (node (node (node (node (lf 1597573) (lf 783720896249823272) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 891797947497889800) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990819) (lf 1062950676525318156) (lf 1990819) (lf 1990819)) (lf 3178821)) (node (node (lf 13758472331) (lf 918828887218683948) (lf 13758472331) (lf 13758472331)) (node (lf 4362575925) (lf 1107970730014720014) (lf 4362575925) (lf 4362575925)) (node (lf 1941613) (lf 1062950677196406806) (lf 1941613) (lf 1941613)) (lf 1134996726899245086)) (node (node (lf 1269899) (lf 123159665082420) (lf 1269899) (lf 1269899)) (node (lf 1468229558381068294) (lf 1130534359494672422) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 139104933028021) (lf 117659825102900)) (node (node (lf 15772000427) (lf 1144050657679884352) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 1062977065811017832) (lf 16309215443) (lf 16309215443)) (lf 3162371) (lf 109961766305822))) (node (node (node (lf 4630618117) (lf 1135007169977434152) (lf 4630618117) (lf 4630618117)) (node (lf 11437260579116744491030) (lf 85222084411404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15906676901) (lf 9529851918) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 10671480967) (lf 1144046258291195948) (lf 10671480967) (lf 10671480967)) (node (lf 1564735) (lf 138001998053446) (lf 1564735) (lf 1564735)) (node (lf 139104127393965) (lf 1062950678135930916) (lf 139104127393965) (lf 139104127393965)) (lf 14362632232)) (node (node (lf 15033958558) (lf 9371810780636921724982) (lf 15033958558) (lf 15033958558)) (node (lf 128106595131529) (lf 129752774836272) (lf 128106595131529) (lf 128106595131529)) (lf 140204444672183) (lf 123158188548160)) (node (node (lf 130303739076749) (lf 123158993158220) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056413) (lf 1130538762373087342) (lf 2056413) (lf 2056413)) (lf 3244303) (lf 1116988375703076894))) (node (node (node (lf 4764803079) (lf 16107880488) (lf 4764803079) (lf 4764803079)) (node (lf 106115288719541) (lf 1044920335097200652) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638257831) (lf 1107975678219698212) (lf 15638257831) (lf 15638257831)) (lf 3285391)) (node (node (lf 3422740499) (lf 131954818531374) (lf 3422740499) (lf 3422740499)) (node (lf 12819292319) (lf 891797948437413910) (lf 12819292319) (lf 12819292319)) (node (lf 140203773485231) (lf 11140464678) (lf 140203773485231) (lf 140203773485231)) (lf 918828887084204067)) (node (node (lf 1026919682631049378) (lf 136354475720758) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928551661581) (lf 130854233006190) (lf 59928551661581) (lf 59928551661581)) (lf 136905775456441) (lf 123158994116684)) (node (node (lf 91277957943850287122169870) (lf 138553498501198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8523604047) (lf 747672308155727880) (lf 8523604047) (lf 8523604047)) (lf 3178789) (lf 963875883977277470))) (node (node (node (lf 13356032135) (lf 1008905284120641580) (lf 13356032135) (lf 13356032135)) (node (lf 1548467) (lf 85221681004558) (lf 1548467) (lf 1548467)) (node (lf 136904835915977) (lf 1507476) (lf 136904835915977) (lf 136904835915977)) (lf 3506559)) (node (node (lf 100615985488019) (lf 1144037462332391470) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 11007123492) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 15570108464) (lf 1990771) (lf 1990771)) (lf 109962840096803)) (node (node (lf 8486322024707295297670) (lf 131954280874048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197523471) (lf 16845930564) (lf 61028197523471) (lf 61028197523471)) (lf 1711436586065690684) (lf 16107962563)) (node (node (lf 1466419) (lf 139654621560958) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 101165003014156) (lf 876647) (lf 876647)) (lf 3309873) (lf 9371864810638310735902)))) (node (node (node (node (lf 1597575) (lf 123156845396008) (lf 1597575) (lf 1597575)) (node (lf 134702591025317) (lf 1130531058946473992) (lf 134702591025317) (lf 134702591025317)) (node (lf 7047258181) (lf 828744804337893390) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 112711552835717) (lf 9371864818334892130348) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 82473305202710) (lf 4094074925) (lf 4094074925)) (node (lf 132507057873101) (lf 7305658340891777351716) (lf 132507057873101) (lf 132507057873101)) (lf 107213926793256)) (node (node (lf 19059408908) (lf 136354475704372) (lf 19059408908) (lf 19059408908)) (node (lf 963880284776317062) (lf 1130538757541249062) (lf 963880284776317062) (lf 963880284776317062)) (lf 9298276040563618513076) (lf 136351522775092)) (node (node (lf 1417261) (lf 123158994157644) (lf 1417261) (lf 1417261)) (node (lf 958533) (lf 1099005862830047336) (lf 958533) (lf 958533)) (lf 3260675) (lf 1144001175226744862))) (node (node (node (lf 11074084997) (lf 112163608428584) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 1130493675819008012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 82473304588310) (lf 1892455) (lf 1892455)) (lf 3178857)) (node (node (lf 96217938911367) (lf 900819992709611566) (lf 96217938911367) (lf 96217938911367)) (node (lf 8523358271) (lf 138004279754856) (lf 8523358271) (lf 8523358271)) (node (lf 9298240007368015970476) (lf 9076680879959936892964) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 16107462696)) (node (node (lf 1351843) (lf 963882482657755190) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 138005084799024) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140204310421719) (lf 136352529645632)) (node (node (lf 1062952877763674252) (lf 136354475901004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2056415) (lf 16846323828) (lf 2056415) (lf 2056415)) (lf 3424537) (lf 1080962877219045406))) (node (node (node (lf 2617434119) (lf 138553498501160) (lf 2617434119) (lf 2617434119)) (node (lf 105565532897460) (lf 1071941932861472780) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577781959) (lf 12349243440) (lf 16577781959) (lf 16577781959)) (lf 3449251)) (node (node (lf 14161207443) (lf 1008918478394589230) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 1098963531296833558) (lf 17114325151) (lf 17114325151)) (node (lf 1144046262788374702) (lf 12349390886) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 107213927071788)) (node (node (lf 1368103) (lf 9372080996614564446262) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 891820488761327684) (lf 130306155323533) (lf 130306155323533)) (lf 136905708437688) (lf 1135019269370642508)) (node (node (lf 855780147877691534) (lf 1144052852273938510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 17114603743) (lf 101164196954120) (lf 17114603743) (lf 17114603743)) (lf 3162407) (lf 9298023791147809767454))) (node (node (node (lf 13490004103) (lf 9371765739143089799212) (lf 13490004103) (lf 13490004103)) (node (lf 1564851) (lf 882790748645785614) (lf 1564851) (lf 1564851)) (node (lf 136905372803273) (lf 16375775348) (lf 136905372803273) (lf 136905372803273)) (lf 878296495940796446)) (node (node (lf 118208171532423) (lf 1080963978207084596) (lf 118208171532423) (lf 118208171532423)) (node (lf 1663171) (lf 101166211096614) (lf 1663171) (lf 1663171)) (node (lf 16443662547) (lf 1062957276547874884) (lf 16443662547) (lf 16443662547)) (lf 918841538044854318)) (node (node (lf 26940786663433) (lf 131955758202944) (lf 26940786663433) (lf 26940786663433)) (node (lf 22549241934) (lf 1062958374113345606) (lf 22549241934) (lf 22549241934)) (lf 1139548161054572732) (lf 139653010710654)) (node (node (lf 12148170899) (lf 1130481580922486792) (lf 12148170899) (lf 12148170899)) (node (lf 1925349) (lf 6125057699778824273932) (lf 1925349) (lf 1925349)) (lf 3359031) (lf 1135024764445753374))))) (node (node (node (node (node (lf 90119) (lf 1144037461258649630) (lf 90119) (lf 90119)) (node (lf 8929043885775664726162) (lf 1130494775062216712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990887) (lf 8560027917512914272268) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 11476787339) (lf 918844286689706028) (lf 11476787339) (lf 11476787339)) (node (lf 1466523) (lf 1044920335231418382) (lf 1466523) (lf 1466523)) (node (lf 1117024664621465800) (lf 7305649325995941199894) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 109962102816798)) (node (node (lf 963870386419851410) (lf 9371810779537410097204) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1026932878649893058) (lf 1130512369261789222) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2007157) (lf 16376070260) (lf 2007157) (lf 2007157)) (lf 131953073610798)) (node (node (lf 57727112224777) (lf 136354475802688) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353741) (lf 13288824902) (lf 132506252353741) (lf 132506252353741)) (lf 115457101795695841518534718) (lf 138555109695612))) (node (node (node (lf 1597587) (lf 123156979630120) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759972) (lf 1098963530357309448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6778560549) (lf 7305649321597894688782) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 9961448981879698046982) (lf 1135001672419491884) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1024061) (lf 9933119536) (lf 1024061) (lf 1024061)) (node (lf 132507057823949) (lf 101166076002340) (lf 132507057823949) (lf 132507057823949)) (lf 98966985670696)) (node (node (lf 10551960982613777367054) (lf 900825490804703286) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147973) (lf 107762541953072) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 117659959320630)) (node (node (lf 59926403915789) (lf 15034138824) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108003719927611542) (lf 1071986464089030764) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913) (lf 1008900885134540830))) (node (node (node (lf 11074183301) (lf 139651399532584) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 101165472776204) (lf 135801968320663) (lf 135801968320663)) (node (lf 7449927751) (lf 747687708029403172) (lf 7449927751) (lf 7449927751)) (lf 3342697)) (node (node (lf 1171593) (lf 1008911881324724270) (lf 1171593) (lf 1171593)) (node (lf 8523341871) (lf 2056340) (lf 8523341871) (lf 8523341871)) (node (lf 69826438094895) (lf 108862657576996) (lf 69826438094895) (lf 69826438094895)) (lf 138551552344104)) (node (node (lf 29140078370853) (lf 136351656296502) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772262603) (lf 108864000450630) (lf 15772262603) (lf 15772262603)) (lf 135805189939383) (lf 13423370318)) (node (node (lf 34637904994343) (lf 9372081008709192351820) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663131) (lf 747678911131074568) (lf 1663131) (lf 1663131)) (lf 3490077) (lf 1008906382692761630))) (node (node (node (lf 11208302727) (lf 138555109113896) (lf 11208302727) (lf 11208302727)) (node (lf 516157) (lf 10403020812) (lf 516157) (lf 516157)) (node (lf 197919140266084) (lf 1212464) (lf 197919140266084) (lf 197919140266084)) (lf 3416479)) (node (node (lf 98966046916740) (lf 136351119425582) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441187619047702576) (lf 882795697320525860) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132507192074449) (lf 114361557975088) (lf 132507192074449) (lf 132507192074449)) (lf 131954482970668)) (node (node (lf 88859811120685952352403462) (lf 136352865189952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 1062957274601717828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1040507) (lf 16644595790)) (node (node (lf 26941189365801) (lf 16644964566) (lf 26941189365801) (lf 26941189365801)) (node (lf 1144037465621446814) (lf 936849886690279432) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3457325) (lf 136352864911390)))) (node (node (node (node (lf 1138821) (lf 1135043456143425566) (lf 1138821) (lf 1138821)) (node (lf 1387172460931489828) (lf 138001058430984) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1925315) (lf 9395634188) (lf 1925315) (lf 1925315)) (lf 3473729)) (node (node (lf 5167751181) (lf 131954818514988) (lf 5167751181) (lf 5167751181)) (node (lf 2056347) (lf 1071941932995690510) (lf 2056347) (lf 2056347)) (node (lf 15906726059) (lf 882806692101259286) (lf 15906726059) (lf 15906726059)) (lf 131952335372318)) (node (node (lf 18790662152) (lf 123157382545460) (lf 18790662152) (lf 18790662152)) (node (lf 1630279) (lf 1062940781927301158) (lf 1630279) (lf 1630279)) (lf 136905641320629) (lf 864790095440904244)) (node (node (lf 3154485291) (lf 1135039060378615872) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 1071971070926241872) (lf 15101206729) (lf 15101206729)) (lf 1148555360443547838) (lf 774706000279437342))) (node (node (node (lf 2483101701) (lf 117659958427688) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424645268) (lf 16845438984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15638241445) (lf 9076536752677232869390) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 9961593105864873598982) (lf 136354475638828) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12685058221) (lf 16845832340) (lf 12685058221) (lf 12685058221)) (node (lf 132507057627309) (lf 11006246948) (lf 132507057627309) (lf 132507057627309)) (lf 112163272884264)) (node (node (lf 1581215) (lf 1080969475899523126) (lf 1581215) (lf 1581215)) (node (lf 128106595147913) (lf 114359611818032) (lf 128106595147913) (lf 128106595147913)) (lf 136905775538359) (lf 1144014371850010678)) (node (node (lf 95119232770189) (lf 138553499123836) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827037) (lf 16846258284) (lf 1827037) (lf 1827037)) (lf 3244301) (lf 7084333437505344225310))) (node (node (node (lf 1006706695) (lf 15033024552) (lf 1006706695) (lf 1006706695)) (node (lf 9076626847213796245654) (lf 891797947766325260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16040927463) (lf 891802896105521188) (lf 16040927463) (lf 16040927463)) (lf 3309933)) (node (node (lf 1712269) (lf 109962840358958) (lf 1712269) (lf 1712269)) (node (lf 12953575583) (lf 85222217875478) (lf 12953575583) (lf 12953575583)) (node (lf 140203907735783) (lf 134151425392676) (lf 140203907735783) (lf 140203907735783)) (lf 878297596391964716)) (node (node (lf 125906229502117) (lf 1135024766056366134) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162629) (lf 127555698122856) (lf 59928820162629) (lf 59928820162629)) (lf 9372058511608756486326) (lf 138551888470140)) (node (node (lf 61026049810471) (lf 139652339056718) (lf 61026049810471) (lf 61026049810471)) (node (lf 16980353229) (lf 738665108900970504) (lf 16980353229) (lf 16980353229)) (lf 3440927) (lf 900825489194090526))) (node (node (node (lf 13355835527) (lf 1008901985585709100) (lf 13355835527) (lf 13355835527)) (node (lf 417835) (lf 738675560569667598) (lf 417835) (lf 417835)) (node (lf 197919140249640) (lf 127555698065512) (lf 197919140249640) (lf 197919140249640)) (lf 3359103)) (node (node (lf 2080563219) (lf 131956429144110) (lf 2080563219) (lf 2080563219)) (node (lf 12953559225) (lf 1062939682415673380) (lf 12953559225) (lf 12953559225)) (node (lf 132507124990160) (lf 13153894448) (lf 132507124990160) (lf 132507124990160)) (lf 1144008874291871788)) (node (node (lf 1035927981531652258) (lf 1080976073640476736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028331806791) (lf 1130537660042870852) (lf 61028331806791) (lf 61028331806791)) (lf 2056427) (lf 139652339359870)) (node (node (lf 1369121227842879528) (lf 138554573062268) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 843877) (lf 6051171644292049518604) (lf 843877) (lf 843877)) (lf 3178801) (lf 1080976071358775326)))) (node (node (node (node (lf 1138823) (lf 109962705862696) (lf 1138823) (lf 1138823)) (node (lf 103916265447589) (lf 1130512367248523272) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929278100447367282850) (lf 738671712278970382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 11610988677) (lf 963882481986666540) (lf 11610988677) (lf 11610988677)) (node (lf 4362575917) (lf 1130538755930636302) (lf 4362575917) (lf 4362575917)) (node (lf 68726792233005) (lf 747687701318516772) (lf 68726792233005) (lf 68726792233005)) (lf 1144003926154002462)) (node (node (lf 2326540) (lf 131955758104628) (lf 2326540) (lf 2326540)) (node (lf 127008023060679) (lf 1098969578946330662) (lf 127008023060679) (lf 127008023060679)) (lf 136905641205941) (lf 117660831875124)) (node (node (lf 11745452171) (lf 9372081002112122585152) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (lf 3187075) (lf 123155905839134))) (node (node (node (lf 4630814725) (lf 1144014369366392872) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 137998642544652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443547845) (lf 130851414065166) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 11745222791) (lf 900818893197967406) (lf 11745222791) (lf 11745222791)) (node (lf 4362592311) (lf 114359612375120) (lf 4362592311) (lf 4362592311)) (node (lf 9298240007368016167116) (lf 12349374500) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 15033720872)) (node (node (lf 303139) (lf 117661167435830) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 138004547862576) (lf 128107132035209) (lf 128107132035209)) (lf 136905775440087) (lf 123158390112320)) (node (node (lf 846771849111306380) (lf 131955086180428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810587) (lf 15973179502) (lf 1810587) (lf 1810587)) (lf 3260687) (lf 9297942726354516951070))) (node (node (node (lf 1543626759) (lf 16644751400) (lf 1543626759) (lf 1543626759)) (node (lf 136901614297269) (lf 1130531059214909452) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577847527) (lf 91269397610534) (lf 16577847527) (lf 16577847527)) (lf 3482023)) (node (node (lf 10134659219) (lf 1135017068938100782) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 936833944711200790) (lf 17114325175) (lf 17114325175)) (node (lf 140203773452463) (lf 882806693175001126) (lf 140203773452463) (lf 140203773452463)) (lf 918828892922937388)) (node (node (lf 1026915284114751620) (lf 1135030263614505014) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 138004682702958) (lf 130305886871749) (lf 130305886871749)) (lf 136905641238713) (lf 131955087138892)) (node (node (lf 131403384971431) (lf 139653010145358) (lf 131403384971431) (lf 131403384971431)) (node (lf 6375989279) (lf 828753600028393480) (lf 6375989279) (lf 6375989279)) (lf 3195173) (lf 1008911880250982430))) (node (node (node (lf 7305658333200028598407) (lf 7084369473998944649260) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548459) (lf 137998239137806) (lf 1548459) (lf 1548459)) (node (lf 136905372803301) (lf 1062957274131955780) (lf 136905372803301) (lf 136905372803301)) (lf 3539327)) (node (node (lf 118208171532435) (lf 1135039059170656302) (lf 118208171532435) (lf 118208171532435)) (node (lf 581699) (lf 16845668388) (lf 581699) (lf 581699)) (node (lf 7986913395) (lf 16375513136) (lf 7986913395) (lf 7986913395)) (lf 109962841055278)) (node (node (lf 26940786663461) (lf 136352327385152) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 936857584546742342) (lf 1712209) (lf 1712209)) (lf 14020088513050675347516) (lf 16644833475)) (node (node (lf 3691421747) (lf 1144052858850623612) (lf 3691421747) (lf 3691421747)) (node (lf 843843) (lf 882786900220870668) (lf 843843) (lf 843843)) (lf 3326257) (lf 1134993975838097438)))) (node (node (node (node (lf 1204363) (lf 131952938418216) (lf 1204363) (lf 1204363)) (node (lf 134702591025301) (lf 1062934733338279944) (lf 134702591025301) (lf 134702591025301)) (node (lf 7047258149) (lf 6125057700878335901710) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 918828891447050372) (lf 117659287535660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499765) (lf 90170356564004) (lf 499765) (lf 499765)) (node (lf 132507057873069) (lf 8560036937906308562980) (lf 132507057873069) (lf 132507057873069)) (lf 95660598951971)) (node (node (lf 1302559) (lf 1135030263480287284) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 11141341222) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135043461982863540) (lf 1144013272338382900)) (node (node (lf 26941055131685) (lf 131955087179852) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (lf 3514795) (lf 6420241643651337650206))) (node (node (node (lf 13221568645) (lf 13422411816) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 747682759690207244) (lf 105015777091751) (lf 105015777091751)) (node (lf 7449944167) (lf 101165137297430) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 783713206178758790) (lf 1008906383766503470) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309039) (lf 129752305197164) (lf 4228309039) (lf 4228309039)) (node (lf 9298226494919463764140) (lf 8560181053094384680996) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 16107724840)) (node (node (lf 1368227) (lf 1008918478931460150) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 1269808) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204310421687) (lf 1135012670153392192)) (node (node (lf 8707709974640019669132) (lf 1144037464345657420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826971) (lf 16510050422) (lf 1826971) (lf 1826971)) (lf 3375389) (lf 9297969747952281223198))) (node (node (node (lf 4764917767) (lf 139653010145320) (lf 4764917767) (lf 4764917767)) (node (lf 1116998273120780468) (lf 1130534357749841932) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577781927) (lf 107762072191024) (lf 16577781927) (lf 16577781927)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1080976072432517166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 10403102742) (lf 1581121) (lf 1581121)) (node (lf 1144046262788341934) (lf 127554489745446) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 117659288231980)) (node (node (lf 30239724216359) (lf 109964048318528) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629957) (lf 1130512371275055172) (lf 130306960629957) (lf 130306960629957)) (lf 1121531563521933496) (lf 1144026466477916236)) (node (node (lf 1071961176664260774) (lf 16107962582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101321375) (lf 1044909887320358920) (lf 15101321375) (lf 15101321375)) (lf 3227943) (lf 9371810767442782191646))) (node (node (node (lf 13490004101) (lf 963875884916801580) (lf 13490004101) (lf 13490004101)) (node (lf 1564843) (lf 1130511268139532302) (lf 1564843) (lf 1564843)) (node (lf 9150666052579048063176) (lf 6125057705276382412822) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 810737553727979550)) (node (node (lf 118209782210711) (lf 963875885453672500) (lf 118209782210711) (lf 118209782210711)) (node (lf 1728707) (lf 138001058676774) (lf 1728707) (lf 1728707)) (node (lf 16577880275) (lf 13154844740) (lf 16577880275) (lf 16577880275)) (lf 107214061289518)) (node (node (lf 57727649128487) (lf 136353804714048) (lf 57727649128487) (lf 57727649128487)) (node (lf 22549241932) (lf 1130533262130511942) (lf 22549241932) (lf 22549241932)) (lf 1139548160517701820) (lf 138554572562556)) (node (node (lf 16308936883) (lf 85222084378632) (lf 16308936883) (lf 16308936883)) (node (lf 1990885) (lf 738667307924226060) (lf 1990885) (lf 1990885)) (lf 3424567) (lf 1144031963700510750))))) (node (node (node (node (node (lf 548871) (lf 136355549265950) (lf 548871) (lf 548871)) (node (lf 1482805) (lf 85221278351368) (lf 1482805) (lf 1482805)) (node (lf 1892547) (lf 9002749775282748817420) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 109962706141228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056371) (lf 1130531059349127182) (lf 2056371) (lf 2056371)) (node (lf 1117024664621449416) (lf 8560027923010472411158) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 109964250300446)) (node (node (lf 963870385950048390) (lf 123158725558324) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412634141899923931268) (lf 936839992360697894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389566579) (lf 114362363281476) (lf 8389566579) (lf 8389566579)) (lf 136352529498158)) (node (node (lf 57727649128457) (lf 1135030264285593664) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206733) (lf 16845946950) (lf 15101206733) (lf 15101206733)) (lf 140204310388927) (lf 139654621061246))) (node (node (node (lf 7158066364012550996100) (lf 131953072652328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759956) (lf 1130537656016338952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15906709733) (lf 8560027918612425900046) (lf 15906709733) (lf 15906709733)) (lf 3342663)) (node (node (lf 9961593097067773902854) (lf 123159665016876) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953559221) (lf 16845537328) (lf 12953559221) (lf 12953559221)) (node (lf 132507057823917) (lf 882795691481890852) (lf 132507057823917) (lf 132507057823917)) (lf 100066497314856)) (node (node (lf 10671546511) (lf 7527136373262611120182) (lf 10671546511) (lf 10671546511)) (node (lf 110514274869385) (lf 138001863180336) (lf 110514274869385) (lf 110514274869385)) (lf 1684411689229664310) (lf 123158390030390)) (node (node (lf 90671650296583557193433100) (lf 16107880648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1108007568553853078) (lf 1130534364192292972) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293449) (lf 1116987276191432734))) (node (node (node (lf 13221666949) (lf 123158993141800) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 138001058463756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449927719) (lf 90169885982756) (lf 7449927719) (lf 7449927719)) (lf 3178861)) (node (node (lf 14026924169) (lf 1116998272381616174) (lf 14026924169) (lf 14026924169)) (node (lf 8523341855) (lf 738675561106538518) (lf 8523341855) (lf 8523341855)) (node (lf 13503516619794991923246) (lf 114360215797796) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 139648916504616)) (node (node (lf 88255274378863047984037892) (lf 1144014369366589494) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 138001998348358) (lf 13758980235) (lf 13758980235)) (lf 9372063017957968232630) (lf 14362935459)) (node (node (lf 26941189316623) (lf 15034138702) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956932425629850) (lf 81372987654152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845) (lf 1080963976730689566))) (node (node (node (lf 13355786375) (lf 900815594528817196) (lf 13355786375) (lf 13355786375)) (node (lf 499763) (lf 16845471756) (lf 499763) (lf 499763)) (node (lf 1621353597059760168) (lf 107764488765508) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3441021)) (node (node (lf 98966046916740) (lf 1135002771931119662) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028272) (lf 891802896575283236) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507057856721) (lf 127555697705008) (lf 132507057856721) (lf 132507057856721)) (lf 136350985904172)) (node (node (lf 100617059360903) (lf 1135017070146060352) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898132620) (lf 1130533261996294212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072827) (lf 16107880611)) (node (node (lf 35737416622125) (lf 139654621479038) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101321425) (lf 1044936277747367944) (lf 15101321425) (lf 15101321425)) (lf 3359023) (lf 1144024267119116318)))) (node (node (node (node (lf 1204357) (lf 1144050655398182942) (lf 1204357) (lf 1204357)) (node (lf 101716973740197) (lf 882790748243132424) (lf 101716973740197) (lf 101716973740197)) (node (lf 1925283) (lf 882806691430170636) (lf 1925283) (lf 1925283)) (lf 3522881)) (node (node (lf 9887797121270128132100) (lf 136352865026092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9224227824150015983770) (lf 1130534357884059662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040943787) (lf 891813891356016662) (lf 16040943787) (lf 16040943787)) (lf 136350381883422)) (node (node (lf 1302683) (lf 131953475567668) (lf 1302683) (lf 1302683)) (node (lf 1468216364241534982) (lf 1130533259983028262) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 139104664576181) (lf 109963243708468)) (node (node (lf 11745468587) (lf 1144046259633373248) (lf 11745468587) (lf 11745468587)) (node (lf 16174948553) (lf 13959913552) (lf 16174948553) (lf 16174948553)) (lf 1148555359906676926) (lf 783713199668396062))) (node (node (node (lf 4630585349) (lf 123157516566568) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 698136016963354636) (lf 1499191) (lf 1499191)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413)) (lf 3342673)) (node (node (lf 10671480971) (lf 1135030262943416364) (lf 10671480971) (lf 10671480971)) (node (lf 16980091061) (lf 107762542608452) (lf 16980091061) (lf 16980091061)) (node (lf 139104127590605) (lf 891813892295540772) (lf 139104127590605) (lf 139104127590605)) (lf 10939383848)) (node (node (lf 1843359) (lf 1116998272918487094) (lf 1843359) (lf 1843359)) (node (lf 128107132035269) (lf 127553751547952) (lf 128107132035269) (lf 128107132035269)) (lf 140204444672231) (lf 109964250579008)) (node (node (lf 130303739125925) (lf 139653010751614) (lf 130303739125925) (lf 130303739125925)) (node (lf 1810643) (lf 1130537662861443182) (lf 1810643) (lf 1810643)) (lf 3162383) (lf 1008901984646184990))) (node (node (node (lf 1543577607) (lf 16106766376) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651826838) (lf 1130512367516958732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577798375) (lf 1044925283436396580) (lf 16577798375) (lf 16577798375)) (lf 3342701)) (node (node (lf 1712265) (lf 117661167370286) (lf 1712265) (lf 1712265)) (node (lf 17114341567) (lf 101165472858134) (lf 17114341567) (lf 17114341567)) (node (lf 132507192058031) (lf 101166210220070) (lf 132507192058031) (lf 132507192058031)) (lf 819749701120606252)) (node (node (lf 125905692565637) (lf 1144031965311123510) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 138004280049768) (lf 44535388872717) (lf 44535388872717)) (lf 136905775554793) (lf 112161125417036)) (node (node (lf 61026049777679) (lf 16107962446) (lf 61026049777679) (lf 61026049777679)) (node (lf 138553499295948) (lf 828752500516749320) (lf 138553499295948) (lf 138553499295948)) (lf 3473695) (lf 7527136360068471586846))) (node (node (node (lf 11208417415) (lf 1080959579623637036) (lf 11208417415) (lf 11208417415)) (node (lf 11585104751533025017898) (lf 747682759824424974) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 136905372803303) (lf 129754721321068) (lf 136905372803303) (lf 136905372803303)) (lf 3383707)) (node (node (lf 3691241495) (lf 136354475655214) (lf 3691241495) (lf 3691241495)) (node (lf 106115624304824) (lf 1071946881670430756) (lf 106115624304824) (lf 106115624304824)) (node (lf 132507124957392) (lf 13288128560) (lf 132507124957392) (lf 132507124957392)) (lf 1144021519279570988)) (node (node (lf 1035923583015338118) (lf 1117004870659440704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523106831) (lf 1130538759554515012) (lf 44535523106831) (lf 44535523106831)) (lf 2072701) (lf 139652339622014)) (node (node (lf 1369129474381430828) (lf 139654084690046) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 876645) (lf 738671712144752652) (lf 876645) (lf 876645)) (lf 3211569) (lf 1117004868377739294)))) (node (node (node (node (lf 1204359) (lf 918828887084204072) (lf 1204359) (lf 1204359)) (node (lf 103916265447573) (lf 936833943771676680) (lf 103916265447573) (lf 103916265447573)) (node (lf 7315726437) (lf 101165003030542) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 13758472325) (lf 1008918478260371500) (lf 13758472325) (lf 13758472325)) (node (lf 532541) (lf 16845488142) (lf 532541) (lf 532541)) (node (lf 13429720636300764741676) (lf 828753601907441700) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1144021518340046878)) (node (node (lf 2326588) (lf 1144031965176905780) (lf 2326588) (lf 2326588)) (node (lf 118210990497927) (lf 1130537658029604902) (lf 118210990497927) (lf 118210990497927)) (lf 139104664461493) (lf 123157383241780)) (node (node (lf 15772016811) (lf 112163608445004) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 1071984265065775208) (lf 16309182611) (lf 16309182611)) (lf 3195139) (lf 131951998861342))) (node (node (node (lf 9463472261) (lf 117660629598248) (lf 9463472261) (lf 9463472261)) (node (lf 11437512780695877238806) (lf 698140415009931276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16443547813) (lf 738672812193251350) (lf 16443547813) (lf 16443547813)) (lf 3162467)) (node (node (lf 11745353871) (lf 1008905284254859310) (lf 11745353871) (lf 11745353871)) (node (lf 4362592303) (lf 138002669142096) (lf 4362592303) (lf 4362592303)) (node (lf 9298240007368016167084) (lf 8560172045895129923620) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 15033983016)) (node (node (lf 319523) (lf 123158725574710) (lf 319523) (lf 319523)) (node (lf 1044949476249747652) (lf 130852286480432) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 136905775440055) (lf 131954281570368)) (node (node (lf 1062952877763674276) (lf 131955758301260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827027) (lf 16846274670) (lf 1827027) (lf 1827027)) (lf 3326223) (lf 900818892124225566))) (node (node (node (lf 2617368583) (lf 16107962408) (lf 2617368583) (lf 2617368583)) (node (lf 136902151184567) (lf 1062934733606715404) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911047) (lf 101166211039270) (lf 16040911047) (lf 16040911047)) (lf 3252619)) (node (node (lf 14161191059) (lf 1144024268192858158) (lf 14161191059) (lf 14161191059)) (node (lf 12819226783) (lf 1044920335768289302) (lf 12819226783) (lf 12819226783)) (node (lf 1144046262788374758) (lf 936849888703545382) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 918841537910636588)) (node (node (lf 1026919682161262724) (lf 1144037462869262390) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323589) (lf 138005085356148) (lf 130306155323589) (lf 130306155323589)) (lf 136905708437736) (lf 136353133649996)) (node (node (lf 131404458746023) (lf 138555109113934) (lf 131404458746023) (lf 131404458746023)) (node (lf 8523603999) (lf 8560036922513145774088) (lf 8523603999) (lf 8523603999)) (lf 3227941) (lf 1080969474288910366))) (node (node (node (lf 1122313) (lf 1008906383632285740) (lf 1122313) (lf 1122313)) (node (lf 1548443) (lf 101165472792590) (lf 1548443) (lf 1548443)) (node (lf 132506789388489) (lf 13154549828) (lf 132506789388489) (lf 132506789388489)) (lf 89620801191966)) (node (node (lf 118209782145171) (lf 1135043457217167406) (lf 118209782145171) (lf 118209782145171)) (node (lf 1614019) (lf 91269867372582) (lf 1614019) (lf 1614019)) (node (lf 7986896947) (lf 936856486981271620) (lf 7986896947) (lf 7986896947)) (lf 109962840268846)) (node (node (lf 22542605918217) (lf 1135012667535769664) (lf 22542605918217) (lf 22542605918217)) (node (lf 184723389923404) (lf 1044943975603830854) (lf 184723389923404) (lf 184723389923404)) (lf 1139548161054703836) (lf 138553498820732)) (node (node (lf 92487031301390908245950482) (lf 698134917183275016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 106994141370981130044981282) (lf 6051207673089068548108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277107) (lf 123159664902174)))) (node (node (node (node (lf 1335435) (lf 109962840096808) (lf 1335435) (lf 1335435)) (node (lf 103915996881045) (lf 1130533257969762312) (lf 103915996881045) (lf 103915996881045)) (node (lf 7315693637) (lf 738668407435853838) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 1171471) (lf 123156845674540) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 91269868191782) (lf 8389107765) (lf 8389107765)) (node (lf 139104127639757) (lf 8707610890496253411364) (lf 139104127639757) (lf 139104127639757)) (lf 95668450738216)) (node (node (lf 1288063580368977934) (lf 1144037462735044660) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8486466154191170060422) (lf 16845684774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1117027414004498612) (lf 864791194952532022)) (node (node (lf 26941055082509) (lf 14362935374) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951430) (lf 1108013062084804712) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3547567) (lf 7084324430306089467934))) (node (node (node (lf 10000375941) (lf 14362935336) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091735) (lf 1130494775330652172) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986815079) (lf 882788000269369366) (lf 7986815079) (lf 7986815079)) (lf 3228009)) (node (node (lf 9597722761) (lf 1116992774823395374) (lf 9597722761) (lf 9597722761)) (node (lf 4228309023) (lf 138004548190316) (lf 4228309023) (lf 4228309023)) (node (lf 9298240007367613317292) (lf 8707755005684329529380) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 16644333608)) (node (node (lf 1400995) (lf 9298077847537477845046) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747592) (lf 2056240) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140204310323415) (lf 1144019869408149568)) (node (node (lf 1062952877763625100) (lf 136355549642828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2056403) (lf 16846340214) (lf 2056403) (lf 2056403)) (lf 3391773) (lf 9371756724247253647390))) (node (node (node (lf 4765048839) (lf 16644964392) (lf 4765048839) (lf 4765048839)) (node (lf 136351858475188) (lf 1098963530625744908) (lf 136351858475188) (lf 136351858475188)) (node (lf 15503777959) (lf 108861583835184) (lf 15503777959) (lf 15503777959)) (lf 3219847)) (node (node (lf 98966046916740) (lf 117659421753390) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441187619047702576) (lf 747687708499165220) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1144045712696983726) (lf 134151559610406) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117660831809580)) (node (node (lf 88858040197222780681601030) (lf 117661167517760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 936856485035114564) (lf 130305886822541) (lf 130305886822541)) (lf 136905708339384) (lf 1144026468625399884)) (node (node (lf 1071952929991475342) (lf 16644833494) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 17114587351) (lf 9127198728) (lf 17114587351) (lf 17114587351)) (lf 3309863) (lf 117661167239198))) (node (node (node (lf 109960357789828) (lf 1008911881190506540) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564827) (lf 891797947900542990) (lf 1564827) (lf 1564827)) (node (lf 1117024664621465828) (lf 738672805482364950) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 878300893987373086)) (node (node (lf 118209782145159) (lf 1008911881727377460) (lf 118209782145159) (lf 118209782145159)) (node (lf 1613893) (lf 882796796832153638) (lf 1613893) (lf 1613893)) (node (lf 16577880243) (lf 1044949475108126800) (lf 16577880243) (lf 16577880243)) (lf 117659422449710)) (node (node (lf 57727112241161) (lf 1135024766727454784) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085556937) (lf 1071965573368102982) (lf 123709085556937) (lf 123709085556937)) (lf 9335178535360133824700) (lf 138554572824700)) (node (node (lf 12282388627) (lf 137998642511880) (lf 12282388627) (lf 12282388627)) (node (lf 1876163) (lf 828752500785184780) (lf 1876163) (lf 1876163)) (lf 3473719) (lf 131956429013022))))))
set_option maxRecDepth 524288 in
private def p22850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7a102c1410409054609d81508257043c095457f8ace15fa722c2a50ae10c1e17b8306860b0bdc1824d4d80de35326f7c06f1bdd360e16a8d829b0b15a46c24d4180e635026aec2f71ab9390e02c805f18393906141827d049106fe013840702dd06e60dc8275037d38fe1938d569c7b02040544da782fa369a71dc4571aad345e24584b48c6b378c18845c585a2345a0ebc5c504de18d4302417180ca04f46d7845903aa075c0b84da580ca37e22f0c6070bc105c60b8823b84760a3a6b6c17d026e35b40e48da49b4f04dc0e48da69c730f7c6b94e379b4611a26a6c13d048a35326edcddb08cd0fc629383f108c9085e09e824308ba05b2074c21701d137e609e8df89bfb15446fe4e359a3e0b7a189c2f5062505ce037813d048a05ca699c13d1a65376609b8dd89a6709046994e33888637b2718c06d1a8938be20d843d08cd37f627c84351bf937e622e8df88b4f18cc2d380789c5b01cc6a146458b5219142334e2b8b4e07b431985f29c1f383c24046498cbe19222d7c65d0b5d38a60d1841f06a6382a2edc5db03d9389e05e81c103d9389601c807e8c0319bc300826e9c470ab41154ded826e05ec6f64e2180f2112c70fc2f50b52181c31383129c3b0dcc7088e189c37109c24584e10971386622283730621385e09e8d329c2b0aa40da430985ee0c22709c3111c2302a42d986209c1f0fec26c4e0d889e11fa6d0c47f082a065c26581e08bb736842ed4dff866637fa705c489092d382610e80e29bc3101c20480269baf0bd41188dd702c637843124e0785f2109c021832506be0c1a702c5290829380e0298de88c7313846fb43f78cbe18e41fb4e01827a05c26ffc42b090537f610e851e9bf7122c25c4df9848605c26fbc48b09b137d6270844d09b137ce27084d89be316fc2e54dab832e0a3a30acdab0c29058e09b844b02c537be2298d6e9bdb071c0b04deb838202f26f4c2f51bad379e27a85269bcb002c00b80e09bc734d430f4de18c66177a6eec6251bba11926efc3b906c1377631986429bb7364c31d4dd9839205826ccc40b0a310e9e17c83271b310e961d283b7074d353e0398d4e8c6f0bdc31b431d84620c726ebc4490625375631985a6849f018c03f424d849a09ec1274dd388521554241431d826e0c722d9c6570b653746007800b0201373e0058102863b110c02d816286330be418c422d80da0c72114c22d04e608a26e6c66d024134ce0398d3282130ecc1d682d50b19041608480170209148e2998d688a3b04ec0208150897f148c1fe851c897712fc1fd84ba8bcb19542f24dcb888211a26e4c43902b1371e06a81028c8b181c3224147826a00c40d281469b8b0354072454b891612f22a3c547080a152a0b9c45d02e5370e1658d469b830bdc1e4830a8bfb196c2fe4dbf827e06440134d9d80a636726dec019082936ee225831185ea0c426dcc2f500be0c4a6dbc1f9051d36d613b8289036936ce09e8459082936c626e85a09b5f1164032816e9b5b01e42eac5d51b57197c2d14da98c7e17c632b85f09b4f119c6d2c1611b47137431d4da18cba17b26cfcd930c51367617a83110c3b01e430e865d0b41366e0c781da9b3300f418444fd882a15ac27e83c69b2f0adc170430185e60c026cac031006a2fd26c9c65d0c3936461da83c506c5363e09a81469b1b076c26c4d8b85e6106c1804d89883611a26c3c0d501c136161f182db0b1d360e2b483df0a8616326c0c58b0486078a6bfc2bf01de04826bec2c30146048a6bdc47b070213c26bcc2a3092a15ca6bbc569059e163a2bec3cd0af935d62b3857b0afa13e4217841481c7038c00780e88b3304ec01d84370436055a2cbc0090b32165a190c071064116ee2b485290b1a0edc281439d8cb616ea190c2f9073a116c1904d7385b216426b8c42d090135be09e824102e135b621e846a9ad710740a34d6985aa162a6b3c201051d35960fc82488b2315a42c84d6385ee04ec02480269ac30c946984d5f88620d7418546518cba1942547ca8f151a0f1a6aec43900920c1a30cc6330c31356e32f85d49ab30ca4698c4511aad021e08980868b9334c42e4431b85f20c6a6abc2f90639353e17c8d4e9aab0f5444f4d53898207826a8c56902e6116422e85909a9f117c18e4d4d88ba05c26a5c13d02e5352606a81009a8f063c0f04d4585f20c826a1c2f908be0c826a0c13d08be05ca69fc3c906fe0d8a69ec18f095606ea69dc6170b5b195c2d6464b8cae192a69cc4f90a3134de2b3857c9a6b197c30a4d3388be05c2003c0070002107c24b83010c96195c30b4d318cde1982697c6190c661762696c5f90cb617022c5c5690b1534ae30a865f0c79199e2fc865b0ccd121e0c781dc890b12141fc84869a53101420584d69a4f0fe41fd84d69a4b0b9c3344d23827e05041474d21831e06ea2b8c5630ae1344e68982e29a3f182c2dfc6650b7d347617d82fd078d346e1078d149a330be422b80710639345e0fc8d15831e0ab41474d138cc6182a45dc2b7056a22ea11ac1f5046918de21a83088c1f174c26ec65d0bb5136e26d840309b9167e2cf860e8b2b165431b83f68bd319542f445e78cde179a331c6650cc534463048d0f8cde1722686c1230cdb19cc2e8c6350ba11676337866c85d30ab40db42e78b3a1712132c2e904ca0b9a685c34506c134262488289078d) (ReplayFast.packedGroup 6 0xbba301c033069e131e1bb862b0c5234d46c98c1e81d303a402c8cc706de058c03284c71956032c60280810a4e332422c816f038216d65fb80a88a4f016470c81cb1c21131e0748cc7064f0dbc02c837a863711740b740e982c6019402d8cc70ca201f41938ae715d232f419b831b098e05c40748c4c87e3119429386030c810c6e0b180cb180602046548cc707e233040e5831b06ee0d2c1a88935197d0fc66d28cc3087e019422c8daf1c0207041178241190a015405485b50b5e180c31d83f08ca30c9c65745e19906300402a8e3c815b065c20a40ab815a001405544c79a86392a187c059061d0fbe6ee8310864f058c0328d42863710f431485f70ca218fc26383ef08c9058e6178ca302c601646638e490c4e17842258327038e05941b786210b6602b4077816300b2331c72486270bc2112c19381c706de18842d980a901020c6c4d3432782c6331c02d832718fe19741998ca70196392430f813700b20dbc17a8ded17fa02040198bfb81da165a32ec163198e392431385e10c4216cc225805906de0c3465681c7015a059418d80ef18f90c9e1b78063019637b408e8dc7188d0c6e32e80ac82c7016c663816319360cb40338327063632740658c991b4e2fec1bb83799c9a188a18fc41f010200cc0d1808f1a760c020b1ccc700b6331419683270196019c612831f038e015c0b18cb7180a02041a78378984b32ac6538bfd088632ac611c6231a6a18f420d84648cbb047432e8164983b113421384e108fd0c7e0be831e98330d346c54c15879615da5f6c4171bb926a620b8464926b10c4185466f88ae351231ac057185111b66cf8d6c863f35b426e846c86370dc46a284571941058e1b88d4508ae332202dccc702c6016c032831f06363064612807f007a00dc01c8c2317da19bc31a8c268cdf01746f1431b80b6019418d807f007a00e431ac453189631246e9839b18a10c6e02d8065063e058c663831b00aa01fc01c8c4d06de0dec6274623806635aa18dc065063e01fc01e80370c69016e0b18cc70636305449a8c19183a309464f866f089a30846e98c2b0896016c18986230c0626a42a98c2d0462379a6ebc2ef04e6091a64fc935063630546128cc701962fb4719834b069e321c6114bf78b6618841874935926a331c1b7899e934f032c5fb493586363054662462f8fbe03bc49a431b985e058c663831b019618bc1b78dd7107d18be63e8055107a375c3178c9d17f632542208081062218842d985f701520ddc0f2834b1b4e0d444d38889007a327c25383068c5f01543178e491bda189c07785e102ca071c6564c7d990a0dbc63e4d09838e05821bcc3790151321e01e842b060d18be221844b197916de227855309050de61bc85b70c5d31f663e8057190a321c63f817d1a1132c66588c9702fa3292727c3ed0601378e01984411ad6378c189463597ee321c6428c8308820dbc02c80330c6a35aa726c5f70c2d11b631d846b88da0fb42354e4b86e20dbc660431b80ce0c6a60ac0670cb5184e1f1812a849f2b9c57483c682c7331c031824f001e00a401e80370072058c081811d0c26029c60a4e33983a36ec2d8ce4b0c41029e1b780591bda029c6a6845302de070405685b10b6634d4310831107da112465d8c091b470d3c18040a780b20dbc5fd8c991b4e020405385b10b6634d43108c1f86020fb41884613849e018c0b1865b007231320b1c24f001e018c6638da3020e08bc7198163048230841b78cae82c700e401b803d0052331c7268c27184a2fb46118c1d1ad6184c26e816302fa307a726c36f189938ce663824f007a00dc0148e33184e2fb4611834f1ad6185c725c5f706ed38ce031824f001e041c081811d1b46331c01b8039107a38cc1208c489c67375c6228ded80b2392431085b3014e02b404081c717f9375e65e8c9b02fa32a26d3cbfb069e32626d1c063063534ae6958d889b3f368c6c44d819a1e04826bcc441062135b602b81c7088605821bdc4410622367c1bd4d6b869e362a6a8c56109f2157a684c44b038e19963328dba9853392422581c70cc919be1b7836d1851199631385e102c1197e22c816e8cbb08bc082431f88be0c7a32dc451063d196616a8d808caf110c6d34655888635b2329c13d1aa118ce2b68d088c630134719462d80a237b2312c05f1bad184609a8d6a8c0f158c6bc45758ac615d20a4c1350291059609b816482bf04dc0af4161826e05822c2c5650b0916062b28580861f0bd418745738ac615ca2c1c5650b05171e30885c68beb181c2fa45b78c0e16da2d4c6070b51181631986248bc719542f145f98cb617e22cdc6650b3517ee33785fa83ef194c0fb46038ca619622fbc6570c5916ae32f85aa8b2719742c943ab8c620eaa137c60504dd166e301826e83ef17dc0fb40098b3600222c9c59300113926225805f06de0c4218cc4570631386602c8e1882c7017c0b1422d85f208b26e4c13b1b9136be09e8dae828f10840a34dbb80be36ea2bec5670af935f61ea8d7c9abf0bdc6af4e4788a635c206ec11101b9140e2b58502833304fc0cc45898ad216222c6c5690b19163e2b4858e82df04f40b7416d827a05b21a4c2fb0691056609d815882af04ec0ab41538276054a0aac13b02a905ae09e816a86170bdc18544918ada12422bdc5670af515e62b385788aef159c2bb431f85f2)) (q (ReplayFast.packedGroup 6 0xd9c1b482f7004e04f457b840908021a640bc8b2f09ca30b2198cae1034a044408986d506a20d4c5968b2505ee009c09e840115ee0c1c1988a0702ee1a62756c277051206ec2e94c1f95fe071c53d4665947a28bc51c81c703421b322e9c1110226199219ac5d304ee0a240dd811102260cd40d081a30cca28e236cc113021e02f40e08c1e8ccb055409d83ff004d0cd613b828903760cd42e98665076a0f141b486d90daa37ae0648b928daf0ae417146d58222044c36a86d7004d2e4e5c98351069a29225c9ca5106a62d7a36cc289022209fc089810f03b61b3433d80270db219e45c986d48cf7043c36d86d70cf62e4e0518a7b06a628ba332c277051206ec19a811102260bdc6b180270cca1a645bdc6e506662a2654481750302280a544cadf02f62802372c6e5030605f456f46e595d605d4584466584ee0a240dd811302220bdc0138401066a0f141da830706ce1b9433284090802060c0ba8d2b16111b9608981111ac62b7c064811302220bdc0138d6304fe3a8c53681c70d991996089811105ee1a6401345d384ee0a240dd83350222044c52b8b0d0ba6009c09d8aed033e05d434c45d384ee0a240dd8335161a295c089810f05ee0be45b28b7b0066112c02f86e515da067c21281751b1e19942e946e587fe0552332c4dd1a1205846f58a88866b0f1408883b5022604f401382f707fe0da43328a57066a0554576433585ee2d941ff8459033e1b5c1a78b8b0dca2e4c2728ea90302120419a8a1c9d53067c34d46e583061a6a332c3b5078a0bdc1b482f91d52068421086d71d5a292452680350dca294c22081830cca1842372c3b5078a0bdc1b481a10dae3ab4524834d14a213943724ead85ee0d4c5b84eab85ee2dc2754c3ff05ee3aa40d186d706a605545724ea982aa28e2366c11102261b3436580269d4f068451c4ea58436054a252c4cf1aad126e24d84a508293a8e09f813d03b53a5e07a80fb004d08861108e969d430bdc17d83609d3f128c24c84149d3b143c28b84149d3710141fc851e9d330d0419c84511a8937ee2718dfa9d230a540f38e909d2f10dc0ac4e9585b23a4e29881e387be16320efc1e304fa077a748c18d03513a3e25483609d1b13447434e8b9c820772744c3db1d0f0b642c74e8588ba05b2741c2ab1a6d3a061d783a29cff01ac0b54e7d858e0f5c2c14e7b87be35da73cc29b028a083273bc43302a906760ce82089a9309040378d489aa7027c6a941d38bd6074a73ac43302a539ce299858c8bd717442f546678a12199a738c5130af539be253849d082939b615d85808ae30a7c28485709cbf0ac472f4e6b812a02440134e698a720e8a733c1f9044d399621883089cc70ac41e5857a8ccf0a7c33385709cc317f42e64e5f8796394a72ec45902d9396e03581e099a305dc6684e5982ce02d40ed412587aa028c0924e578866055a72ac06b004d17fe2f485fe9ca712ac69b4e5180e23522725c4c50b05199e333820a9c7b0a0c0db4e3385960782708c1f50c0137b6046811a9bcf02dc0f04de3889a12026eec45302d916e62dc810c9bb710dc0a945b98b7e16e26ecc1b5032612d26e3cd2d041936be0228150916703ac292824a90df21bc26288b29b5310b40a948a1914202344da4da7884a00c26d1c42d1b3f00ec0aa4d6f9b5a00c2187c06b061d35b60168dad197935ae18781d901fa02f26a6c443083a119a6a5c3db0b1934ee0368e3a9a5713942404cc98432038a0b8c06b02e13316040815f014a03c42cb4ca1887232822d3c5a70bbd31fe0228c7e998701040684cc180de35ba65fc045086e08840ab4435886a0c2a65ec41d006132ee21c8049061532e62f881ec996f11040168ca9883a32721fdc40b07f6147a653c02b009a01e2650c0490611327e015843d193b191403c4c9b86960c0206ac0d51933086406f4c01887a0db46004c85808e18da641c4471bb131fe2168c7d8432055a629c4470c5931460388d30989b0d2c625c425060108b6228822c984b111c0158c24985f10946d14c05888a3012616c32f090130160158c04868b0d142484c2b83f2092a614c61b0b5201e2613c451064a374a612c1cf183f01e4604cdb102c1301e2228c0586da3672116c3290459300e22f816e9803376c18840318062067c6c74bfd886e055a5fbc1ed1b5211aa574c3ad074528ee1568d20934f10b40aa46659ab618f4233437b86de0dea32ec453085a38040b781570b8a0552328c43902ad188621c81548bc300ec0a8446d888611b21b5c44302fe05821b2c36507620daa2dac44b00be07241b686648b6712b4275430f83b211646a5417183b2197a0b1cd2b0c4503a602e83128157142c20a405b80b630ba053c11d0265016e0b180e900b60ccc6638651014e02ac032845302de0704065836f061e16cc51c8a3b17de0e6c6038bff0aaa08740b882ed04c516ce02c836f010216d2187c05917ee1782055c651198e058c07480650196114c0b781c100b60ccc1b7865d00b20c3c31085b3015202041cd8c0717fe15544e540a78ca2331c0b180e900ca032c229816f0382016c1998def1a9a01641b789a715d2371c08e80ab014e16cc01986211bd23022574cbff00b20dbc04080a90b6618846f48c52934f01646008cbb010238446f4465d80b232e46008e1901023842328c0e900b60cb466246418592) (q (ReplayFast.packedGroup 6 0xbfe17f81a306460d9e0238ab086470f141da836916b60d4c44c838f11090bfe1e283b508ae355c191836905fe03241b342ff8346051c17f8b610382061c0f68ca71baa17ca1b3c1a314f60d4c1c7889885ff01340a38b6105fe061c0e3836b1b62329a17fc16f15fd0bd601881a300ee06fc17a835117262e240248187198e32f42eb85f103da070459980d085eb0f141da8367006209dc14481bb034613c444c4031800e06fc01482f50842060417f803100a635ba018c0290302108401885d91baa175c2d681a31ade329c002808f06a22e4c5418b75064a34ea17fc2f50302108401885d91baa001c0df80290226043c6ac8d6f194e014c0288a7f05fe2c0a17ac2f515e6068c00381bf04ee0a240dd83c502220ed40898d63008a0da4272817b153d139640b8b9309ca207218fc113021e0bfe0ec80bc85eb001c22681bf0022004c13b82890376044413f811302e205bc700831f1ac610b46d482ff0816368412a82f4863f2b8c6f7810b158d0bfe0b880130222044c6b1842d1b66031c17aca771682051e1a9831e818f0a141e08df90c9d001e0df8011002609dc14481bb078a0ef413f83b5050a0f0431980c703ba001c0a38181030e13cc17a8aef172e0bfc5a944f3850a0f0451c8a53148a0bfe21684531bf21e8a17ac3b5078a06fc1de83c10c660a2413f80c703ba001c0a38181030e0bfc1b481e10052004400982770376068c17a84f30b2a0d4c5c9822d16b516561de83c10b2a2d045ad8d331bf217d61d18d428b2b107c244c4891c5113ce5b083531132032427542f585ea2d8420f8e2906a61226326861906010bd622282f50346122422985f515c62d04216841f1c520d4c20a86470da613cc2ca45f588a60a141e08def1bf217d421687a3882a193e75285028beb0ef418683c107522b941a9889485ff01244344147800e0a2413f80c703ba07841da83bd078a0f0431981bf0022004c13b81bb050a051c50e89f7034617d417f8a57030628645058453085637bc6fc84150a06374c613832f14260e8450b836d113917d650e89f7034609dc14481bb04fe031c0f08147078a0ed40878369141e38a41a9864f0f4617d404f81c103de224c15c829707aa048c576c5cb15a316fc08b4a1d851209fc0638335818a07820a3c0c51441001e14480c7038206fc13b81bb000e00a419a814713ee00f401d8a491d4e28e420f8a1c828f068c0f685ef0c92356c714814714af295c024803d1401295e507803b15c90cd61e283b514b628840d1803d14ad001e06381c1037e00a40038ea7066a108450ecd8f0d9b32e42eb4007851209fc06381dd037e01140e08029000e1b32409c2411ba11b3603c85a50be207b40d18a32800f013c02981130222358c08786cd000e040440982411689204e02780071a66204a003c489146e001c5684813891229145a0800783460d4c00346cd809e014c5bf8ad91a662d4a19acea714722bbc0f685ef0c9238a44348ae483e3090408040c7866a031c0f8866504ee0a240dd81bf0d9a3a9c4094869808e2a72409c113021e204c0e580bd14d919965008a89030e05bc2298aea83e3031c19a81f1151206040c1816f08a628620f8c66504ee0a240dd81bf066a1b342448ea70842051c2eb864b092e0d442f88a1d03e20d2c7538113021e21a405e8a8290d309dc14481bb10d20b74437c10f072204ca434c3bd04fe22842c7886e8ccb031c13b8289037606fc19a86cd1d4e28e44fb818104ee0a240dd8113021e3ab440940c784ee0a240dd81bf066a1b3475386651472031c0c1817514a619ec51e40c7884200f424480291b1e175c32585f1092e2e4c0638a1d145d19961da83c5037e00f41b48277051206ec19a86cd09123a9c33288690842051c2eb864b0be238a424b8b93143a031c53d4a1d839607b2434c03d143a2b92332c03d15da2b941a988690392199456f4aed807a060c0ba8aed06a62d8433d8afe95db05d401c8665153d1b3675383c5076a296c5778aed144200f41b48b6906a6205c0c181750d992bb652d83c5076a0604560804714af0da45b48a1d86a6205a44dc0bd151d0cd60df8277051206ec1e28111076a044c6b1803b06d20cd45b48a5b14420d4c0d1881702f6061c366cb11172e19ee229816e866b0ed41e281130222358c1b481bf008a00ec13b8289037628cc089810f03460cd41a988690cca02f4616466590d20ef413f816f08ba164444d84c511250cd60d18a0f066a2bfc0b7845f08a62d6c5b08053082e061c64f4335839205ec40941bf84ee0a240dd85d3037d0cc606481e0837f0cd413b82890376044413f81130662199475386d5037e07840ee813d004e0bdc6f582f714ae2bb45b2834f1716031c7548181143906fe753811102261b3433d8ba503922c3409e81be8cf71b34089810f017a04440898c2d027a009c17b867a9d5b072c05e8a2e9d4f3ab47538a568ccb0cc419a8277051206ec1e2811104fe0ed4089836905ee009c09e81dd166630b43668ead0cca295a756c19f03462bb2616cc2d0396071c5884c2d878a0ef41da83c114de07245474b338226043c05e4331866a09dc14481bb078a044413f83b50226043c5998a41166e2b8419881a506d20bdc013813d03ba2bdc36681cf017a29ca19ac277051206ec1e28111076a044c19a8b3314823ab457081a50662) (ReplayFast.packedGroup 6 0x9a110cb3d01ce011c32d8b891432294c089811105f218b409e802700522d841108aeb1407011455c4221974a0882500c50b0a0527f609e8b0c8cb718b402383bd078235844fe8d331bf20e8c74c865a93fb011c13b827f05de27de1da83bd10cf0fac08781328c5b299417c8111022618b409d8027008a27f2316c0070c5a219c270848b008e109c1e2828904ee0ed40da8a9306c612e2433ca0b14ca280c02389f70c5a2cf4144811104ee09fc08981dd144207245078d63064a06d4500819f10cd283e50b89f7078a0ed41b18a0f069e2082505ca650c5a2cf45448a0b18fe27f2586c427050a0f042458c1d082a15542a9850294cb18b459e8a6502f62a2457d8c7f153d299659e80470c5a1144003842705f20f141448277076a2c3451e805114ca0d8c58c8a4900f2168426e8c8314b6122c27084b9096a06d409d839b082a297c2858c1c94cb2c3451e8051167a18b408881131ac60c9453286d31716296a532c04714c92c3659e80470c5a1144003842705f20f141448277076a2c341b18b9b0916138425c84b5036a04ec20a8c1d1763142c2bd4b9b80560be40888113173604ec01380451762014403c85a109ba320c5604bb19736044c08882f90276009c0228a9e973700ac5cd8b0715fe2b7c6d38ba59a5e30ba5cdc02b00a201e42d185a11ab613746418aef1b4e2da25b2cb0715fe2b7c1a7819f11092c366b0862c95270c94532462d808e039c59e81110226294c50c8b89161200ac0bd80510c5a2d846b18aeb01a235bc1f686d88c5b01440bd802b069e01e42d185a11a6a137418083ed0c5a05845498a84818f00ac5c5404781ce2cf40638b0d14a62e5c50c802b16ca2e6c0238b0902f601445c5c5a71905011e17c8111022604f40138047008a2d8457581811b4e17646ea8ca717152e6e0738b0d15712d960738b0d018e0a2413f8b770662039c58680c716ca2e5a5c5c0c915092d9659e8a530226043c50980bd15092c365158b3d01920a24063827f03c2001c2738b0d08a611446168b9302f6209a586cb3d01920a24063827f03c2044c0888277161a06d46b18b190276001c273842716ca05bc5c58027008a2e4c0bd805100f2168426e8ac118a629a25c9ca3d16222c0c5098a6e971730b435186fd02f62c44581837314dd2d96194848096b307745994b19805600bc5244b0d818e0a2413f83311666031c59e867b185a2c341c1838711a12c3600384e704ee0ed425d857b01922c3258ac18115c52c3600384e7084e12e42018a2b018e2cf4144827f03c22c340bd816f08fe155457d4b0d8512031c13f81e1000e139c21384b908062cf40b78c2d104d0c7e177813285ff09dc142845308fe36a42e98e010a26011412a8226818f001c24584e305fe0c7c06346d3805a00ac51c44239ce6135a18fc4271bf612dc2268277077a09fc1da84d7070611f42bd854f0b1908860c08da6818f001c17f86d301ce2cf45298a1916c200ac063822115d6369c21285d91baa35bc6538051150a0c7c5844221943210cc6fd80c7161a0884026831f150908862198dfb0696031c3698b6100f2168c69a830108462e6c55c804504412c36584838300a238ec03c8b770b420324225861d89ba18b454240c7891605ec0c08b0915d62d3409e84590866174c063801308290bfe07382ff17411076029861d1c050bfe00382ff077a1134271848b04fe107217fc44d000e138c13b8289036a10cc23f844d000e122c2718277051206d421983b50a9e15ec17f84b495b714a426b46d388621b4a549c1c11665299669d80d094af2d6c50e8ae49453102c25e4a259472293450ec053196d017e02f8656942702041b985268c9f0164709441d8b1a135a0f8c18319790526181802681cf039c5158b71167a061c08881131ac607c451c841d005a11ac31e8d5b0292081c0858a371466011c6e241f18c9e044c0888d63030e07c43d1cdd50c8611aa369c3571bf507c60158111021e01e4085805115c62b1c0f88ade8c9f061c65e8d5b0c7a11aa073c00701ce2cf2322c0530625039e07381870c9e375432186451b11193e07381870836193c69a863d1c5e36242eb8dcb0876110c5ac86d3149a2dfc5c18b03194e090c1878a7e8da70ef41e081131a8a1b4c58c83a31762298c6b58ca715251b4e190810b15b9193e0c3802f0736193c5228ca70c4629dc0648b488c9f01e43278051162a382454f464f821e01e408580530c9e3524071821d15b5193e5588d3315311936088804501c1039e4fb8a0b01ce060c500839b13fa32fc51240e781ce10fc2218a291bf2280a073c41b022211a431e89fd1ab60e6c6d38a251402087402280e68c8b110c220843f087a19141cd8bb9177a10bc27c8bb5163a191e2458db28c8b0be45c24633819e0cda2f9c17915c10c1e21883068baf10fc23444f3830a2c8463e8ae086d30444070430786ae0c1a184c33306110c8e08881131bc10bfe1c18480837f100c25e4007967a2eac0df8277051206ec003807d076a00f41e2836914ca00f40d180cf1726221217ac081011d001e515800714c900c60298113021e02f40ec85951479001e00381bf005209dc14481bb00620bd417f8053064613cc5428b3303b22c242cac17b08961b62279c053082e061c2208c9c86470c8c0a38b6109cb011c55c4323882e061c2208645194d)))) (q (q (ReplayFast.packedGroup 6 0x11a32dca85038e2c22313cadf038e29b20b1c48b1be9039e59e861f04fe0a240ed816304ee180c0da803101ce1024365819f011a2b9c37c8e3f1b21039e01880e709cb044408982f7007a009a073cb8f167a187c13f828903b6058c13b8603036a00c41e28111077a0ed41e0811306c6039c01384e50dca196c19686271605196e37283c5077a0ed41e08d3116ca189e0ba824e8c3f09fc14481db02c6180c0188b3d149a28f45178a3902ea071c17c81110226139434f802689cb01f440f41638c062e3c59e828904fe05240ed8163147a28bc51c817506de071c411416384fe0a240a481db078a058c13b8603036a2e3c0188b3d000e0ed430f836309ca0d3c313865b033e199603e88848cb72b7c7218a6d08960dbc04081c71c25189e0888113004e1b54313874e8c3f09fc14481db0222044c01e8323004e103c30f8c2d1be61b9434c86af0c4f067c1b78a6c8c3f1bd45bd869e89cb2b9453d8aff033e0dbc0e3886a86cf0a2413f8b5882c705240b14221833e2b920b1c2770512180c0da8007078a0ed417b8363171e2cf413f81db04420d9c6168e1b0dca13945848aff0882058a301cb8f00622cf400383c50512044413f83b5022604ec6b1803b06c60c8c01380e70292076c1108367185a37dc27084e514de2bfc2d5c36f00b2180a272c44b038e29ec542844982fa058a1b3c6fb0dfa0d3c1b78a7a844328f4517836f038e1bf20a4c0c50061039e17c8031167a29345ad834f018a0be4581828904fe076c53f81c70df5023e0628a82808f044408986990d36009a018c047171e28ac0478149167a039c023822109ca001c01883670b2a0d3c52684490b5116565ad805306da0dbc5b48a7b0916138422684d903b2165457f4367829228ac0478031167a011c1a580e7044213940038289022209dc13f8113021e0bdc6b181b51c3616a42d58b7f06e229fc05e81dd027a0d9c01345ab878a0ef41da83c10226043c029836d06de2bbc5478181033e02f403c81c11c5516a62d48a4c811f044408986d31ac62c62018ca2b0442023c5268b3d008e039c27285ab088a296c01880d08b5736740c08a390607291463f8a32811f05241a78b71167a011c0a4834b01ce08842728289022209dc0898d63036a228408981111ac6023c0cf8af2811f221c23d88a2800b00cc1bb86030c5600142d5808e829328ac59e8047000e039c11084e50222044c0a48a4d00a60c0c0bd8181147a28e46b18a0b1632292427084c70b530db452d430380a62cf40888113060628e46b18b19149201e42d185a51a6a17dc1808a1707da296c6ce844986de00c4517430380a6001c213828904ee050c01681b500f2168c2d085a51a6a364c2fb8c4b1492285c52d848b09c2386c25b8303147a392422586d9145d0526023865b167a11240c082770512050c0da811102261a6440b869b102a05246c844498cb62cf402380e70442139400383c50512044413b83bd076a0f040898449036a093c2d48a89162a04f46f78df907521b7c44a802710d236422d4c0530056109c602807915de168424584e11c36364c25b8d9106061d02224cb3d008e039c11084e50cca0f1402383b5022604446b183630cb600ac59e80e70442139402984490c3e189c2d585a905ea01e40bd889b06da1934501461b96d2186c53d4a038c5a2a7c0b88a689137044c0888d630672265a224c3c5008e0ed408981111ac60d8c32d8b3d01ce08842728449000d186e0b88afe8893014c08981111ac600ac50184490c36226c6dd83111c9e2bfa44dc3bd04fe0db41b7889b0916113460e85530b1a138426b489b878a0a241de827f076a0f04089810f03ba226a30dcc7f00a6044c0888d6314161384557860306da18b2224cc7f00a6186c2d4807902f62a7c02981130222358c6fc844906da282c270862c94170ce47234449862211245de4a0380a6044c0888d6300562d04501817b15f6282c3158a0f0c2e16b417a8a7702e22d4c50bc36d06ed283e08981111ac62d0418083ed0c89282e69a85ab06020bd41f68a77062205c41b68b529407044c088813b0d5a009c0228aa88cb700ac59e8047000e039c11084e5078a04441da81130336067c32d85a10b4a364c2fb8a031ac60d8c70d85d3008a18b41bb836d1561280e1e283bd076a0f041278ae300a61d046fc8de915e11d060298a8915be392422586d914d90c0e17b844d022209dc1da8113027a36cc0138303176211f232dcb3d008e039c11084e50cb6014c028804f16062b4c6f78b448cb72cf40cf802b008e039c11084e500f2196c5738665968a31fc558465b967a05ec0cf804701ce088427280070222044c33283770c52364c188843b088a196c17b8d6315be2bbc4fe8ae28ccb2cf40bd819f0222044c1b6836f0cb6358c56f8aef0cca0764536465b967a067c0cd80e7008e08842728007078a0ed41b18e1b0c5b2bbc5a98c7f158113961e28111076a044c5298a1917122ddc272862d033e196a316ca5314322e245bb84e5078a04441da81130c5a196e575813b1ac60d8c19d87411406009a316c4e500a600ac089810f0302301403c8d6f172e168c1f685ab05ea2a1436c80bd03b22c22272c05300560444089810f069e2d846b18aeb0302067c03c8d6f0b4a0fb42f88d9d06de389c542422181ce18b432d82210226044417c813d09ca) (ReplayFast.packedGroup 6 0xa240ed804b006e2eac18f842316122b7c57b8d6d1479108e018804b08462cdc5cb8aef1ada296a211c6d30062012c2d38369888e320c0b081cf14e50c7e245845709c61362118c06d01a103c65418ad514a22c1c0b1802b0102071c078416380f2329c023408b81162904018806d14e601cc57b804b00ee00dc6128163166d022e018800b175610cc0aa819b04fe01b4144807303b601dc01b8163185a0344045882682c709fc018806d051201cc0ed8bab0916115c26c84e301a100de5d58163006e0da421981ef0062002c118815704320c7c0c38ab8863f0c7c01b436986d22cbc0c28ae086d3061c0c08aea806f00dc515431f82c62cbc0c28ae1086607bc018800b09e62a8a118cb4d030e2c820b1c0371456058c242823082c70c7c242842706d207bc018800b02ae0ef413f83c102c601842a985b70846163c1298547062e0e8218fc31f090b00dc1b481ef145600c4037807100d212140b185a90062012c2cc817b148229cc0e780811c3a2ca22cccb9315ed0c7e01b8a2b063e114c2e9431f86d207bc018800b134e109c0ab801b006e28ac09d828507820c7c0b1821b0a06105424e847f04aa174c144827f00d607840b6431f884e0da40f780310016055c00d8037145604ec144827f050a0f04125831f090a01ac0b681e1091610542868502890b2bec0bd8b20863f09fc1de842704ee0ed4087847f09ce0fac18f41ef808207ba1b4c03714562bcc0c08b3c842f0a2413f82171cb637e21abca8915ee2b840bb8a068463042c56742218a8609420f7c4330366055201bc03700720da201bcaa9006e001c032806315922b340be817515ae2b1c63f8a9882cb0dcc32740618aa6383201bc061001600dc01840ed8222044c206840f004d018607680cf000e0184032806702ca07bc07583bd07820e841b48a9f02ea016a0f7c163084e019c032806103de01ec2db4007819e032c00341ef877a03ac1e083a904fe0a240ed8b2d14e62bdc59b8357039e237a0b2c6e5165e17cc57b40ed819e10cc0ab8155036603b4018807b1cc904de22a84d881db06cc01882190b3210cc09d80ed00f60592076c1370062019c032806101d904de1e283b506c600c40308067165a29cc5208b2516520dbc09b40ed8062012c076822082cb0f04018806700ca0184025801b03360a140b185b70a061214211849d05ba105421d8a9f0d6230b40f785ed09ba364c0b2823106262e0a358c3c5076a0d8c018806100ce2cb45398a41164a0d5c09b4485877a0ed4242825910cd03c607885a08b27033401843f58222044c09e8073004d057e21280351b5a363a09bc34f00f6265a078c1370b5e13740b0815f014a0fd407885928d4305dc2218ca88ccb02d4018465b87ae048a313c06d1665187e72683008c37105c0bf84668c332cb45c68c83160d180e0858ad88bb70a942b945d3967a05ec58e45a9966e05ec58845979afa139668882e2884721bc4fb437b864e0d5e1b8836f16fd0cd60398c02864f0f141de83b507822a0c547836d14fd03b60768b0302fa2dda110ca8502fa29ba076cab902fa0dec583408b84ee0a240dd84ad04fe00c4039806d03b601c4025810f09c60884616802b03da1e3c34e86a1104217bc045859701da2b72191ca2514a50886018804b147a052452d41638032006c2268b0c829307242ed8c8281cf068c0f6408f86ae06ea023c1110da632645194031800e033c0184007800e039c04784590292011c5c481631c01011e0188149000e011c219803b02ae2d2410c8ab4808f052459e8031051209dc0da8221198e060c193804682930cd419180e7011e11640b781c102921304018813d09ca056c2118b5b0c36110402c808106de384a211c32302920d3c31186170bee0df219ac0e7006204f404784590222044c17c85d3004d0c9e03e88148647001c07383c5076a00c409e84e506c6023c22c8e0102c605c40a4811102262d841a7832305f2009c01c8ab886472a14088811316ee0dbc3a88619132d058e22c848b077a09fc0b1414981ce023c22c800709160ef413f8e010292294c0b1c4e1084630720a4cb3d01ce023c0b88a2f006204f40888113029200ec01382f9064e29320a4c13d145e04440898a390306052401382f9149a0dbc3584149807228ca047c6030062039c09e8b3d0222044c0a4816314a22e2404782f91806009c0e0803b198e060c0f8c6cd03e1023e0b18b8d0062294459e8b751426023a0b1c03101ce0a2413f816300760c8c19a4163967a00c4073860302920f141da813d09ca0d8c003828904ee06d40b185a908be174e03e8d568b530f141da83630b52224c40c85d3069e28e40c18a528ba72d840c18ae48b5316a42e9834f0cc9174e5ad836d16d1058e0888113004e0ffc20684ef097105260cd8163029208820b1c03b0ba5052609e8111077a0f04089814902c60be422f8027007228cc0cf8ae31a6637e41bcc3a31a89052627281490222044c18683791472294c2d481830d6220f430cc07d004d0de60cf834f15d62bbc1bc8a168c0700c4073828904fe114c19ac33502dd0886528819f198d05261108a48800b0d3c00240e78292039a0b1c3c5077a0ed41e08a4d033e093a073c2770512180c0da8b8f00622cf4003827f03b6187c0738c2d02c61b94313819f0cb607c42ec86190daa188c60f46d5807a)) (q (ReplayFast.packedGroup 6 0x27417f834b06b63aac625830114da331c1f685a8865f2eac183819b0366033417b8b3d008e2bcc029803700f2168c6ad830d1756363c0af83ed16be16546ce4323803636f210bc44d09c2122c2088413042d058e2458277076a058a183cbab008e010c183828580620064213844d0036122c20a84e1050a0f0460e83230a06143428581571b6a12da191c019084e113400d848b082a138456d430780a600dc59e8047060e0fb42228a5b1ade18b2183c05309e503a600c801b084e122c270844d082a11f426b83bd04fe14a42c6409b865e0c1a027c34b01d1010e59e800b008e0a2413f804308a6013c04d81e102dd0c762d185a11ab6364c18883ed088a363c577409b8016017e0608030809f011c0218453001600c45d584270916138402f40438086013c00580311756011c21380370646002c581802916220d9c222842314dd010e027800b008e00dc5d5815b00a2010c04d8367185a0c742d084dd190605842258b7e863b00a403c409b89ce002c018842709160c72021c00b0062010c0278bab008e109c03b803701360ce42708de28647122c270831d889a017e02f848b0022004c10bc277076a058c26b409b82b600a40058367013629fc54185b51519026e028815b00f2168426e8d93190618647248b7e809f002c0188047009e0144020803f008600a45d58037155e2a7403c815f0b4616840cd8d3509ba312c641834b1c362b0202fc4b5013612da027c047001600c40278bab007e114400983bd07822aa46f789fd042e17d2027c00b006200fc54f4047808e00dc0278b2f063a2d84017846b1612138c5bb83230896014403c805f0c3a1682191c04f08d62c24028804717560c8c0f78aea89c7013c2358b0900a2011c597831d16c200bc01b8bab0226138c005806d06462a1403c8aeb0b4616840d98d3509ba027468485478696393a271c2f9009e011c088811309c62bac09d8041004d138e023846b009e2c2402884e288d7013c023854705f211ac1fa4547863a2d8401780371756044c5bb80530a8e2bac0d98041013a0d2c1ad80791712168c69a830101820fb454285a986de36722a3c05309c70c8c235c03f15710c8e18e8b61084a00bc01b811300f2057c2d1819b1a6a326c04e431d9756093e218804309c505660288656809f011c01b824f02b200fc18e846b021e190c6ea8079009e2a644098aa8863b011c0ac803f049e00dc18e807900a22a7a18ec04702b2010401f8043049e00dc6ea8643063a2a7c02886a0863b2b9456f83138836110c2334159849e056417c8047006e2eac088811307ea0c741a5835f0646151c03c85a30b4234d426e83131b162b9457f813b0c62009c03680c68a8f0444089804b00a2009c09d8ade8647011c127831d02b20be41fa803706462eac1af834b006e168c6ea8d350c86362c6a68afe863b056417c83f5049e011c01b8113013a066c18e86110bb23754191c07900a201340608a6e863b2eac089809d03660be41fa803715c22b7c028844300f216846ea84dd0c8618c41b58d890639093e0238bab005200bc0168547049d0c7606381c10c4d093e0f78ae482b3011c01b8bab049e00a4017802d063a0d7c52b8aaf086606cc0ac821916810c76089809d0366174a127c24f06460c742d445d3926a2b922d4c0371756044c5ba835b0186027453f819b0366013457380790baa1842127c323006e093c2d1807900a6101602680c114fd093e01b8bab078a0ef41da83c1022634d46ad85a9080a362c1a5809d033606cc308831d049d16a65d585478862138e1af830a880b00dc5d58a5716b6050c2208d9d01820dbc0634323807e2ac418ec03700a61104279431386960d7c6c58b2481d3066c04e40c7822629ec536835f011706cc04e405f80a2002c01486d8808f00dc018804b011603a40358069008e031c02f8a3d16062b2401584410a8e01e202fc037006203a403580470116031c0348313163200ac5208a4d080a296c519805f083229146fe8a5e862700c4034804b006e01e42d084dd06d60c4c0e4810b15990c4e01880690c05031e018804b165e294c58480c7172d011e1898bab091600c4074806900d6022c01b8665008e2ddc5848ad70c4a04dc5cf40478062012c0058037063a177c6ea804700f10c7601b808b01d20c4c3328bab091600c4034806b026e0c8c5818ad3063a2e0a191c03101d201a4035804b0b510c4e5d5848b006203a4034806b0116012c27185d3064602d418943238062022c00c801b00ee00dc5d5849b082a10c421984a706760c8c40a808d1075174e01b84550b522ddc5268b0315a62e0c01585a7063916a601b8405005616645848ad70c4a2e7a2ccc7a300f1101651b8a3d0c4a298a189c03100160c4c023c02b008e2912189c0370062012c04580e900d62e141898e2116110c4e2028bab091600c40258037077a09fc22080791baa190c26f84670b1a106427c8bb881d3022c0748b8482c735d41de827f0b1903a6018804b001600dc5d0831300de058c01580790b42364c018806f15ba11040744163888200dc5178a3702c6151e2d08d9301d1058e0b18a4486271104018804b0a8e00ac5208a2f147a18c42ef86050625151e0188441009600dc279ce1f00f112161a58d8a888f29b470c8aee88470dcc6ce408b806201dc03680d1006201cc045827f00da) (q (ReplayFast.packedGroup 6 0x380234ec66d1cf9175616c85d48ceb14cc11b4385894e0e12332c53901fa092a329c3d71afd0f8e15a82e2861f0f8c16d830e8c9f150c2c845f3895608b22eac4d509a61752223c4ad037103c66c284c901e10c3e2f9830f088d18e6254857c8c6b0f4c7254423884619d2318c30711660482316c18f05b213440b085a708ba121a313ce7d1aa6196a312c35319ed18862b98d25065d18762b68193051d186e156814d0a2a08922e4c5c90ae918660c581b68c2704440fd8d1481770a943098116817302ec05c46139a4a3912308ce910c0b17942e145b3870216ca301c06f02dd0f3e1e783c68bef0f546bf45f5856e0ae43d745f382e6194c03580ec861f0c3c329806f025502b61418275051202b205cc0b9004d07f60fe85028bbf0894113804502a917663b887730829175e2988e388bab0ab468a8d2303fa10520e9cd7d0586074a212c5410849174e271800b007a351419f45a783ba169c0f040ad9a4602b414745a985720ad43e245a3856e168a2d3c06b1c01169668f82648b470ad445e459583fa0a3a2c0c28f1a46064c20a446b855a11aa2a3c14d0371149e2728d7e8a0f007408344f382ba334a271c341066e019c6a244b3831e0ab40168d1b03690216042819888fb052c0dc446b836e083e107828e888f0f8c16d8590888b135420a44258a7a1052211c59f05c51016077811e87ef0b4c14743f58652055401d834087db10541d5816904910f1628383f6875714b429b8414870b0ab40a6837b831e06da1b5c4cb099e10521b4c4430c350d9e21e89a886bb10642eb435b853a045a1aac185143907de02b8d08827304e40fb4343854237b2183c3d7060d08b6157822c865f0a9408c4035806a312a02ec05d1bd10ca60248620864f0ccc643432580923722191c2c71a1e16741eb83070242149407583a2863f38d46f6431d85c6347c6f64307858e1602181c2a515a10bfe1528116850b0f6c16a858c84ff0f241c283ea847313446c2423787c60b6c2c6423186860eaa116c5130af1020e0ee81e10106395210bc2ad1c7a08920b1c4b30af9058616c84d10b15057e2978e0481e30b6c1f18d850b1a133470240ed85b6184a074c2b505bd031e1aa835d078d0296220841b1b9618ec6c98644813708e41348236811701441b5404f9c6e0582016c02d145600dc00383bd0782019c03d8063074220fa025c0990969011e01a84251b1d010e08881130d3e1a8c013402d967a010c5d58047006e0a24088827f022600b4045804f05f20fd4194822d03b60c7c61686f5004e012c03880cd04fe0a240ed8c2d0de61bdc03c85a30b4213742d7809b06d22c7204dc3c5077a0ed41e08a5b16222a3c6628ad8809f2eac0238043005a022c04d84e7018e2cf4213803716b6013c018801b0032012c03c85a30b4234d426e80a500d62c0c6418b7f0916113426b84d902c6070425a854702c102960638bab008e010c016809b16b6013c5268b3d011600dc018804b00f2168c2d085af09ba0bcc144827f14fe0a140408b7f03c20da40e58b03014a01bc34e8bfb15a5013e01b8bab02260d6c061809d14fe06cc026804f15cd00b60638b3d008600dc5d580e901da03c40f78ae7005a085c5bf823102be2d6a118c13d006e2eac088811305ee0d7c013809d009601ac0cd807914fe16940e58cb8842f03b40638bab008e03a407881ef15ce114c09e8043084e00dc24584e102be2d6c17b835f082a085c25a415f880a013a078c0e9175607bc07680c71606014459e80e91756011c01b8ae7005a01e42d084dd19062dfc24584e1089a0304144827f1b19013e01680790b4634d4089815f009e312a076c0e901820be402183f501da01440268a6e81db09fc17c804307ea0a240ed8b3d022604441188027027603b407480471756381c22880371be603c2118c0e9008e2eac70382f900860fd459e8037051209fc025806d03b608c40f780f08463114431c40f1846203c45af8619005e169a118c11315de2da4016815f00f2066c2d1809d1a6a3132078c11301e2066c04e834b0462320c2ee85df0bee37541bb807906e200bc53d423195be2bfc0168c29189503c60a48adf02be2bfa074c077006208c401b8043167a031c01880f101d2012c00c801b1756011c2138077149a00ac03c85a109ba03440358b0319062dfc24584e1089a0c72078c04b00362dd41fa807100da03c45a440e9869600c403b8303046200c402580c7167a011c01b8bab149a03a401580790b42169426e85f705fd0c0e6c880c7008e0c945c242ff80962dfc6418377160601ac1bd40c7808e0bfc01580c706061b4a063cbab008e010c17f808b005a00bc0018b3d084e00dc1838cc715ca0bdc1af80c1018e18d41b7852715be2bbc09e84530916138418ec4d702c612d2183c1ef1755022e016802f0226026c58c8ae506b6022a17fc0530086011c01b8bab02260c1c17f831d01360d6c061809d033606cc03c85a11b26111c0af8a7b1c322da218ec2ff060e014c1868043006e2eac0f780c100f216846c98447063a0c9c1bd8e1917190c76029803700f2168c69a8bab0226367418e8445033602741a5835f18962da217fc3071756011c213848b09c20bfc25a8099096d0bfe023844d17561384245830700a6010c2138037051209fc0898217064601e42d18d3509b203040ed8db3065e) (ReplayFast.packedGroup 6 0x2bc2565c56d0ace12dc25a81b3069627e40198d8a82170e6c58b40d58ad6159c550821907362b5458b40498092042c56580d515412d4e2b5856704362b520a4cb4108ae2e640cd805102922cc252fc56d0ad60be452f4b4d805628d25a2c56d0ad22d125a4c0c515012d1622b84de968315b42b5813b05ee10e420a4b3d8382137a189cafd06262d0a59bcba71c5e2d9a30fc44108862c12307c41b08322db2225c34d083e187c1be4047889605d40fb860f008d2cce155857a80af015c0be81c7009d2cbe12c8a2e86230d3420f831100020c02027c443009d17562b485d496530abc1e58e70943b086c50e44d9855a345430e84d88bbb07dc17a85ad0bb90c2601e83088b4316846c98b28965b01440bd80789653112c6dc448986a600cc2444b25834233aa567cacf12312c860a28ca4963b33f41cd8d0496330edc1f54b1597d233a40c08cb296230a9c57282ee961b0aac2bc4b0985fe2c1e6f8812095a30aac31c449f85b2162a1a2c49f0689237e14982e28d630954358446d82fa11b2441c297110518d61588ad0872f0b1431a420384060e5a144c289005a124c13b81ba8107237c0414119852e0462581c539073d2bfe1128c8504452bee159828e95ef09c412548838542220a08cc74f02312bce66a817b17c1181e692860695e3117c20a4aeb855e15fa572c27b04e2089206bc0d701c1083e09d8aea830b06141078b31141205fc57c479d8f3a2c8a035c06b15c9220e152888287ef043c1fb431d85420c723ceca0d030e2d3a37cc6f90f392bbe14b811895d704fc0db410185320402573c43309792b9673f831b18552b8e0c08be495c310bc6cc84bc95bf10a4216822490270ab4409431f854207ac18f46f98df22b7c0be8bd495bf1be45f348a181c22282514c3fd14511e7e1a1879e95bb025c01347ad8802103c25e478d8866367a0dfc3f9037d18961148227055a05522c0c2ad0b01141e3128d00842b141c3c6420f842a083a3cecccf17b605fc67347919a1e35fa3c6c7910f5a07943cf45078a0e1e3c0f3878c8a0f07a40f5879c802b005428346278b3a343c0c782d10c4d22161a18d1f11092b6e20883ff0a3d06760ce835a83a307940c681d094cb0ca473a851d06c900de1da8a65006d2b666e3835a9527038c62448b383ea28e44598177159128e60fa829d0ca628e410448b3858e03bc459426784ce045a2b9c2a50b7e198c197857301122a4a459c8b30ca52b5e4fb894895ab10dc2904ad382ae005c1fe820495a312c4288857894b703bc52d4acf90ae05144554acd9bb639d42bc4ac985820f5c077810d821a0482563c2ab14df0b245374ac183ea28aa557c52b155d2ae62958393073d2ad62828556956314ac29a8e6e955f14d424d41c3838608ca27ec45b09f90a7e14f8574940727b450188aa82c70ac40b14aa98b4a0d6a551c2b117612a7e158828e953b10cc25a4a2b853a28ac1ad4a999be20d6a549c49303712a3615e8e10951334b41ad41d783ea075a51ec29d0a0328f41ad43958a020e541024a8589562a0e510857894ff0aec5394a07858e281a211c2bb08450e5e1cb850289af102420784d694f7343c2ce862694ef0d6c692857094e71d3c1ad4a6f84ae0bba536c2bb05c529a615a82bb12ad12be1e684ae94cb124c74144af895e298e28885768c9f0b5432740ab879a15f42bd849f095e02aa52fc4510829209e169882694b70afc2fd8d0f0466047c0ad809f03b506762de85c10c0217e40ce4a5785720b7a524c4331491294e0ff828e94a306dc0208a4d885a055a524c03b02ad29162df860b07c5189e1638626948316f41ad46518092194251ec5c10bf2082251cc5f90b9928de0a28cb49467062c3004a2f85960bba515cd2d0415289633482e706b51b6615286d9065d28860dd81b7143b01045fe4a199be20d0a222c4d30889285e6c388a0941f089c022822494170f5c16381208cb70b1c32d4a0785c634443294a03892a26e24fec36f19dd27de07787f6926b130404f81de8b07102c20185488847108c2c148df827e04f40ee459187be1642459ce610465228e73e82c707ae3432450c22310d6055225bc433096d0fb60fc85150a1a0fb244dc56d1b5503ce07c80f3004d2256449806f03b516562b58594912707840ed84591c01221e1578e70910b0a54172466585a61992318c3d7058e343c2ce863090df0b54739486b844610dc113460585a609221fbc1f907ed0e7611284330bbd04362e6839d021906a630281a88dcb03f4372410185760b92034c069020121a61f0812a90cf14cc125483d88f61582413c3e101fa04aa411c2bd058a255a410c2e70ce5206616782ee834f18140d346d98b8e1b6240bc2c3058a20123a7cd1f05c506160c28cab19a22f720c2c74f02fe061464a464b8c9618fa40ac297022d204e1418213036d1e8e2b382ad08d606dc1da821b0afd1dc65ef8cd302ee32b23a7cbcd02f22f4a3a0c013004a038237ec2ad0a2e12c42bc46fb895613a237cc18702f6336237bc3930a5614340fe46f3858e0f5c6e68e7c8d3b0b1c34e46e583f2091a36fcd0f0ca5188615286208db319ac2ba46d582f620922dcc2a50b72045a108c211051d1b4e2fd85bc8d9b19a417382fe8d6307e4299824880c7018c083469d831e076c243809f09821a7432d46a39cba3a142c546a180ca))))) (q (q (q (ReplayFast.packedGroup 6 0xec0aa819b082e00a40398a4b06a20d9c3258e0a80e700ec0aa819b087a105c014834d1c16192431e89a8809b00a42498b63069a2cc45b184c100520dd4275804d086e0e6c5ce404d80520dd41b0899d09820a0409d8ad507ea2c2c24381c911b900a60018b870052297c5d1402996e62e44014804d011628b2026c003019e2852014c003170e01345c88029082e02a40398bb682cb05fc0b240738ada15a422b84df038201cc50980d502cb014402740a9873602a2026c04d167d02a65ab8cbf155901365c88081009a022e01d8067065601fa026cb91010210f40148417009a28440c384670c7613740458b0100e62d0a045c1c9011501ce1dd83bf08be385c0398d3304860de2026cb91010200a420b8489015201344fc8a1d01ef0e6c513404d882e12242608493005e061c71786431baa01341458279037628d410c8dae81532e4401484170912291c231879d01520e6c4ff8cbf144d030e0e081c9066a2812054ce2f0c8637545c88081098200bc026c28b0502030c596807903c2013419a8a708103000c5a38cc9156500a60018029170d016630a8b2c805315b42b5813b05f2297c0148b63172a07bc2198a5515aa10545988033161610ec22b8b99039201140678a1a808b05ec0288c09165900a617c856d0ad604ec0148457082a10cc5d64029827600a40228ad50866353c19584c2808b011457c817f019e2822022c17d030e033c5024029810201642b6856700522e9c25b8389000900a6717863d1a6a00a40228151157e08645a84045808a2afa014ce77000a00a4242408185160a0409d8b6716d62c9c2198ad5160207740e48655103e01441958a1080b30be42b683c3051a0eec1d9813b00b22cdc717843315aa13f41898bb316a60d745d74059967e139c31e8d3508360164421832b010210cc3a88acb069600bc18040818736073a02cc2f90ada0f0c2b5828d07760ecc09d805908b613f4737805d886e0e6c5d440598c76137402c82f9051615ac13c83bb05020efc09d833508be385c0398ad51cde053c6a281bb010603dc1d1405985160a040ee8b1f0392022c40f832b145900162b6856715cd000e3078b7308e602041b0856d0ad604ec0028059085a113420a8013134e0174145827903762eb41a68b3f00062a5c0b88165017e28b202ec56d0ace138425a405996e601641a6834f00ba2e540f78a5480bb2dcc02c834f0ed200145b98059069e16c4220834d08e601741b783ee80b30014186805903de295423485b114610166186800516e611cc3608b95166229540018a8702e22c2c0bd80bf1435000e20f805906de0ddc263862b0c52000c3248d351b2616bc18880a907e6079424b46c1800a0c3423985b108d201762208a8b00ca29d422c818713f629e46d28cc1152a29ac5f6805c8b6311cc0b885b10d822be40c380bf14091b06239817f02fa02fc50445b1948605f451f446986de16c4360430d96e62e8c2208c2280cb2a1c53a817d14e100165db808106c20db400289b501020d845b9830d0e8a0db400289970ea2268c19d834f14b211a41fc828b0502212c032816f017e0782234cb7301020d843a8846916a11d462b6856715390016040836116e61d143a88b7303de10cc002834f148e11a64f28468800b2dcc1b681ef01020d842b68567086612f40cd80050836299c1808d350ec500160028a5494cf10cc0f78033146a287e4f28a468ec70db431583768ea302041b08b7309d61d161b6856d0ad604ec2168751082a1d143b1847b0ec91d46216836d0ada159c2298751096a265c425c28b050207744254997869a26d2425cb0f166a0724471475188a610b42b6828b0ad60a0409d84710ea20d341a78769161e2cd40ee81c911991d464da89970ea211c420a46c180b20dbc6bc447388e62dca35ec6c10d7a2d8442f46c188f611c436084148ed307bc53346b9975207bc530447388e6183e5628cc901022d2a239cac50c1e11ca322c5b5174d183e1a7834d1992291c0f78b5088e702041b086ad10760c342b6856b02760cdc216841508e6212a234c34d069e029655f81ef146902060408cbf158902063b484410102183c05284690c76364c0678645142102963b48081014a0e6c0678a26810302045d180cf145a061c59f44c3943e061c59a43c589861ae41e243ef95162d9c02c841b07dd284e0bf8b1e93cb011463e476997460206040838f13ca11cc09d856b0ada10b420a876914260e6c5b94a13977e153c5dd4769861a0eec1df8525073e1da24f2c081085a0e3c23f844f07760c341df839f13c917765d4839b16cd139e1cd8baf197e2b0a0e7cabf197e2ea20b2cb1f02f62cfa040c0c9019a10b45ad8281051607840408a4314ba28c40e58373119902062168b5b05020a2c0f08b650ada0f0c2b5827907760ecc1df813b02ca06ec4d380130016105433d843b01022ce45478b6b028e2e9a0b2c02b085a2d6c140828b03c215b41e183bb0766159c1df84e716be2d6425b8e47069610ec0cd808116722c4c547817b0bb902065098af914ea02040e781649427284c538817b0392207a5b2c0cf14592d86239841496bf15b42b384e709692d6e2268d2a86c30f0c1d9836303de0d825acc4e70901052652f813b08722b545858329166205ec0a44b1795aa2be252fc13b085a297a578c02f18312b562b6856b05f2) (ReplayFast.packedGroup 6 0x2dcc1f38d1c80932bcc6704045847a08ea015c1f707e6125a014c18319c9000e1e58b328003000c0148b4b000600a4000843913ca2ada014c001065232ec1ac828b04f2023a002c2a51a26176a001c0010872000c2b682f70ad636cc0028b5513ca2b0a002c001087200141d3802906da0dc45a440298776000421c8005074e0efc5a0800308ba0e7c1948ca10052118c65d856d05ee15ac6d985b31391000e0008cbb0872001465083a70052118c5a08329000611842d9804500562c8c4f28aa6808b214c29a885e80570004014843902fa01144f28aa080070eec0008439000a0e9c1df8b4108aa0e7c65d802908c6000c194802b197e27942ae8b2310aa01160be8afc80572a9c55f8aa1095a05f44294029800a000421c8029066600ac4f28aba80570014000802906662d3a002c001087200ac02289e5009a00140a48ab2800b000421c804513ca00ac559813b000210e456a804d008a01240008651009a04ec21c8ad508c60014001805100b21662026c00100560ca40cd8b41087204ec50a8a5f15aa115c5048a1b140a288c0be80c317ed0116506802b00022d04022845f168d0116015800316a207bc5a38001168210ec22b805716462d540268afc805728b40008b41005615b417b856b087236cc229804f0f3a2d54029837500020db40228c07109e32fc5a6824f09d5014e0018b95173207bc6028a54809f28b42b6800105ee15ac21c802b1b662d04229865104362cfc5d18187176e01160298003180a300420c86b8805700ac0228b31164631fc553404580022d04015804f000610ec194856900ba11345ca8b0b03de015c02281c109b612b465d405d80ba2c2c57e8c7f15410176001800108720ca42b6856b027605ec2da8ba717321af46ae84ad1085013e14582811412281450d844d03ba288c1b681c9119a11c4471402b809e00ac5048a05144605f42da402b88c60004001865100a6001402e85a100f200ac03281ef0c8a2cd2032ca430b6a297202ec003161e2c4c0f78c05147d013e231800300022d043288455009e001402e8b0f163607bc02b841c80bb000c02c8b3f0b422cb202cc0010872015c0f78abf13ca2d4202bc001087200ac50f8b4c809f000421c8a0d13ca27fa019c821072d00a66508000800b01dc145828d05021e740c38184800700042498329051609e40dd80010652026465d40018102000c52f800100ee00a41ba83411a9d000e001808114be00040148005082e00cc5938b0100a2059432b81c1168a2daa019c029000600040408a5f000a2bc469a863d06d22be40c380d5062500165b18b31161600bc20f834d00b20c02001c005027615ac2b6808105f2000c5d38457082a10dc2ee4003800a2d9c0408a5f172a106c179802906ea159c2b4813b098210f40198b0f15aa10dc5d4800309d6362443188610c7a0f144274033800a2d9c0408a5f172a106c00080510cae2cd2002c0330102297c17c800100520dd41b0856b027607bc2198751000a39bc56a8457009e0d3c52a8a5d148628fc20d8158809f04ec040843315aa297c0008b6300ae2c9c58080510ca901360e480448067000403b808114be00a41ba834100520dd41b0883b0007000c0408a5f000204ec5988b3502fe10cc58b40038102297c17c800100520dd41b0856b0276061c0bd8b9516161d44002845f1cdd0006001800114be2e1a000c00300022854001802916ba2de40198b7d165601340658a4e809b106c2448147009a2e040b88a808067000c5ae841b00520dd41b081ef000a293c595819b00660d3c31186171a6a16b431e82f5150201340b88b81087a1192026cb050c3e1122000c001009a013c02b8065027615ac2b682f9174e115c02e841480cb0be4014856d0ad604ec0f7843315aa105421d845714ba2ce42248b1280af0be42b6856b02762d9c5b5843308ae1052027c02906ea0d8409d804f16ce10cc0028ad5164e066c580817d03922fda027c43d0052106c232863d1a6a188c1cd86b9197e0292026c00105f200a41ba83610ada0a2c2b5828102762e545b181ef0866295456a841516620d3c5858457173207740e488cb062a2362000c04d00ca00045b180c5150e032c598814714a900060008b6b082e013c580844308ca18fc2f88b27082e015c0be8a7d168a02fc0e080e71495013e09d856b0ada0be422b8415086e2db420b80671c2e08bc5a18df916de10fc27a83f0800304ec0008ad5086e0e6c59d8baf02e22a440a380cb14c10006014834d09260be41ba83610ada15ac09d807308ae105421b810b000205f405440018886115c20b856d0ad2119c31e8d351832000459e804e80e72c4c59c84eb02fa2122032c04d05f215b42b5813b1446284422b8415086e03da026c04d141200a40268a11069a286c20b84c109260be41ba836105160a042b38287077e030c24484eb11ba27e442489c103ba01043ce8d3301062d4c06e8a2704321424485404d80521304249837506c2013420b808b09d6073c1a6848900ca02fc039843707362982032c84909820a2c14081e1066a23740e58064839f105c260828b0502073c05f81e114fa0cd402b8b00839f124c14582790376292c1a881a31131022e0458437164e02a61cd8b3a811700ec01484c109260dd41b082810ad204ec56a8155164e13ac243834d1386237426289b480e7)) (q (ReplayFast.packedGroup 6 0x44011814102760384111442587b63a3220fc3d707aa27521d8c4990762163c1d683b91a6e09d424843b184e209f469b83b1092110761ba8d68883714fc1f941138222044c013805f1d4510660f0837103b5105e0e98698882b0b2c15382ee87e31394090434587e216f20cbc197068910460f38d9687870f0c2c6440d8a7e14ec18a4407825e254217cc18f05f10ffe0c78d4705f3076c69082f903690fd614b805505190fce1ef858887e3343c6be43ef852e0fb63a7811687d3113c27f831487cf15ec1d683b50b1a348c0af43c786521e341b243c585622a8c31a8d3709420c521e1c4551a6e122c18e43bf8a660a121dec48b08ae0c521ddc47b0aad0026004858081e7002407943ab80122aba1d3c009156102ae00480aa86f700241f643798012111205cc00901710dde00485d4815b002405640f1801203c21bac0090849020e004808282bf00240af43718012191a1b6c0091cdd0dae004836a86d300241d5436780123a5a1b1c0091d3d0d86004849a86bb002474e4359801239aa19ec0091b7d0cae0048db2863b00246ba431580121052013c009004d0c4e1ef85310b110c4612a8d64861b0c6c125816a860316741cb42fd859e16420f8c183033e07c217dc00901262b7217cc0090866191a17bc00f1b9d0bd605b813285e70e5c3368d7c85e302dc16b8d4685ab0b5c6f342cd87b61622146c29714d90a1e16a858e82cb0b3c0b24281871e08ea0e9ccb103a6060c0ba8cd8847b11ec2af423b88f613ba117c2a1022d05be145816e840f06040ba818317ad07de64b8ca502f62f3a0e9cccf02f2339a009c2bb02310026004801281430a9c05041cf8342302a0e5ccad02fb332c0be8ca28393027c4514189813e196a0b7c001036d059615582ee82af0a5c1f14149854e034a054c2d90151051e16d8e9282730a9c12c8818805300a467f413584ea2062091cccd19ea05d466f40d384b20bba051c14503ea28f2033c2b1095615e2012c2b11ca5004e0098735052e045c2df860b05c61dcc15b82bb05721c0c012877a809f05140f58ca4804b08e4345401b831a028c0e94013881a101c1ff84110bb2034c012801301be013c069871900ce1c9c0fa801a80cf095c3ba402189563a0a00dc04f00421c0c0698719053a101c00d801300ce08243ba82570d6e05bc393815d18aa06040c18bc518b211ec03f406781a62a2438c404f809e1de415580d30e320a7409a8067095615e408b8adb0b7a343c09141358dc2019c0108703031a013c3bc82ab01a61c6414e8ad110320bbc3a9877b05660b241a1856503ae1c9a091c81914de0bbc3bd8727059a194c34540a989a20782010c0a90d6e0aac069871907fe0094009802102ae019c568875301aa1b8404e8145011a037c5f740d589560dea069c77504b20a9c012801301c202a4045827b05dd030e16c84868143094c320408b8a260abc113408183f20b5443340559a3e045a029c47b09e1013616a86b08013030c029808108f60024098873a80130204029838b00120f6c085804d052e3a3436280550e12045c0f48e3480ab0acc15b858f09a21c22004c2dd01020bdc029838b018611ec1ff841101aa051c15d800907660ed41e583c90a3201343ad8b1d063a098437585c504c500260298081018611ec026878500a602041c582bb05f20bdc19c80c308f6118c20383ff0036004c0108e5f011605541f583d107b2052404e81651c36031402d81df02b6380411782d103c2062c13a857b15b61d0402a80090d21015634d831d0d5900261038135052e0aec2b2807705e20bdc6ca82e30c121834687859d0c02178c09081231cda034c27b818900aa04e40f5800901421b6a0b2c0530102030c23d83ff082234dc2bb82af0a3d052617d82f71d1d051e17d82f70d9201343c583cb1cbe022c377869703d60ae44428e8f0ebd035604080530716030c23d840d080e03541e5808b07d6137c1ec876f0036008405e87650d221c1c26280a31869035602980c3010211ec026878480a7006c17d82fd01aa159c1e5808b028e2ca40a48053078e0f64098876f02ca0b1c38a8731030b0a7453941658cfe1a0c0acc29d14fd05261de859307d5051e061840707fe11fa045c3cb0ace0bec17e808a82170f2c07bc3db07d50356026877e81870be417b80810c660cf2040c0d501ee02042b380c281ef006c2c940d581aa0fac1ec874881cf0f641cf40d58796030e026874c8117043c04540bf8596366a054c04d0ef102961e5808f87b20faa045c3dd078d020617d82fd07d20f9c1e34079892601ca032c607068501761538b2e80a316f417f404f80ba103420383ff0822019402880250026038463c404d809e0132039c6cd0bb5013603c8051009a01cc02e407980a201e2026c07907d2013203cc2f71a0d01ce206840707fe1044032c38f0bb1014602e837505f20bdc19b807308f601e4028808100ca1d5a040c02500260bdc0708c7680f30dd417b82f9066e01cc23d877480e70dd417b82f90672019c039805187920142039c025002603842b7840d07fe0bdc25a875500ca31d4065835117e9019e206840707fe10442ec405d80ba1d2a032c34f069a188202ec2a5026204bc3978687057201663a782fe80af141405d40538ad20f6c68e405185f60bdc750836309260224310404f873602ea026c2f716e2) (q (ReplayFast.packedGroup 6 0xaa4517408184aa0202056c27d015905be13c816e833b0a840ce42eb85a20dea056c28b01590ace1ef840d0b1909361ef82ab059e0f0c6bb420f859e3a4a080c2b107c502ee04c8446808f093409f8141008e0aa41078493005a02ec23082eb055210f205dc0bb02621dda05dc13f0276012e15481b50112083c2498620808f093409f813b0096083c17482b1008e04ec10782b10e7a04fc1748a770175012e080824d027e04ec222804b04e20acc21d404b892600b409f814108c2117402544618ace2a7a025c04b05220ab405d8461056e29ca230c01f0e011176255801f0e0212ac0f486c3056e124c002444589260934222808908ba188439e445d89561cda222c493049a04fc09d81b505620ab439e845d0e190406080824d027a04fc09d84450552103c05f444581a61a0423084450e79118609981a50e71111609e813b0ae619c42e581d70e7e10e602b87368203093409d829708720ae436b860b0ae6040409f813b056210ee0da8089023110e609f8141027610e42b382b1041e06d42498089005a2bec08c4439852e04ec06986930ae6182c171844500ae1a32207c0c103690fc615d8004849b001c368869903d21b8c36580d304990d5e1ab86d6839304f409f81c8849b001c3688057088a1bb433c824d0dcd07260ee81db09820722126c6dd07ae04f40a08297140e0fc436780eb0a720932025c40f080204fc09d81b50096083a0e5c13d03960fb4669817919e50fb60ba818319b90f8e255820e80af04f409f805681ab0ac406a4387827a04ec0658770849b0b4412841a5965210fa080c01f0eed02ee023870c80af0b640d24047803e1ddc53b8716803f093402b804708c6040405d813d02820fd400f838704e209242a18786870f0fd41c386cf0e5a019439184170e510e1e14b841307c5073e16986e48177118c02380ba8203118c02380bb08c6015c230404780ae093421f8439055a011c37481cf020222143ac83d904fe1df2080c6e903d61b0a023c43f00ae10e41568271049a3a4c02383f50dd9011e1268057087e10e413882ad00ca0b741ec8e93070e04040f5804704fe1aaa1c3c46700b30f241c383ea80af016412683ed0022008c0708057087e050409d822b04e23a4c232843e80b3118c02c82bb057210ec34782370f0d016614b805888c709341f781cf85720aec15a86930f12073c39543ed852e10fc12a872b056a0fb2224ce8107d510ee1268463087e0954298855108ca1cac15a877d049a0f64008802304fe10ec070844888cb0f64008802308ca09fc070844907ea119e3ae80650dd911961fa878088c7118c1fa878688c7093416e854304c11186156801e849b09343b540bb88c202ea224c1410276388a126c767049a0f6c21f846304e20ab42c6840907220f6c2008011004604ec20b83eb0f5a370407084650452154c22444658a9e13c2231c391087e0f6c20484010022008c0a0813b08720fac6e080e104561554224c4e30e8d011e09e813f008e135c0ee41018202104e181860a803f050409d801e849b1dac21f8409027a00640118413028209342a68255087209c4123812f020510ee37486c3063e1d62126c76b087e093414b87250eda281c0978688849b04f412a84490499105e1ed827e86af1824687859d03ad0bb614c86d6844310ec134866683ef0ad41f741d78cb624d473e41cf85a604f40a080fd0441069626881dc81a704f409f82d7089d011e38286e303ce1cda003c00704e20bac21e404386b61b7c2de4031898213b2003c007008600c420084130ace146c2318bba8063001c021843f00621ad2021c00704f2034c35f8007006304f409d8b3f163e05d457a401f80ae0892003c011027e00640a0801f000e0aac147802d0062124c2be809c800f011c021813f003205041768006824704f409d8122808f010c02386e3039e1b9c23d81a4839f04f409d8416834b004400c807e800f001c14740478086011c065813b034a073c60681a5827606940d18cac808707dc021411397a205ec6514043827a004409f8019028204ec14782ef00620d5c08980890d7e043c008801904ae096433b86c30d32010c35386a50542158c197818d0586075a231c78308c3142438d4047805a011c691444f816e076a0e5c13d0276072a06fccb319d2067c6094047854e04f400880190276113c17681d308c207dc062807f06660cb4011801101be04f4231814518ce305c62d8c57008e31a2231c13b189107de22782ed054e04f409d846303ee2f6c0bb8cce88c704f409d81f70046004406f813d02ea06045e2446182621c5a22fca250ae9117651285da889f04c435a4449827a0064011814102061814083423b871608ea222c2b905761a52221c1f50ccd10ee21d857088830e441f5443f826204bc011801101be10fc386867d102a16f42df8d0f0c1611043858d7f07aa1c42220c3bf051a1c7221fc43f053a0d6c2df860b0882142439e86d70d2511062008413087e148463d443f8882110c14e81170b7a343c224843f071a03242828743158235f439084450de911261e583eb02160f441ec876d1afe1c943b0865b1afa027c37f844585a23a8a221c12f07961a241ec83eb071a1a12220c71307960f641f5838d0e1d10fe1e5840f080215dc7318391070e12e221ec023002210e406f8c72887719ac2cf88de8873) (ReplayFast.packedGroup 6 0x17561f182af0b6a009c1d785790946012c17581fc8b370a5c21141cd8586194c07781f50b961734379859b0bfa07322dac2af004e15ea119c5130dee08b42ab85350095084e23d8ab4837b1bf41754137846e14ec29f8d8505b6051c08782b1078a08cc26c8579026e123c1fd861d042606f2119c3c505b60f8c1198067086e0aca1e2c2db012a024406083c48a2f0abc28b857880a70e3c0294411852a1042119c529037107360e682328b670ad415b88c08b632b942d7c6f70a2a00620e7cad3112501ae0e780fd00d6209a01ec03d0615136e26484da88a7132400c416d82da397422984e888d710bc115416f82de0aa423582ee89b70b3c15941e388ae0caa09bc4db026e078a2d6ce9b0af114ae1d68dde87430a0c06e833c862f0f7c327417382e60e8203ac31700e90f0629583c08b4b167c1d145a194a206ea0bcccd319e605e465643c18a6a15442d04337866e169419f439587820e522d2c03d0869168626c85788b3f31441cf45999bb206e2195c4ef0882137a102c24f068102fe16582a91b8602fc1028d291a4e226c19542058596063c4498dc3002e08122c9c3af0a4239441cf4591837610cc0da439587260e5430e80188b1f07d410545898a261624045412389de13b423781228b13283c6c344a187be1284258837705d635ca2c1cdd11b0d160626c822c8afb0aec15a87ca8ae70f7c43743f387e634641cf445d831e117219cc33f067210ac185417b97ca335c0bd8ce48aa70ddc04145458fb225d46be88c682e305c4128452985b6127425382b284cb07a41324521875e2ba2128c1f904a1146e0fc8545001108462ab821d0abd0006000821081730b5c05c45198726140a0ffc1ff08c113f60ae823283bb13442eb4045808a131408981dc89ef04f40b040e5802e002c07244f5822613b2273c5a51029036606c81da86c30ac4255836100cd0ec626883b11d1a0eb40b0852f0a52127c0258a62827718d409d449f8276127a172c63505ca2a8c0af852f093d1396294815e89b312c42508018840b34a410244d787a6108a263c2bb056a253a262c56b1acd130e260823a89730aec15c87fc871704f411b40f7871603da25bc3d5092112d64758d7d1395126e1548a6e853f142414f44978716014a248c2bf091303bc584448787920dfc07b4485866e116c271447f81de252a239c52f0599070e2e585cd0b3617f40e1446982ba07a46674107892a119206cc0d900de041a233c4550ace37dc09b84d9045a07e42c1443f8a262c4221cc23d08f613c46a884ef08aa048a20ec2fb073d106e2ad855f09da142c237804a881b11dc27844098a6621bc1db82010212148c26684c90096298c00c4201840228021f3c567110e08b41578513075e0eb4251849907ce04ec13d85030b12133402544018a6a14ac00c43e389920ec21e2c3e101a604aa1dec47b0abe072c6bd43ab899a106a1d3c4cd062502be05980af00210e1e0ae809a86f313b41bac50b02250db62de811686d70a5c71a835a86d30ae41f7436787ae161205cc0b902550d8e4fa8a77123d0d860c78a20846b0d6c369823486bb246c28489f086b306540434357816e077a18ec12f0fcd001e00383e28223001c088424d800e0932159c00705650c56003841c85f7001c1de42eb800e1032172c0070789075e00382fa81e7001c07941cb800e0eaa0e4c007074d02ae00380aa834b001c175415f800e0de205cc007017103c600380f0827b001c1ba413b800e057a091c00706d9044e003836a8203001c1b440d3800e0d9a025c00706c5011e0038360804f001c1ae4023800e0d6200fc0070639006600383148023009c003c011000e011c39b40078022012c080800700321ce2008c011004606940708c648033034c00f8011003201fc23d81ca81a7007c09e813b0ee2007c09e80d302ea06045ec40d3803e04f409d811280af060c62c404b8096011e003819b08ce007c02383868097012c02b801f027a04ec65a817519b5015e0e487330392048c21c81230392015c21f80d304aa1cf438f873f05821a0407783d71611072602581a5834a007a091c04b003e048c0d2c1eb008d048e025801f0de2079402340578096048c00f84090802011c0e581eb03ca11fc02b86f08247012c00f804703d6079439f86f101a61a0413082d10391012e632801f081204f409d8ceb034a098c10e81cb0ee2048c6ff804a834b33ac00f81cb003e1024200813d027615540eb84810ee2069409141d798ca007c09e8019027611ec7128770834b0ccc025c39b19d9007e00f812f0d69007e00f804b0d52001c08086ba809719dc09e829700961b1c0d2804703ce0d5c34f41a58cee012c3638297057204f417286091a1e16740eb869f05e61aba025c01f0096069435a404b80961aea09fc38d0215012e00f82dd0202015c34c869f03ce33ac3598d8304c1007e02586a9003e04ca025c6c3027e04ec025800688cf04fc09d8e15000d11960468611068505de66d8cb502ee2faa231c3d904fd117616b8460888f00b414744459cba3a142c4444189de122c278443d87b2110221dc429084e15da1ffc00f0016041a088c11106b20a221f4c65106c900a60148cc687c70b440c781db02ce159c15883e306b2044452943e38562159c168818f0512359c1ff42eb84aa0baa1e1c0010cb905060a083e886f7)))) (q (q (ReplayFast.packedGroup 6 0x7d407782bf032608d4515888b0a4a084a0c9c8ad02cb04d4096804f032e05940c981990f72135448f419d9be2282a0ccc04f026a04b40cb8165032607d414d8199045e16f42e08d0f0bf2194c20182088333028c42e419381c60aac1078acd13ee04144898c37028a21420b2c197015604d4027812d02ca27cc11785bd1a1e194c400416581c604b40b2819313ee0414150822f12260b9c0fa88ef031a0af454d826e832f02ac09a8ad1009e24f447c82ab12a6038c046882f159a051449b8bef08f6014c1c780cb040904d609a887f009e134a09ac04f026a23fc0fb88f8826b02ac0cb8135009e24ac0fa81330536038c280819903562624160819d18c906ae0a38978833315945528989034203c42518abc832f261409ac0ab009e065c14d8135148a08ba09ac35b0b7e182c20888bd076204d4534893d063e20ba0cbc25d01c62aac4a982b503ea067462d404f8156013c56388ad158e246c0cb814505362b44563822f0b8617042f285f9041208341368505161a124c0d5808d1375065e5638858809f013c43f88ff1072051414d80ab032e066409a896b068611cc2e18a3d0bca09b40d5849304a7014c4b04199930a013e0cb804f026602dc41388a6826b0f342548389095e0de42bb404f852a02ac0cb8135009e20a448f81eb0576145c16f404f8156065c0278133016e209c071885103d6051428f8c47064a39d428e8c5d00a6318c5f883531335013e48d826310b207ac0278daf18b5065e0cb88ff10fe20e40a288c503ca063414d80ab034e25ac1e684a90aee141456c4197862a094c2a080ab0812066428b81968a3f0f3425483890aee13c4071855518b5066628f88b6832f066420881968a8307ac0f3882484a70c54477891b056e094a18ac87310da206c15b831484a7079c1b540ab8a8227bc45580ab1306163c2a4854113de02ac4c188ab04a607e4164812d0ffe08bc31885bc8b1f254409684d50ffd1526055898313d622ac48c829b05562b3c566854912a207d4280454984ae2a4a2a0c0ab130627ac29ec20f13b914be0718c728a4734b473c44d58ca613542e54407802e002c45040ab81560fd44f7405580aa0b7a055c4071372148c05589ea8a4723b4455851f8822145e30584d58b7e08ba201c1450f29065e15d88f282bf0f5c4f140ab85b212bc20180ab04e613540af81970031135628585ba8807100c26a849e880f27ac455851f080e27bc15d8516880f19d420385168a3f22ac3ff82b90a2f0c7c42b44d383ee21da250c7af09421ee21f1c9490bee271a1d5c02702121ee21a2c34512850c560f4836a84bf0eac2ea410987c6097c084854106290b963ff88ed05e6273a09dc5ff070d030e16c82e5075a3a1c2c684d30275017e0c782d90562001c06080b500be34842c884c509b2057c0b480c288e7023443f416189a2058429785a685c311d425384f080630adc0f482e0800b00c4002413d827a0a12233c4cd08e50dde2be831e834f02340d38342826f0b6c6c28237021e1bf41bb813708cd13fe4098a2083ff063c16881fe89ef002c05e442d885a08aa235c599050611aa21dc5310599005611b80150a9110a629982570a460b3c2688a6f04e614d212fc3e30b6a0fe412f43158a7a04f4025851685470284099425f899a0c52054c4d1015106a60ca801083330a4c16f40818b9a17f41c3404d8a4601342cf8080810b125415181a8804f08dc2558067004e13e4214851e802b36142648239046e0b6c087856909f213fc033828f0332021400a416582ca0ec412f413587c6134474684f7075a128c21d84e880430f8c01084ab00ce0424214813c815302a432c8134873b0abc289822d04aa07e41ce458985b60364076443780ce12ac1f182b10266009c11b85ad09f20064214c437085217622c0c2b711bd15fe26885230c59005600a80ec89fb0af427e402780ce0f8c11b8d8508aa009a2a9c1f905a6043c2308191055a187412a85130c36283c08080f3185514fe2ca81128a6b157c125824908de180a293c2bb056a2502259c2b90a4d12c622c886901ea03ec1588d29029d12861688db688a30e3c211c4cf0b1d077e0ef80c909dd0a2615d880e8063108c2498030829b189c2de408385b20f7c743858d0a7613542b3818f0562020c26c8a8281070ac416c818f0c2611441da802d0512124c04a82e90afe020c0a6850f02bd114616c818f094228ec1748095029a154a126c2ab145e0b2c0c780670956093451044198c261e8c24984b1005a12cc2ca8023016a1062126c4ab0f45074600380c10bad06f615e815d03a1064e1ef82cf0b1a14fc6c1820f055620642ea825e82df0f7c167858d0a7e14ec12683b5037a13640c9816e8783221c1d683af04b21bdc28982ab0b02052429a827b0ab2162422883a883530d0c04681a8873f03ac584433d8556019c25585f300a60cf413e8a20867b019c2858021075a0ebc31a85f305560bbc54283c103260e7c19e84570031151e25385468bb70aa412f88188bb306e406684f08b3f116430145218556144c11685f30292096413d839c867b008437d83af075a167c290414f804613640dd81b903260cf40a7801882e705cc1cf458f88e213ba1e0c2b10781087e14e858e8003087c000443f84b210fa2bec2b90af9175e1588d3c86c317cc1b042018a5a0802203c2b5080d) (q (ReplayFast.packedGroup 6 0xfb40bc40bb8a1a018205ccadf0bbd02d616b810f031e0e14156853f05e102ce67889fd186501861c08423008e018427a40af8076330a04ac1a91125024614180d880e301c4716866f06ad022e1fe83f90a99006e0f2801a810735040b9407b8bd606f203ac2f3132501be37b8531074e0c4c26485af003211d42ab406783a6178437c40618702103202fc2db104e0c5c2a180fd02e100e61c48099095a0fa405d403385860492013c4d109dd00961c48a64804339d46d484e8802b174c21a40118f4a100c3dc400d801a13da005c07d00f60042003c01502c600541588567000e00cc087800b031e0b5405b82d708ba165417c81db0c260254011845900de136405c84ff075a2baa005c033025a009400a8007001617cc0108c64804b005400380330016154c6f2816b0be60094041802100be13cc08440258be604da005c0150066001c15885670dfa002c2558067004a204c1d783ad00c2009c0b6803913be022c13e81bb0122034c06e8023015e033406584ed09e201d422684828117043c230808b0322034a045c0dd015e04aa01cccbf1b0e06dc0dc827d0115009e03083f70322009c01c4061812a11f201cc19105a60eb41d780f3074202cc095402785a632fc0dc809501e6009a005c033004200e413080bf13be336c1f08d411d0a05ac03783a90016035c63940398042001c00a86fd0066043c2b381f905a600e428789df0a3603f4125821d18c900e60198015000e1bf40fc810f05620b4c30e838b0ace0fdc0c880210af215ec0d783af075a33ac11581090072090412183350752277201cc2d302f21dc403080390169042641c80d587ea2172013c1f9043a03846158027048d030e1868246817f017c041815d09ce20e205ac0f304a1022e060812a80bf017c46240839256017e2d183ee8067001c00a82b10ace04cc019818f082a0b2c20c4033802a04cc019800700be17cc116843f078209640a4814b197606cc0828ad704f6022c070801702d632345fc8c8b191226e41a78c910192033c60d8bcb038e1b5202fc007006604cc02f89531002107c0778d7f0b9617342df85fd11de216413384fc80bf00540b789de80870a5c40a8d1f006100de22a801880670a8c0034027802e0c6a010c98311da07a442b4007802a009c010824d123200840138015049a04b400382cb158e030c0c782b10086017c0fa829d00661e5428080370286103c05f405f8f8a20bc1ad80370b7a02fc68781888087255c402803383ea017a003c91b0066001c0138021059600540c789f3008607d4400805f94b62902021c7c514f62902019c021002a020c4ef4007804e00841658015031e07041588567000e017c05a811103fe13140a781690066128434e891e8067005401380210596063c00380b5022211840f982b103fe008c0da81431479008600a802700422b1c071812d00660cf4020c10515ae310a019c0e312322b1c4a8803313de010402187ae80830a743ff8565039900ce563820f059e041456b86a3153630ec61c829d12a207d44748ad7038a05740e183e30f290086013802113d6246c00a85db11de208c00a812d13e6159425582b1006607d408d40338f8a0d141ad4021802a009c15882c9004200cc25580670b5a0bbc1fd84df00ce12ac37d84ed071e374a019c027025a0b944f78021802a009c01089ea804f0054013818f006623fc4c283610186262402080071256035416a82d703b612c44bc40d580861f52020c09f016e1f5454c865a8067005401380330266175c06a804103a2063c08780b705ae073c22e4033802a009c08480c3006629a409a4109804e04240998015031e0b5405b82d703b612c44ef4109804e00cc0fb8015031e0ac447c818504d216a451e810f016e11740a18589078a06d2019c01505ea001a013c015004e00cc46281090956094c47f892b002a12ac0fa82bd056205944c4856502370a7451e8117028616f451981b6821300cc4c140ab873208c2019c0ab004e00541588033021212ac2bc80530a0a0d6c2e085f9043e24da084c0270b4604d2019c02704ba14ba013c015023612ac013805312c2046c00a80270956014c483811b002a0a4c2558067004a0eb4282813305a60d6c2e085f9041a050c0dc8091012a0304079812a804f005408d80a70212231447f87d5004e26244b8803306b504260c982bb021205641468609060224320c9c0a7023600540c982b7030a0eac48f4193802a23cc01387ae82cb10dc00a411b9306046c15d8135830a246208dc9eb13de15cc4ee4109830a22da055c8b7009f0adc1f740158156005402782af0c71005600a804f0156042411688a70dee012c2378232821322b400ac04f0156005429080ab002a013c1f3839d021225ac2938295102a16fc30582df03d6211a084c109002a046c16080ab009e08b425184990a2604d437b8401009611bc2ab413592f20c7c428411b8156013c1168493073a24ac23288bd129224dc37b8451009504260558015009e0f9c1ce89bd011a0a8408d85bd1a1e0424096898914d20c7c42e410987ce0e744ab8805083e35fa00ac04f002a04b40508109100213544a94109809e02ac4ef825f13e500564c2801505760a5428b82e2802b013c09980ab021227cc1578d8504be133400a4109809e02ac08489f2809f02ac0278135025a059443988770f4a) (ReplayFast.packedGroup 6 0x3060038955054e216c06080c913ea031c40c40c9800e03bc15f83d70ca617342e885fd0ce6032429289f104b2157a064c007070e026c2c288f102b613040ef40c784b227c2060c00713e211ec4d6409787aa2c22030c061012d02a616783df1cf616342608525027606f2030c06112a227ac09687ff0152172c329853d13dd02a6181817c812f01844a881f71305018604b813f00c2260c0be80a901d606142dc8269155228f40c08856812f025c06087fe812f07e404b89eb0cca2772060c0a700c3001c03040a9827e02a43ff80c100520d6c2de8d0f02c903060be813f0442260a054c13f025a260c1ad81590b7e27bc30580ed0b0202dc47640978152260c04b89ef13d609540ac813e8153095c4f540979b062772030c12d0ffe00a44f683030b96059201ac03510c900ee0c9893a805304c401480a1012e14e44898097005214e429b8a6f04ea070c6a28257093604b403080a101521e943ca801100762a4a054c53902be278c29c8525058e0d6c2de8851114e271c687859d0076051432d858506e632ba04bc0a1123604b4400806113e600a429283070ce216fc1ad40618052150c29989de8077066c73a8da91b5e14740a8818717e6068c62d4029826200a412b8007007627c2023c3cb000d00ee014813104ae02842b7835d097e038c63d40358a1220aa014c0a1006a04fc01a8131025a00a4050803b05a22b3c3ff835b147a16f40f98d0f049603ac4ee8a0b05fa27ba01dc131000e370c15480c11a42124c03989ec806b04c4003812d005204240b4816705a202841bd858b05de0084139829104ea092c71980eb019213b42498035008e040c282803b123a1ee448f85c9141500ee00380a900762174291835a807728dc42d803b0f2900d60548035146e216c3ca885d0077107c04b40358f72242448f819d068500a605082d106f604b409882ef055609cc12580eb0492076401a802900c21344054803b146e06e2054c8af0f4a22c46aa8097858e2c2201dc1510a3a00ec73a8da901a20e3c0c389ad111612544cd4061826204b4030815102a60bdc6c18d2680c312ec50181c5162a0c9c06780cb027e037c0cb8896806b03ac414879506b616f46878a0b10ba02a442b402985a20bbc1398249014206ec0e1837b036a00941c484d10696092c155827904ee04c409681cd0ab6025c0298061077a11ec27d8e2d07ca00a4063837d067618ac02d8d35006a33840c18cf8812f04c416882ef04e6092c12480a10376070c1bd81d9036a04b41558025039a156c1c484a50abe138423a8113012e14ac55c81cf19ca338c618836f138d025e1848637012e03420e7c52b06ca2ae406589c7039e07441b78ae3198d0746657818117c5073e61081811781073625f810300c226aa081c5190406040a0dac2ef04e6092c098812d036a29946ed8da9070615644d541b581d606d46c1813f146e229a0dac4c1039a28dc0da41cd8f4a1bcc45841898312207424a8860838b33a468181831965070e1688e58830f33a46818183030e32cc01d8be88377075472041b9923a21cc0328908836b1ee4379891e81bf037c59041b39272258c15a815c835f06bc46282c5131106be15d82b711e506ae4d7888b058218041548618835323fc53b8986834f0ab40dc846b036906662df8aee809f001c4c3804f11e1064615b819080eb1f6403a88c6832f33ec680834f1825064e07787e883230ae43c7418993720624098896c831306241fa89c2831306243f689bf136e3a5446e88150b7a343c6be89b4831304bc4dc417d800e27b20bcc95503ee261a0b9c3d50f2105c60fa8208808f0e24023416f92d6019443f416b9b0a04b40a3826109a20c3c096814702d505b6215843109e105ae4c2895311de11a442c416591da35f44e74163918a35f44b8413f923204fc09787ba827f058c48088150b7e182c0b28163120220542de8d0f122a360c47d813f1afd0596146892082c704c448c413f87aa243a091c96702462632056c113015a0782091c123130e10f44bf412392fe25dc09f87db130e058c4ca8425119235f42e585bf132211ec4c383ad075e0e3408a835b022e022448188830dee151c09180530882100420e4163930e04fc3ed83b507660eb41d7897705e60c8c46485bd06b6045c48188830b8a24c407786f30986264209fc12f130d04de1e583ea808715ac2b68018806304bc09f83bf08f204dc23d813100621ec402188c91182239c2d980ef07aa2c1c40a404386d2010a0a7c3d511c5052e14c84b2808722e425b88c2806311ec1df813f0262052c0a7803107aa35f468786090086058c248892c82c70a640f48a56808709944c640318062010c4bb4031806225ca0a7c14f1011057614b8054829f1f5c018c299082600c20a5c47b077e04fc0a7814b0f2d053e23d884e82970f54418849110c104de09b82d91a9504de2728e8881bf037c0d081a317fd04d64e985711219049627085a081a70ae4069405b818a016a06cc1eb063e051413580d8823709cc57b4047808e13b2088c9451afa22fa078c2e101e101d603a897482130b4474540fd85720c7a06cc2a1034d009601c8024808b0b4402240d7875a164a069c2b70f69024e47b8d7d13ad009e26880270126109c24f40cd88b638c2058c349079d024e26884ec810f065405883470126021a05fc17902fa))) (q (ReplayFast.packedGroup 6 0x155c018844d1ae1018e298806f023a021c2ab821b043a3a54594825507be023c03183eb003e0f240758dd1086a015c03b80cb034e01fc2dc8958811f04741078133023a14c410780870aae2ca4091825500960e34243801f01d6374421a805700ee16e2043ce95087600c42268e0e80ff01fc47a814f029501fe03f81e703d2207203fc2bf02b901c640089f307ae12444a9402b834210840e381ed0bde17b432484dd0055018e1c6804a803b011c0478006802f007400b80bc80af0d04025403582ea015a011c3510a0d00561618b08802712fc01a8c70801f0ca457f400585ae02dc0978061000a209c43480fb01ea003c0eb8012801f001405b82d710d203d407d812f104e01840b5812d001e004e025838f01a201f404a400f800e022401180c914d20462002c12f000a0184005c38f0095001609789df05ae02dc00a812b076e03b4096812f00c2004c0688005016a018c267897900e2002c007801703f60374043807f08f6158412a80d50d4202fa043c0d11b4608642b0400b816e0b5c00a812b0772004c1ac800b01a101c628a850d0159002e005804a800b04bc096897905ae02dc097801501da04ac03889e3057604bc09680c707a200140304071800e2782009c071016e04bc00a80ed002501c6097812d12f1004e044801313c5018e0f084ef05020a0c13a846f08ea02b428681fd0b6e02e202ac33f00950056025812f00c2018c11c847b002a01540658071067d01561ff8d87025a04bc00380b705ae070444a8055031e096c0a88c5b189231b40f88bf2802b04bc030806308f602440b485d3025e0184031847b01220904122855d02d203cc0438014812304bc03082d706ae113c26781950ba603ca031c12f13bd015616b80b700c20154048806304ea0b5444a81db099609540d28229015e091407c810f07861572048c1f90121018e02a80b705ae043c44d809d112a0a2c031409d84aa06947334063821e0b5c14781950252226c03080b5016e0ffc025838f01760274068806301b602c205dc38f021203441e380bb0455042623d838f08a2014c1af84e280ab27c44c289f305760a6442c8061021202d445681eb00a904264c28159123503660cb8c0f069a3042051c33b0095020604080328097012c051896101b225a44af8167028e1f341df81090276259c24883d512b904ee02580a312c205940b340d98096028c4b080d9025e1f3206cc1670146012c1eb813b02120364248896681b3028c02580d88277059c051804b12c204ec0b289668277028c025813b0f9a0b1c1eb896112c60e444af8539073e007a09dc04b014604bc4b041138b4a157a051c1310276172c05180a1025a042408987e081470184483816f0ac60d6c03985bd0b82059c24985f9027e028c0848257164a066c6398daf1969028e030890702de158c1ad85bd02ce01cc24985c10bf204fc0518840827f0a74445849b055204240fa8171028606ac0db857f03162a34468413b8b7e04ec1ad8906827716fc05082ff014d044e0bc8d7e8097059c025811302fe05f41df88bb02b9044e025817f07ea235c15b815c8097059c0bf83f50096235c0f48844809705f409d811302fe0efc084804b11aa110c45a806f119d012e0be83bf021204ec0a981e7027e012c221887100de222209fc0f102fa0f6c010813f102a16f4687899f1afa1f7a09fc53107e60e8a09dc17d07ea26c40bf813b11a5044e0bf83f502fa059c0018b2911a626c409f81e7077e223408481131cc5054e0bf817d0722054c469417f86d20fd40bf831d02f905fe0be84250fc604bc0bec9a502fa0fd44d7857302cd05f60fb810882f30f544d0416f800e26b20b3c9ab02ce04c44b2416782ce0da43f24167825e26aa0b2c13101b3000c4b140a5858e0fba025c88d111e000c4484021875e2c6200fc3d90891000e025856f014e2ca4098825b07220f2c052812f020a397c00184ed09de08ec20d8021093211bc00f80e304e209d462d85a7042a3a1406c8c3d02b703bc41640d98c5e32040ba8c888097036400383910796000c1f583b70402012c23784ee81fb04bc00340d9800e000c27484ed0796305469b85550a9e09cc1388275066214d2001c003000d005600a84e28007059407e815b094612a4001850b01b20bec19b40d98796056c0b284a902620fac1ee80a51cbe2ca406c89988007059400180c501fa042c1e5857b0aae1584138827508aa36940ed832a8007056c25481650932128c07e83cb07d60f740528b2900060c1407181670aae0404082862f18820e6c61f41679652059400180fd014a0c64071815b0946397c28583711cea059c41f8207188a313c0bf8bc282cf318462f8c4706aa2f1a001c15b094603f40b283cb07d60edc594833f05f6142c6a882010006096a0adc0fd02ca13c207ec4e1182a056c2aa83cb1a6e09c4139854f0a6a11ec0b283eb014a0f740828b2901c6059c61e40d981b222244af80fd107d03663c987b70f9a03643d04167825e18ba0b2c391000d056e2888374827704ec0a9c1e9108504ee1df82dd0365044e2828ac0821304244928937025e0da43e14109826224da081c4eb00c1037e09780610a8605aa064c16f130d031e14e829711fd029e00380a681830e5c4b840a782f2029c003812d1005029e03080a7000e25540608007123a274c1ea8a991afd) (q (ReplayFast.packedGroup 6 0x5b451482fa812b11ec1c781e30501024615c828881170e3c27884ed08ee114a043c0eb0a4a007a014c0290029021644e887d09ae22a200dc01b00950196091888100ca25ba002c0a300090206060800480ff02b4002407b8192001203cc463000900860108004803f007c0024071826e0012037c467000901ae07b800480cf121c0024061859a001202fcd4b00090176212800480b3105c002404f877e0012026c10b0009010e13f800480830a1400240399b820012019cd3f000900a61ec8004804f0f6c002402587ba001200dc38d000900661bf8004802b0fac002401187920012007c3d707aa2732005c131000900260738004800f04bc002c0610012010400280290502012a002c029004e00140078007014e2b5c005825910a201ac40b80110fee244c45989488023001405b8804801700a40078007002202ec153814904f6002c23d804a801700a400584f10116124c0384011804e001c72e80a70016017400882a905de09f4092801b09e1004600380a700ba009c72e84c10066019a003c029001e009c00580050592126c12b80a10032375c07582f700b202cc0088027000e22bc037886d02be0052008cc5b000a001c0128c49002202440a282c702be2c2442d4025804e01e445b401984ae028432f80e518e5003e0138029001e0b2453782570a7209cc08d824901fe197a007c4c10052003c24984e10032072c012825900e2156200cc00f091600a40038019017609640a484bd037e10cc2d84019801e130400c8e750085006e0e98a490df10066014800f039213842ab80a7054a003c249804c801f1304014800b09e211d4237800f003600cc15485a1050609f4247839505de100400c85550a0500ce6d48042803700a400584f100a6029c013800501760964153814904f6006c0198525080e34c41d28dd1142d003e014800b09e211bc23a8053004a1bdc05d8259054e052400c827b0172003c2a7805f1a15009601280390087029c013805d008601bc4588877116621ca021c04f116e23e403d8042809f00140698145009e1eba013c027016a00a202ec0050f2a20bc054885c804f00a405f800b004e002402e80a709260bfc2de85c71a1e19ac14f804280e302c4053404d8a0a15d433086691a1e0b9c1ad8043800a247c47c86530f7100ce0388043000a06340268033068602142de81e50bce01fc3ca4071800a1e94436889f103603bc04040438086286446d404d8b96173c2df85e9068606f4423401b800a1f1443b88bd1286006c4174043800a021c3d74033800a1fac4d980ef006500a60208029014e00140384029808227cc0028801001200a447782f313a100260998005825a013400281af00120fbc0028095118900260048043014d013602680608167395c52684f0807b10c401e40a987ae1242051c37f07920ccc1f580cb077234fa04ec2bf080901e60f2882880df04b43d2406b904a22f445b88f3025a22cc3d7404f91e628e445e400980c204b400480a90ade06a40208005035e0024054856f030a0d8c45b809d009d0026020812d000a06bc004825507de2612004c10f05a607e4054812d000a01ac4ef80c301f2049c03c83110a6e14b4004832112f2013c037800b0165002630d800880f30cd433d865f0146033c03c81028147002c06880a3049e040a061c00503f20b4c06180bd9bca31ca035c2d300d502a607e812d130e01041fa89f4813b0e5c021c3030ce1010604e89df008204e40544027808612340134041809a04cc04e89df08520274071804d0081027604e80a9809a04ca04ec03113560f7c6bb84db071e11dc27884a707be3a346c1804d006220044a9803111de03bc01888ad01522162026c237025a037c4bc809d025a001402685a300de057204ec23701be277c00580f0812322c442e8145123d008e0cb802301b1023e1d683af1cd1017e1d683af0225013e02683f513a9013605e804f00be013404885f5018e0614047809d0b2e243202fc675130a19d402f835b0b7e23bc305858080bf19d448d804d8266013402f89de81a707940a28cac81930f64581401381c6004a060c13d09920a1a05fc029017b0014099408b8ab2022c2ef40bb8292096413d861b016a1274025847b071e15842af803709dd02de0af8b08816b014c02540b18a0a0a94057c6cd0ae902b611d883d092e122c01b823c812b03044c4403789f200da017c02f0895016e067805a80870b640b040098086002202cc2f71b8900c602580950a6200c42af83bf00b2083c12d409d830a1ee204ac09503ba018204ac007012a083c4c38059123a051c06988f113a6001c4c382930b2e200a04ac573028e025402c87b908861f1204ac09500b2023c0a38095053217d4003805905da165c3058663026902560a38059041e024647f85710cc2343c0b187d4811f088445b40878bee238203fcd7d109a06f444f406f8a8221b40f4881a80c7003400b80e080b3051c02c820f026501662988059042200c421d844d00de3a54707405987be0164298820f1d2a01bc749827b04e209f40a3843b1652021c04785570abe145403f8d1705d2018c10a408f8062113424085150859021e749827d04e209ec0378e9508762ca41df83df010e08ac11185150aaa345c22282e918c602fc0c440879d2609c413d806f087614c403f886b0abe00c46f1407f8436) (ReplayFast.packedGroup 6 0x44000804b002a000c0044001809600540018001001e0014005800700360074091899300ca003403a82ff029a004a00ac011001600544bd803113150056008800f0016006c4b9897b131e0f5401482c7008e048c2488b09131624b4075808e80230da4007c00f002a001c00888150b7e182c0ab83f50f8e013c405400f800e003a008c0070016003c3eb4009801625f2002c04b00ce0044002800b000e0022002c0110016001c0258003000900560038806802300440254013925e1f6425b8122801f003c025800100161f6404883ee801300244bd401180320044014400d801a003e001804a801b00340058974801b00344ec80010095003616e83f512e9002625c83ee800b279c3fc80a512f9000600180010016098c2974001804e0e3c00a8001001200146c28529099a13840074005804e000400484a701020ab424e838f002a0164026800b00ba000c002800d1a720bac242810508e205041308225044e07bc6f280631a8a009423f87f8801b002c013838f002a01740008059000a002425380810042000c03084cd09c2003c02b808301ae03141308c1718b631b4633846d18ad0026013838f002a013402c800100062b840df800900c2010402f823709c2152c13d8271001e10cc06b822a80130e3c02c804d0016000c292800700ba220c08b85bd0b7e343c2fd860b0a8a0174004800d0fde1ecc08387a6801b017425a8d83022202742fb80ef013603a40e388e48013024c4064005807a357c127800d01a10006002800b00010016013838f00e1000600b8007004e00b423b8081000609841c7800100fa034401f8c728003009c01684770102000c13084710116102c1c78001020a160c01482eb0726002401c832d18ce31bc5e4802f18d5000600b8027005a11dc040800304c211c4045840b071e007c1598001000a0cb41998022800300b423b84710116102c00f805f02820e3c27680370566005c01380810006098402e8ddd0ad20344015830b0002324c6488c8d005e2f2a000c30b04c200ec0008177009205ec0aa81ad03620d34223400184c2004c0198625042e19340d6800080570d2c04c815502ee00ac019c033032220da00fc38f09da161c00f402b992632246458c810056306a019c15b106e08540ae401f802e009c01684770102000c130838f08e2016400f830b00660ce4011c0cb004a008c01d4033817a351200bc027005a11dc040847100ba0e3c01a8237001a005c0348033003e38c201ac05d006a001c0064035805a11c4045853b019a00ce1c78059018a0ce2016c38f09e100966468bf91922323c2d58c1a80070e3c001806b00de00c423d8053001f174c6af84e2800700940298493005a0a04003800f00660e3c010847b000609540218505085e1544028807900f600a400f854b0766038c04a80eb047e09040c7804503b60a4404f805500b6045c2de85c11a1e17e4036820b041a09a41b5811f006a1e62036c7bd1416248a02dc3f108be15d448887bf0cc20f5415c8d8080ab02bc091405180861414007825500a6124c019800300a201540918905054a117a02ac051008614140078255122e0a5c02984930006117c4f4405180a6010c282800f04aa0a042608493000e00cc001805107e21fec1eb859a80a3048c15285750cd20b9c1ad88fc8087003c1c7847b08820eec29c810102da1212019c257004b014c41e842f00fd003e1c7800f00f2009423d80030016014c0038281092613040218431085e0b8402b83bb00ee149401981230ac601540288ac90f9e1f443cf86d907a6171c05540558fba24cc15f8055091100ce2be803300da015408680ef10f6250418f883480ab016c02a406d8f361eac18f87f280b70f54042894680ab20441ea89da80670fc4019858506ce0f4c3fa40438502014c03c800300b6152a019c1990ce1003e012800300e6149400382810982003c1e880330afa010c4f4832f0b7a343c4a78d7f0ff9010e2c280550ce100ce003800b000601b44c0400f800e010c007803280e7001c1dd8505004a021c044800300a6124c1f8829700e62532044c0030016014c09184930db1021e1dd8505004a000c02984930db227a202ac5bf022900960128007001f000c005805500b6003c09189e9052e01ce3fd8aed0ca5003e02d80530926002c001800f07e201b63e983d700d9003e02d8055001e1ff202dc38f087211ec220828100a6002c01081c90776002422b85af04b5003e007849080ab0e3c14084c100a6124c005800300aa014449987cb0afa253c029838f0392007c4a380eb012d01461f887c1058e0f5c0288d0f0b3a04841b380871251015609187c912b615f414b836d07ae343c2ce812106ce021c4a640258006015403b8025000e002c029849300b601cc0468089024620cc1bb8878811b023443d4089811a0fc443a4073924e25041f8893e80b7016c03980850f9e0fc43f9408581de16e2039c7f11592271202dc07302460a5c08b808d0b7a1ea40b988a48067000c0298281037e28a42a5854d085e0eea012c07900aa022402183b90066000c00582810652016c2608025033e220c0424025898200941e8806d052e131c16f859b0c1227343fe8173129d01b609187d3092224a202ac08908f60e3c02a80d10502028403680790cdd028623d838f00aa015c00180530502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22850 : (runProg 6 (evenMask 217) (s22850,get4 s22850 0) p22850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u43 := (R u44 (R u42 (R u12 Z2246 12) 42) 44)
  have u48 := (R u44 (R u42 (R u12 Z2255 12) 42) 44)
  have u36 := (R u44 (R u42 (R u12 Z2257 12) 42) 44)
  have u60 := (R u44 (R u42 (R u12 Z2258 12) 42) 44)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5304 u48 48) u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1293 93),Z5974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2510 113),Z6949,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩,⟨⟨(R u1 Z195 1),(R Z5461 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),Z6136,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2677 u84 84),(R Z7309 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4210⟩,⟨⟨(R Z559 u76 76),(R Z5604 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1735 u36 36),Z6412,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2939 113),(R Z7707 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4402 u48 48)⟩,⟨⟨Z1001,(R Z5742 u43 43),Z1001,Z1001⟩,⟨Z2068,Z6588,Z2068,Z2068⟩,(R Z3234 u64 64),(R Z4718 u56 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5331 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1353,Z6014,Z1353,Z1353⟩,⟨(R u49 Z2529 49),(R Z7084 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3645⟩,⟨⟨Z315,(R (R Z5484 u56 56) u103 103),Z315,Z315⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6184 u10 10),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2769,Z7497,Z2769,Z2769⟩,(R Z4259 u84 84)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5649 u56 56),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z6450 u28 28) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2997 u106 106),(R Z4474 u36 36)⟩,⟨⟨Z1108,(R (R (R Z5763 u36 36) u48 48) u103 103),Z1108,Z1108⟩,⟨(R Z2237 u108 108),(R (R Z6670 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351,(R Z5212 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5377 u36 36) u48 48) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,(R Z6054 u88 88),Z1394,Z1394⟩,⟨(R u49 Z2578 49),(R Z7185 u10 10),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3797⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5530,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1566 29),(R Z6218 u10 10),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2787,Z7535,Z2787,Z2787⟩,(R (R Z4304 u60 60) u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5679,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1870 u108 108),(R Z6494 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3043,(R Z4556 u36 36)⟩,⟨⟨Z1148,(R Z5812 u56 56),Z1148,Z1148⟩,⟨(R u109 Z2324 109),(R Z6737 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454,Z5247⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5413 u56 56) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6092,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2626,(R (R Z7232 u10 10) u88 88),Z2626,Z2626⟩,Z3873⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5561 u48 48) u103 103),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6354 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2867,(R (R Z7633 u28 28) u88 88),Z2867,Z2867⟩,(R Z4352 u48 48)⟩,⟨⟨Z959,(R (R Z5712 u36 36) u48 48),Z959,Z959⟩,⟨Z1971,Z6546,Z1971,Z1971⟩,(R (R Z3104 u108 108) u128 128),(R (R Z4626 u43 43) u103 103)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5855 u43 43) u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2421 109),(R Z6829 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3506,(R (R Z5272 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5308 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1328 u10 10) u28 28),(R Z5984 u88 88),(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R u113 Z2514 113),Z6957,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩,⟨⟨Z247,(R (R Z5467 u36 36) u43 43),Z247,Z247⟩,⟨(R u93 Z1496 93),Z6150,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2682 49),(R Z7321 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4230 u43 43)⟩,⟨⟨(R Z563 u76 76),(R Z5620 u48 48),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1762 u106 106),Z6426,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u42 Z2965 42),Z4416⟩,⟨⟨(R Z1014 u28 28),(R Z5746 u48 48),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u72 Z2072 72),Z6606,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R Z3258 u128 128),Z4730⟩⟩,⟨⟨⟨Z35,(R (R Z5347 u48 48) u84 84),Z35,Z35⟩,⟨Z1357,Z6022,Z1357,Z1357⟩,⟨(R u113 Z2550 113),Z7091,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩,⟨⟨(R Z323 u8 8),(R Z5498 u43 43),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1528 93),(R (R Z6190 u10 10) u28 28),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2774,(R Z7503 u88 88),Z2774,Z2774⟩,(R Z4270 u84 84)⟩,⟨⟨(R u80 Z757 80),(R Z5657 u43 43),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1850,(R Z6458 u88 88),Z1850,Z1850⟩,Z3026,(R Z4498 u56 56)⟩,⟨⟨Z1119,(R (R (R Z5776 u36 36) u43 43) u60 60),Z1119,Z1119⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,Z3359,Z5220⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5386 u56 56) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1408,Z6062,Z1408,Z1408⟩,⟨(R u49 Z2589 49),(R (R Z7204 u10 10) u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3811⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5540,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1580 93),Z6242,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2815,Z7553,Z2815,Z2815⟩,(R Z4312 u84 84)⟩,⟨⟨Z907,(R (R Z5693 u43 43) u48 48),Z907,Z907⟩,⟨(R Z1920 u103 103),(R Z6502 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3049,(R (R Z4568 u36 36) u43 43)⟩,⟨⟨Z1155,(R (R (R Z5824 u43 43) u56 56) u103 103),Z1155,Z1155⟩,⟨(R u109 Z2357 109),(R (R Z6753 u10 10) u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3460,Z5256⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1473 29),(R Z6102 u10 10),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7239 u10 10) u28 28),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,Z3878⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5572 u43 43) u48 48),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6368,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7638 u28 28) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4362⟩,⟨⟨Z980,(R Z5716 u36 36),Z980,Z980⟩,⟨Z1975,Z6554,Z1975,Z1975⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4680 u43 43) u56 56)⟩,⟨⟨Z1206,(R Z5862 u43 43),Z1206,Z1206⟩,⟨(R u80 Z2476 80),(R Z6834 u28 28),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3540,(R Z5279 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5312,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,Z5992,Z1341,Z1341⟩,⟨(R u113 Z2518 113),(R Z6984 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩,⟨⟨(R u72 Z276 72),(R Z5471 u36 36),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1500,Z6160,Z1500,Z1500⟩,⟨Z2731,(R Z7345 u28 28),Z2731,Z2731⟩,(R Z4244 u60 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5631 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1788 u36 36),Z6434,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2983,(R Z4438 u103 103)⟩,⟨⟨(R u93 Z1076 93),(R Z5750 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2076 72),(R (R Z6628 u64 64) u128 128),(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z3263,(R Z5197 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5359 u56 56) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1380,Z6032,Z1380,Z1380⟩,⟨(R u113 Z2554 113),(R (R Z7107 u28 28) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3741⟩,⟨⟨(R u72 Z329 72),(R Z5502 u48 48),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1535 93),(R Z6198 u10 10),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2778,(R Z7516 u28 28),Z2778,Z2778⟩,(R (R Z4284 u84 84) u103 103)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5661,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1857,(R Z6472 u88 88),Z1857,Z1857⟩,Z3031,(R Z4532 u43 43)⟩,⟨⟨Z1138,(R (R Z5785 u36 36) u56 56),Z1138,Z1138⟩,⟨(R u109 Z2315 109),Z6694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3384,(R Z5231 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5403 u43 43) u48 48) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z6070,Z1412,Z1412⟩,⟨(R u113 Z2604 113),(R Z7212 u10 10),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5546 u36 36) u48 48),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1590 93),Z6254,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2822,(R Z7572 u88 88),Z2822,Z2822⟩,Z4326⟩,⟨⟨(R Z930 u84 84),(R (R Z5698 u48 48) u56 56),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1940,(R Z6516 u28 28),Z1940,Z1940⟩,Z3082,(R Z4592 u103 103)⟩,⟨⟨Z1170,(R (R (R Z5829 u48 48) u60 60) u103 103),Z1170,Z1170⟩,⟨Z2382,(R (R Z6805 u64 64) u128 128),Z2382,Z2382⟩,Z3465,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5433 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1484 93),Z6120,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2660,(R (R Z7245 u10 10) u28 28),Z2660,Z2660⟩,Z3882⟩,⟨⟨Z524,(R Z5579 u48 48),Z524,Z524⟩,⟨Z1659,Z6394,Z1659,Z1659⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R Z7666 u64 64) u88 88) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,Z4378⟩,⟨⟨(R Z986 u84 84),(R (R Z5727 u48 48) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1987,(R (R Z6566 u64 64) u128 128),Z1987,Z1987⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4694 u48 48) u56 56)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z5866 u48 48) u60 60),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u49 Z2492 49),(R (R Z6905 u10 10) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3547,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5319 u84 84) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨(R u49 Z2524 49),Z7054,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩,⟨⟨(R u72 Z289 72),(R Z5477 u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1504 29),(R Z6170 u10 10),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2762,Z7491,Z2762,Z2762⟩,(R Z4254 u84 84)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z5643 u48 48) u56 56),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1812 u103 103),Z6442,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2993 u106 106),(R Z4452 u48 48)⟩,⟨⟨Z1091,(R (R Z5755 u36 36) u43 43),Z1091,Z1091⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6660,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,Z3320,(R Z5206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5368 u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1385 u28 28),Z6046,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2558 113),(R Z7175 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩,⟨⟨Z340,Z5521,Z340,Z340⟩,⟨(R u29 Z1556 29),(R Z6210 u10 10),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2783,Z7527,Z2783,Z2783⟩,(R (R Z4297 u56 56) u84 84)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5668 u36 36) u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1866 u108 108),(R Z6480 u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3035,(R Z4542 u60 60)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5807 u48 48) u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2319 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3433,(R Z5242 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5409 u48 48) u60 60) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1452,Z6084,Z1452,Z1452⟩,⟨(R u113 Z2614 113),(R Z7221 u10 10),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3855⟩,⟨⟨(R u65 Z446 65),(R Z5553 u43 43),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1594 93),Z6278,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2836 u103 103),(R Z7582 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4338 u103 103)⟩,⟨⟨Z934,(R Z5703 u56 56),Z934,Z934⟩,⟨Z1963,(R (R (R Z6530 u28 28) u64 64) u128 128),Z1963,Z1963⟩,(R Z3100 u128 128),Z4614⟩,⟨⟨Z1193,(R (R Z5836 u60 60) u103 103),Z1193,Z1193⟩,⟨(R u109 Z2409 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3495,(R Z5265 u60 60)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5452,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u93 Z1488 93),(R Z6128 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2668,(R (R (R Z7271 u10 10) u64 64) u128 128),Z2668,Z2668⟩,Z4194⟩,⟨⟨Z555,(R Z5593 u48 48),Z555,Z555⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6404 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2921 113),(R Z7691 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4386⟩,⟨⟨Z993,(R (R Z5738 u43 43) u48 48),Z993,Z993⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),Z6580,(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,(R Z3206 u128 128),(R Z4704 u48 48)⟩,⟨⟨(R u93 Z1281 93),Z5956,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2506 113),(R Z6921 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566,(R (R Z5300 u43 43) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5305 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1299 93),Z5978,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2511 113),Z6950,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R u65 Z221 65),Z5462,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1493 93),Z6138,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2678 u84 84),Z7310,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z4212⟩,⟨⟨(R Z560 u76 76),Z5606,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1751,Z6414,Z1751,Z1751⟩,⟨Z2942,(R Z7718 u28 28),Z2942,Z2942⟩,(R Z4404 u48 48)⟩,⟨⟨Z1002,(R (R Z5743 u48 48) u56 56),Z1002,Z1002⟩,⟨(R u72 Z2069 72),Z6594,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R Z3235 u64 64),(R Z4722 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5332 u84 84) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1354,Z6016,Z1354,Z1354⟩,⟨(R u49 Z2530 49),Z7085,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3647⟩,⟨⟨Z320,(R (R Z5485 u60 60) u103 103),Z320,Z320⟩,⟨(R u29 Z1509 29),(R (R Z6186 u10 10) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2771,(R (R Z7500 u64 64) u128 128),Z2771,Z2771⟩,(R Z4260 u84 84)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5652,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1845,(R (R Z6452 u28 28) u88 88),Z1845,Z1845⟩,(R Z2998 u106 106),Z4478⟩,⟨⟨Z1111,(R (R (R Z5764 u36 36) u56 56) u103 103),Z1111,Z1111⟩,⟨(R Z2238 u108 108),(R (R Z6672 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352,Z5213⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5378 u36 36) u56 56) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,(R Z6056 u88 88),Z1395,Z1395⟩,⟨(R u49 Z2579 49),(R (R (R Z7187 u10 10) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3799⟩,⟨⟨(R u72 Z383 72),(R Z5534 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1567 29),(R Z6220 u10 10),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2801,Z7537,Z2801,Z2801⟩,(R Z4306 u84 84)⟩,⟨⟨Z883,(R (R Z5682 u48 48) u103 103),Z883,Z883⟩,⟨(R u45 Z1873 45),(R Z6496 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3044,(R (R Z4558 u36 36) u103 103)⟩,⟨⟨Z1149,(R Z5813 u56 56),Z1149,Z1149⟩,⟨(R u109 Z2325 109),(R Z6750 u10 10),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455,(R Z5248 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5414 u56 56) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6094,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2628,(R (R Z7233 u10 10) u88 88),Z2628,Z2628⟩,Z3874⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5562 u56 56) u103 103),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6358 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2869,(R (R Z7634 u28 28) u88 88),Z2869,Z2869⟩,(R Z4354 u56 56)⟩,⟨⟨Z960,(R (R Z5713 u36 36) u56 56),Z960,Z960⟩,⟨Z1972,Z6548,Z1972,Z1972⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4636 u56 56) u103 103)⟩,⟨⟨(R Z1199 u88 88),(R (R Z5856 u43 43) u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2424 109),(R Z6830 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3512,(R (R Z5273 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5309 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1330 u10 10) u28 28),(R Z5986 u28 28),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u113 Z2515 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩,⟨⟨(R u14 Z256 14),(R (R Z5468 u36 36) u48 48),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1497 93),Z6152,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2708 113),(R (R Z7332 u28 28) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4236 u48 48)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5621 u56 56),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1763 u106 106),Z6428,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2973,Z4422⟩,⟨⟨Z1042,(R (R Z5747 u56 56) u60 60),Z1042,Z1042⟩,⟨Z2073,Z6610,Z2073,Z2073⟩,(R Z3259 u128 128),Z4732⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5349 u60 60) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R (R Z6026 u64 64) u128 128),Z1358,Z1358⟩,⟨(R u113 Z2551 113),Z7092,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩,⟨⟨(R Z324 u8 8),(R (R Z5499 u48 48) u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1530 93),(R (R Z6191 u10 10) u28 28),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2775,(R Z7506 u88 88),Z2775,Z2775⟩,(R Z4278 u84 84)⟩,⟨⟨Z776,(R Z5658 u48 48),Z776,Z776⟩,⟨Z1851,(R Z6460 u88 88),Z1851,Z1851⟩,Z3028,Z4506⟩,⟨⟨Z1120,(R (R (R Z5780 u36 36) u48 48) u60 60),Z1120,Z1120⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z6686 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3373,Z5221⟩⟩,⟨⟨⟨Z88,(R (R Z5387 u60 60) u84 84),Z88,Z88⟩,⟨Z1409,Z6064,Z1409,Z1409⟩,⟨(R u49 Z2591 49),(R Z7205 u10 10),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5542 u36 36),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1581 93),Z6244,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2817,(R (R Z7556 u64 64) u128 128),Z2817,Z2817⟩,Z4314⟩,⟨⟨Z926,(R (R Z5695 u43 43) u60 60),Z926,Z926⟩,⟨Z1924,(R Z6504 u28 28),Z1924,Z1924⟩,Z3050,(R (R Z4572 u36 36) u48 48)⟩,⟨⟨Z1158,(R (R (R Z5825 u43 43) u60 60) u103 103),Z1158,Z1158⟩,⟨(R u109 Z2358 109),(R Z6768 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3462,Z5257⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5423 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1474 29),Z6108,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z7240 u10 10) u28 28),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩,Z3879⟩,⟨⟨Z512,(R (R Z5574 u43 43) u60 60),Z512,Z512⟩,⟨(R u80 Z1638 80),Z6378,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2889 u88 88),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z4364⟩,⟨⟨(R Z983 u84 84),(R Z5720 u48 48),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1976,Z6556,Z1976,Z1976⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4682 u43 43) u60 60)⟩,⟨⟨Z1212,(R (R (R Z5863 u48 48) u56 56) u60 60),Z1212,Z1212⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z6838 u28 28) u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3542,(R Z5280 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5313 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,Z5994,Z1342,Z1342⟩,⟨(R u113 Z2519 113),(R Z6987 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩,⟨⟨(R u72 Z277 72),(R Z5473 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1501 29),Z6162,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2734,(R Z7348 u28 28),Z2734,Z2734⟩,Z4246⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5638 u43 43) u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6436,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2985,(R Z4446 u43 43)⟩,⟨⟨(R u93 Z1077 93),(R Z5751 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),Z6654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3317,(R (R Z5198 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5361 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1381 u28 28),(R Z6034 u10 10),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2555 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩,⟨⟨(R u72 Z331 72),(R Z5505 u56 56),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1553,(R Z6200 u10 10),Z1553,Z1553⟩,⟨Z2780,(R Z7517 u28 28),Z2780,Z2780⟩,(R (R Z4290 u43 43) u84 84)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5662,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1860,(R Z6474 u88 88),Z1860,Z1860⟩,Z3032,(R Z4534 u48 48)⟩,⟨⟨Z1140,(R (R Z5791 u48 48) u103 103),Z1140,Z1140⟩,⟨(R u109 Z2316 109),Z6696,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3385,(R Z5232 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5404 u43 43) u56 56) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1440,Z6078,Z1440,Z1440⟩,⟨(R u113 Z2605 113),(R Z7213 u10 10),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩,⟨⟨(R u1 Z420 1),(R (R Z5547 u36 36) u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1591 93),Z6258,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2828,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2828,Z2828⟩,Z4333⟩,⟨⟨(R Z931 u84 84),(R (R Z5699 u48 48) u60 60),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1943,(R Z6518 u28 28),Z1943,Z1943⟩,Z3087,(R Z4604 u48 48)⟩,⟨⟨Z1172,(R (R Z5830 u48 48) u103 103),Z1172,Z1172⟩,⟨(R u45 Z2396 45),(R Z6806 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3488,(R Z5262 u43 43)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5438 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1485 93),(R Z6122 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2662,(R (R (R (R Z7247 u10 10) u28 28) u64 64) u128 128),Z2662,Z2662⟩,Z3885⟩,⟨⟨Z550,(R Z5580 u48 48),Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6398 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2893,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2893,Z2893⟩,(R Z4381 u36 36)⟩,⟨⟨Z988,(R (R Z5728 u56 56) u103 103),Z988,Z988⟩,⟨Z1996,(R (R Z6568 u64 64) u128 128),Z1996,Z1996⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4696 u48 48) u56 56)⟩,⟨⟨Z1254,(R (R Z5867 u48 48) u60 60),Z1254,Z1254⟩,⟨(R u49 Z2495 49),(R (R Z6906 u10 10) u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3550,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5322 u48 48) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1348,Z6008,Z1348,Z1348⟩,⟨(R u49 Z2525 49),(R Z7057 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩,⟨⟨Z292,Z5480,Z292,Z292⟩,⟨(R u29 Z1505 29),(R Z6171 u10 10),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2763,Z7492,Z2763,Z2763⟩,(R Z4256 u84 84)⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R Z5644 u48 48) u60 60),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R Z1813 u103 103),Z6444,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2994,(R Z4458 u60 60)⟩,⟨⟨Z1095,(R (R Z5756 u36 36) u48 48),Z1095,Z1095⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6662,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,Z3323,(R Z5207 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5373 u36 36) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1388,Z6048,Z1388,Z1388⟩,⟨Z2575,(R (R Z7176 u10 10) u88 88),Z2575,Z2575⟩,Z3793⟩,⟨⟨Z343,(R Z5522 u36 36),Z343,Z343⟩,⟨(R u29 Z1557 29),(R Z6212 u10 10),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2784,Z7529,Z2784,Z2784⟩,(R (R Z4298 u56 56) u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5674 u43 43),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R Z6484 u88 88),Z1867,Z1867⟩,Z3037,(R Z4544 u60 60)⟩,⟨⟨(R Z1145 u88 88),(R (R Z5808 u48 48) u60 60),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2320 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3434,(R Z5243 u56 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5410 u48 48) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6086,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u113 Z2615 113),(R (R (R Z7227 u10 10) u28 28) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩,⟨⟨(R u65 Z447 65),(R Z5554 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1595 93),Z6282,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2837 u103 103),(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4340 u103 103)⟩,⟨⟨Z936,Z5707,Z936,Z936⟩,⟨Z1966,Z6534,Z1966,Z1966⟩,(R (R Z3101 u108 108) u128 128),Z4616⟩,⟨⟨(R Z1195 u88 88),(R Z5837 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2411 109),(R (R Z6818 u28 28) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3498,Z5266⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5453,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1489 93),Z6130,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2671,(R (R (R Z7291 u10 10) u64 64) u128 128),Z2671,Z2671⟩,Z4196⟩,⟨⟨Z556,(R Z5594 u56 56),Z556,Z556⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6406 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2927 113),(R Z7692 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4388⟩,⟨⟨Z995,(R (R Z5739 u43 43) u56 56),Z995,Z995⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),Z6582,(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56)⟩,(R Z3207 u128 128),(R Z4708 u48 48)⟩,⟨⟨(R u93 Z1286 93),Z5960,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2507 113),Z6946,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572,(R Z5301 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5306 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1304,Z5980,Z1304,Z1304⟩,⟨(R u113 Z2512 113),Z6953,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩,⟨⟨(R u65 Z232 65),(R Z5464 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1494 93),Z6146,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2679 u84 84),Z7311,(R Z2679 u84 84),(R Z2679 u84 84)⟩,(R Z4214 u36 36)⟩,⟨⟨(R Z561 u76 76),Z5607,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1759 u106 106),Z6416,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2946,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2946,Z2946⟩,(R Z4406 u56 56)⟩,⟨⟨Z1005,(R (R Z5744 u48 48) u60 60),Z1005,Z1005⟩,⟨Z2070,(R (R Z6598 u64 64) u128 128),Z2070,Z2070⟩,Z3237,(R Z4724 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5335 u48 48) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,Z6018,Z1355,Z1355⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩,⟨⟨(R Z321 u8 8),(R Z5486 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6187 u10 10) u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2772,(R (R Z7501 u28 28) u88 88),Z2772,Z2772⟩,(R Z4262 u84 84)⟩,⟨⟨(R Z750 u13 13),(R Z5653 u36 36),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1847,(R Z6454 u88 88),Z1847,Z1847⟩,Z2999,(R Z4490 u43 43)⟩,⟨⟨Z1114,(R (R (R Z5774 u36 36) u43 43) u48 48),Z1114,Z1114⟩,⟨(R Z2239 u108 108),Z6674,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3353,(R Z5217 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5381 u36 36) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1406,(R Z6058 u28 28),Z1406,Z1406⟩,⟨(R u49 Z2587 49),(R Z7202 u10 10),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3800⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5537 u48 48),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2807,(R (R Z7538 u64 64) u128 128),Z2807,Z2807⟩,(R Z4308 u84 84)⟩,⟨⟨Z894,(R (R Z5684 u60 60) u103 103),Z894,Z894⟩,⟨(R u109 Z1905 109),(R Z6498 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3045,(R (R Z4560 u36 36) u103 103)⟩,⟨⟨Z1153,Z5816,Z1153,Z1153⟩,⟨(R u109 Z2326 109),(R Z6751 u10 10),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456,(R Z5253 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5415 u60 60) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1468 29),(R (R Z6098 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R (R Z7237 u10 10) u64 64) u88 88) u128 128),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3875⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5563 u60 60) u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6362,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2872,(R (R Z7635 u28 28) u88 88),Z2872,Z2872⟩,(R Z4356 u56 56)⟩,⟨⟨Z962,(R (R Z5714 u36 36) u60 60),Z962,Z962⟩,⟨Z1973,Z6550,Z1973,Z1973⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4640 u60 60) u103 103)⟩,⟨⟨Z1202,(R (R (R Z5857 u43 43) u56 56) u60 60),Z1202,Z1202⟩,⟨(R Z2433 u103 103),(R Z6831 u28 28),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3531,(R (R Z5274 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5310 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1333 u10 10) u28 28),(R Z5988 u28 28),(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R u113 Z2516 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3617⟩,⟨⟨(R u14 Z267 14),(R (R Z5469 u36 36) u56 56),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1498 93),Z6154,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2714 113),(R Z7343 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4238 u56 56)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R Z5627 u48 48) u103 103),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,Z2976,Z4426⟩,⟨⟨(R u29 Z1044 29),(R Z5748 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u72 Z2074 72),Z6614,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z3260 u128 128),(R Z5193 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5357 u43 43) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1359,(R (R Z6028 u64 64) u128 128),Z1359,Z1359⟩,⟨(R u113 Z2552 113),Z7093,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨(R Z325 u8 8),(R (R Z5500 u48 48) u60 60),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1531 93),(R (R Z6192 u10 10) u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2776,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2776,Z2776⟩,(R Z4280 u84 84)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5659 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1854,(R Z6462 u88 88),Z1854,Z1854⟩,Z3029,Z4510⟩,⟨⟨Z1127,(R (R Z5781 u36 36) u48 48),Z1127,Z1127⟩,⟨(R u109 Z2313 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3375,Z5224⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5392 u48 48) u84 84) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1410,Z6066,Z1410,Z1410⟩,⟨(R u113 Z2602 113),(R Z7206 u10 10),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5543 u36 36) u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1582 93),(R Z6246 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2818,(R (R Z7565 u64 64) u128 128),Z2818,Z2818⟩,Z4316⟩,⟨⟨Z927,(R Z5696 u43 43),Z927,Z927⟩,⟨Z1936,(R Z6510 u28 28),Z1936,Z1936⟩,Z3051,(R Z4584 u36 36)⟩,⟨⟨Z1161,(R (R Z5827 u43 43) u103 103),Z1161,Z1161⟩,⟨(R u109 Z2363 109),(R Z6794 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3463,(R Z5258 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5426 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1477 29),Z6114,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z7242 u10 10) u28 28),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩,Z3880⟩,⟨⟨(R u12 Z513 12),(R (R Z5577 u48 48) u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u80 Z1644 80),Z6382,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R Z7651 u64 64) u88 88) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z4366⟩,⟨⟨(R Z984 u84 84),(R Z5721 u56 56),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1983,Z6560,Z1983,Z1983⟩,(R u109 (R u93 Z3151 93) 109),(R Z4690 u43 43)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z5864 u48 48) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u49 Z2490 49),Z6887,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3545,(R Z5281 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5317 u36 36) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1344,Z5996,Z1344,Z1344⟩,⟨(R u113 Z2521 113),(R Z7039 u10 10),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩,⟨⟨(R u72 Z285 72),(R Z5475 u43 43),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1502 29),Z6164,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2754,(R Z7489 u88 88),Z2754,Z2754⟩,Z4250⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R Z5639 u43 43) u56 56),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1799,Z6438,Z1799,Z1799⟩,Z2987,(R Z4448 u43 43)⟩,⟨⟨(R u93 Z1082 93),Z5752,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3318,(R (R Z5203 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5362 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1383 u28 28),(R Z6036 u10 10),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2556 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨(R u72 Z332 72),(R Z5511 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1554 29),(R Z6202 u10 10),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2781,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2781,Z2781⟩,(R (R Z4294 u48 48) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5666 u36 36) u43 43),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R Z6476 u88 88),Z1863,Z1863⟩,Z3033,(R Z4536 u48 48)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5792 u56 56) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2317 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3386,Z5233⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5405 u43 43) u60 60) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1443,Z6080,Z1443,Z1443⟩,⟨(R u113 Z2612 113),(R (R Z7215 u10 10) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩,⟨⟨(R u65 Z434 65),(R Z5549 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1592 93),Z6262,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2831,(R Z7578 u28 28),Z2831,Z2831⟩,Z4334⟩,⟨⟨(R Z932 u84 84),(R Z5700 u48 48),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1956,(R Z6520 u28 28),Z1956,Z1956⟩,Z3093,(R Z4608 u56 56)⟩,⟨⟨Z1187,(R (R Z5831 u48 48) u103 103),Z1187,Z1187⟩,⟨(R u45 Z2397 45),(R Z6807 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3489,(R Z5263 u48 48)⟩⟩,⟨⟨⟨Z139,Z5443,Z139,Z139⟩,⟨(R u93 Z1486 93),(R Z6124 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2665,(R Z7252 u10 10),Z2665,Z2665⟩,Z3886⟩,⟨⟨Z551,(R Z5582 u56 56),Z551,Z551⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6400 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2895 49),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4382 u36 36)⟩,⟨⟨Z990,(R (R Z5729 u60 60) u103 103),Z990,Z990⟩,⟨Z2030,Z6570,Z2030,Z2030⟩,(R Z3183 u46 46),(R (R Z4700 u48 48) u60 60)⟩,⟨⟨(R u29 Z1255 29),(R Z5868 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2497 49),(R Z6907 u10 10),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3551,(R Z5290 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5323 u56 56) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1349,Z6010,Z1349,Z1349⟩,⟨(R u49 Z2526 49),Z7082,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3642⟩,⟨⟨(R Z298 u78 78),(R (R Z5482 u43 43) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6178 u10 10),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2764,Z7495,Z2764,Z2764⟩,(R Z4257 u84 84)⟩,⟨⟨Z724,(R Z5645 u48 48),Z724,Z724⟩,⟨(R Z1814 u103 103),(R (R Z6446 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2995 u106 106),Z4466⟩,⟨⟨Z1096,(R (R Z5757 u36 36) u56 56),Z1096,Z1096⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,Z3337,Z5208⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5374 u36 36) u84 84) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1391,Z6050,Z1391,Z1391⟩,⟨(R u49 Z2576 49),(R (R Z7177 u10 10) u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨(R Z352 u103 103),(R Z5527 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1564 29),(R Z6215 u10 10),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2785,Z7533,Z2785,Z2785⟩,(R (R Z4300 u56 56) u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5675 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1868 u108 108),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3038,Z4546⟩,⟨⟨Z1146,(R Z5810 u48 48),Z1146,Z1146⟩,⟨(R u109 Z2321 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451,Z5245⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5411 u48 48) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1462 u76 76),Z6088,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2616 113),(R (R Z7228 u10 10) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866⟩,⟨⟨Z455,(R Z5555 u56 56),Z455,Z455⟩,⟨Z1606,(R (R Z6290 u64 64) u128 128),Z1606,Z1606⟩,⟨(R Z2838 u103 103),(R (R Z7622 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4346 u43 43)⟩,⟨⟨Z941,(R (R Z5709 u36 36) u103 103),Z941,Z941⟩,⟨Z1967,Z6536,Z1967,Z1967⟩,(R Z3102 u108 108),Z4618⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5853 u43 43) u48 48) u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2412 109),(R Z6823 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3501,Z5267⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5458 u43 43),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1490 93),Z6132,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2675,Z7307,Z2675,Z2675⟩,Z4202⟩,⟨⟨Z557,(R Z5602 u43 43),Z557,Z557⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6408 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2933 113),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4392 u103 103)⟩,⟨⟨Z996,(R (R Z5740 u43 43) u60 60),Z996,Z996⟩,⟨(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),Z6584,(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56)⟩,(R Z3208 u128 128),(R Z4714 u56 56)⟩,⟨⟨(R u93 Z1287 93),(R Z5962 u10 10),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2508 113),(R Z6947 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575,(R Z5302 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5307 u56 56) u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1307,(R Z5982 u88 88),Z1307,Z1307⟩,⟨(R u113 Z2513 113),Z6956,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨Z244,(R (R Z5465 u36 36) u103 103),Z244,Z244⟩,⟨(R u93 Z1495 93),Z6148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2680 u84 84),Z7314,(R Z2680 u84 84),(R Z2680 u84 84)⟩,(R Z4216 u36 36)⟩,⟨⟨(R Z562 u76 76),(R (R Z5612 u36 36) u48 48),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1761,Z6418,Z1761,Z1761⟩,⟨(R u42 Z2952 42),(R (R Z7747 u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩,(R Z4412 u60 60)⟩,⟨⟨Z1008,(R Z5745 u48 48),Z1008,Z1008⟩,⟨(R u72 Z2071 72),(R (R Z6600 u64 64) u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3255,(R Z4726 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5336 u56 56) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1356,Z6020,Z1356,Z1356⟩,⟨(R u113 Z2549 113),Z7089,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩,⟨⟨(R Z322 u8 8),(R (R Z5494 u43 43) u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1527 93),(R (R Z6188 u10 10) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2773,(R Z7502 u88 88),Z2773,Z2773⟩,(R Z4266 u84 84)⟩,⟨⟨(R u80 Z755 80),Z5654,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1848,(R Z6456 u88 88),Z1848,Z1848⟩,(R (R Z3023 u43 43) u60 60),(R Z4496 u48 48)⟩,⟨⟨Z1116,(R (R (R Z5775 u36 36) u43 43) u56 56),Z1116,Z1116⟩,⟨(R Z2240 u108 108),Z6676,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3357,(R Z5219 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5385 u48 48) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1407,(R Z6060 u28 28),Z1407,Z1407⟩,⟨(R u49 Z2588 49),(R (R Z7203 u10 10) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3810⟩,⟨⟨(R u72 Z386 72),(R Z5539 u60 60),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1569 29),Z6238,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2810 u56 56),(R (R Z7545 u64 64) u128 128),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4310 u84 84)⟩,⟨⟨Z906,(R Z5686 u103 103),Z906,Z906⟩,⟨(R u109 Z1906 109),(R Z6500 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3048,(R (R Z4566 u36 36) u43 43)⟩,⟨⟨Z1154,(R (R (R Z5823 u43 43) u48 48) u103 103),Z1154,Z1154⟩,⟨(R u109 Z2328 109),(R (R Z6752 u10 10) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458,(R Z5254 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5421 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1469 29),(R (R Z6100 u64 64) u128 128),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z7238 u10 10) u28 28),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩,Z3876⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5564 u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6366,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2878,(R (R Z7637 u28 28) u88 88),Z2878,Z2878⟩,(R Z4358 u60 60)⟩,⟨⟨Z979,(R Z5715 u36 36),Z979,Z979⟩,⟨Z1974,Z6552,Z1974,Z1974⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4678 u43 43) u56 56)⟩,⟨⟨Z1203,(R (R Z5861 u43 43) u60 60),Z1203,Z1203⟩,⟨(R u80 Z2470 80),(R Z6833 u28 28),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3536,(R Z5276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5311 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1335,Z5990,Z1335,Z1335⟩,⟨(R u113 Z2517 113),(R Z6982 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩,⟨⟨(R Z270 u8 8),(R (R Z5470 u36 36) u60 60),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1499 93),Z6156,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2720 113),(R Z7344 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4242 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5628 u56 56) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6432,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2979,(R Z4430 u36 36)⟩,⟨⟨(R u93 Z1070 93),(R Z5749 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u72 Z2075 72),(R (R Z6626 u64 64) u128 128),(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R Z3261 u128 128),(R Z5194 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5358 u48 48) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,Z6030,Z1360,Z1360⟩,⟨(R u113 Z2553 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3696⟩,⟨⟨(R u72 Z328 72),(R Z5501 u48 48),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1533 93),(R Z6194 u10 10),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2777,(R Z7513 u28 28),Z2777,Z2777⟩,(R (R Z4282 u84 84) u103 103)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5660 u60 60),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1856,(R Z6470 u88 88),Z1856,Z1856⟩,Z3030,(R Z4516 u36 36)⟩,⟨⟨Z1128,(R (R Z5782 u36 36) u48 48),Z1128,Z1128⟩,⟨(R u109 Z2314 109),Z6692,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3382,(R Z5230 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5393 u56 56) u84 84) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1411,Z6068,Z1411,Z1411⟩,⟨(R u113 Z2603 113),(R Z7209 u10 10),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3817⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5545 u36 36) u43 43),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1583 93),(R Z6250 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2820,(R (R Z7567 u28 28) u88 88),Z2820,Z2820⟩,Z4322⟩,⟨⟨Z928,(R Z5697 u43 43),Z928,Z928⟩,⟨Z1937,(R Z6512 u28 28),Z1937,Z1937⟩,Z3080,(R Z4590 u103 103)⟩,⟨⟨Z1167,(R (R (R Z5828 u48 48) u56 56) u103 103),Z1167,Z1167⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6795 u28 28),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3464,Z5259⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5427 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6118,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2659,(R (R Z7243 u10 10) u28 28),Z2659,Z2659⟩,Z3881⟩,⟨⟨(R u12 Z518 12),(R (R Z5578 u48 48) u60 60),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6386,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7659 u64 64) u88 88) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,Z4368⟩,⟨⟨(R Z985 u84 84),(R Z5722 u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1984,Z6564,Z1984,Z1984⟩,Z3158,(R Z4692 u43 43)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z5865 u48 48) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u49 Z2491 49),(R Z6903 u10 10),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3546,(R Z5282 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5318 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1345,Z5998,Z1345,Z1345⟩,⟨(R u49 Z2523 49),(R (R Z7042 u10 10) u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨(R u72 Z286 72),(R Z5476 u48 48),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6168 u64 64) u128 128),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2757 u56 56),(R Z7490 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4252⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z5642 u43 43),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1800,Z6440,Z1800,Z1800⟩,Z2990,(R Z4450 u48 48)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5753 u36 36) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),Z6658,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3319,(R (R Z5204 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5367 u43 43) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1384 u28 28),Z6038,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2557 113),(R Z7174 u10 10),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩,⟨⟨(R u72 Z334 72),(R Z5516 u48 48),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1555 29),(R Z6204 u10 10),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2782,Z7525,Z2782,Z2782⟩,(R (R Z4296 u48 48) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5667 u36 36) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1865 u108 108),(R Z6478 u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3034,(R Z4538 u56 56)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5803 u43 43) u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2318 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3390,(R Z5237 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5408 u48 48) u56 56) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1446,Z6082,Z1446,Z1446⟩,⟨(R u113 Z2613 113),(R (R Z7216 u10 10) u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩,⟨⟨(R u65 Z441 65),(R Z5550 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1593 93),Z6270,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2834 u103 103),(R Z7580 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4336⟩,⟨⟨(R Z933 u84 84),(R Z5701 u48 48),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1962,(R Z6524 u28 28),Z1962,Z1962⟩,(R (R Z3099 u108 108) u128 128),(R Z4612 u60 60)⟩,⟨⟨Z1192,(R (R Z5835 u60 60) u103 103),Z1192,Z1192⟩,⟨(R u45 Z2398 45),Z6812,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3491,(R Z5264 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5449 u48 48),Z141,Z141⟩,⟨(R u93 Z1487 93),(R Z6126 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2666,(R (R (R Z7256 u10 10) u64 64) u128 128),Z2666,Z2666⟩,(R Z4190 u84 84)⟩,⟨⟨Z554,(R Z5584 u60 60),Z554,Z554⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6402 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2908 49),(R Z7689 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4383 u36 36)⟩,⟨⟨Z992,(R Z5730 u103 103),Z992,Z992⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z6578,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,(R Z3205 u128 128),(R Z4702 u48 48)⟩,⟨⟨Z1278,Z5954,Z1278,Z1278⟩,⟨(R u49 Z2505 49),Z6918,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3559,(R (R Z5298 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5330 u36 36) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1350,Z6012,Z1350,Z1350⟩,⟨(R u49 Z2528 49),(R Z7083 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩,⟨⟨Z300,(R (R Z5483 u48 48) u103 103),Z300,Z300⟩,⟨(R u29 Z1507 29),(R Z6182 u10 10),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2768,Z7496,Z2768,Z2768⟩,(R Z4258 u84 84)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5646 u48 48),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1815,(R (R Z6448 u64 64) u128 128),Z1815,Z1815⟩,(R Z2996 u106 106),Z4470⟩,⟨⟨Z1107,(R (R (R Z5762 u36 36) u43 43) u103 103),Z1107,Z1107⟩,⟨(R Z2236 u108 108),Z6666,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3339,Z5211⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5376 u36 36) u43 43) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1392,Z6052,Z1392,Z1392⟩,⟨(R u49 Z2577 49),(R Z7178 u10 10),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3795⟩,⟨⟨(R u72 Z380 72),(R Z5529 u60 60),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1565 29),(R Z6216 u10 10),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2786,Z7534,Z2786,Z2786⟩,(R (R Z4302 u60 60) u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5678,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1869 u108 108),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3042,Z4550⟩,⟨⟨(R Z1147 u88 88),(R (R Z5811 u56 56) u60 60),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3452,Z5246⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5412 u56 56) u60 60) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6090,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u113 Z2617 113),(R (R Z7229 u10 10) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5560 u43 43) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6350,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2839 u103 103),(R (R Z7631 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4348 u43 43)⟩,⟨⟨Z957,(R (R Z5711 u36 36) u43 43),Z957,Z957⟩,⟨Z1969,Z6538,Z1969,Z1969⟩,(R (R Z3103 u108 108) u128 128),Z4620⟩,⟨⟨(R Z1197 u88 88),(R (R (R Z5854 u43 43) u48 48) u60 60),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2420 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3505,(R (R Z5271 u36 36) u43 43)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5459 u48 48),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1491 93),Z6134,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2676 u84 84),(R Z7308 u88 88),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z4204⟩,⟨⟨Z558,(R Z5603 u48 48),Z558,Z558⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u113 Z2934 113),(R Z7706 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4398 u43 43)⟩,⟨⟨Z999,(R Z5741 u43 43),Z999,Z999⟩,⟨Z2067,Z6586,Z2067,Z2067⟩,Z3209,(R Z4716 u56 56)⟩,⟨⟨(R u93 Z1292 93),(R Z5964 u10 10),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2509 113),(R Z6948 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3577,(R (R Z5303 u48 48) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22850 ok22850)
