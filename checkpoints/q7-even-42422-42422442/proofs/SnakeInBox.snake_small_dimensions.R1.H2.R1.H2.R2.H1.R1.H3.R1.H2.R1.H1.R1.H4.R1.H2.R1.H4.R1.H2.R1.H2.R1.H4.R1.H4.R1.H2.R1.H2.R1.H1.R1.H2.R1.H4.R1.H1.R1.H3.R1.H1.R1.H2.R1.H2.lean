import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 1008889885857742872) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 85221278220296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071986469458493610) (lf 9076536757075279380502) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11342520455) (lf 1008893184392585246) (lf 11342520455) (lf 11342520455)) (node (lf 34637770711055) (lf 1008893184392740894) (lf 34637770711055) (lf 34637770711055)) (node (lf 7718232147) (lf 10402267168) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 9002839860469435924516) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 1135006070465912884) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 9298077842039919706156) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 1071986464089030764) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195157) (lf 8707800059272789360708) (lf 3195157) (lf 3195157))) (node (node (lf 1302683) (lf 1135023665269669972) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 7527136373262611120182) (lf 499765) (lf 499765)) (node (lf 876645) (lf 6789140487533087719438) (lf 876645) (lf 876645)) (lf 3473719))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 783718704742776862) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 738675560435449868) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 8707908120375079010326) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270128132100) (lf 123156577386563) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 167130062790700) (lf 1135006073419169844) (lf 167130062790700) (lf 167130062790700)) (node (lf 119311307530437) (lf 1071946881670430756) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852466233) (lf 9003074047650059616292) (lf 7852466233) (lf 7852466233))) (node (node (lf 47832447049751) (lf 107215269249088) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 9297978763947629002798) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 891803994811580424) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 1099005865715728488) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613844549646) (lf 711652309242986520) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309039) (lf 918839882200711232) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 738671705165398036) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 89620398800920) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9297942726354516951070) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 85221681004558) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927441) (lf 129749620228128) (lf 16040927441) (lf 16040927441))) (node (node (lf 11745222795) (lf 107213927071788) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 1008918477992099916) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996333166656897046) (lf 127553751547952) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1139544861982818492) (lf 108864805044272) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 18143619768341) (lf 5235081283) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288703145) (lf 1135002771931119662) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 9076861008551869251592) (lf 15101305045) (lf 15101305045)) (lf 3326245)) (node (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 35737953509409) (lf 8265096213702441074752) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443613413) (lf 828743699055116308) (lf 16443613413) (lf 16443613413)) (lf 3244369))) (node (node (node (lf 10134560903) (lf 878296495940796446) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 936833944576983060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564533) (lf 129755660517408) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422724115) (lf 819754099167117364) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 114362498113616) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 1044943977549987896) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210760) (lf 1008918473160097859) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548467) (lf 9298023803242437673012) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 8560117989505461846028) (lf 1826975) (lf 1826975)) (lf 3506479)) (node (node (lf 125905424130181) (lf 810731501582188568) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 1135019264605601868) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 9002947938064399990804) (lf 16577847527) (lf 16577847527)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 8265060162915189489688) (lf 127005875298439) (lf 127005875298439)) (node (lf 126457193447558) (lf 882790748243132424) (lf 126457193447558) (lf 126457193447558)) (node (lf 68726792233005) (lf 972859988790083606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92919001325701) (lf 1135014319085289502) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122169870) (lf 918828893258481708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 13288562720) (lf 1744981) (lf 1744981)) (node (lf 135805928259766) (lf 9002893903664964468772) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283269) (lf 954863182198366262) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 1008900880974135340) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 1108016360619688046) (lf 1007709) (lf 1007709)) (node (lf 3277079) (lf 8707908145663846449220) (lf 3277079) (lf 3277079))) (node (node (lf 6241394709) (lf 123158389325910) (lf 6241394709) (lf 6241394709)) (node (lf 1024061) (lf 8265006136212335362102) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 8560027918612425900046) (lf 1925349) (lf 1925349)) (lf 3227961))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 1008898686111711262) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 882790748511567884) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 108862657298464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 878297596391964716) (lf 13758472325) (lf 13758472325)) (node (lf 92487031301390908245950482) (lf 918839888374759488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307415701) (lf 108862792491046) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872483031964266987576) (lf 891813892429643814) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 87421443301511) (lf 105564055715904) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655833) (lf 7822284274044454305838) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 891820487486242824) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 9003074071839315427408) (lf 3490079) (lf 3490079))) (node (node (lf 999903581552459926) (lf 9297870665461944008728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 1008911876090298432) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 882786895388737556) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 83568118751256) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8264952079822667284510) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 936833944174329870) (lf 130305886822541) (lf 130305886822541)) (node (lf 15973843152) (lf 108863999639584) (lf 15973843152) (lf 15973843152))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 123156577386574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 882806692436803640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16510599358) (lf 118760544075824) (lf 16510599358) (lf 16510599358))) (node (node (lf 31338296188951) (lf 5771952195) (lf 31338296188951) (lf 31338296188951)) (node (lf 864792845495992488) (lf 1135002771931185198) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353237) (lf 8707529812508821061644) (lf 16980353237) (lf 16980353237)) (lf 3260711)) (node (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 9298167925027583557696) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547813) (lf 7674674278363839266836) (lf 16443547813) (lf 16443547813)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 1008893184392626206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 1098963531162615828) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 1098997064119549984) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 98966985834548) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 864785691287486508) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 129755660902508) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 1107994372333289528) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507029) (lf 1135019269370642508) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 1135006070465953844) (lf 1564843) (lf 1564843)) (node (lf 53332287299617) (lf 1062958373106712588) (lf 53332287299617) (lf 53332287299617)) (lf 3260721)) (node (node (lf 6641602578041397330052) (lf 819738699897421848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734143692805) (lf 123151745466446) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781927) (lf 9003074038853966594068) (lf 16577781927) (lf 16577781927)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1008889885857792024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484331) (lf 891820488425766934) (lf 16980484331) (lf 16980484331))) (node (node (lf 9814001136676590682123) (lf 100066833752118) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1071961176664260774) (lf 918829992770109486) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 129752774836256) (lf 64327403610133) (lf 64327403610133)) (node (lf 974953) (lf 1062958374717325348) (lf 974953) (lf 974953))) (node (node (lf 7822230218758660702340) (lf 1135007172595253302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 810743595270570030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007699) (lf 891795198718427144) (lf 1007699) (lf 1007699)) (node (lf 3490073) (lf 1062963874557165648) (lf 3490073) (lf 3490073))) (node (node (lf 1279072875734892556) (lf 1135030259721961539) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 12685058221) (lf 1135007169977581622) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 936857583674327054) (lf 1925351) (lf 1925351)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 774708756306296856) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 774706002158518302) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1062934733606715404) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 1107975676205760544) (lf 1958123) (lf 1958123))) (node (node (lf 25840603750411) (lf 864785690951942188) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388627) (lf 1008911880922333248) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1071947981182058534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072701) (lf 8707836071577133973542) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 1008911876090257472) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 918829986596061230) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 972886380290703368) (lf 8389402717) (lf 8389402717)) (node (lf 3244321) (lf 9076870070726705397868) (lf 3244321) (lf 3244321))) (node (node (lf 4362346527) (lf 1008898685709058072) (lf 4362346527) (lf 4362346527)) (node (lf 12819292319) (lf 918839882871832640) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1062930883167911956) (lf 7315693605) (lf 7315693605)) (lf 3457357))) (node (node (node (lf 1105927) (lf 107212584960024) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 7527091324072197799966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 698140415546802196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 1107986671322202144) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026907785) (lf 864786796906020910) (lf 14026907785) (lf 14026907785)) (node (lf 103916265447589) (lf 7527055302971760164908) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 1071957876786708536) (lf 5973401685) (lf 5973401685)) (node (lf 1024065) (lf 1062968266563715120) (lf 1024065) (lf 1024065))) (node (node (lf 31338296188949) (lf 138551552344136) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845361676440) (lf 7527091336166825705524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338135) (lf 891802895568371724) (lf 6510338135) (lf 6510338135)) (lf 3440941)) (node (node (lf 10773132750418740527108) (lf 8264925054926368129048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953567420) (lf 1135023662652096584) (lf 12953567420) (lf 12953567420)) (node (lf 7986815079) (lf 9002839851673342902292) (lf 7986815079) (lf 7986815079)) (lf 3359063))) (node (node (node (lf 13356032135) (lf 918841536971112478) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 8265060166213724373022) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513262256791076940) (lf 85222217875478) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 139104664330421) (lf 1108016358136594464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556974613) (lf 954862087988478004) (lf 3556974613) (lf 3556974613)) (node (lf 65424633159703) (lf 864785692227010604) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288921) (lf 135253219041398) (lf 6510288921) (lf 6510288921)) (node (lf 3293449) (lf 9076861034940148318264) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 138549404860494) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 1008905279020580916) (lf 1400987) (lf 1400987)) (node (lf 123710025179345) (lf 9003074034455920082956) (lf 123710025179345) (lf 123710025179345)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 7527136356769936703512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1135023662652112980) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257833) (lf 936831191234117654) (lf 15638257833) (lf 15638257833)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 9298113859841822457880) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 698136016963354636) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484325) (lf 1062958373777801238) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 112163273637964) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 864790095776448564) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 828752501791981604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958553) (lf 9076734923155465437220) (lf 958553) (lf 958553))) (node (node (lf 30238650343447) (lf 918839888039215168) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1098953083653980168) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 1062968272603676760) (lf 3440925) (lf 3440925))) (node (node (lf 34636696838159) (lf 6641539518842936737816) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 1135007169977630774) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 9002947934765865107470) (lf 1990891) (lf 1990891)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 810737553325326360) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 9297933719155262193694) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 698140415144149006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958063) (lf 107756703318048) (lf 1958063) (lf 1958063))) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 29140480991253) (lf 116559507521608) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 107762541953072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104597410012) (lf 108863999639600) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 819738705199775878) (lf 1135014321366990912) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974297) (lf 918829987267182638) (lf 101717107974297) (lf 101717107974297)) (node (lf 761941) (lf 1107994369112064008) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 4362346521) (lf 7527046284777389129752) (lf 4362346521) (lf 4362346521)) (node (lf 1564831) (lf 105558888267840) (lf 1564831) (lf 1564831)) (node (lf 15906709733) (lf 891802896105242644) (lf 15906709733) (lf 15906709733)) (lf 3408207))) (node (node (node (lf 1543626759) (lf 1134996726496591896) (lf 1543626759) (lf 1543626759)) (node (lf 95119232770189) (lf 7527136360068471586846) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 828747553519894548) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 1107993268392067104) (lf 2007157) (lf 2007157))) (node (node (lf 13959807116) (lf 1008901984982138926) (lf 13959807116) (lf 13959807116)) (node (lf 134702859460773) (lf 7084360466799689891884) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348761) (lf 1044942876092203076) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847))) (node (node (lf 48932092911641) (lf 954875284275494988) (lf 48932092911641) (lf 48932092911641)) (node (lf 417835) (lf 864790089736650804) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 9002758782482003574796) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 99517413531813) (lf 810731500642664472) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1135019264605536332) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 936857584076980244) (lf 16040927463) (lf 16040927463)) (lf 3490135))) (node (node (node (lf 1188989884648439812) (lf 954849988058832926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 1008893184392675358) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712333) (lf 1044920335768289302) (lf 1712333) (lf 1712333)) (node (lf 1135041812513849524) (lf 108862657396772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 1008900880974020652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866671256) (lf 1071971070926241872) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162383) (lf 1062958376864809028) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 116561319477332) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 1008905279020646452) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 6051207674188580175886) (lf 123709958095056) (lf 123709958095056)) (lf 3522869)) (node (node (lf 10846928735012479320070) (lf 8265006119719660945432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839618) (lf 698134917183275016) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960235) (lf 1107967979624333334) (lf 16040960235) (lf 16040960235)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 1134990677303164952) (lf 100616656707719) (lf 100616656707719)) (node (lf 15436669122) (lf 738675560167014408) (lf 15436669122) (lf 15436669122)) (node (lf 1941613) (lf 7969741119849947774998) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325703) (lf 1008913529518686238) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 1134993975838162974) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 8254783520) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 891820489365291044) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190661) (lf 864791194952532022) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 1008900880974069804) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1099008061853302892) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 9002947964452679057476) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 1135023662652096579) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 864791189248278582) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 7231862345302922264590) (lf 843843) (lf 843843)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 819747501761806366) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 747682759690207244) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 9076861016248450646038) (lf 15906480301) (lf 15906480301))) (node (node (lf 11610988683) (lf 123158389915744) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 100066833006646) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 1098968479434702884) (lf 134704738771155) (lf 134704738771155)) (node (lf 860249) (lf 9076861023945032040484) (lf 860249) (lf 860249))) (node (node (lf 84022336846697872777953286) (lf 954868685058244672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655861) (lf 864786790799114286) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 108860778348552) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 1108015263993741420) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777367054) (lf 7822131139562495524888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 105558351347776) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 747678904554356756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 107212584845336) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 7084360459103108497438) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 78073580355598) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906709713) (lf 134148203610144) (lf 15906709713) (lf 15906709713))) (node (node (lf 10671480967) (lf 1008900885470511148) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 1135019267558703180) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 129752774836272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577847487) (lf 972885277557686320) (lf 16577847487) (lf 16577847487))) (node (node (lf 13745439023113) (lf 13086867528) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 8265096203806836424750) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 9002650696090946486284) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 319523) (lf 9297933715856727310360) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 9298113881832055013440) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 1044916484390125588) (lf 15906676933) (lf 15906676933)) (lf 3342673))) (node (node (node (lf 11208302727) (lf 783715955963707422) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 9298023791147809767454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879339945998) (lf 1044920335634071572) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852433461) (lf 134153707094048) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422740499) (lf 864790095440904244) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 819749695013699628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 114362497851472) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 1062958376059502648) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107194376) (lf 1008918479804039244) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548459) (lf 918833285130944564) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 9002839847275296391180) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9298167931624653324364) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 9002983966861419020308) (lf 16040911047) (lf 16040911047)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 9298077831044803428376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 126457193447558) (lf 108862054137864) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429788191944845590572) (lf 1044917583901753366) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11342651529) (lf 94569275613228) (lf 11342651529) (lf 11342651529)) (node (lf 131403384971407) (lf 1008900885806055468) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 114359611818016) (lf 64327135158293) (lf 64327135158293)) (node (lf 974965) (lf 936857585150722084) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 1008906383028650038) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 1135001672419557420) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 666607513789169672) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 9076861041537218084932) (lf 3375385) (lf 3375385))) (node (node (lf 1279055281669701644) (lf 138549404860502) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12953559221) (lf 9298023804341949300790) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 9002749776382260445198) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 734173610880778264) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 1134999475678314526) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710789) (lf 108862054170636) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 972867685371379744) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 810742501865848876) (lf 13758734477) (lf 13758734477)) (node (lf 12282405043) (lf 105564391194688) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 936839992360697894) (lf 134704738771093) (lf 134704738771093)) (node (lf 1024123) (lf 891820489499508774) (lf 1024123) (lf 1024123))) (node (node (lf 100615985504407) (lf 105558888177728) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 864786791738638382) (lf 35737953542169) (lf 35737953542169)) (node (lf 999920077649821850) (lf 7674728314962298044424) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522847) (lf 9076861048134287851600) (lf 3522847) (lf 3522847))) (node (node (lf 999903581552459918) (lf 783718704340123672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 1135012667535720512) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 108861583523860) (lf 7047258181) (lf 7047258181)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 107212584894488) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 9297969747952281223198) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 1044920335231418382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15973810384) (lf 936849882931986464) (lf 15973810384) (lf 15973810384))) (node (node (lf 9597722761) (lf 810743601377476654) (lf 9597722761) (lf 9597722761)) (node (lf 93091568025198314593222676) (lf 123156577386582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 108864000450616) (lf 1777753) (lf 1777753)) (node (lf 15973728446) (lf 127556637229104) (lf 15973728446) (lf 15973728446))) (node (node (lf 48930482233367) (lf 123151745351747) (lf 48930482233367) (lf 48930482233367)) (node (lf 864792845495992472) (lf 9298167915131978907694) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 972854491231813644) (lf 16980353229) (lf 16980353229)) (lf 3309863)) (node (node (lf 1400995) (lf 783709902878392344) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 1135019264605519944) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 7969822183543728963604) (lf 15369543845) (lf 15369543845)) (lf 3473749))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1134993975838048286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 85222217744406) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706483601589) (lf 1108004263508508704) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 107214463893556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 7527136367765052981292) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 130855172530286) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 7969930289725995352120) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462601) (lf 5772001347) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 7822338320538517733428) (lf 1564827) (lf 1564827)) (node (lf 6510288929) (lf 1098987170125742092) (lf 6510288929) (lf 6510288929)) (lf 3309873)) (node (node (lf 8412526040113757855906) (lf 8264961083723387158552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 138546787303502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 9076861015148939018260) (lf 15503777959) (lf 15503777959)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 1134990677303214104) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 1062934733338279944) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726093) (lf 936857584211197974) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597722763) (lf 105564391891008) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 95668786544686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 130852286480416) (lf 64327135043605) (lf 64327135043605)) (node (lf 974937) (lf 1071965573972082724) (lf 974937) (lf 974937))) (node (node (lf 954862087049461892) (lf 1135007169977540662) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 810743595673223214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 738665108095631368) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 1098992671576195152) (lf 3522841) (lf 3522841))) (node (node (lf 1279072875734794252) (lf 1135030264486920288) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091061) (lf 8265060179407863906358) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 972886380693356558) (lf 1990887) (lf 1990887)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 878296495538143256) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 7527046288075924013086) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1071941932861472780) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 108862791532576) (lf 16040943791) (lf 16040943791))) (node (node (lf 43433863536651) (lf 878307491996762156) (lf 43433863536651) (lf 43433863536651)) (node (lf 16308953267) (lf 1135012670488936512) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 1098969578946330662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566573) (lf 8707908129171172032550) (lf 8389566573) (lf 8389566573))) (node (node (lf 6715326495144419672198) (lf 1008913531800387648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 95662746697774) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794717) (lf 1044943974328762376) (lf 794717) (lf 794717)) (node (lf 3277089) (lf 9076897092324469669996) (lf 3277089) (lf 3277089))) (node (node (lf 6509830175) (lf 6641602569237720039448) (lf 6509830175) (lf 6509830175)) (node (lf 1564855) (lf 8265060184905422045248) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1071938082556870676) (lf 7852564549) (lf 7852564549)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 1008895936929988632) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 8264961087021922041886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 738675560972320788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 108864805044256) (lf 16577880275) (lf 16577880275))) (node (node (lf 9530605704) (lf 864786790463569966) (lf 9530605704) (lf 9530605704)) (node (lf 101716973625493) (lf 783720898934194220) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 108864805756996) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389402689) (lf 1108015258624950320) (lf 8389402689) (lf 8389402689))) (node (node (lf 31337759285257) (lf 112161125417036) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 8264961099116549947444) (lf 1007677) (lf 1007677)) (node (lf 6510338127) (lf 7969732107153134878732) (lf 6510338127) (lf 6510338127)) (lf 3457325)) (node (node (lf 10773348927599370608674) (lf 9297942723055982067736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953567416) (lf 123151745466440) (lf 12953567416) (lf 12953567416)) (node (lf 7047274535) (lf 891820488291549204) (lf 7047274535) (lf 7047274535)) (lf 3408215))) (node (node (node (lf 1122313) (lf 89620801503262) (lf 1122313) (lf 1122313)) (node (lf 26941189349391) (lf 9298077834343338311710) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791060552) (lf 882790749182656534) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 134705544077493) (lf 1108019656671526944) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704458261) (lf 954862082686738484) (lf 5704458261) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 8265006130714777223212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 972891879123910736) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 936857587298205764) (lf 3326217) (lf 3326217))) (node (node (lf 119307280490633) (lf 138546787237955) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295240175770) (lf 1135006070466002996) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709890961617) (lf 9076861010750892507148) (lf 123709890961617) (lf 123709890961617)) (lf 3424565)) (node (node (lf 1368103) (lf 864774696573861912) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 9298167936022699835476) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241449) (lf 972859988789952534) (lf 15638241449) (lf 15638241449)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 1008889885857857560) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 698139315498287116) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 8707800033984021921814) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 116559508168788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381430828) (lf 98967321378868) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974708232082422267924) (lf 882795697320525860) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958521) (lf 8560262117887677497380) (lf 958521) (lf 958521))) (node (node (lf 47830836387863) (lf 918839882200670272) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 819750794525327406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1107960283042938888) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 1071975471858434136) (lf 3473693) (lf 3473693))) (node (node (lf 10551816850933027094542) (lf 7084261376612771282968) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4362592311) (lf 8265096208204882935862) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 8707836058382994440206) (lf 1925315) (lf 1925315)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 819744752580083736) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 85221680873486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 13287948320) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593105863866925062) (lf 918841537910636588) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987412517) (lf 11274993736) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 13288824880) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104597409980) (lf 936849882931986480) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 819742003801809030) (lf 112155286896707) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106115288719529) (lf 8265060175009817395246) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 8707800026287440527368) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 6509830169) (lf 774702704026288152) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 1008911876090347584) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8707601874500905631764) (lf 16443580645) (lf 16443580645)) (lf 3440975))) (node (node (node (lf 2617368583) (lf 1134990677303123992) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 864777995108745246) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879407095882) (lf 828743703551475732) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7852679221) (lf 114362497499168) (lf 7852679221) (lf 7852679221))) (node (node (lf 13959807112) (lf 1008901980485607470) (lf 13959807112) (lf 13959807112)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1062957274601717828) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 9076680890955053170744) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 112155958018115) (lf 48932092846089) (lf 48932092846089)) (node (lf 1007659) (lf 7822284277342989189172) (lf 1007659) (lf 1007659)) (node (lf 6375989279) (lf 972854491231944716) (lf 6375989279) (lf 6375989279)) (lf 3408175)) (node (node (lf 95119098552453) (lf 7527082313574408159256) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 8265096220299510841420) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 972886381096009748) (lf 16577798375) (lf 16577798375)) (lf 3539287))) (node (node (node (lf 1188989885655097350) (lf 86867190505502) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61026184060943) (lf 1134993975838097438) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843409) (lf 1062934734277804054) (lf 1843409) (lf 1843409)) (node (lf 1103514964915290292) (lf 972867685371478052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 1008905279020490804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 1135001672419442732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866671256) (lf 1062968269717995608) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244303) (lf 1071965576119566404) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667668) (lf 1008922875703066708) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532541) (lf 1135006070466068532) (lf 532541) (lf 532541)) (node (lf 123709958062288) (lf 738668406630514702) (lf 123709958062288) (lf 123709958062288)) (lf 3359031)) (node (node (lf 10847144907794593103878) (lf 9298023787849274884120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 698136016694919176) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726091) (lf 6789140491931134230550) (lf 15906726091) (lf 15906726091)) (lf 3228009))))) (node (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 7822338305145354944536) (lf 100617059360903) (lf 100617059360903)) (node (lf 13356253318) (lf 747682759421771784) (lf 13356253318) (lf 13356253318)) (node (lf 59930564993069) (lf 108861717872662) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10268778629) (lf 1134996726899245086) (lf 10268778629) (lf 10268778629)) (node (lf 91276186993368266130636814) (lf 9298167906335885885470) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 107762541953056) (lf 14295916691) (lf 14295916691)) (node (lf 16577880247) (lf 7969876235535350530084) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235077) (lf 864791188510081078) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 8265096202707324796972) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 1099009161364930670) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 8707836088069808390212) (lf 3162391) (lf 3162391))) (node (node (lf 1269899) (lf 1135023667417153620) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 7822284278442500816950) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 891802895702589454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 864783498035593246) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 85221546786828) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 9003083047152732979222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758472331) (lf 138549740724348) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 1008906383364194358) (lf 3691421747) (lf 3691421747)) (node (lf 134705007239381) (lf 91269867372582) (lf 134705007239381) (lf 134705007239381)) (node (lf 860217) (lf 9003083054849314373668) (lf 860217) (lf 860217))) (node (node (lf 87421443301523) (lf 954868679756505152) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 7527136368864564609070) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1098953083654111240) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 8707836094666878156880) (lf 3440927) (lf 3440927))) (node (node (lf 855771350710796430) (lf 711652309779857432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 954868679756546112) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 81367081943060) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 918823944382414872) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 810734799580200990) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 882790748645785614) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723298000) (lf 135247849455648) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 11745222791) (lf 1008900880973979692) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 116559507521614) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419557713788950) (lf 130852286480432) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16510730462) (lf 1107993268392067120) (lf 16510730462) (lf 16510730462))) (node (node (lf 31337759301653) (lf 116553870278723) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 9298113871936450363438) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 666609712812425228) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 417827) (lf 6641611576436974796824) (lf 417827) (lf 417827)) (node (lf 4362543137) (lf 1008911876090413120) (lf 4362543137) (lf 4362543137)) (node (lf 15906676901) (lf 1062930883168043028) (lf 15906676901) (lf 15906676901)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 810737553727979550) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 918821190503039006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 1062934734143586324) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 135253218738208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 864790088998453300) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7527091331768779194412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 118760544624728) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 1071965575314260024) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 1135019267223158860) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 954862082686779444) (lf 1548443) (lf 1548443)) (node (lf 6510321697) (lf 972886380559138828) (lf 6510321697) (lf 6510321697)) (lf 3211569)) (node (node (lf 125906229502117) (lf 9297969744653746339864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1008922871206674510) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 8707908119275567382548) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 954846689524039704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 936833943771676680) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429720636300764741676) (lf 891813891355901974) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 756688309476966532) (lf 107213927809068) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 1135001675372658732) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 118755510911008) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 972886382169751588) (lf 7986913385) (lf 7986913385))) (node (node (lf 954846693886673028) (lf 1008906378532118582) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322663) (lf 9298167914032467279916) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007711) (lf 891794099206782984) (lf 1007711) (lf 1007711)) (node (lf 3408153) (lf 972891882009591888) (lf 3408153) (lf 3408153))) (node (node (lf 1279072873855746060) (lf 138546787303491) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12953559213) (lf 918834384642572342) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 9076536752677232869390) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 878288798956634136) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 6641602572536254922782) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 936833944040112140) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 1062939679260966944) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828891447050372) (lf 819749701120606252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 954868685393788992) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 1044926383417786406) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007731) (lf 972886382303969318) (lf 1007731) (lf 1007731))) (node (node (lf 100615582834823) (lf 107215269314624) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 9076861052532334362712) (lf 3178785) (lf 3178785))) (node (node (lf 8191210140077751713934) (lf 92369177870360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 918839882334961728) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 972858889278324756) (lf 7047258149) (lf 7047258149)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 89620398915608) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 7084369466302363254814) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 1062934733740933134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15839592656) (lf 972878680487821344) (lf 15839592656) (lf 15839592656))) (node (node (lf 14026924173) (lf 878300895061114926) (lf 14026924173) (lf 14026924173)) (node (lf 101716973740197) (lf 1135030262674980960) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 936849887965347896) (lf 53332287348821) (lf 53332287348821)) (node (lf 135255903944894) (lf 129755660517424) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 31337759301641) (lf 123158389325896) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 7084369478396991160372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1135030266232471756) (lf 1062926485121400844) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3375405)) (node (node (lf 1466531) (lf 7822203197156533583896) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 138546787237960) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 8560117993903508357140) (lf 1892455) (lf 1892455)) (lf 3490133))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 918821190637289502) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 738675561106538518) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461525) (lf 1108013059601661984) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 918833290969448500) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 864785691690139692) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 130855172268142) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 9002947957855609290808) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507017) (lf 13086933070) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 8265060178308352278580) (lf 1466539) (lf 1466539)) (node (lf 6510223393) (lf 8707836057283482812428) (lf 6510223393) (lf 6510223393)) (lf 3162419)) (node (node (lf 8412490009117514285188) (lf 9297978751853001097240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 1135030259721961550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 828744798566613014) (lf 1908841) (lf 1908841)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 954846689658306584) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 1071941932593037320) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 972886381230227478) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 107215269986368) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 1008901985317683246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 747687708499165220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974905) (lf 1098987171736354852) (lf 974905) (lf 974905))) (node (node (lf 954862087250813060) (lf 105557948653632) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651925142) (lf 8264952088618760306734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844770111562) (lf 108860778217480) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3375389) (lf 1107999870830952528) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 756691609017630744) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9298077847537477845046) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1044943974731415566) (lf 1892547) (lf 1892547)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 783715955561054232) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 7822194193255813709854) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1098963530625744908) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958119) (lf 1107976775717404704) (lf 1958119) (lf 1958119))) (node (node (lf 43433863536647) (lf 94568939323436) (lf 43433863536647) (lf 43433863536647)) (node (lf 8929043885775664726162) (lf 112161460944968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 1107976778201088038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852565098911132447113276) (lf 9076861025044543668262) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 711652314142883974) (lf 1135012670153392192) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288719541) (lf 1008901980485648430) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 1062958372838277128) (lf 6241820749) (lf 6241820749)) (lf 3293473)) (node (node (lf 35736342749209) (lf 7084324427007554584600) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 9298077853035035983936) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1098959680723746836) (lf 7852564517) (lf 7852564517)) (lf 3539277))) (node (node (node (lf 1543577607) (lf 1008889885857701912) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 9297978755151535980574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 747682760227078164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 936856480001851424) (lf 16577880243) (lf 16577880243))) (node (node (lf 114358739894408) (lf 878307492130979886) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 936856485035114564) (lf 53332287348809) (lf 53332287348809)) (node (lf 794689) (lf 891820490707468344) (lf 794689) (lf 794689))) (node (node (lf 48929945329673) (lf 112155421147203) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 864790089333997620) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 8707601870102859120652) (lf 6510338079) (lf 6510338079)) (lf 3506477)) (node (node (lf 10773348923200854310916) (lf 6715425574329711493144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953551032) (lf 138546787303496) (lf 12953551032) (lf 12953551032)) (node (lf 7449927719) (lf 7969876226739257507860) (lf 7449927719) (lf 7449927719)) (lf 3424599))) (node (node (node (lf 1188963496369373188) (lf 86866653634590) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 34637904994343) (lf 954849988058923038) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206733) (lf 108862054252566) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980628) (lf 891803996690628644) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801155093) (lf 98966985949236) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 9298023798844391161900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493337) (lf 1044949473161969744) (lf 123709622493337) (lf 123709622493337)) (node (lf 3358987) (lf 972886384317235268) (lf 3358987) (lf 3358987))) (node (node (lf 119309428007061) (lf 138551552344142) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 8265096207105371308084) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 666610812324053006) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473717)) (node (node (lf 30239724199943) (lf 7822284261949826400280) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840311429) (lf 1135030259721961558) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541542568) (lf 1062931982679539734) (lf 128108541542568) (lf 128108541542568)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 1134990677303279640) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 698140415009931276) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 9002947939163911618582) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 11275624534) (lf 1155085) (lf 1155085)) (node (lf 167129056133164) (lf 954862088324022324) (lf 167129056133164) (lf 167129056133164)) (node (lf 102762974726246480931749908) (lf 108862658273316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597337) (lf 8707836070477622345764) (lf 7852597337) (lf 7852597337))) (node (node (lf 47832447000599) (lf 918841539252813888) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 819750794927980590) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 891802895299936264) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 1098997069622706264) (lf 3490077) (lf 3490077))) (node (node (lf 10551960966121102950414) (lf 711652308840333336) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4362592303) (lf 1008906378532274230) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 9076861011850404134926) (lf 1925283) (lf 1925283)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 864780748853870616) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 783713201413275678) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 738675560569667598) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960233) (lf 114354578391072) (lf 16040960233) (lf 16040960233))) (node (node (lf 9961593105864873598982) (lf 94568939372588) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339638464533) (lf 123156577386568) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 114359611818032) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104597278908) (lf 972878680487821360) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 819742003734659206) (lf 112163272884296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719513) (lf 9298077843139431333934) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 8707908112678497615880) (lf 761933) (lf 761933)) (lf 3260709)) (node (node (lf 6510092321) (lf 7822194189957278826520) (lf 6510092321) (lf 6510092321)) (node (lf 4362592305) (lf 1135012667535769664) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 92369916772382) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 7822284265248361283614) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720623630) (lf 882790749048438804) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8389566549) (lf 118760544075808) (lf 8389566549) (lf 8389566549))) (node (node (lf 13959790728) (lf 1008913530592428078) (lf 13959790728) (lf 13959790728)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 1071964473856475204) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 936857586492899384) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107210772) (lf 112163272966220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751533025017898) (lf 864790090273521716) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843423) (lf 1098955282677366796) (lf 1843423) (lf 1843423)) (lf 3440943)) (node (node (lf 99517145063557) (lf 810731501045317656) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 9298113888429124780108) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1044943975134068756) (lf 15638257863) (lf 15638257863)) (lf 3359067))) (node (node (node (lf 1188989885655097348) (lf 1008893184392323102) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 25841409253391) (lf 8265096195010743402526) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 90170355646496) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 1098968476816900132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516071190675) (lf 1008913530995081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 7822338316140471222316) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564360344) (lf 1062977065811017832) (lf 14564360344) (lf 14564360344)) (node (lf 3293455) (lf 1098987173883838532) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850667656) (lf 1008922871206674499) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389140541) (lf 9298167918430513791028) (lf 8389140541) (lf 8389140541)) (node (lf 123709823844560) (lf 1107963581577822222) (lf 123709823844560) (lf 123709823844560)) (lf 3408183)) (node (node (lf 10847144912192639614982) (lf 918817891968155672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 698139315229851656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 891802896239460374) (lf 16040943819) (lf 16040943819)) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 918817892639277080) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457193447558) (lf 85221278351368) (lf 126457193447558) (lf 126457193447558)) (node (lf 59930162339885) (lf 936831191234248726) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11342520453) (lf 1134993975838007326) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122169894) (lf 783720904437121068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089987672217763986) (lf 13288824864) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577781943) (lf 8560172045895129923620) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 878307492667850806) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 9298113870836938735660) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 1099009159217447022) (lf 761931) (lf 761931)) (node (lf 3211543) (lf 9002983993249698086980) (lf 3211543) (lf 3211543))) (node (node (lf 2214764557) (lf 123151745466435) (lf 2214764557) (lf 2214764557)) (node (lf 8389107757) (lf 864791189785149494) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 7969732108252646506510) (lf 1892581) (lf 1892581)) (lf 3178809))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 92369580523550) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053954476615417994) (lf 828747552983023628) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 90163174998048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988677) (lf 783720904101576748) (lf 11610988677) (lf 11610988677)) (node (lf 3691405331) (lf 105564391145536) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771141) (lf 882796796832153638) (lf 134704738771141) (lf 134704738771141)) (node (lf 729145) (lf 1098969576328527910) (lf 729145) (lf 729145))) (node (node (lf 100615582834835) (lf 954870336271843392) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 864786791201767470) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 891813890416377864) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 8707908152260916215888) (lf 3473695) (lf 3473695))) (node (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 105558888218688) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 828743699054985236) (lf 7315726437) (lf 7315726437)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 918841536568459288) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 7822230222052832739358) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 108862054187022) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973843176) (lf 882806686598234144) (lf 15973843176) (lf 15973843176))) (node (node (lf 11745353871) (lf 1008913530458210348) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 11274993742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856315822102) (lf 134150821412912) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16510730430) (lf 114362497499184) (lf 16510730430) (lf 16510730430))) (node (node (lf 18143619768329) (lf 116561319460936) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288604825) (lf 1008901980485763118) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832804045) (lf 7231790286609372577804) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 4362477601) (lf 1135012667535835200) (lf 4362477601) (lf 4362477601)) (node (lf 16443547845) (lf 1098959680723877908) (lf 16443547845) (lf 16443547845)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 954849988058873886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 1071941933398343700) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576213) (lf 1107999865461932064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 878307492533633076) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 8264961094718503436332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 127556637646952) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 1098987173078532152) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 1135019264605519939) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 1008905279020531764) (lf 1564851) (lf 1564851)) (node (lf 6510288977) (lf 1044943974597197836) (lf 6510288977) (lf 6510288977)) (lf 3244337)) (node (node (lf 125905692565637) (lf 7084369463003828371480) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 1135023662652096590) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 9003056024455457079316) (lf 16577781959) (lf 16577781959)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 83568655712280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 972862740790706184) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944442740780) (lf 7969822184643240591382) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1006739467) (lf 98967322124340) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 95668786495534) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 127553751547936) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913337) (lf 1044943976207810596) (lf 7986913337) (lf 7986913337))) (node (node (lf 954862087250813074) (lf 1008913531129298998) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135801968320663) (lf 7084360467899201519662) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 9002677715489687502856) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 1044949476047650896) (lf 3424537) (lf 3424537))) (node (node (lf 1279072875734892564) (lf 1135030262339436640) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 16980123837) (lf 1008906378532159542) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 891813890819031054) (lf 1876131) (lf 1876131)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 92369916723224) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962452104) (lf 7084324430306089467934) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 1044920335097200652) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493358686254) (lf 1098968476816801824) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 105564391260224) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1062940781927301158) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007723) (lf 1044943976342028326) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 1008911880586788928) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 9298023799943902789678) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 936857583271673864) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 9076861061328427384936) (lf 3211553) (lf 3211553))) (node (node (lf 2214846489) (lf 92369177985048) (lf 2214846489) (lf 2214846489)) (node (lf 12819292335) (lf 7822338327135587500096) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1044916484389994516) (lf 7315693637) (lf 7315693637)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 83568655622168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 819741998432305182) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1071941932995690510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1990771) (lf 1098979471933243424) (lf 1990771) (lf 1990771))) (node (node (lf 14026924169) (lf 819750800632234030) (lf 14026924169) (lf 14026924169)) (node (lf 134702322573477) (lf 783720897994670124) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603593) (lf 1062950677531951160) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024097) (lf 134153707094064) (lf 1024097) (lf 1024097))) (node (node (lf 18143619751945) (lf 138546787188803) (lf 18143619751945) (lf 18143619751945)) (node (lf 864792845495894168) (lf 819754093060210740) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826911) (lf 1107962482066194444) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1351717) (lf 783709903817916440) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 1008922871206674504) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 8707691946493453205524) (lf 7449944167) (lf 7449944167)) (lf 3539285))) (node (node (node (lf 13355901063) (lf 86866250981406) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7822338308443889827870) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525640) (lf 747682760361295894) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104664461493) (lf 1108015258624950304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3556941843) (lf 98961281540148) (lf 3556941843) (lf 3556941843)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 134153707413620) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 9003074058645175894072) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007063) (lf 123151745400899) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 9298077846437966217268) (lf 1466523) (lf 1466523)) (node (lf 106389051217826615441096736) (lf 9003056020057410568204) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 864774696171208728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 1008922871206690900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 108861717741590) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 8265096191712208519192) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 1107970729612066824) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1044943975268286486) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 112161461657676) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1135002774884286510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 90170355744804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958569) (lf 8560226089090658467876) (lf 958569) (lf 958569))) (node (node (lf 1237015) (lf 107215269199936) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9297969756748374245422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 936823494652723208) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 1044953874094162008) (lf 3391773) (lf 3391773))) (node (node (lf 18144022421519) (lf 6346391613663047041048) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135012671898681516) (lf 1008906378532208694) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 1062958373240930318) (lf 1892515) (lf 1892515)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 878297595049787416) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 8264916051025648255006) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 1107970729880502284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 101158828245024) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863667727) (lf 107213927022636) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 11274928200) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 101165472088112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527037) (lf 882806686598234160) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 819742003801809042) (lf 1135012667535679552) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101717107974313) (lf 1135002771931070510) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369941) (lf 1098987169857306632) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 53328528793625) (lf 774702703623634968) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564847) (lf 954868679756595264) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1107966880112705556) (lf 6778560549) (lf 6778560549)) (lf 3359055))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 864777994706092062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523139599) (lf 85222083657748) (lf 44535523139599) (lf 44535523139599)) (node (lf 1108019665060905138) (lf 1098986069003108384) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 114358739894408) (lf 95668450951214) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702591025301) (lf 6715425585324827770924) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 972885279906660420) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 7969876246530466807864) (lf 3195139) (lf 3195139))) (node (node (lf 31338296188937) (lf 112163272900684) (lf 31338296188937) (lf 31338296188937)) (node (lf 1007679) (lf 7527136372163099492404) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 9002749775282748817420) (lf 6376054863) (lf 6376054863)) (lf 3522861)) (node (node (lf 10773348927598900822020) (lf 7084360455804573614104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 1135030259721961544) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 9002893894868871446548) (lf 7986798631) (lf 7986798631)) (lf 3473751))) (node (node (node (lf 9740205143286557491204) (lf 107212987547678) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 86867190595614) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 936833944711200790) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980596) (lf 9002758795676143108132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941829) (lf 98961818411060) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407855638) (lf 918828887084433452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034163412) (lf 1062963871671484496) (lf 15034163412) (lf 15034163412)) (node (lf 3244301) (lf 1044943978355294276) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 116554004594755) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 9298113875234985246772) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 9002677718788222386190) (lf 123709958095064) (lf 123709958095064)) (lf 3506485)) (node (node (lf 56628540203047) (lf 864774697110732824) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 107762542403652) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449976939) (lf 1098960780235374614) (lf 7449976939) (lf 7449976939)) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 9298167903037351002136) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 85221546655756) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484301) (lf 8707836062781040951318) (lf 16980484301) (lf 16980484301))) (node (node (lf 5167751181) (lf 123156577935456) (lf 5167751181) (lf 5167751181)) (node (lf 167130062790702) (lf 1008905283852566580) (lf 167130062790702) (lf 167130062790702)) (node (lf 102762974726248130400518164) (lf 1062939682415673380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852597305) (lf 9003056033251550101540) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832446984211) (lf 105558351306816) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558581) (lf 8264961095818015064110) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9002749773083725561864) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 1062977068696698984) (lf 3522845) (lf 3522845))) (node (node (lf 10551960982613844549654) (lf 7526983234382605828120) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362592287) (lf 9298167919530025418806) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 7969669061156398088212) (lf 1990851) (lf 1990851)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 747682759824424974) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960209) (lf 118753161773088) (lf 16040960209) (lf 16040960209))) (node (node (lf 10671480971) (lf 94563235029036) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 138549740404808) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856315822162) (lf 118757658394672) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104060407996) (lf 1098979471933243440) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1253401) (lf 10939383880) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 95663283617838) (lf 101717107875993) (lf 101717107875993)) (node (lf 1024093) (lf 9003074032256896827400) (lf 1024093) (lf 1024093)) (lf 3309861)) (node (node (lf 10625756967207516225560) (lf 774702704563159064) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592289) (lf 954868679890862144) (lf 4362592289) (lf 4362592289)) (node (lf 15638241445) (lf 9002758786880050085908) (lf 15638241445) (lf 15638241445)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 774708756708950046) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 864777995645616158) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920481182758551566) (lf 108862054236180) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389566517) (lf 127556637229088) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675923) (lf 1135002774548742190) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 1107993270875504708) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 972886383511928888) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252196339615170568) (lf 1008918477656555596) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 7674674273965792755724) (lf 15101321375) (lf 15101321375)) (lf 3457327)) (node (node (lf 125906229469349) (lf 7822230218754297856024) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 1008918473160179788) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 8707800032884510294036) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 10268778631) (lf 1008895937332641822) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810447) (lf 9298113863140357341214) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 91269867290656) (lf 5839167571) (lf 5839167571)) (node (lf 1135041811574325428) (lf 891813892295426084) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108257235091) (lf 1135006073083625524) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163352) (lf 1071984265065775208) (lf 15034163352) (lf 15034163352)) (node (lf 3326223) (lf 1107994373138595908) (lf 3326223) (lf 3326223))) (node (node (lf 972878684850651272) (lf 1008922877850550356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 864791188845625398) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 738668407435853838) (lf 843877) (lf 843877)) (lf 3424567)) (node (node (lf 100617059377319) (lf 954846689523990552) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 698140414741495816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 9002749780780306956310) (lf 16040943787) (lf 16040943787)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p28475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d5238ec71d06ba422e3f887929fe3070c13c8ff0a113155c21087d58a2a1f542614e9783923a5a201c5e708051f1e40f87c6a10f0adc07d4f679ece0f22842c5e906023eba841c06f1f290fb61eb83ec83fb070c0fe457d80da0724187857c9a33072468c502f838640ba840c4a902ea13f274cc5150fab1f5440a87e09a330bfc68c46919d161a4474c507f8ba640e274cce990bce036c83ec06b1f2d41ee2d585cf0bdd41261c583d09d2f17a482446918d223a5a3ffc6f30ffe17ba83cc7ff0de541a60b89068a0ef01bc3a0507580ae01d27abc3df1ead41ce2a384b4a0e3177418cc3df063120662ee8708880f17741ef8071080d200640c88008df3205c37c504f849a16bc21a904ea0df1acc307506d9fda0a72835c01b019141560e19054a0d300f404650678b7a40fa3a1c743102e1bac03a50658a8241162ae8578800b0014091503f895240fa3c5c8290f160d7274bce97208a3a2c00c85dd0805417e1d683d09397267482f89caa0c70e441725039838640e2830c6890b1617d282fc3b503494176160849301f5416e1c982dc89770eb479c44b7896e146425d50598a82415e2af857887ff0f741ff505583f60a7c7f6cfed0e85414e1b083caa0a3177c10e807a8e0b205c382430d87ba0c32827c5f70c19413632a8372a09716542cb80248f470f7c2dc830d808e1e8a183c307061a0dca3d1c44907f9083e290857880fb0724107407b8b7a17d203bc7a300ed000603d800100f94126180820ea08f0f5c01783ec9f6f059c7db503f87ba40fa822ce970e823a2a821c7170e453fce11e83728f473fcc3d150418386175c17881fca07f012c1ff503d87721584364503b87ba16f41ff4ffb838605341768ffb00f540e613b81faa06f010c7ed5035877240ce2b081a8a0631484225502f84f207ea816c5990ce93fa61ef8fe8a05701c47ca50298ca2171c2d150278b8e129c7f54f4587ba3d12378c7e90de140960b68061011910262f3831980ca102218bc31706ce0c62811c5bb0be93f7e0e08fdea043070c13b81fb01721bee3a3880f0df53e26006800902651d2600481348e130f7c20142e78e92202438442e385ce0d841714d1980e23e22689c51702770ecc36441378276005409b4d0b9a1634641618d12a03f071c02281e88cff039408546798cfe162c33c501d90461d4e4068752a037197c3318bc28eaf1e843ab501984660a2280bc5cb03e1405618783030451404e328867684230ec41da8210a0230ebc188500f81ca04d2806c7af103e1ee23ffc7970ffd07560e08031049e0752805c6510cf540261d583d09ec706047b1852aa00f07242bec5e9042115ee2be85170af51e561ae87a10f291dfe40a877e8caf120c32b5005839608dc01250039e720d1c085500187520f2a7ffc1c90bca168a7fec1c3028e0bc403a8ffb83fa3fe67a086ea81d303a42434ff789423faa7fac0790e731ce47f9c8190dd91d9e40787669fe317bc0fd8fef9e821fda7f6c8170ec51f2640a87c89fd70f747f4c04107fd3f9e194833116fd0fae1eb83ea9fcb07040ea4fe381e2280a7f0c3d70b56103c1f54fdf857a16b401a81d69fbb19c435e4fdb81ca04327ecc56107721b2a7a3c3b11e8d3f5e3638301052d3f561d18119033d3f4e1d280b7034119b633686670b4506a60c081a89fa30eb42ae86c90bc20e3c2a286bf0bf204527e7c55d1f9b0eb43654fcb89863f26370872487ab152c35f41158d7a1afc32885c10b45043e087800d02290f4e1ea835f07a51b6602583fa8daf001c36c86d69f8f17f4213440b80de102a387c8150e1d102e1ef85e708153f162de83f89f8716b40ea4fc187661b1a7dfc65106061a227dec2b306e53eee2a384509f730aac1894fb781ca04e27dac3dd038e0134012470190321c02403c817100d313e627852a9f67172c02683fc8f531fa43d44fb190321ce27d7c6510d113eb615b834a8e8317747cb46df8dbe1d0204dc185013510161ef84049f5717ac1484f9d803604f2390cf9d0e413ea622e8fa78dc61c9a7d2c2110bca3e8e2f486cc9f4307241084f9f81ca04ca3dbc7b71f3b20a43f54f9b81fe04140124f99846a0a527cbc3df08153e561ef85eb08153e4e0e485eb04211bde40786f69f230e3c1e84f8f90521eda3d3c7a70e0720243814803901e200a3bcc6510ce91b9e37387789f1b15141c986be9f1720643d14f898bd6083a7c3c7eb0fa320a43e847bd8e2e1fb2371c6e30f791d3e40f874e9f0b3e0c26447d98fe21f62370c6e10fa93e0e3ec87f10f053e063bf88150f753dfe3d487e90e7d3df63b988150e313dee3d188190ff13de63b9881510413dde11a82909eeb1b944124f73871a0f2a7b8c3431e6d3dbe0e581cd06e53db611a82689ed70d8c1484f6987363d327b3c79b0e2f207c38b4f6583b20e441314f6381d206a23b8c81f0ee13d861f083e30a553d7e15282c89ebb134423f84989eb713442ab8f5988fe130a7abc06f080d3d561558f53846a0e441b94f518a7e063a374c6e90fa2130a7a7c39d07362c6a7a6c2a505ed3d2e19f817c9e93041c0bf4f47830204ac0d44f458b8e0ffa7a1c7371e83205c3a1475f901a1d7a3acc8290eb13cfe0728024835706040d5481d903e207279ec7991e7720a439047298fe21ca279cc3411e6f0e2c1e54f3587220992372c6e50e39) (q (ReplayFast.packedGroup 6 0x18f42bc902300f63a442908e950d72112c3598a72817b065c02c84ff0ac63a2c37f80bd0dfa202c4d081411b724204741842f1d2216e431e87c30c5e3a4a40bd0911cfe1ccc848872d058205446fe8e29103e05240cb8995214626c2399c80f044a42440a88dfd00b239fc73a8e291cf20bb413b83c10e65203e8488e7502a237f473c8277101e01647f88e28901f174c747472d85823a2c407872d102e20a68388d84901f20a402080631f2a023410e880e90e7176c2fa47c38b9a17d2396c72d1d160544848880f044a20a402085bd07fa10a46fe8e291cf2065c02c8e8b1cea428413b86ff213e17642fa46ff817a11c437f87c28e5b3a2c0a890911cfe37f47148e790782065c0a48059214239d40df82ed04ee1cb47a081f885830b0443981771bfe022c6bd8d811afe0f041e98aa69bff21cc84882c102a205dc6fe8e291cfe065c0458e790782289c5538dfb87560692439d0911b0a0544160909101163a2c6fe8e292142065c55e90a3144d1c1e81080d889f30ec40d242e7891e4092160c13f02a23a2c27c882902e605dc84890291b0a37f402c8e29032e39fc173821d00c6177c03e902305d23a0c6dc8e9501be00dc1608493024603ec380870685cf20a40bb8173212239fc6fe8d851c52065c02c813f1b7239d406f82ed1cf2048c13b82e703f113e674584f91b0a01943a0909a89f303641ee803b1d164244439817302e238a44078e7f0b7a0ffc1fe80ff011601fc05284f903920092439d09101b200ec0a88e8b10e605dc8138e850b7a0ffc7fb84f51c5216f46fd803b07fa0f740cb808b00fe02942fa85970bb2009484f80eb06c20d9c1e581a514b606f453c4dfb9bf637fc045868f0bea176c7004e8590e6409c84881771cfe41fc7474873a12203641ee803b02a23a2c714817b101e37f40cb82250b7a0ffc1fe8873213a427a439c547101e05ec112887300fe203c112803b014a3a1401248738b2e21cc8118fa5034d3a1624280eb06c20d9c15882ad07a20d22414c82900ca1d047fe8e85081e3a6a851c55f034d35466a88e29030e36e2850ce8d0ad238a284fc4591d253d162578f44a13b176403d509b9b12205c0bb90271b021a7c6c55093993a14aa83fc69f1d2905460a89051807603627bdcf7b1b0d3fbe7f78d86a0533a3c2078e829ffb10642068e8682a301840a884051ffa40a41128e7e9ffb018420281511ffa40a6046816b1cfd40966c385ab006e1fe47c583eca0433a3c6c28e751cf2174c7eb8f410fee17bc6c385a71d060c347484ffd80c210140a88e7f043210147148e791b0a3a3c73a85d300b609dc7f8c3c720a93f5e02d907e9fa3174c0fd4d878b5617ba6c1cd89081e360a40bcd8708323622399c29f1fda07e20a8c1510e651da62188fe08e6701842028e288df7170c1fe415180c23a2c2028151204a1bec2bd8405063a39e474683c10ad20f4c5d446fb9d16203c414905109f320a44078e791cea36141e0827700b641542e6807a82a301840a8808b09f2101418e8e790782205a27cc405063a39e474683c102b21cca0a8c6fb043a3a2c0308405101e05b418e8e791d1e0f042078e83204e3a5427c87691b720b8c0a882c107a6275a27cce95063a13e42548db905c6054416089dd08d6278a7e1c3c10e65205e27f87691b720544399c3d313dd1bee74580610116101473c8e751b0a0f0413b805b0e66207c27f87691b72054437d476981ca403c09c83b10ec7157c0d5473387823a342b481590df70a7c3b187691e821ccc0fc8817037d02ee05d86fb03f5203e4078e8c9f4b147c25a4f698bca0832414ce8d081a3a0a40fc56309fd205e0ca82e9026d20564fc81b1134d203e20c8e8e8daf02c436b480d80aa3ff2404c05b20411fd61d98fd68fe7174c7f847f183923e923f4c3dd21251f9e029907e8fc7015c81c47e187ba40a23efc1c11f851f367e88fce8d6b1aac35a41d38382074a0e8c1c103a1075e0e081d687df0f5c1f747a1863e3da20fcc1c303f107ee0e181fa8f0b1e843c2472b8f421caa38fc7a10e3d1c4e3d087128f671fc43e647978fe21eca388c7f10e211b763cb86dc8dff1e5c37f46f38f2e1bca003c7e9000d1cd63f487348dfb1fa437e47b1901a1ec23b9c8150ee51e3640f878c8db7207c36d47af903e1eba3c7c8290f1d024641480908ef720a43bd473390121cca3e0c80f0f811cc640787308553205c15445858fea16123eec7f30b0914563f385148f271f8428a47918fc614523c7c7dd0a291e363ef851486bb1e4c1ae476d8f1e0d7237ac79106b91b6e3c6835c85531db415440918dea0242003c6db000d1b7636e8006a133178c38442118392084280bc1c7202d07562d881d481d30f8c0744fc787c23f1a7e9c55b1fa51b661ee86d8a12f0ea47b9509580de10127e2c3dd1f8903ae0c180ea847f072c11f420d83920832213c3e1084d07c60e381f083df071c0f741eb838e07aa0f6c1c703d9082e0e4820a87f70f741fd440187ba100215ac1cd0569121e1f1848683d3071c0f441a78302069a0d6c181035906960c081a487fb0f741fe43f987ba0fe27c9c0711f253ece1ee8fb2a127110c1fe508b824a0092136c0bf0049099e133836304d91f9628a835d21161f92745ce8b0d2242460328404a11f0194846c5e31f2d10261ef8408861b170c1864f55875e) (ReplayFast.packedGroup 6 0x42ce821818e9ef33de416450b1816e1182857c2e506da0992856c09d04cd42ae3e887aca1530e2c82f50a78f921252852c3a907a1128e251852aa147047417b50a1854a1e2a84fc2bb04ad42761bf8535013e426e07c8192a107031c3b1508189ea15042bb507f868e0f4a835c36303e60a42828c7b10e3540be01f808ca05317240f54f3790461ec421c470d8e2e1c3237dc04b0df50cd61d383351e6d408608b86810629403e0ff828e9fdf1b8c22e481f874e207a79fc5b71b113cce2df803f03d93cc602980749e5f054c6c2873900013cb60338f3e9e5701a45534f2380ce41ac09e4f0b805a3fd46b94ef19cde1d2a37ac2890ebe1bd2769c5d30b5a17ba75ac55d0d91360e035908c89f3124c27c49ad88c21b8c3c8470580d226b2140c5cd0e1107f62d6802d0ba6014c37686eb1f623d043ef81d70fce3f440fe82a506fe09f414086d78f161d3412a458382ea043a223c047088e0ff2091c6eb0e0a3d0437681c31b060bb406f858303f21b5c09141d1857a0742257c5cb095d3a8e7c184c282b7056c84c8f229cdf1bc403c4e238b6a0b0c03a873903ad37ae0248fee800b065c0024db98b9601346bc4d9d8fa612fa6b9c5ad1b11350604a8fc69a331d9c14e47ff8b5a10022ffc5ff047d16262cc85890cf51fee2d685cf00b23622399c0290df3014c03c45a984263462257c04d07fd10063ff807882b710040ad8e2288034254791415b880235cc37c8d41005201540ad8db900e9056e79186eb1e8216a40ad8f2f1e6201c403584ae8b53101479144af9d6a1fec6ce440182b63cbc37c8d410802107420f84171e563c8c7968f0b008e110c7fb8fb307f616942c385c71d4612242548f571e6600b46f58e230586050c06f80fb81f6075a200c15b1e5e100475185ad1e62173c2d487ff095d16a679186f91a82015402b8e2321063ad2257c4af0df201e46a04401895e1be46a084011b3a014c03c84011b3a3cc40ad8f2f0b9e1bac37888070ffa3b4c6c385ef1e1616042d287331fee116479544019e4601ac20086f91a823b4c73780570b5139be79886f91a8237ac737814f00021bac7a08dff0b533e5475a4401808a071c2578f2307be3cc40ad8f2f0b9e1be46a08ef11b3a024c035802501ca388c02a80790de21ff46c385ef1e1616a42008f329de301142578ed30df235040298f3102b63cbc2e7827b00f21bbc37887670ffa0a746c385ef04823c2c2d4901705b63cca3fdc2831fa112be798815b1e5e3c8c37c8d41005e3c2c0168ea30b963fdc795802b1bd6009c2e784011e6616a425785ef08b21ff46ce86f1012601ac0008e6f1f6a051c77844af82b63cbc01386f91a8200b4751802f1e1600ac6f584011e6616a479885cf0bde1fec3e0846f08523eca200c5cb095e0b6c20080ab03e13ff62de8ff682b7056c7914f4580963d127fbc0470fd13fc621c87b10f213bc60728e229af7085c6bd4dff8baa40ba0adc7031da63cc437c8d411b3a3fdc0ad8ef11fe21be46a080530dd601d479186f91a8241dc6ff4ff18df23504013802d00563a8c6f58fef844216fc16981ee82b71be46a08ed31e623fc46b98fef004e00b4017802b1d463c2c6f585bf20ce3cb40ad8ffd0dd6000420d87e91e553ff637c8d411fef3d047fb8eb5080e3c8a7fbc5d50fc53dee15f8f7a9fe31be46a080291fdf1be46a08ed300a63cc47f78f231c461d040a6807100ea3ad437585d51e821f8a7f7d0771e453f0e2148fa58b6e0faa73cc5d5005239e27bdc5b503ad3da621186009eab0aac18a4e9b8f561bcc03c4e93805201d2381c5dd20f903ee38180fa9d23151435f4e858bba408a73cc2831ceb01e47fc81fa9c0317742fa4dff9b72388a6fec5eb041936e60a38e6e9b1b10c455a4d89806209247f24d85806e0af40eb4d8380ba0bb40fe4d8187223db237cd0911e4502e6030816b011901667d887f90bdd001602c86f90e0a001405c4d7f80b609dc2e990549af7177c2df8d7980fa08340f78f5503d935462e581ee8e7b172c0f647038e061cf2204c5d3081111563be82f6889f113c28d8454954f0a344e5c5e51f4109b6072826d201d26b61468f6890533dec019412381be0514091481f867a0f2a40bc2ab05b9203e2f4820c90170acc32b47c3847a168a399c27b0c591cb61d983728e0f151435c42fd85fa04e2204cfef1fad0b061dc81518ac206aa0a4c543089502f60a882c1017a102403187071af21ccc10c8d7f1b0235ec0a48fc28e0f10240318f9505821c1c046803b007a3542383c151058202f4204870700c63e5410c872c8ed30404075472d9cf21cb473f403380661da2396ce29032e05241e0899d1bf627ba383c0631f2a37f2204c70720e210246c244f98b660fb2204c2c102a202f438384f920e210246fe44f9844a41c473a8e791cfe09dc64e8dfd1c52065c0a489ca8813102427c86fe8e0f424405e87068dff26b455d811b144d10264d68abb023a2a8a05ec0bd0e5a3a2c4148d851b12360c20490271b1a1a346c540bd858202f437f8063043a1cce828808c8dff02f40318f950e5a0b040a88e8b2052010404682191f2a39e473f8dfd1c5205240cb83c109fe428c1e9899a8dfb0d7c18d462f8bb2192205ec2c10e5a203c40b84ff09fa15040a890a30e6642447458dfd1cea38a40cb8e7904ee02f4233909f0bb2))) (q (q (ReplayFast.packedGroup 6 0x30bc2e78212a2cb06140c082790baa015c0fd874b0de2032460c8f311856050c84a8c1c915322a48b1c52306d61b2a812d163204a30c28b1c249049a327a73ace7504f609dc6584e758a52148c28e8527187e09e462748b9830a060406448a986ca0dc41348529030614740c288a91986309473a88b908a60f74012859722bb3e5c65d48b9992e093c0c18185117210d465c83dd004a163c1fe4e75830606140e3802507be32ea613cca704ee311245dc183030a22ea454d16303060614454824b049a30840e38c26918306140c080c904de39d245dc1ed038e163401248a986ca0dc4134915d22c6459428e852908a622a445c916908ca02bc315818306d606140c091671176071c012858d1182218444681f10ab6108479c846111661efc1cf81b10e56068245dc183030a45ac01288bb111945ae44588bb8c8208aa45cc183030a22e445d8024a2d345a4219842f185145a6616843519a9459e0c181850302033c8b48025118222ec430888d116e022c2339167106545a60c088bd10be22e444588b50116119c4189167835e322a454c37103060dac0c28181051e22a48b48025117a217c8b388b8a2d3060446088bb10c2459e05b8c45086a30628b2c36506e209a40c2818307ba00942c78fb522c64574294836b0a3a0ff422891691116459461186410456033c8a89167183145a60c2818307ba00940c0885f1f6a11dc63e81b31185459e13b88a8a2cb06140c183dd004a163c1fe84290b62075439d880308ea183c36788c2a2c7060c0c29161004a165c7cb8ce8a2c30f7c674515d830606140e4802507be33a428e852907ba114c8ae405980b21f7a8aec3df07ba30ac12688bb086a334a454c183030a22a44538024a04b092c6104c27804a0f7c6154213830a060c7da8c29007e01245fc8c1b082e40942f784930ffa30d437885c90002054c613821322b9457e08d819c9fbb15241c98fdc9b7317ac0388db8a2bb0b540f5515b813e06428acc1ff067e08b28abc6130c36168a8aac4690a5e027c0c890512235454e2e185c1096145460e581c9051d453e29990b485b70b6c878514d84760a528a5c3dd07c2112a88dc52f2235452630c86110b45451e334866f0b4545162c985870cf5450e1d8812b0349450622e913f8dc61f5a89ec3b102620692861c4111a4d42fe0ff82929083020406d442b908210ac8614f3788fe134c24c499d8a763cdc889442b9082267421590be90470de414c8822a217022c06e50f18b9207c2245c33f0406089a14bc46917450a4e14b8369052510ae420899d085606c45748385222e14b42a1854517422eac3558609091643c435a910b1035122e0d88ae9222e14b42a18ba10a8a2eac2a08ba5091615ea411c23304a9122e30486ab013e0e142328ba30ab6108421c87ad0f6a1ec43c7871f1046064c2459112a277187c225513988fe1e3a89ac639226944de23d9130a26b0edc36551318a8a411286bc0cd052921064ce884120fe435c82f838b07a60cf418e847b0af605dc06d80af15362a8c55d82a521d9435e83f91212262435a899c33d07a544c63678abca24719941645103871e1afa7cfc3ad079d27f61c2909d0cca1c7c4139112936f0bfc0368f9e90870e2c8524841933a10ac891847b035e26dc4208843070a1f34893905f208a280c4fe838b0a5a15043049103219a27fc35a8f75213944be05b90ec94cb2994144512d80da082a895c5c503d5448e0d781b31401440e0d789d894cf1b6c3be82f294cb1ca43b04a31863a0f4a4ced10314ae28c44ce83d3068e289a518c42b1462448c53583870d9e29a48938a650a7611ec822854114ce197404f80f32253444c7ba8192a24f11d42a19044a24b07fc1485123a206295c890c38f20bd444e304853b0d69440e8899102a23f0cfc113511d86b2090c163511b884210e2889d1170a8a444a88cc47f09a2130a88bc55d222b11ec2bc51038daa29a2865c68305ed1f761029010800f001c3ee442b8856440c86591138da229aa865d10308560e5486581bd14d144463428687221f187430a85a2a21b021406e5103885642e452b50c5871a0f42858c34307a510ae86290b9036227bc85f910309ea2e9429c8ba708fe1564265847b22122eac1c4865d0d5615742bc85431742442c3e2881b092a1ad42178603085619243c8862b0c721b8c59190b11745442e27a8ba5174e11fc2ac878f08422e8a884c3952195441e23b85430ae943fe05390fea20b08d41db8294a207435485f50e38a8a438a880c1d905b943fe0518024a1fb148422850fb8bda1aa287cc2c90dcf1b9c3e750f784060c4287ac19708c143ce2a286bca1e315042a28ba50cba2eaa877c6cf175543b61d1855902421a0c0d182f721d71dfc39250e98c720edc14880690529439e0e790aca1cb121407550e38aba15da870c71f0f9d437e2ad80b7034543762e281eea1b7076416f50d9871a429286bc1b317ad435623d857aa1a701fc06450d188421182867c10705c1433632e865f16c9432e2a290c98c421afa862c13f218a417c861502f843e40ba863c623015609a23d7c7af08713e9e7d38460a18b0e34861d0c3037206c44ce50c393de06bc52b50c18abe3d1a85fc1b303622ea285ec38f2149420e1da9082a177179c38450b9871a417a7c1cf83098d42de2ad81211f52068a85ac0f1031d) (ReplayFast.packedGroup 6 0x98c64b8c5707f2129c40281d70e7e1bc416b85910d7a18a22d2c183030204d22c1c5ab0b5a32e40268c9688a7078c131404f9512009c0078011197e0a346608075030a06042d285870b8617142e08cb9192e331c54e8c07009e105c2c184891f360fb43d586f30dbe3dec65b807900ae015422945839982301c20b8c9715ca1cfc0eb8f7b056e160c65b4ae58de201e402a8cbb1eae31c254eccc7192e32e41b2851d06de149c01e8c5709720b9424982c3010e2a72544c60f22b926de2e188a988820ff2402c4a9094e315c1618cc688e706cc23947f78dd601e2399c52306d618f436546c190fe06c4497460f8306061482545a78b2218a2229cc71136e32920eac643197901de0c0842b190101d645480751986309403b8cb9009a012c62b8041004e325c0ea873f0de2301c2298cbb05af3d5c16b44538a460dac65d908d0bce1b3216bc1d118e101de03a8c25198622a42d7843500ee093c64b803f180e009c16b83eb0f561bcc0248c57007e301c0c18181000204fc0a1813518e101de28e852907ca114c03a8c25198610d4454836506e209a403b803f180e2bdc16bc417051a330203bc51d0a520f942298075184a330c21a88a9004e0d941b88269192e02c4603804f0b4e01dc08482d715fa1b043078cc68b4f10d4544822f051b1d0465d4077886a16bc146813f02ea059c65f8c71082a015403b83ea851b10d42d7810f09120fbc3d586df03a902c601e8c57030e320203ac0b119d2423405888a9051a304c01f8c9f204a01d466d8c311a023cfc219873b0ece1d0467e840f19ee2a1c0678c4c886706042158c90851b02c4454807519b6009c0aa8cfd082e169c674828d1a0241ec83e87f70bd63d041098cae851b22e41468433195d169e05888a900ea336c618815519fa105c62687330dd63d047eb880482ab1d046744075804e0134020804b204a327c6098c6502aa074463d85a700ea015c402cce91f2a32ba2d3c183030204fc09a41d180aa050c03a415598621bb437586ef1f623d043b38fe51ae607442bf85b519fa333c6818ce91d0a086c657829d00ae40e413788b91899028604780a081630d941b88269115202c40aa85a7211a302a2d3c5a7008200f44028c5d030e3212402c51d0a520104229824d1009055605881550b4f42346154155816222a41b2837104d20554013908d049a339c2d386ed0e8a1d9414e826f15ca012c62f88b9188e3f5c7988ca90286054c2f28fa118ea0bfc6654ae58a5214742298cd3086a105c57b45a78b4e14a40c185230a3a149c0c28f8b1f6207548498fb519a610d420b83ea937301cc06e443380ae174c4604155816222a44dc8ae502aa16c46c4873b1006093403980d71b063384677843320dd2b9632080b08c1f197458041558b62362439d876710060554126860f0da20a8256dcce1083633920aac02722ca012c21984290b62362439f86f11f8a129c3208c6119e605547988c491b0633824dcc0b1049a22a41b2837104d214a40c1851d030a413c8b4916b1f6a01242df81dd0442114c8b6916506ca147435f8adb0a3a149c5808ae501f203c457e89b9096613d43678afe95cb2b6c1b5836f18b219dc191865106262b928b6c51d0a52114c1b285270d8212e48b28adb16022bf433280f918d145ae039864101ae360c64e5169849a02c41b2837104d214a428e91690c8211447458433151145a612680b106ca0dc41348529030614740c28fb508a62a248b2c64122d1413e0588fa31fdb06140c0828d01913e8e03980d297f316fc7004ad19f621d92058c37106d602c4148829504de22a40138bf9204a2b442d88fe51a33346439d4bf986e20dac0588291052a09bc5fc4f8985fe3e225fcc18503063ed47f68fa317f233aa7f6cbf918553e8e126829d0eca20048278cd317f317ac83e4ad18a52148c28e852715a22fe264cc183030204fc0a98143193231b417f813297f341f48494ad18bd63272519d07900f102c605881850302183606480d28427015c6ff40b186ca0dc413488a9042602c48128a33184216c402085f7004e3f9439d88030ece18348b480cf150e3062519c51d0a5222a4020845306ca0dc41348213016217dc8128a330b62075439d88030ece413c3069169150e033c6224a8784f60a72519c0411936201621a8087151102c68128ca1016230cc294851d100a319c025845319ba10d45444805900a30ca058c5b11866009c0ea873b0e7e1bdc37887a9016201040258c1518ce14a4291851d0a4e06140c08a331e6203246274a33829e324a058cc33004e14a428e818108a6337421a8ad114660fac1f780b1182a00f40448c6701e626e2058c5290a4614742938417014233ac67f80b10e06313a109c8a90092084c6198c67100b061c64942138a3a14a40c281831f6a114c4548049007e009c1b2837104d220145438c2917f2306c2d79165184608342e685df042630ba543c18503020934543843515a23e8c0648e749f47148c1b58fa304192a1e1268a87194e08342f58cd2950f09e45434805809200fc0c281831f6a009c0ee916b049a2014604916d194e09e42ea8057053a3fb40fd516d830a060c7da8f9519a5201612684350b5e413c5688adb100a09e43d483eb07de03e462a8bfd042e105c631516b809200fc0c281831f6a009c6148bf9183616bc8b28c23042e)) (q (ReplayFast.packedGroup 6 0x33a2135cc37182609ac45ec06519d109ae61b8c1308ca14a428e809d08a2060c0c2826b19b610c44a98ccc84d702741b8818306ca06146118fb512a609ac04f88bc999b255c0128c91007a061c6324cb788ca14a428e8451083a104467e8cdb0b7a0ff40048074990b1074674907719f902ee14185d508b202ea61bc073015e027423280d4986710742e987fe985b06042358c298856321a613c05f00e922e603588b8984300240644c1f8366296260cc0690191160e567858319a92bde55881b114512ade65e8cf91bfe32aa45dc1470e8522d60328c4691532adc54780b7144d229e41e81af10d11bde3cd83c88bcb00c40508bfb089b01ac605442d84f241b46ff428d885a1e3a050c0af01a5021e01c85b7114e3cfa027ccd319ce104c672403180ea00c4291836b0c7e1b2a01fc5c3008222a2019c181085500c603a80a1006600c431e8cf480630a3401881c90066060c0c2804f007e1132027c033185a013c01880a1010e1794106826f051a3a2c6b9873b0ece30da043c28d006207240198183030a021c226c02507be3382019c28d00620724611804f0306061437b844d043a085401983df1a0500ce0198ce6914f3dfc1f540338a52148c28e852719a600cc3d586df1ae6424a430c40f19a51bde01880a10dee1c1406c46f7851a00c40e48c231852060410e8c2f081e30ca050c0a10c951136050828d006207240278183030a1bdc2268c2d19ea21841ef8dfd004a09bc01f8e8b113334646b9486199c2113614680310392308c0c1818510c200fc01283df089a22642188c2a91330f7c669444d8a521474226889890c3013c146803101421bdc0e48c2306e20d941318f950a5214742268c2b19a610c457b840f19cd1bde12086f7007e22ea37bcf950f51028601885df051a087403a85b90be900c60188c2100620d941b88ccd04c60a3402786f71b06321c3d480a08def00c4027828d10c233341b2837104c633cc294851d089a32dc37b8c1f190a323c20788b48def1bdc6c187a8911b060442e81af105d1ea629485230a3a149c615824921251bde8b3803d1b06317c0c38c2a8143308c020888d01163182018cccd10c20a3402780751832229c73a863d152200c41248c4b1ae61cec39f86f70f5202840198c268143170c02083fd0852028462380411525312e625827719592a4664a82771879229e0278c1906d60dc41478365199a098c5488597114e09247cb8c9c952321841b58371051e0a3429481830a3a0614611844d196e2a440124c23830606141ee8041004930661b58371051e2184146804f1856308c60c827715222a4e3078f96952314a428e8041089a021c5498a8f08ce2a42681c087004922d60c088b50856021c6c68c84916b060c0c28025030210ac45a824918f933ce31e807498430dc41b58c20999b21840c281831f6a14a428e844d038e0a3401f8cb7004932fe42b81af110532de1ef828d06ca0dac0c08c2b19a610c44388c87030e06bc0d88c5f108e24740b883ca90c30a340c1818519c20f7c4308c59838e00fc0124861991630b4146804f06e2060c1b281850302098c745824918b222340458c61004a21840d7883298c3060442f81af106122360c18185111622340124c59807a061c6304c37853a0a7c120824907863a2c666803f043e22ea61ac345044d30ce2158c1e851b0a3406e4b6380f23fe46ff4b3199561044653474380ae1d0c6ff460d99f2104466e428d851a2cc4306428d851a2d8c6734c21852222e260ec029005e30a25b1c64300e92cce57981b3145d2cc631f80749623334c20a8ce495fb423467342db80920b6a572c1810856323a146c07522c618fc14645eda11a302c20b8a9c851b458c14685ed18150a361469163083a17b46704acf959e105c20e8cd4959f30342078c08956b00a429485230a3a149c8498cd319d633941248d730b8626dc220804b07f21cec39f8c5f094e1d9c3788cef053a0744346826f04f231d4678857d19512a9e1b8836b030a06040648fab20f918361b8836b030a06047cb85eb0522183254ed08d19a528ce2d28c728bdb360c06b428d809e0b5c03a828d14662a7455a85ed0a52148c28e852721263c2c3fd805700a601546758ca9188e31d43828aa705fe08ba55ac529030614740c28fb5089a334c67081c70306061401984310f5624f455a86f3004a0774000804916c603c462f4a9d8bda0a34846864a951316643144a33985628cc61085ad005a2a2437887fd0bde173c8468c329513000403c813f00aa2a22519cc2b07be060c0c281c70b8a3ed40128c29004e012460d8a330002074409f8a898b4a3072519c6ed0de23e2c3fe84f920f6361c61a8c330ba2174c2fc8c37184619447ff45839466361a146c2d70b0601d431f804f0a52148c28e8527051a30ac84987fb19d50a3603a863f185633ac0c281831f6a06042e7828d100b10ac642428d805216ac6c387f90ffa3e2c37883ed0002122409f828d18be053c64345838bda01d431f804f0c060604215837106d6061423d84791f2e183c2f58291019239d45478b3516622ccc11581dd03b62c44567838122a90b5e0c0842b18010a360c18049021902c62fc8ffe809f013c14686a31981013e1468cc11512160c0278027197e309403a837106ca147403b80b1180e105c20e8cb9197a32ec026804b0882) (ReplayFast.packedGroup 6 0x1b7c222863f015a090413080790866325c54884f88dbf32f436f8caa85a70bfc000803305a6160e31f8cab00ae160c2e985d111821b7e6248ef10fcd174631f80328b0700cc31f8cbc85a70bfc2d583e50002054c1ef844100e60dc41b5829105a6329465e8cc500ae160c022822b154e20345474583806611140c18185004a02b40e382410866325a169c3ed1cea0b4c029807909f31bac3788f410ffa3f443f442d3987e0b4c239c0570fe50fb603980af05a603342e78cab00ae160a17fd02b02a50b4e29485230a3a149c62780cd19f1000622082ff05a600240238043008a11cc03b873f1fda1ffc2d583ed20f6361c6508c670ba23cbc6848cd10602401c13784f90f4a1eac3b386f30dbe0a7c00081d7077604fc7d644f9a0f613e48428d0487db00243fc87fd1f163ec437883ed00f2000402a813f0e72169462847398e7232623ffc181193631742d68cdd0b9e17bc3fc87fd1f621bc47ef800103a2332409f8f8918e51cfe232807301b51ce607a81d688e70b4c00482ff08e601e4000805700aa04fc2d28c6e88e7110416980450086011c00782ff02a61bc43fe84730e72015c61947398de21ff43768f8b07be00cc65387e918aa17e42f184f91b0e32cc2e885c1196a19442d14473993632542d585d30bdd0b4e17f815307be11040198183030a254c1698429089211cc39c80790dda1bac7c58f410ffe3f8464d8ca7038e1f9c012806b18251ce60c1818500a2015c01281c7192911ce22082ff05a600cc224842902a60f7c4a98073039e08ac39c847300f11ce6019844908521bb43788f8b0ffa3f847698ca688e7060c0c2818100a2015c0128ca710ba3f843d28c7f0f8211ca169c15307be254c17f844100e600cc0c18185015a0904130822b05a61f7c39f86f100f200040288057027e00944468c7e85a700cc0c280ad04c20f7c4a98c97192a015c2e980790dd61bc47a087fd0fce3f446c382d285ff054c1ef844100e600cc013802f005a00ac4a9830d02ad0b4e609826f1171055e64d8c5d0b8a09ac13081f105a608b20a9c441006606040a98157004e00bc01682ff0892201217fc185015a09841868c9a82af055c5b18033030a338422280cd015a311c120826100a6327403c87390fbd055e5b18bf90dda01e4000805700a601546238ca918ea3cac64382ff02ae332a5fcc0330a52148c28e8527030a3e2c7d88c2317f23f8421480ad048209843ef909298470c340194bf9830220125b1c0450086011c0c08b630dda01e4000805700aa04fc6698c5f193a32a463a85ab1e5e3e246654b6399a63ec47c580330b560fb42448c5f193a13e40eb8cef056e03d42e080010cf61bc432887fd19e217446c347ff885211142248cbd1fc232e22dac18517f1054e2208183030216d40e48c2319d6173c3ff907b0b561fe43fe8f8b0de20fb403c80010912014402a813f18ea04cc17f8ccb02a640dc62f47ff8066060c0c28cd307ba011c0128b6300a21ffa617c2410159309e222844919a9308e0198027005e00b45b1c5290a461474293818521262d8c6694c13830a31145b18c3c97f3009c5fc45b58b6a32ea5fcc02f005a32e464b8b6388922ad613080ac8b6b32a422085b5030210ac64945b580ae00cc0c28dff0fe610b43a585ab04821bc403c8027015a11246694441806216d47d18069195200c47d1806917f200cc2da8441156a304c018805100f21bac7a08fd119d609e465d4ab5806201446608c2f195a33fc0148b6288832ad42208ce6982700a46154bf9806618fc4dc4441883a338420b844119a52ad665d8ce71856107420b841f19c218fc55a48bd9982105c65c48bb8baa37fc0fd880d850631023f4ccad196241ec65345d780d6035a2dac03100d63e8a220c4411f6509ae022826a81ab01a406a407580be01d2135c5c504c207b20fcc1b110ed048e0d881b3126503ee43681bd110501d606580308077002401d8030806701d40198c4d00d633a2050c5b5058603ea019c075006631ec0378ce8806709ac0fc812319b601d4004803319ee02040508ffd0fd2172c11540a180ea09ac04080a084d702bc0fc8caf06e20dac0c08cc3051e09dc6118a2083f301d40388ce88247048c609802f19d201d40378c7b003200244a98caf080632440ad85d7101905561108e00829b09dc0a682ed1e623fe40fc4123917a01d603a815519fa00cc67b837103060d940c2818101a2304c648842b082e336c7da8047088622ea019cce9024609ac61880470066019454940338066309a4a9c183030a072403880248247048c232851d0a52112c019826b1862036c1b88365030a00ec45dc265015910ce2db80391fea3f92019ccc30246327c1358c3108ca0dc40c18365030a099421980cb182632440168ce900d6254c01281c9195e00cc6428d8318f622ec680495384d630c40658c13192206040238cdb082210aa219c51d030a00448a580ac824710cc4a98caf186e014462c8c13083a104420d8c8519d233f466d8cfb18f601ac8338c4d18ca00ac5fc822103a2048c6674c59917a30de1358c31008a071c0c1818522c200924a9cc371826018c8b08952986f10cc0c18185082233a466d80711f69309e23280da9847065c648426b886609ac609809d196d09ae1358c4d013a309a4a9c183030a3162135cc37182609ac22c8d01211e)))) (q (q (q (ReplayFast.packedGroup 6 0x15c7e840518b8a097c0f6403b89e613c426f8bd28053019c064400383622eca000c0290076036c019864300a200040148003181e17940198c110ba230542e78c0b07be254c27c804318122ff420982e680a30004014803b17f6000c6078033180a016c60285e5180e13e431f8c09182a01443218c1080a316ac20987f280770004014844d000600040148c0f0bca148c28e8181019a303460085750ad200ec604840d085500fe1a382268077060c0c2818107ba011c7da80250392227c43f8227036206bc497834710a500a603a800300660dc41b5818100ee00ec0328063010201fc147803f07ca013c31e8c87005239d44d581af144100fe019800300ee00ec0328ce506d60dc4019800300ee00ec031828f00fe0204030806500a200fc65c8c45194e31cc6438277029626aa028c003006603541868ce100a200cc20c8c47185632a4673808f0c7a02ec675403b807600c430780d1061a3e5c06acce519c2103466940778076000c0c185230a3a06140c08077006203442ba842b1916035401283df129a30b40a340d5830210ac6408c3b06d607248a888d704ee31fa03bc37106d606040318061010201fc1478a8f0dfe31c46378277187100a60328cba800700a4001806500762a4a038c11918d500a600180010052304438180010066000c0148c110c86303483b8bff180e0f7c1b8836b06de2fec31e8c15052a116413d8741080601c460b831b05a63012014c02900021794019830d1812301c00183df030a2b3c22280cd17f601dc4a980ad180a09041308fd718061d1401c8fb10fbd01de00085e500660c340148acf019a2fec6008c07000600241e38d7f1f2a3012014c00105ad000e0008c0b000600cc0c0802900ee00c418680d51851051e0c18185127e250c01240d590c2338203bc0290076000c019837106ca0dac1b7818100c6017c1478cbb195233846238fd704ee1d1c03b876710c20a742e190271fd60c3412087a9095207b40f8821f05c101de04088a88053000c068803100ee32ec0308063195230ac6438c750ba600a203bc05f1169000e0018ce68053023c0cb8808804f00e42db8fe480071ccc01940018066060c0c280730002009c0fe800300520724321815707ba0c3406a8024805300cc000863d0066009c0fe800300522c444db8ada805300cc0fe800319d601dc000807304d6055c18690670062014406b806703aa1d2c3788147005200ac60d41d59bfe32a20a3cc5f03a231d2001c073000600c4035826b01ad000e000800300a21d02001c0010e0600cc000863d07be009c4a98033061a00040019077028d000e0198003005e07546538cd5188a02ec66e414787be009c4a980771cea0dac1b8828f03fa00cc186836f04d62cc4306874308060c6c0a38411188a31cc66f845905a70bc458e414798ee051c645426b8066190c00041fd8066000432182d303fa01dc0138001006606041ef89530f4609ac1f583ed100a0f7c4a98185030600940e382ff005e01e43758f411bfe360c22042ff85fe329a1f6c05700aa41dc63743eb87be009c4a983eb00ae014c61f43eb87be009c4a98077030a060c1358025038e07f400080330f4618f41f642ff830a325421682ff086509ae0fe800100661e8c1ef802712a601dc0c2805100de01ac31e8e7507da09ac1308221015a10a4237802f00f21bb43758f8b1e82201c1f58ab70afe07ec61f8cb10b021164316446f98e6329c66e8cc90baa3fea1f6c44107da335455b802f1de111060c28ca119ba00b4219807904821bb40568f8b1f850fb60c283ed048202b4214842d1bfe1d1c3a587c10de211bc03c8459005e3112216cc95194e00b474d8fa487db10b464a8433194d07f603980310bae01dc0188051006600040398c2b005201e43758f4101ae01a46548dff0c7a33aa0eac02d005e06144db8c1d1936111455a407799760fb403b806b18820f7c0138953194a015c00080330c7a33140fe8c25011e02ec0ea41fd8f4607f465c43ed80ee01ac62083df004e254c6528057000200cc31e8cc51cf222ec612874b0b6a39ba17fc429185d01de000803300621e8c65c807703fb10440ea40278066000401381fd05a7060461441fd801200c4023864302af334c2088ce082a716dc6c2402780121d04000c07300661104000830d117a054c20e8417159e309c66981570012009c02185ed18ba33740fe87431f2a329a0fec13f028628ca0abc3df006606144a980ad194e033412082610ba6311464d87e3005a3d0c3ef415380021104019830d117a01cc1b8836b030a060466c802f0822339c67a83df088a054c4a980ad195a0334130828f1896323c115863f144233fc0d7874282a7339c017800900862bf46318cff02a61d0c7ca8cac82a704fc0a185a518f10006572844100e600cc0c2815307be00040fe8027005e00b40158953184e055c05684f904c21a420fec00102a6110401982d303fa0bfc2c181fd07be254c0238a9c85ff11040a982d307be0bfc4a98047008601143ff42ff8882054c00082d303fa00cc0c1818505fe3ed427c8e8b19f232f465585ad08e50bfe65383ed00ae0bfc03c44f98b863fda17fccb91cea13e20fec033184e02740c2800900a201c403580ad0dbe09844db8c9b00f22fdc65381fd18890b4e0008153088200cc0c283e505fe0b4c004805100d6) (ReplayFast.packedGroup 6 0x7740448226856b195415a46f5854a0e0411983a105121bd43ad875d0a121c5c3a7877f0326094415e82f699b30a94643c3a3190d33561c0853921350a2e093828a99a719745ba4cc587763312668c3770591333e12282c4999b3de4664427184e20bca604c7250efe3022665c23306fe1b6a604c2a506423022664c3830d690aee3a786db0576094a662c6610662278a661c39506e5330607c8db4984f17cc6134cbd8da22df265dc0f102163692653c381194e32425fcc3b903023dbc5fc86be99730c8417b4bf98c2e2fe265bc66317e532d61d090a091af137c46b4cb39efa15a238ec56907420a9438e49639966258c5af4cb3865a0c8c5c4431385660c4a658c2a5058d32be0ff83af1eed32b632f8c4899570c84162419d872a0672654c3e7093d0d660ed8089045d0a1e1ac82a3050d329e07c8c84994b0ac418a4ca18c3e1ae264fc11b02b9091e123878a8cc30cb419789f88cb703c46d245858cb619842c24c1d81f2198c1644963864e2d4a36ec9630e310a2e15882fe812f0a2c04b4287862607cc14340ef81de03dc36e4261a28604ac60e8260993b0ac41b94c9b84ca011464cc5bf03dd325e2df8266992b180c2274c9381f2448a648c3810a7203e40c7403d807a042a313c3a30c4d323e0268d50991704745a34c878242156417b90eb033d32167be82c8989314fc1c48c4903f912c61f183dd096131fe022804305b931ee821840298f30e4c5984c7786f209525b1c1dd16c526de4db8c769827304c27984eb179d304e50b84e7140126de4db8c1298ef26dc5c44c758b7e16ec1714c73823a046454045998b3216443444c6f8d8e31ae2f4868898cf17a41164c6585ba31440f64c6384020a4a098c131025e009262fc043008a0b8a2ffc6d1143d025e04b85fe98bb13ac5f74c598d06428a62ac72512c71c3c0ae495f92be258c0124c5185ba17241704c4f870e095480e86b4981f0ec460746df85561b7a61bc55909a630da5fbc10317ed31360fb81f5000d143e2ab8f8f0fa2118428784c298971a0c23f84d10242130a624c71f185d307660e8314988f17042dd8644980318c46004c458662215a612c5611ec11c362ec8c2485f71a0c23f855905f5058e3868162987f14e461f4c0398062ac2620c53906f630fe079818e8fbb04b43ee42cf86da0b3c1324bf9a07a3f642b085e117f1254e4a98ab0987b0044011810c98770e4433786250d7530e61c48f50986f11fc17d4c3385560c42618c6351fb130be41386b4985b1a2c35a4c2b8352019c0d54c298cea0b7a613c5f10b4530962ed86cc98470db41314c1d8bd201a41064c1b8bb61b1a60bc77b0e29305631586ca98270ca44fc406380c6203a4e5c0631395304607682e4981f04c487b4c0d89a63d62604c11905ed301e08b81a8980b1b445a54c0393620c9455247f18ac20ee43f84c018c263da25ffc10705c52ff60ec826697f7188c13342ef85de14340d04bf99ec204525fbc1dd05c52d8e08182dc9663187c1ea4afd82de06a2553c107055a2a9a572c1cd11192b6e7ba81fc959f145c87e4ab784720dca177cf3b0eb20bbc3c541298252422a55ac681207905461dc80af02a12a9e09290e4953b060c1568f529527078c08182e29523208c3a9871a80db01b41064a8f8ac23d1a532c54d0a5528ce33a82e09443156c7ea49b786620c9c4f549ab864e2a924a9c3311361250e23f826a927f0e741cf8a3e8fe31fc4034815091af04740ae48c1813a07f245ec32714a51f0e1b6836306e21f0a45dca1b0242269a45cc1a91ec604e245ac9eb173a046c52948a99186231c2d1488d855a0092430cfd3074a2992177c28505de066a39cc6870e712036148880d052921061db86870d0a1f0e7b787c306e520a61cf839b14a5200e1ce8802901b01a403e48078c723f62402c1d90455200e1cd8b1e8fff0abc1b947e98b16161c34447e790061cea3f1c3731ede08e42d147df80da1fc23d5c1e504cd1ea600d81388f4b194c2d147138e261f6a3d1c097047d0b3616683728e7f18ac39ec56107721b3239cc6850b451cce3688b5e8dff15640d046f38c563f6236fc3b106e51a460ec821105b918ce11c86008c5b045c8654627824215640cf42d384760b4a307c1cf045d18360ec822e8bdb18cc31b85a28bcb0e8c85b45d7806a388a0a6c057029917461c291548b9f0dfc88e45b5881e20a2204c40f08110b5e2a882d68917020c24545ad818a21022d2c4692235160e0dd914e8b0315648af41d1805607422b4c3812169148e1c890da85fb039c17e42a980b640e20e2c1c50551100e1c2840283fb0e240fe44f9870e444a239c3ab0ec5051e2e2814688df0f7c4a9444d809a1cf2222c38f1d2111061118f328867013480b442d8ac23f6481e8f470bc21a22201c53d22b50fb629e8f6722b50fae2af84f50aed0f361c981070ce20b8217fc1ff202104ee2ae813a85f73f2c0cf42f986d20d7c13242f188560ee412f42eb8ab2046c0cf42e79ed60f3216bc4cd1eb10b4e1d7900e84d7108429a851484c304ac1d8831084bf06ac215421186da0d840ec826483fb14fc0c841d580d2401a0cec62707a906161db86390d8d055e1dc81a482970e6c14c823307920d741758284828f011413081f081ab0bec1aa82f88177156c7d4819c810308440d440778aae11fc8a084c080eb)) (q (ReplayFast.packedGroup 6 0x642c6859507ba0f7c0278d791d56074c0468ef51e2e3ab420785d31e1a03440678d651cba364c0c3808f1bb620240b29006800b16542c683df000a17d478b400587be3a341ee8ef5002200640e9808d027e16542078f0d01a2033c6b28ec91cba364c6b987371e823f5c756818700fa08346ed82e904de05940028e14895b09246b642bf8b2a16342fa41d387ba0f7c7f28f2b0b1a16542fa81d307ba0f7c7f28f2b162236a400c80110c823bec15f8fb5044235ec74183c307be3ab478d80570ba90afe6d483dd07be3f947958efb0c86074c01684ad04363a0c1e182bf0fce16dc2fb8f188fcf0f741ef8fe51e5612b410d8e83057e36a477d83c3005a190c0e98f050b6217de1258feb03ad12b67f28da907ba0f7c7958efb0c82190c0e983df07ba3bd47568f191e36015c1258ff51bfd0afe15b8da907ba0f7c7f28f2b1df6190432181d320220c741e182bf057a12b44008f191e361ac42fb87e6895b16342cf83dd1e0e3754782867b095a19dc12591030d7e0e544594fb583a60f7c7464efb83a63aae1ef8ec89d07074c1ef8ede83a70f741ef81d30d4e3ed20e9cfe5082a0f7c1ee8da91e56190477d8ec10c860f741ef84151df217dc2ca858d0b3e17d410d82210d323aac7418efd00ae092c0e987451bfd3cae795841f082a3bda7f2d011203a13b426d89888fcf16bc01c824b0fce3f9280fc3471145403e1c58f9e9b5336a4807501d87be34c24c2c98507ce25a2270c4e11312133c4bf5017882634ca808d01108f636a2808c47b201f0f7c69883df07ba403c2088ef4a01f0f7c78650098a86452a7b0c0f31b5936a66d483df07ba3d827d0c4171a5d3d86694840d1a5d36a620a8da89caf0aac1c891008963151c2584dfd8e321f2424b4df1877241226dcc55d1ec136a61ef83dd08363bca400c58d0b3e19dc400807307be0f7420a8fb50d363c72400c9510d9e25321f7c49307dd182e321826683a716c44008fb10c16074c35882b70ced15de2af85768acf19c47d040878862021a25ecdfd1b723972248cdf30ace37c2247cdef097a3992246c48f1b5212346da448f8922123c72b4e178b623f926fecdfd200e106470b81971b29401e70a81971b2537f670981971b2136e672d84191cbd15d62a0857495ef37f457b40fb824603ea237c04d08de36e2800c4650c993f2e2e98fca9f0f3e1c2b74f6389523d8a7f3c5ab082e411a346c68d02b53f2e2f790791f9527a67f389e9064e27ba7ffc5dd045920566c388151ff706bc0dc8a609fef17143264ff59e86009a568c38f0d790a6e568829a9fcb092c7f24d538496354a7f6cfe51fd72b441504fe181e61b7461f4fdf8abe0eac0d44fd182323f541908c5486d70dbc1b5831080f300b403c4fcb80ae01e27e1ce9909913ed676f8ed5082a349a7d6c53f071242ca7d5c7bd0add3e9661c9043033d3e8e2b4904305d53e861558339219d3e561c78b309f130edc3634f7f9f1e11727bdc0b71f4d312e2ac8c4a9e670dec7994f59836a3d62677c3a319dd0a2e19f828a97ef0d145fb43eb8a820faa7bcc38d2011160e1c085829eeb0dc4000860306ca09a20a5c761029509b6033826c87db0e141f64f6b836606ec4164995836606ec4ca4f33870a3cca700c1bd1c0125e600980090159138626a84e112f13da62018ae09ec7129c1704f59873e0baa7a9cf2b1a611496292851b096909960e382649ea30e2c8004f3387122bd2156c4850559388e1578e228dbf060436f4a93808e12da2eac2790ba91f9e3f3860a859f0e440f18a93059e0b72797c37b03213cae7958f1684cb072c1324f2b882e3bd2785c4af089d3bc630180008db33ecc1fc86d90b8e0b8a769c5f11f413a6e2e0902d0c5117562ea905495132a244fa84d9177d2a2627284cd13ed0b3e1c882ce8b17152c225457d8b162a22040c5e90afa02026fac1c71be93a461fe800f0b4531fe63f80ac9d0b13b45d34e7989da2f5273ac403145d02a605480248ed30aac1d98310855b0ab43b44e6f8b1e167431445a78b0e169a711c66b0cad12968a986288947129425147e387221f8a6fec1bd1bf938060d988689bfb06cc5124df58392089a6e6c3a51649307e0de8c1e9b1b0e448574d87836606f40dd899a9b0b170c1fc4a23944a0c9c511431387661a141894d5b89e2356a6b0c721033d356e26b84e314290b3616882cc8e5b0aac3964d518fd21de268cc36d06c60b92684c4d709c62efa243c593090d341615680fd01d5340e2df88729a03019c0348c32911b3dbc446837299ff019406d4cfd8b26161c33a4c29838e07346144c3583b230d2614c5a10b1e30a267dc65d0c12313a67ccd5b049e39ea67bc39b05e928ce6288a3299eb154425f47a980261ea24cec609070e2672679c59f0b2a1a22678d0430c4d09f61d2827c99df156409081a299d7022c06d4ce9874a0baa673cd61030e37320d6c18101ce06b2672c44d2256407c2274ce1946e06bc4e04ca78a9219b435e48bb8cc6329a179c4df02363154175427d9e761dec3c5819b04fa0bca45ac8bb116930261d18c0899a70ff425b4cb799a632dc5be4cd38cbe334a073c0e706e531ce3598df4917731cc45d4cc586060d2a073c30901cd19863308cc516bd337e0b581a88f4b3d843d2852a856b03cc5ba40e781ce0ad266ecb7513c6134c5bc4cdb868a) (ReplayFast.packedGroup 6 0x642cf801f0fde074c899907f10960f4c8628f711f2217d431c86770c9a032431480db02ee12c20e9c563004600441ee83e303a620dc08584ff096520de854816483a705941d687ef030e145c29685490a8e3f3489a86c90c56074c19a8cf283a73dac41b858d004600442cf83dd021619dc25b84cb0ade1fac3f68f3b0e2e1a9c0e98857074a3f4c175896c90af160c46647ef875a166c2c68011003e06046f88c250ac23de441983d31f22151c056862901ba193466f82250699059642b886d02b3061c490853102ca132c1dc85610aa61b3c49c81591fb240f448e862b08420b0405784610dc61fbc2b781bb035220fc0958cf28a6314c4297893902b2247242bc18710ad21863908fd290af158c1ef81231cb521461b18f9e90970eb467986c6906f154c2aa88768f7b15bc3de85828e431c842b7482d800a20b2419c3b30ac206a481e830307a513a61d28fa2830f061c0ac84e908d60564416c6cf12a1202608e8fe08d4f1b3c4444187830e255c235893c830f061c1d684690d4d2006078815c8d4f3e44274c6cf12e9061e0c3891c83a71554423883710963f4c21080b708d23e9a07dc4f109ae2142027c0fb009e24ca07dc0fb03a615840dc8857079b3d1c679903c81f70eec07d81d2855314e43318f5c83a713a40088023003e0064154815912be0f341ee83e30d46231c056809f129a074c2a48fdd021612e20e9c1d3004600441ee897f021a0f9c6a346a3872a188435d44e9809e24cc0e9837b0022008c00f8019055205644af853d031e1c643e483cd10ae196435386a30a9225fc4a684e919511a9e0278933079a3112351c04f12661a8c0e9837b0022008c00f8019055205644af853d031e1c5c3cd859b0b2a16342cf83c90d4e237414c88a90ecb0e5486446a7809e24cc35181d306f60044011801f00320aa40ac895f0a7a063c38a8f3b079a215c403888305d62622351c39d073e2374403888282b311e42a581588ce33244332d0e1093115de3328db48553013c154448d8466103605b8860853712346d6404f87a60c7402788dd053623f41c081d30aee103445183470676215c48782a507420b243b7877b18b226222bbc0230022407c085440d87ba0f8c32c865f0cc6264c206897e809f0ea414d858d002243641e983d1118e07c41b1838f132615dc403804e8aef0ea42ca8347067a18e4406404f853623f40e980230022042c0278da11b4a09241258cac8a4718e414a42bf819233aa14dc4bb1145074e15f8857114603c447e84bb12660afc07681d30aee0a6a154c2a913250f2e0118019060604e215fc2bf07960f3407d852302de40d2291c3cd079603b407d89330a460c9c48788a30256022c0bc452381da19c429181788ce30f341e580fb0b2a0f7c2cf812b121e1a244c486831dd115de1ee83e30ce210362a484b8879b0f2c49982bf081a0f7c724832d064e23f448782ab09ee0f3414d45238116228a206c40d067e228a206c90f0b2a0f7c2cf89890d121a0c73243e1854a0c8c3418c868797407c1e942bf800a2532154c6d112650a6e3688992843b0844291415382a621b40dc882c843324f404f88b683a725fc0798856830f11a44904165800a245a0acc3e107ba44ea0a9c1b1035e20fa013c54507c20f8c013407d8aee10aa013c18100f900160c3816502b20aa42c681d30b2a054c00283df0bea190c3208223043a1a9c73f8ea91d723b8c772824b004e09e414d418782ca0564154800507be0f743538ed482b300141ee83df02b21a8c77b415982ca054c00281d30b1a0f7c00c80110826061c04680cf01a2397c7658d951ace08647578277057e3a3c10f8ee102b220fc41b90971ea207c215fc24905363cfa10cc3df1ace3b2c72f8219042a3b847478159049220fc419838d07960da4131418787be00142098187057e3b820c3c005082605940e983df1cbe03440458186857f1a9c0024165800a0f7c15f81650826103478742bf83a60014400840d057e0f7c3b248018b2a16342fa81d301160f7c1ee81d3044a3b540a980051ca605641e9883e8ecb08943538edc89c308942fa418787be359c00c9069030e3772154c1d3044a13820a9c00507be054c154876509c217dc1e183c51c751f9e3f383c5078e3ada3f3ce47078638e23b2c7e70ec913860e9801920d200142ca83dd204611ec25b84e08fcf104c1ef87e6855300140e983df055208943b284130fcf3b2c1e38e5e8ecb0f7c1ee8ec1078e394a154c3df055217de75c83c71c910aa61e183c507be38ea0a9c00503a60f7c0a98413081a3c3c2fb8225055117de002815308260f7c2068f0f0bee0aa676e83c51cb5054e1ef83dd000a074c0b282a902a617de00c81d3000a16541ee9069204612dc2bd84e0855305941ef83dd044a054e0a983c31d8105961ef83dd1dee1064779415387be0f7476a408f84923122013c24b004d01f62af852a809f3dac65f400583a60f7c002807d1d5a086476f821d009d01f61ef83dd1dea00140e9807d1d1a054c76f82251d923c5c20785d31e1a033c0688d931aca023c154415387be0f7477a807d1d1a16dc01c800503a6008c008808b1d920f0c0b287651f62075c0a982b70216376a0b2c2a1053e092413b8d650196364a047cf431ae501f600281d30446087c1ef8edf009f1a9478b40058b2a16342fa8011000a))) (q (q (ReplayFast.packedGroup 6 0x89c115803f0676400c33b8b330776303456d8b10981b216444688fe9667071c04e89570c860372588c53f0776165c2d086b512fe223436788f90d1223aa446c1c9038e342c0788da51b4636c402b863d0baa36ca360c38b06ea223c452853f0d821c7c413865f19911b06452853f0322100c04e889708f2037201fc1c9038e00fa33ec8f90cbe263a272c4e5111915de70086c0822306ec0dc892e81eb20f449a88e30b1e003c01085a10cfa044449180f50aed2b960458df495130e6c1ce88ce9327321461c480989a62022473c5590236239a4c4c55b08423fc237bc6db0ded2616455865f119125fe41c865f10b125d645580f1106125b62ae913492d3223c4afc65f1149257645286d11125256636a889e92af255c71682491c81255e127824d1c4d254647f8663130125361af831091e3197447849478daa1b3c49a493d854a32e249cc61112721b2c28b85210d7e0d8c300493986be0da435f851b0c0124ce39c8fc08d9b18e4366492d83fe3ee2493c3ab1f21248609083230d060e8c7a642fb89a20bea0d3c0130012069a48ec2ab06720b8248bc6ab0a6e1e32487c55f1105235646a8714834f157c09480c3034d241e2dd87789147228c3644005817e001245bcf37116e0baa058c2351f320a3c7b680b104c523f627583311fc123ae2ae83ad0d91239e0da839f18aa067a332c665031d23761c986bc91ab3cec7e948cd8aba151436488a30d95231e7bd8fd28ce314e407c86709183046c61b48b78f921c92459c5db0caa168a021c09300860012451c5e10d7e17e408a489980d6101244acfd71ff23cc2029c0531d2522360dd8f60911311fc2a884c09107150c23b857890ef049c09680a885b315546b0856e84bb011412e82d921e117ee3968688812b17ec04a8426800b00147964871800a3a423f1c0050fc521b60028ae490af0014446484b800a329a098c005026104a600281288f8700143e14739800a1ce2423c005222121060028840907f001488745ed800a17b241bc0051f3520b60029148901f00148ab47ef800a451a3e6c00521fd09b6002826c8f7b0014802466d800a19b23a4c0050f99045600281148b4700142d14025800a00922d7c2211a05167e359849317b9166e0248d7a8417203c18a820a8b2b00146fa8c2680f3015c03c40118022338202ccccb0f3500e62d78039049601620c6c0f3031916361c4809f225114c61b6836305b912ce124889887c7070459981b1146d02a600280a501510f3654483cc816300142e280b087bf00343a443cd97822f1426989f88007307c0018a70838306cc0de8a2e802306cc0dd8996800f07042db8039000d0016008800482b3119c1f38f02802300442ae81588787031c1da8f988537157436241f99fba13ea0acc6cb0d8a0ecc679415387661b2a09ac5611f9903ee1c28c3e809f0eb43634005800a013a011c6290c8d007e20e8d2880330e9c7c84011800a013c00884752012150c30183e2802303ec00c90b9004600642cd858d0022007c05686290b2a163406e83d309c2193207dc00508f6013a013c3e708ce3bca011d1210033001402790d507be008c00c80fb02b214fc29c896912b2009c27a8153026a21c4423895d023637ba0acc53d01f7056448e8005009e006400f847b0c72235449081f901f621b40648fd30e461c5c14d91091272230406c40fb8aba4354265858d0b3e03ec1dc8027079a15040d48939107e30f44938117071203cc7f086750d3636d20fcc92108420014027855d0c7244c482289390a821aac49381f910da0ee481e83cd03521a0441f8117125a155c23f8e99181907e649391311272248446a855d0b1a00642cf801f032a02dc06482f10cea119c32e8d9882b3001402790d50aba0f0c25991090a6213d41e681f90da205620fcc42b03f2119c0d888708d4f0f2c8224531800a013c86a84fd000a013c291c47b20c912ce002804f0aba18e423d90d50032004400f80ad01b200c40648db9079a0f2e2a084fc87870014027863908f60f0c1e583c5078e3aea1e5c55d0966054c1dc903d079606a2259c55d21aa006400f83cd02ee0f7606480da87870014027847b00220f7400f83c3015a442472a90450a821b444c2895087870014027863908f6157400c801f01b203241e68e3d077240f41e181a90796392a258c0f31a890f8e0008db8853722cc201891c84330e14126819083a714cc0e941659f5632420acc3df07ba25444c28e5282470edc29140058daa001207dc1811849001609183ad1f2205642c6859f0cee0f8c0ca8123075a059423c801900220f7400f83d3218a02b407d913320fe212c31c80c901a605dc8348005096e251c21588eb01f20a6a07dc12302ca11e41d68011003e431405683e3032a158c7b580fb09fe001410c8d4a87c705640b28123075a163400c80110b3e0f4c8628f9103e21a9c2b088071fb240f4216883301020b04320834d030f033c1154159a152048e2b18917000a048c36789391fba13da091c15910da158c496812302ca245c49088e702b221b42768479123a10842a98531030e15bc1f087eb120e3cec7c78fd308b6117446a862b015e42fc44a41d383761ef20b2c165075a3e440b283e303a6158c280882c87c70eb400c859f003e44cc42583d31f2210b431c80c901b605dc41641d382ca0eb42cd85950b1a) (ReplayFast.packedGroup 6 0x232441788590d8225b446f839d046620c44b688df0aba0c7419384e112220d7c86086cb011e2214315840c90630fb48938964905f2324360898b06f60cc44b688df073a0f241f6879912ca3cec7ac890f11091b0614c896d11bd17562af81a889c307340e384e08a4f07240e681c7067230cc1af84e185ba041c61444d5822206f442943b587360e741da814f119d12f636a88c2891f0a641e44133830204ca17dc12105f50ae641883b716620ae2225c8c3053223621eac54b19410ed61cf839b10cd0ae6422883504bf0a641f6422589be239a0b8c4eb1fc1053e0e481cb076a22320a0c85909be262a099c3b91edd02f636a86d1131d023e368897080f70f2436a880280e33a0475f824b1ddd00fe1d6800f0396005c0e6801d007e0e3c1b980010062180c1ea80ac807f163c2d0808f007e0f4c0388133071601ec33b85970b1e071c05e814f01a21384301864c817b05c44bf81890d66071c47f86c101e215042ea81af110a11cc2af80cf0af101ee01f83d302660e2c0b88071011e16742cb858f0b4205dc1a38677017a062425b807b10e102f62c785a10cee180c2cb81c7029e03442fa864c80f704cc1c5858f0b420f4c33b8347007e01c40478597038e0c6403d80d1017901ee2c78177001e15ec03d854707fd01ee1a3858f0b4219dc19e817702d605c40e3807b017b25a40a7407b8b2e01ec2c7800f0b42071c0658dfb07fe12d428f8689017a092c44e8ec9091e097c25e84d510fd04ce03883d3007e023c301858f001e072c00b85a1039a00741b985270a3a14a401880ad01a2112c11281710cee04cc0bb907307fd04ce0e3882f0b1e168433b8171002e060401082b9107204cc0a0897e90730cec474482f98fa092c6404141905e092c629814118d920be62b814118e10896007801706820d0c046407187a6072c00b8021039a08941a18335071620c445683730302318442f813300e108961e9803f011e180c2c785a10cee26140b8888b044a0d1c32689751b6a11ec4ab4171801e00840b8810a8d83071c47f85b1131d19f619780f11ba116c607881bb0ba9053e0a7824f049a39f20a7cd570496357201fc08f07a20f4c1c5803f114a222c30488970d9e449c44f403f8b1e003c01085a1007e0cec80186770776071c33e85b112ea053c721824b1c5d053e00781c7003a20bc68f8e7d029e093442c8d570d9e1b04056482f801e0074127824b1a4a35740a780ad10b21b3c360d12710a516c66de8dc71a1e16c4125802d1fd919f600b8021038e26144bf86b311fe03c42ea889b035e263c45588848bab36941258da085730084007810b038e331c6348ca3049625d20c4c9510cbe23c2047c0011ede06241c58375011e00fc447803f12be0ae21eec63905210ae61e9833d007e2294448853f0d6a206c3bd88f504871684216408f871619f4010800f0216023c1e9831d06ea0eec0e48017038e20bc115833b0baa20e412182b910b225fc41d853f0d6a206c3bd8139109a3f7c490882a857307240e58017003a0ae473786430c7a150c148905707b90ae6078858f0b4219dc007801d1bd2371415c82490d8120e60108017107206bc43288ab82723f7a2eac021001e042c2ce858f038e00742ea81af11c22194455890f0c5202b4476809f1aa917560e481c70456163c2d0867712fe39dc7508d1f1cfa015c31e85d51d4923862c785a10cee071c0788dbd1b760ae4737482f8716223c452888b11c220ba33ec67d011d2236063828e8cfb0f4c18e838b06ea2b6c19d888d11f2214c33e898f121603c429f82a519992b6e44f81bb105d226e0dd897e8313165c2c783d309c20622446c1bb0d9e21620c4c0011ede0e2c1ba83d30312226c4464957918606ec418489b863a16742cb858f0b4219dc474817102d605dc89988a5112214fc152865f0d6a206c410877b0ee6324c44d84b710e241cc28f81a911eb2274490885c91d3003c00b808c91c306bc078853f0cbe21742c6890f112d22361c5888e831300047b7838b011e0f4c18e83bb0b3a163c007802101160cec8018189107206bc0dd886511f211cc48780cf0c5219320c4c58f0b4219dc0008f6f06ea16740e38243031222344bf82b901e218a46dd488d8392071c7508e9f1cfa39dc7378d7f08f2192c6c58d831d29090e4648975115a14fc152865f199906262ce858f001e00740c4897f0586090c12482b90c521b060568d48857306bc0dd867d121e197c44242438d2e370a0c4c58f0b4219dc0008f6f06ea165c0c483191d9d06262c785a10cee07240e5824304921b04065828f111a0ae40788859107620d40c486ab07421e54617488d9bce36fc6bf8d768d8307246b88d591ade39bc6bf84791a86192c6c18d6a811f0e2c2c785a1038e1b04446888f114a222c33b865f011d22361e9807307160eec0078021063a08941a3833b2006223447f88ab1072238447484f312ae07f438c870f02c2047447a4957838e02744ab8e6f08f203643258d831c52092471d408f9c86023c717488d8b1e168433b81c7111a2b6c7218db51c5e03c41248c4910b12b6e0e481c712fe03c46d28da31b4236bc1248d451afe032c6ba488d92ea36d434b8dae8d830e2c1dd858f0392003c01085a1038e1b04455888b044e08ac01f90030cee223441846c187160dd42c781c9001e00842d081c70d82)) (q (ReplayFast.packedGroup 6 0x25740aad0b9007d05361c9867a828b24d430489188173027c5488402810f1354045840c80f30e741cf886280eb22bc04f891880df19d4131406587221cb202dc3b71055015e4a380bd125d01262268049096d013632585f90c9900e60f1886c805f0c2c18283728057021c736804d010e39b40158e59005e105c68d840f1cce39948478e7100ca104c73585ab02ee03447228d4f205e38c46c4807504921cec71a87670bd62a1c83e8d7c805f021c736804d1cca01bc0158e59010e39b402b815b005e38c401c8e44805f3994037802b1cb2021c73685ab00b6346c05c8e7300f23e2c2f787fd0de23f9c244802f05aa053202bc0b91ce6399403780871cda00ac72c805b1a3600bc2d59099028a39c46a786a51ca239143fd84011c62015c02a8e350b5237e205cc087017105160438e6d02aa38c40a2804c82ab00ac72c80871cda16ac732806f0bde1ff4378805b1a3600bc03c8f8b1fce12247d881d7056e05368a2907d0df235f2037c0871cda174c037414585aa051a03cc7f90dda00ac72c805b1a3600bc0438e6d20f61be47388d7d1b06399202dce6500de399472280871cda174c0158e5900b635f40a280cf1a9e16d4733405b805639640438e6d0b56016c3f98078828b021c736802b1cb203440658e671c8a10246be4087810e346c8388e64810f084c71a80871ca2399472280751c6216fc0aa40879cca021c83b8df8810f39941098e350056396401787031c8a05346be402b8056021c7369067028a38c46f58e6b1ca23d143508e72828b021c0fd8e6c810f00ac7a28e73010e38c425784a90289012e0258fda810f021c13c41458d3a39aa015c02b1c8902e634b8e6c80df40ac71a402b805635f444c8e64809b1a94728402b805638c403a8278805702bc6db806f0056346c05c804c80df0a0468d806f017308542378e6480df0a0468d80af009b38d413b8e650b9601347f483190bc63ecc14980b9212a394471a806f1cda36dc6fc8317028a0bb434f89c71ce6409c0bd40b980ca087c05c81ed03de0ab43de82d1218d0a060378e6d1b6e0a040a18df9212a3992140c89504f338d4109d02b1cc901be6db82131afa391473290711a3600ac2038e3500ea38c40268741095e01bc2448df90286037c0a681d11ca21bb41108701210e3262109c7031cc907ee0438e35080e3992043ce4500eb399403a8d1b20e239b40438d7d1b0639c413c80cb0966353a043c0751a3639940438e5920e239b413b8fd709661d1c6a78767061a0a74125815a810f01d468d81fb1afa021c0678e66810f07ec6be80751a360a0404382128503399403a8d1b00ca103c14041fb80ea346c732806503f6399c20482818e8239b20fdc0751a3607ec0688d4e83f7016c03a8d1b1cca3cfc39b8f411bfe01e68478e7080eb399401680791cb207ec736870300ea35f20fdc0791cb216dc01684171f9501e602b8e6500f239b40fd8dff1fae39c46c18d7c83f700b43a28fb11ae6385c6a7830d02b501e60168057050201e46be82770df21bb43758fb11e82385c0fd815b0afe0c346c48d4e80f339946c180791ce10a061408e6b0836226c73342819cca16f42ee802d207e3d5c6db8df903a2050c37687431f6239c470b863d02b501d613b8e650502385c0ad80751cda18f43218e711cce104403c407580ae105c03a8f410fed0a0613b80570e6e3d0414081fa9137399438190711ffa034a3fbc02d0fed084e0658d4e80f301e47fc82128a2b14ec2108514912f002420248918b7616e435c44a1894214aa447c00d001204e20c1c1830f9a3dd2147cc8f089d02c61d78235051e08141ca80b10f9a060c64e40b1872a0ebc11a8f751f7a02c2444c4cb09691336266888885f70e8c17d418d8a7206322c6c53d0b190aa607c82a887df00dc1f7488d881e3e82445c1cd11651b361db86cc910b06e462045678726159a3e1c5bb202510fe1b487c2812b10fc04a42bb86fe0aea0e1c1c318991e7e61588b882971e7c0a5428786aa0a1a43fc3b718dd0b3e08182ce90e30ca462c48678652235a432c3891925217e1ca8bf890bb0d145b14859871e0eb4426c8a31f9900168198005058121160a7840c84cb0e54132483b81562fea41cc8e3001e008465d883c881b103445344d5912606c442e411189aa044441e48318a8a0d9477886be87bb0c7c1528cd084cb188413241cb8392072c1ee482f839a071c82d482b8aba1b2a369c90307422342360c37b0a7a063a293c52711c50f761db83dc8c5b23440a78e0085bb0e4416e4527811e23e436988fe811f1b44047440d837206c44154263839a071c831408f8b2e168404781b90362216444290c102831a2481e408fa24e163c2d082630cee23fc4b2853d011e15a42938858811f262c13188ff0b1e168433b808f110a10341af832d0aba1c5438c877b0e1e18b442c814101e2301c0ae462d91fe0cb4860891120660e6c152862c811f10341af89650a7a07240e5839f1f46156442c85270e2a3cec0d080af011e0a3c05b88de8a4f259429e837b0b1e003c0c78c9101da260427a8cd2881b25941968133110a0e7c1f0891107663dbc20688c90d820fb2206cef104c9098e4c5840d072204cc442839f0ab2449c13187151e763d64313819f10b2244408b852684c7259429e837b0396071c0c8809d04c5138619b892c881b) (ReplayFast.packedGroup 6 0x2dc46983b700b63ad4290c62b0d0212f2225c40d12561354435855904ea24dc898846506ae245426783db07b211742f287bb120a1b84225813a89ab103413a8937226211941ab892b122a133c1ec90350582045c0578077123d09d61ab85370d5610344958915099e09d44359035022e1354194427586ae10344958915099e156413a44d58aae247a1abc40d06ae148c49243578a460d5a25ec3db07b2155c22d913f097d087e1ed821e86af00fc475868106ae0eb425e90b111e6260c355894512ee0f6c33c84db0cbe135443c8559043d13564bb894509b6157420490c11e3a242457e83231dcd12f627e90d485ab0e9416a44b388460092194c3db06511036893840d226e1b444b344b18aae250224fd13f08c5126e09086271f921302237c709080a161c00483fc881b103486a44018e1242ec200440d8aba07b420684f50aba10a41eb846f206a3d1c81e840902de1fa41fc8e5308ef0f1476a446f881a13d423d86d11306221c4a7898d03620bec489813b0d0e1c244b9844d88ce396a225c681097d103629184fc881342ec81e421f843e3672203c1b105f5100631a829a87f740d43cf87a91f8d0f2e44b83fa85ab02dc16a43bd8cc619c21dac3d707b614e40798dfd11090d5e29f853913050ca610f87d309810c2e3e38496860b15142bc42d587b20b462ad8fa9034109962ac8f5909be1c94370826485730f6c1ec855909be1e343e98264853b3fbc3c842758a6e09d2140c55904ca1f6c395821f06ae09e60d782ea84eb0f5c1ed83d90d561974136d0a70f2509961ed811b0981098e24d8505093d090e2b48c171279087e1ec83db0f1907ee19383290646275a0ebc55f026206a20e3c3ad071e152c0e341cd876e3dda0e5c0c7052507260e480f101f227fa0e4c9d901e62d92058c16f06060d32007c00f0161060e0078182838f003c42641a7801e2162002c00f0009010e00780428313003c0d34155801e24ca0a7c00f10ed051600788cc8153003c0544141801e1e92099c00f109504c600781308253003c0944115801e1ce2089c00f108d0446007883e81eb003c2f640bd801e20da047c00f1059021e007880e80f3003c3f74075801e1f32037c00f04d9017600787e080af003c336403f801e1d22016c00f0229009600785a28043003c012401d80ba410200bc08b0455003e0aa806f00f200b401f8057017a015c007801700420074132807507263f74598810d015a20bc018831d1ede072c15c808701e6369436a844a810f1b544bd4075801e00840858075010e03c436a8852810f1b5447c407584ca071c6d28da100ea351412484bc80eb071c6d08da504ca003c00e80ad0c3e36c412584bc80df00b401f8057001e00840e3801d125e20f40378265115e01d441c810b11c6021c0788da11b62092430f80ad1a8901d6132883d001e008400e83931fba2cc40868923015a01d42584087907a003c01081c7021616c4471406f926a00b401f80570d9e24ba02bc087226e163c00780210b42445c893854100ae03d4086806e810f44dc047403f83ae00fc0438111011611ec06e4111811e09942c7800f003a02b423b88830af6187c29084f507fe162a043c03f03ae044401f802d03ae15742c7800f004216845729081068a248c33a81890226330447140578b3a163c007801d115e02b403a8629028a353201fc243005a075c01f886915ca0cfc1a2890311c60f84494403f805a01e40eb8ae506f600fc1a2831d0b3a165c2c785a10daa23e4152805704ca22a40e588d9089608cc64186f6807f0cfc36a890a805b075c0a0802d04ca00fc0438ae5067e044409985768223099401f8ae5067e240c1a288e3054a022c18e847b01b602bc49490ed03de21a2043c265007e04440f7840c805b05040eb81c9038e00b40aa88690aee021c20681cd044e0d14481831d08f6238c06d82a5015e43b4494402d805a3de401f402d828201e400b802100ae00b410f8139206900b62b189350d560e240a788d1032a075c2c785a1027e2b9404590c1068a06fc18e890311c619dc39787350e6211ec152865f1f621dac37780dd013a00b40fd878b04660a820fdc53f07121c543b7881b03260b1c66480f71c2d00b60e481c71a4a39f4753802d20e905060fd83bb03ae09d40a041cd83ae07240e3826282830eec09991370aed04ce2cb85a1028101e60e681d700f204cc01f82758392071c10f8263810e447c206421f8ac23d1c0888215a22e084e1e590d480f301e4099c3b5007e04cc48183a3100e21a2099ca890da501e601f85970392005c03c81cb11a23e5c71982751c7501e609981cb00f104ce1ce800f004204cc2b08f47100e20d40fd83930216232c07883bd1b49073610f8215043e084c131890304ca0e642cb858f001e00842d081cd00ae072c09d88d1074a21a40c090c1206a1f8c41e810b0606149c078832f1b4d098e1d081cb11a1087e1cc90c4842b075c10982650732165c2c7800f004216840e68935042a087c2068845107a06042af88d103520e84481903d0fc619dc18185270216197c33e421f83ae084c10a81c9038e087c860833f010e089a10fc213042a240c1d083a311a2420c4344215925e04443168ae507420cfc481421384ca07ee04780bc83df157c0f641d783ae07bc4498265007d07be0eb913712b107b62a2911483af))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8a0f4c7230e4a1b6c3bf8270833f182405c409598123f52024c1e920520122035c5e700d502261ca819d07f236142e386ba80b70224890821f00b602540d9856b0ada067c4c68887207a14847ec409580b61b3c10f805b012a11a4235828101110256044805b043e154c29983db07b209d41e8856f0c561fac027878f0d021aac04a898c84eb016c36784b084cb0e3c099421f92e6067e367805a8113016c0cf821f0d9e24dc48f855304ca3f64363893910d61a0449581b309ae0254044846508d2241448d8115188e0f52132c21f00b6247c36789370c5618d431882650a9204cc02b81a70eca0d841ea8603011e22c448d865708d2174449586810ad612f2132c05b043e18ac0cf891f0aa61b3c49b83d9124a126c13281b30ada21ac22d856103521eec49581170dc21332132c05b0aa614cc18a83d111ca11a41c98b311235087e36a805a834f152402b86b8833f016c36a835f00b61b3c49b83b9076e21ac469805b1662246c239805b03660b5448f409580b614cc1ed8f8719e901ae7cb840b00d6055a044c05b0aa20f6c267405b80b609d44c8809512fa067c498838f075a0f3c044885506860cf447d83291219022604481a700b602544be8539130e0f5c1ed81af01e625bc44084970ace1f12044c05b012a02220d3c05b012a25f44c384d100b6067c49883ad012a25f429c898707ae0f6c18a88fb1ee2215407984970f8a1f4427183351219067e02d809512fa14e44c3827513220f5c1ed837b034e087c440839f09a2099417d8855121a0ecc18a88fb07260aac19c819f0e2a1f140c7849501da196448e419f8ab20f6c79d87d1033e408425f431587b60ef210fc05b012a25f44c384d1076a21540d3837b0a7209d44c883d707b625bc2ab85670e2a1f14648818f092a23ec0768659072624744868683206a00ac10f840b1911069e02d8987062a06c408b88810ac20ee40d580af12de155c1ed83d9207a3f64340862b093e132204ac09500b609d44c885490cb22b4449881a71102148c48685610896016c0dc8f4710a9148e02d82751322152404a865915a224c44c383db0d06148c18a811712de155c26487db0f0a3f743d088fa8a47016c13a89910a92025432c81a708962202271c68307b6137c08e84c488970ee42b0805b04ea2644568893110be1ae436588c50c06187c31c89610172236a0d3c05b04ea26442a480950cb22b4449889870ab206c40d3890d0d32112a0d3c05b130e09d44c88549012a1964568893104ca21542ac852707b615fc3e8894b09b61a2c25f409580b609d44c88549130e0f6c4b78557012a24c41c781a70ac23f7444088fb09c6243440f8855035e046c26f80f1065e1304389815c89c70f6c34181211f0a248204ac05b04ea26442a489870a4e138c48686831fba1d9447d88c5054a148c44081810ac2201c81e8fd911b616642f087e90532015c0a083d50d7202544b0809f1ab9138e02d898709c6016c4b789870aae0f6c2a18f3b0fa2159c25f88810d0206c47e9818511b5150e02d896f04ea2644293854311f615dc42a85490aff1e6438a837b00b609d44c88a8f110206c41cf83c90eca231414c840311b6258445091350c7242fc062828b0c3e02a423c8ace8aef0dec02d898704ea26440dc826509be03c444085610ace1c543b787990d820b244b08355226a06741e488db053223122b3c55707b60f647c787d10982045c0ab84bf015e1a0439f84628a87016c13a8fdd1321149e02d832d064e0cc447d890d0ace2152291c1b1190d12760d88fd2865314e41c082a50cc60c8c07c90f909390c5602d81b1206a220215cc631127109d602d82750a7e1aac02d8987062a215415c888112de155c03b8328862b016c4c383ad0a46243418a854f0ab23d1c4404315867a14fc355805b0652045c18a8681043e138e26d894a862b414c18a43298a7e1aac27186930651148e02d86830a4622042ac812109c5148e02d903512de045c2ab84e38a7e1aac1ed83d91f8512761eb83db01f2127226ac0f1065e3d7a044c97d09ce252a041c0890516020c01044cf8242189c7e484c88963135c4c640058772001224dc4e3124911ce234891e88bf030c05f802088970f6c24d440d825240d21e8c3d908b61edc2b74357818644f2185c639195d0a0649d8f95129d09d6368893080ef045c81a405b86ae01dc4a484e700ee016c1ab853907ae0f6c185827480b7016c1ab80f301f2213c85888f684eb0a0403b805b1f9e18ac13a87b912d60f6422f855b015e0b0443d428180ee016c01f898d1f9e18ac13a835707b60f6448b87b908b625aa03bc07707a215641ab853900b60f5c1ed803f11d61a0425f821f0fa61aac3e3828110b6125c85880f912010f46268835680ef0d5c1e8886f09a201da1e8c35704ea016c26783d100ef016c23980af06ae09d41ec8fdf022e01dc29c83d707b623ac34084c50fa61f1c24b80f301f2212485888ee87a33f3c475862b0d0212f443a427588ca09d4296904484eb09d44a484650af6132c02d803f11d6253c34086ab0962087a13ac465208a150c2a284650af6132c02d827507a2155c233896711d61aac340821e87a3150c4aa854500b60d5c4b983ad21720f4445f838b13fa23ba13ac95b08ce25aa02dc40d123e103426a886b04ea24dc898846506ae24ac48a84cf0896) (q (ReplayFast.packedGroup 6 0x5440c68737031a17b42788151207a1a047ec86350c62201c297873b0d1219b41c986910aa217bc5938b590b6a2e0a39dc4f10a5e1a1408a808f034e175c34885510e7617be234856f0fda1c5c2f7473b96b22edc23f83bc8d232ee42a986908e6f3f6431a8631207a188435186df034e194433d85bb0b92193413380cd058105460dd818d0bda3f64315852f09e2162c2a9846902a215ba381c6890cdb3f643188807207a0ee40c086510caa1a8c1b9823f0f461cfa2f6d03d1fb218d42b083b90ac6249c160903510660264447806f0f3e3ebc39d44ef9be607e435041b785b211a417d8bb6831b158c0db818d215204dc6c384ef0cda13646f981f90bd913be2978a5f170e04641d184ef174d1c063678b208ba71b3c54141b7831a04dc29781b71b0e174c33686a183f60d2c6f6466d823a046c52645d394be2e1c39b85550d4106de89081b68b6b04742da41b7836e13642a883ad0a5e06ec86285d30c7206142cc87e90c52192423287010add174e0dd84d90aa214bc2e984690da61d0c07884e91fa22c720dbc3ad218a1c0a0c6c52f0ac606dc19a8d870bf213c433687051fba13ec6468749031a15bc2348a5b164e2edc1d280f311821a2c45b418d8fd63cec0c684210f1e11fc52e8fd3165106363f687c70e2e1fac0c68bb68e9317e42978a5f17722cac3a0c46910c119b619a85fd0bdb13642fc852f0b1e19b408d856f05b21fb41d287170b0a114c2f645fd8d9e2f1a0dbc52f036e44846c385f909e21a442fe8705857218e489a849f0a2e186444886468d232d743488bb8836f06dc38245fd8bfa15bc2348a5b16b213a459345fd8fd61fb479d87170bfa0bac1d28569161d1c162fc857f09e219b40e941b7876614bc862870303761c1423486d30e8615a407887190e1e06da382c1bb09b215442e9856f0c721fac3f68f3b0e2e1d042c080af02461fd442847038a5e06ec13887470e0a1c5c3f684f10e051c1629786cf0e091d1e3678bea8e8b42941e9836306020a423a1c6cf16e5174e26c85510ade1fac3f68f3b0e2e174c3a08fd30d9e074c58b47418d9e15a452545d389b215442e981d304f20e9458947138e2615ba0dbc32f036d035619280d4839715843668639018e072c1878156878718e41e1473f8f52055a16ac11d05a91cf64478fb71f7e1e7c39dc54d0fd213fc669473987ca12e218dc0970635040614681008dbf1a8c15c903d1fb2178403c4453876e2a7411a8391024643a4060818300ea114c42b431b8b321cf2146c1d9051904061c886df046e0ecc1558181156e0404172866b0ce61f8c08a86350e79040608481010262117c0ab428d87221b7c11b83b30556060455b81e503c60454098873d0636055a0c6c47f187e0634079828c8e6f15a45ae44978bc209d21a9c36d06c60b82146c49706a60a320dbc4d9036e327a389c46917711c063f687130e0114962a985248e5f0cac39747358ad22d5a397c32516a118de31b8c628e5b030406280208e271fac3f68f3b0e2e3f542b4840315ad1c162b4840315bd1c0638b87008e0711a42b747018ad2100c51646f9813e108423486f78cbe2672377c9a9133227f44d146ed8d9e2902375c6cf14e51b4e3678a7a8d43410c7ea469f870e18243558403013e1c5438d8c490f161d4c84f469d8d9e26a234cc4691f551a4e3678a548d2311a40e9467d8d9e284a33bc6cf151919d63678b9889df11b4277467188da11a45e645d3948a160c4d044738c3a1eaa0f3c07508e609a413382390f7a079c01245b3865e20020a8c7eb1f1e0544270458b8daa162a28ac6ab0a2900de01b905c89c311a42e944d587021352264c39509910fbe1d784e0829716cc1f740a186f2052a01ac035014113a60d784e88cdf06bc7d1466d88d2162a316c39300f21af214bc297175a11ac5d0429788da0a5a312c6cf1715185e11b8239084d17f62b48a428bf3154c2aa8a5a8bdf100c2b48ad88bdb100c2f5c6cf15e917963678bc28baf0e4c33786ba80ab01540a185d68bc7177c32345d38aa643422e5c5f30049171e3678a2a8b7b1b3c4e945b78d7e1aec2a491448b6b0e8412145b18cc629fa086c907021a36322d5c5b9192d16a628b90308b470db407587bc8a6314c47b245a18ef20b8a2cecc9b04d1017e034805f0459165e3678bb48b1f1b3c531458b8d9e2ef22c2c6cf165d15fe3678b6089df13bc16c4577970a2e041f38b7e8aeb0e4434845678aa61084234845c8a47394c72f84171a2914861a581fb1c9902662fe8099084d07ee29181fb0a41150e58c8323161d148e0fd85228a4f076479a45258aaa29b2291c331065a275218dc705063514864f3832f1699138e80d8b610cba2d6a18dc2ab0635133e32e8498899b3c3c4468ef2899318847b644bd8562330a258c6cf13f5127e08a81848937356c62e8a1a81d3194c07444738c4a185c012444b916a37b221bc3af2249102e152832311750f6e183865518d50f6627a857487af0f9c21b40838be6020c8ac41c383860bd2138c55504e10f462a98bb880b7045481e400780b6001a1e7c05b0b0903be02d80ee8387016c0e143b596560e3e7e98bb8865303cc7d242238446193218ac53f0ad10b561d0893c850313fc29242758ffe17ea138c55314ed087e3678b48826b0ee40c0838f026a10b404b904d2079075e1d881d70126) (ReplayFast.packedGroup 6 0x12f47de81e7040e18ec0e643dd81f20f72298c1b118f61272081c299182a1bd207ec0fd02060082177cf3b05dd0f7633183dc892b2c0c5f48495172d133e0ec83450a61126613a8bc0892b33c420143bf81fa00821dec09f15e50c7e08a880a84eb11fc26883bc8427155c4d641a384ea11ec0d1821320ad068e13a806521aa132c85c81a3140e267c2ac88eb222e417c3408541071628144ed847f05521f14135c7d1097d068e13a896d063e09d4032803f0346445c82f854107161bba0d1c03f08f64194135853b21aa132c7e788eb20be18ac340838b034615641df8a0d137a27344ef84210c1202dc32f8cc910363e3c23143bf8ab20e2429d86ab08fe19741df84210f2a1e4c3c887c510361b8437184950d6a446421790f4877f26ec4fe89dc84d728744e1911720be15041c58a1913ca07be15490e12139068e4df8a1513fa2782086c47f099d03ae37084c680cb07bc13a913713f627dc03289f10a7a1aac81e911721aa40d44f986810a82132c08b84210aae1f544fa406593ee44dc4cd855913f60e2435589f10a7a11ec4b6911721aa272428c851d0a82132c1d289f50cba11fc1df89f3084202dc13587950e561f1440d8cef0346126415486b513ce045c07689d70c0616ac09d8065055603ac32680a704b204321dfd1170a8227d432e86ab13e214f44da89f309f210843ca881a83df09d418f83bf0a6a07bc3f943bf84ea0c7c2ff85cf2106157c884847b077e0f1c2bd8579207a0b0481a8fd9099614b42a08681015e045c31586d113a6286450e8a1308fe10842ab84c30fa61f5c3c6875f06b60a222e7d1090b9d17fe13a831f0fee07bc84187e10fee07bc2af847b0af615e42968541099640f416090351fb21fe434080af022e18ac368839d138628742ff8a188ff326ec5098a0d013e08cc14c8cfa8fef44dc2e7c6d10b9d1bbe37789968f2b155c89c45cf836226a229ac1b1133d0f5e29a842108ce0f5a0a2c393028909d613a85cf1ef2282413a85cf0f2a287c4e087fb0c120b0481a8df11fb240f405f888f13c618c431a87e9013e02b432f8faf0c5235c23cac275124e173e4d382750fee42e4504827513820e1c35590a913c6197c3fc84f91042209c3b987fb13d60e8c19182a50b9e1e523fdc3d3067626c23fcc65f09f2206c3bd87f913d6248450d47f98cbe1fe411989d10e8b0e9c31c874503091fe6304853b013e313a3fbc2752242287a3fac5570842119c22d427584ea287c36889f884eb0c7c13a873710291d6e2ed864684eb27e418f83c7077e28243fa81811382201c15c82c11fb240f41dc89d1015e1e8c3158635013e40643ad87170e9e208c30181a7142e42744f1839304e91fd640a831e8fe71b4450547d588fe1f522d5c55d08f60ecc09d86cb02261a1434386310c9a16ac01247ef876604ec36581130d0a1a1c31885cb0c991f8636889d2863f085418f47cd8f321e6c79d87171fa6324450645ed922e17b23dbc63102291ea608a813a8f4b410c24e476b9b0a3f1432647618f320c9c2474749865a0fb22ffc2990aae11fc80c84c306831f643b0431f8bfe42e42ff8a0913820c7c1a089e3066a27ac3a48807134d1d2620187151e76189c50d434194120d043a489c0868317fc85e831f8bfe0c7c4d383411be2278a1a0c9c114120d043a4ca1f0cbe13e441286e508050d0618f89a7124e17fa18fc9d10bfe282418f8a1f0e92278c1c58f9f068226c23a4c9c1074a1a7e119869e863f44842ff4059873a0c7c1528059091d17fe50489f90bfe1d2440389a70f4a27ac3b58a1a8f4b1c143a4c9f90bfe1d244e087370f491d264fc85ff13a227e414c87a5073a1d244db83ec8e930a641ce83ed065a1d244f147a593f227444d387a513821ea42ff47ab8e2e1d8a3d4c9a70eca284450d85490ab63f4c50b84fb0e5611fc2688c8d04d51e964e88a1111aa100a3b5c3e105f6278c7ee8a168ec714f47974743839e32c239ac22d100a0d2a381cf9720fa33fa25ec235075e12f236ecf2b1a511a864fa80f913ad0c26184884089df0bec5d74491826e1a821fdc56107720fea0fcc1bb0dba05440fc8fd90c6a1244277870307261baa381c5330e7a1364292811d0dd21b545ab45258daa2e02277c49103f240f47ec86310c6a1b740a885630e921a1439e808f09b2069c27d810f0e8636b2248c6dd0e0507e636e81510ac607e409b87030e7a13643b584ee83f3158c36e853302a2149438182b90e0a1cf426c878f02361d8c3918f3b0e2e1fac2b7873508ca0e4c7ee81f90c5a0aac2488d1307be0c0c08a8fdb18a11cd636a87348f1f1b5452c473d8daa2ec2381c1510b2f1b542cb46eb8e0640f236ed1210db9143e2b7850f0fd51b7636e83ad0ac206ac7ec903d0bc2026481a8c2b0ac620cc39e83d28dbb1b741c581511f3e0d043678ac28dd30c840c646dd82a21b74374418d831a15a236ec4d90a661bac08d86cf16de1b742b446e98d9e2f8218dc5050dd108fe18d823e8ed7047408d8a508c5b0ae4316873f8b0e1cfa3b1cf591b9a0baa3a4c2b91fb240f431a85d78d0a045404785d68e8703c40798b6a8e7f18d40aa46dd81e20cbc36e43c986560ddc1e441518daa054239dc75920311a4679e848f86f20e74247466d9e763f4c5f545ef8e2a1f4416b45ed8fa6130a2dac583031b03c436e41518376))) (q (q (ReplayFast.packedGroup 6 0x1df43c186db0fb21444261449581e2137c43386830aae1ba418dc31b0e15114609780a885bf14e4155881705be03b432c8664887703ec2018bda87e713ec66e8e3e87bb137c24d42438a0a13020c5c39b06f20a94078903d0d0224f4121877d0efe142438b87710eda333c0c5424587360de412243c996da1cbc5c9824581e20f2415282450f350f3e15486e70b9d0b16227845107e6109401042bb96e232445f242458ee21c5c0c7818b058a0b24284824f048a0aea1e2c32d153d0896198822486ef134c7f0435d85d62e745108be8858f1cdc2eb8a488513122c11b80fc8507001c0d08283016b188415c87650d46145c2a4828900f218d405a428996a62dd4142c40716f10a0e0d8826b8c420ae41d985d70eca1a8c5bc8b1516e2145c689855908421b2c08a862b0b76400446342558c1a08e4334859483ef312c7e48cee83430adc00381a112c607dc128c7650a921cdc5298a7d07ba1ddc3d982a9150107de35186590eca152431081b103ee2d0c2058b1e83ef06c41bb81f717362f9424e87230e2e1dc43b190e7196107de0d8840b19221e945cb41a1856e001c31081a30eca1a8c28b85490b123d1c0d08a7d1a262a040fac115040e172485641a1836203463b28549056e1a8c2c48621072a16dc689811500ba16ec2e4864d04ce03443848523179e09d45e9400783ea001c0d181f703422b9c56e8251100e28da128cb091fba101c58241a18346001c0fa81f7034208c4128839301160d140c2802d0bb6319a118c8071491068611881b108061c5479d862715961c5479d839f034108c60d884030e2a3cec1cf81a1154907de0fb8ae7100e28dc1f183e1161107de0fb823104a3201c514423183622a941f08aca83ef0adc4b1808b03ee094412a809f0a7a0adc4b18377100e18e41db913514a620a453e8a790a2e0a94210826b08060a14148828304620d8c3ba86bf0ea6180c1e38c76850b201c53c8421226a147c0c2868114a618e44b181f30402086c17a802d058e1e0a141d1350a2e0edc0c2863905220d8c01686bd0bb619642ff426ba26a145c0c28681076e18e438a871b0ef61ec467b81f305220d8c01686bf0bb6180c3258465087107de045809f0a7a094412a8377100e061489a874915021a042a7826b01da064c38a87190ef61dcc0fb426b82fe05e426581171f061e8212ad09d1efa09520fbc377100e18e40c283b714a629f434082a503ee41ac67b4255900e0f745294251873e06c420187151e7606820fbc5490d7e1af430886590cce32c42ca860e834344d42a781a1015e18dc0918363005b0ae40c291350a2e00b20fac705000f001c0d1413388421e52047c0bf0116015e07e8178800f0ae430c8007163e2b5402b8b1507263f745a18b47080e18b451f4057963e015c51f81810ac20b0481a903d1fb2026408b86810c6a1bbc31d8b4280af06c420187151e76189c5a340078c32200c15c800715ce015c51b81810ac20b0481a903d1fb22c0c58480af0132045c340862b0c6a10842ab863b160a11fc099808f15b904ce29e87a101f21df43c087170f1a1d7c360835b078e0a2202bc1b100ae2b747ee8b0502070bec58440579612005e0d883e0800f186440182b9000e015c00b8963011e22f200bc29910060ae400b81810ac20b0481a83b9207a3f6405787a30132045c34087e90c5618d480c80250c761d7432a86e106e60e4c5b88b791eb62dd200bca491fba29f454084d10532005c51440ef87260ae435f86bb0a2e01e405ac75b0d8902462ab825504d61d32047c3930c59015e0d885310929005e1a284f71d79001e14c82b70e860f1414c82b70e8606c404f8749000e15841609035077240f405781170d02040a003c29904660adc3a181b1013e14f41bc82b91502073453e800706c20d7c00b8a790c6a10840d38057011e195c32980ee800f152434182a504660a641bc81330d7e173430182550dae1d542898797000e10e40578a2908ca33aa00bc29904660adc3a181b1013e073453e85490d0614f41bc82b90d961b1c53c851f084202d407785cd0bd2176c00382c70eaa094451481cf002d001e119829906f21afc30182550e9a1d64048828503ea001a077c549013e14f401681a70c0609543aa86e50f2e064c07681f6816b108404f81cd14fa1524341887d054a14f4119829906f202d405980ef0b9a179c2ed8007058e1e0c1ae8cf7050633b2163c53d0dca1e5c0c980ed0c8e07de2a486030d6e1ce421d4007854a0de435e86bf0cb2180c12a86d70e9a1d443aa86ad0d5e1dec3b987970f420b1c21d811f000d03be152823305320de40d380570c06095436b874d0eaa1abc3bd86e519ee064c0fb828301de0f3c683474994a606042b082c1207a3f645ce80990bc2081c31d8b9a8e87258c1f646198572175c39f831f0e8618645a38b1503de2d0a3a1cadd16122c1413a8a8f07c5186615c873f063e175c54786f50362292454081ef14f90c7e15c81a700ae186418f808e8deb0e7414c86f50e92292237ac6f50a622dc237ac299073a1d22348c6911fa51bbe3d08c17213918ee15c85490fd20502316c18105820ee481e8fd90f46125a2ebc2b90c5a344c34385d68bff1d0c11545cf8702307229acc19062112f65e2820799aa438415441e780fe00820e6c3dd1efa3352007c3b7046a0e5400780c50306) (ReplayFast.packedGroup 6 0x175c00740b9911e19fa05ac13f07b9003e00190b9016a003c00380b9100e3fea05cc0b5076e000c11a83950172031c2b081ad207902e6003813f03c1003e0078002816b02e405a8b5f1712001c190813f0696000c003813f0e6e1d9440a854902a902d605c80d1016905ee30b852a816b000c39b80b514910346003832b017204fc001834b0eca152408780f11b820f1c0aa80068173000c00380b90e6e3fea05cc0b900060b1c06880028173001c09f819502f62cb45af8bb3102a0e04078853d0172063a0bdc003000e06d40d0813f0eca1524087817a834309ac5b6417b800e06d400187650a92001c078813f09f6304c6d64155827e043c24882b51b4d040e1b4836d067e0c4207dc47f1d32312a077c4f702f50066133826903c60da411b81290352069428f80c301fa168a008c6210a4e022c1a282550439001e00880030e6e006400380030eca145c2a49135217229845c48bbb17822cb405b81f71789006600181a3000e0e5440f831f0572175c3108bc116be1a8c3b28d1303ea2f12003c0030e6e000c0ce80070776000c3b285170a9244d400c828302aa2e4a00cc0030d460ae43108251149201e431a80ee80230674001400780061cdc001819d0776000c008800f07760a0c0034011863e175c07d8b6c800f0eec0018a7103420b1a001c00307262cc40018019000e04fc1428fdd124e2c1451b833515ce0044081428580322bcc0038003027e175c0b88fdd15ce2c2451b8b05036a0bea003c01915fe000c0d190b1000e2bca00cd121003105c62eb83931fb218d437540198032000c032c3930572201c316401980ca00645c48a6100060e4c7ee8bc5178207dc0578bbb016e2cb4016c1850c7200b42f4829281731c5479d8fd317750196032813f000e29c400c80b9000e000c7ee815597b6101c5ef40658006019400c89b7102a20a41bc8fdd02aa29f445a817082ab0d74821843a8033175c001d1210006006409f8155050a187c54785b7207a0f543f4900a850b000c00c813f02aa11e456e83e305622c1413a8b0882ab2bcc0038afe80074484001815505762d7c00c813f000e2db2001d12100060a140aa85ff00b306042b0903d1fb20b0431a80990c75000e0aa82bb050a000c530801902aa04fc1a0805917120d4430182b90c72069c2f8864686a32ecc04f853d178a2eec49084210efa0fcc3d7434180060a145308963165a2e245e282bf854a44bc5dd400382aa00641428003057711e4158c61f05722cc40d3835f0c6a1b1c2ed8644800704fc05c800714e2000c1f08bde850b0c7c0aa424781824532118c3611299073615880ff21c905568908155039a2d7c5a98b75048e2c541428230848f258c5af829916a60e6c1238a49207a3f64160903516f22dc4340862b015e045c2ab901906824462123cb5f03620d4424741cd82aa258c1238019039a05544b1813f0572201c81e8fd905821fa43158635015e009432883d5000e2f6c59d8bdf05320d520e6c15512c60734123cbc117120a941e78bc4839b05544b181cd14a629f415283cf150107360d882b9003204fc123861f08f20f54598914506be017404e81cd17360f845f741cd839a09d45ce4247800e03ea0c5c8910c99055600c818b16be2a3c52481b105721c1458a82990dea2dc45b6848d08f20f54315815483170064547818b048d09762738ba8848f1c145968b43147e2d1c122c1b104e9062e1378019027e0ae41d9873f151e062c30f847907aa2cc402e809d014a097412284bd178109161378245048e0f12122c26f048a2bdc123c48b057d0556623815480bb2b3c227805d0d91091624787990f363cec38b82bb1922127453e418b81f606845e083bd097903ee0018bdb04ea2f7a05ccb89000e2e4a02ccab1000e2b0200cd1210032016457989c103722b9c56e8b031612047424a4059803201645af89e316a603ec5ba818b032a06e45a9839b06f208c42db8b150c06187c14c80b90791062e5af89e30372078207dc1b9064a0de40b880fb02321c5c3cd8231091e2c5202cc0190b12091c02c8019069627e40788b890642043c2f38bc080b3162400c8059031626dc1a58245048f15247ec85b70c3e0fea122c10f03720a941cd837f0346285c30f85cf039a03e46e7876f18b6091a0c5c1b913d501662c480190b9a0d2c02c860f100e0cac12282991916062a307c32b100e200c58f829907da2e4c2ffc61f0b6d01662e6832b021e03c462d85ff00b2201c2058b428bff03c40878b9b0bcf13ac2808dca8b9b27ac0d1861f0816285c2dbc2b9207a3f642f081a68b13006440a81e08923043c0788da686a31e6479d8fd316e1078645a8490803300640f0835115610c7e15c873f063d0d461a881e1037226c224cc29915290d460f0835112a60ae439f831f021e13ec6d38e4d19ba126c26880f1142d078638281e0858b02a416243f388ce2ea218dc0f102ba0c6c0c641e185721cfc18f81e10cc2205424c83f314fa292413a8a8087e70fcc4e88b150b6e2d1a24ccb5f09322f121f9c58907e60a6456e8b090b6f03c411243f3821e196c1f945899382278c3e6848e83c30b0481a903d017e045409885f303c2405229cca9f054a2a92291c9b1035e28a2289c08b1e95141626d84c68957022c19f817d095605e21aac2a9079e1f141aa873a89a71a0c08e84df10e2)) (q (ReplayFast.packedGroup 6 0x8aa00cc6231076055410c80ab08f212347dd801901b2037421290d2891b188c41d815501563602162c547058911562ab850488a32654291410d8a6e04320c5cc790315055611f8154889f356c609444b8b221cfa21dc08f16290c4e15b831284c30adc130428f856e0a3a0a8c42902a107e609f81f883870e840e143db86da0f6a052c47904a2442c052814f0a6905fe0bf8cf9049a354a0bfce9d095a3b42021c08b221633ac021817e884725e40644407873a29021fdc08f19222ca20e6c12703990fd6152832321d9063e0c78aef19222b620c7c403031e2ebc07c8b56805b048c1b1802c87e7187c31c8648851706cc14543f19ed22e021f1c09902810f765698b39167e1be45a443d188421bda1e7c6cf152d0f261d082a50aa20c8c26b868303ea0bdc2888ea28763012c5788bb9213a1c547c786f309c10e562a883d0871f0a9419183ce86f32c645948b2b0a860a941e7432b813a081a181c1bd14990b4e0de8a5a801b00344bc8f9d01590a2e0de8a5e818b109c53240a981360b1c06280a9221a0082060c345055607fc14587dd19b6008406082d283330664260414b8b4e191a06fc16d206900de06f814b0f4e00da130c26108a60adc13081850c720de40fc8303071612ec19a85990fd218a4439864686070adc13091350a2e0de40fc832b07261afc301838f072a42f436a8302872b281c4df85d1141d0e3e0fc899f132e17444d0437986f231e4854838b8daa12c21c2c7e910e50de6278837886ff26e40b043798daa0de463c832b056e09842b1837f0c7206142fe811b08f2192430d8613022a04dc27f8df286ff0adc421826086f331e419582b704c2210c12d409b8476030421280a5013509c62a8827086bb02a422743559ea61b74795901686a3388c012418f870a14cc0c743419f6e04aa195c2b7100e0982189c04b04c242a46c343118d9e27b2130d0a90daa0984147804b13360c0e36789fb1fba175c4fa82fb13cd0986147808f00961b5413081f90d9e0e9429982eb1e761fac2a88c79055a162a130c26103f10bf60d981bb13490be63678a1c858f036c06c807f01510ad62aa8fd308d61c820f3c08503cd010e021817c851f42a436a828f0a5e023c0258a5f0aaa1b3c5e38fdd1a1206cc1c78f3b0fd61c4a147c73d051e023c0d986d518f2162c2aa8fd31e761fac63c85330d9e0ab6156856f08d62eaa156c4ed17550a3e025826198f2096e36a858e843311e413041359fa61c8c38b82190919023e09a808f026a1b548908b0e826b04d4858804b04b606cc0de8a3a84b7012c12d82591fba1b545958b2905f6175c58c425b8daa28ea09ac25b026a27143678b171f2a07e212dc1350daa2c3a09ac04b026a096c367912113a5096e19a81f903763e5437685330d9e13c45908b4102320e8c16c846b166d04d609a8c7904b31b542c241358daa04d210ec25b04b2113a09ac9c902a22c92047c6cf162d012e04782c100961b540b8821d217204d483f82678d9e2a8210ed0350582045c0578a8f16ba2d345ac8b570d0615fc02c8fd916b618ac16b913f09c105c681a82c1017e04a404281250ac20ee4615813188f202a406e408f811e0b0405785610096249c7e690b90c5604c40fc826713ba26cc4ed8609013e138480685a4826320cc2b09035017240f47e686351f5e249c2b1812b09f604c4272808c82631b3c5bb412b8ac20ee42a382810f3d023e36a804b011e275c0a88b56811f012c36a818b0afd004e009800900fe030c069408d8d9e2792025c6d50772012c7b88065011e1fc481a82c1017e04a466d86cf1565012e36a804b1ef204ac02583b90ac230ac0fc80ab08f220ec06e81d903c60232025cdf1009604ae0b884b080970ee4025838b1e720cd416080bf077215846159035111e0874002886d18c9012e02581f907721584615903508f204c4228812a826307e42a383b90ac240d42b1888f0f3e001421182810ce619ac618802480970b0405f83b90ac230ac81a817103f211e4147812f026240f405486870d0a0c0c043844f07ea12bc02585a0851f158c27d9035111e001427285e4850b0954054812a8213042440b428389ae3a12139c397001509ae23c80ab221608fa133cb6f02a227920c5d03d0a9611e41ea82b10c3e19440c5867a84c302ac3118f0b107504ae063903c811f0ec41559143067204ac1308357011d019636f806484ab04bc156401981560e44311801884a311e467541e98d32100a0cdc11903d2066c13b827314cd08fe23c80ab0c460a3c41d421d83020bf411f8372842306bc18a400b83020ee47ec903d0582002c81a40d381b6034c23c80ac83eb0a941d08ccb08a9031e3438685010e031a0f0c3a521bd06b61d786390626069621f8290834318e40c2864b0c8e1fa42cc84790c5106760a781cd0151055623c8ce4827b18e47c483b707a6417c1b190e91d2e0a42073c7c32026170432340cd824e3292063c44f1f760fc4259409786c21bf2006c00d001204f2005c09701cd001e0058c208007000c0ce80030e6e001a03cc1090009001e00390b90005003e61d82350c42132435187650cd2146c07a86010c8e192403c85df019a0a4a003c007027e031c0078c03069e205409b844a801f000c0078621187607641ca86bf0d76084417c85170a3a19a455b86cb0d9203462f08024818f) (ReplayFast.packedGroup 6 0x23c02483a502360bac39286e10d9e2dcc1218b6881670044046802909b206ec059811b065e16d2059c011011a00a40fc8f9509b2012c419855103a61b4c23586cf14d5012e008808d005207e47ca804b037602cc047804909b214cc3678b73056a2da2059c1bb01660f84380853309d102ce0dd84d90a660174349404b8022023401481f909b204fc2b1804b03760f4c81e8fd9206a0d043f485e11f7e02e444784fb1cd207c46d682c31c5502368588312805300448908011005244cc33e88330d3a03dc29985bd0d9e135c15a8a02805300a4059869d01ee02341f0831081ef004421286cf078502ce81a804b022e1b3c4e9823f138500a6008907f04ce004483f802902e2171c0618533079e135c05982b507c219d2061c1b30b8d00a6299801120fe00a40d984d7079e0e94367815481670f845514029802241fc01485c680931b3c5254029802241fc1d683d30ac6158481e8fd9085a0f8c160903515fa17847df857d0a9a02fc0148167009212dc02384d7012305fc33b406581f20f9c6fe909c805b073c2578c9504a50046008806501661b540ca8d8704c2158c26b802d057613ec0878dad0d4203c42728b5a805b135c0ca8d8704c207e4299809113ae0f84016831f13cd02ce0088065032a361c13080b30daa15fa059c011071607e423c80650236136429981951b0e0984274818d04b207ec0c2863908961a14044c0870c91019636a801101120ae4032831f0a923f7415d876503f60d2c0fc89f1136a266c04f81810ac240f47ec85b70fd218d4246863f028212446a08d5e80cb135c2b184fb00ca1c144038d8704c21482032c313016601940fc89f504ea076a059c5630376205406189f50e6e062c10381bd013e27c2044c0110aa2135c1c5825b100e012c2c581d308d612b202ec11d0dd1004636a801103520ae429981b301662cc430f847918f20f541af83750562451402e8089013a064438a8f3b1fa60fcc5948275011d02ce26b81b30a661544048802d063e15247ee876505b215bc0598b8107c22d5a059cfdd063e11a45c183e116b102462a88705226a145c3b282d9052e15ba016c4d7036614cc2a8802d0bae02240d5856f08d22ebc13a8b5681132edc13a8b58805b06cc01684ef170100b626b81b30aa20fc426b81b30a660e8c09081b680231b5401681a90022019623c8c7903160ac4521827514b900460d48533005a154400885490eca0f8c517878f0806135c38b87ed0ade11b452b4011835214cc0168d0900ca1e3c52e82751486296c2a884690ade1fb438b8e7500222892032c53300ca40f47ec8737058240d4156818f0d0218ac05781170e2a0fec3e8846905ae2eba016c6d503520ae40168b310c3e11e463c83d503160d7c1588a43228a2974195805c805b15ac0d482b9011202440168807030a18e4057878f03820b4c340809f07ae297405986030b4a1eb47c7856681671d6c0d340898aca15ac0d485510ac61cdc3b286a305a61e3c2a48659084213dc215808914ba0f9c23f8cd704d902460d48091151e175c18f878f038229740f78a42812315b42b2856b03520de47ee805914861e3c0e083031476296c1d08683054a0c8c2a884210962024413d827708b63e0417a40918aa20a9434183a1084212c405983c9023e0c8c04881c3085502460598421074208cc04f82a5070215443f28cf501221ab435787d30fb6181c38b878501ed070e1d08233013e0a941c08511090209fc3b686d70e2a1dfc303860501ef064c07b81c2896311743dc87bb19961b8428884be86f306a41bc8a5b00ca0ab21bcc56b06f2012c3c781c106062974341809f07af10ac23f83d7215633d21bcc2b706f212c42928b8503de2b82258c4b1071e2bba258c38f14ba40d408b83c887f7154428742ad975a296c5768bb716b240f481a909d0d02045c2f741a98daa06a423c83fb100e061431c825b0c9619242dc8613022a18941d182ac87f709640d4817104b606cc299858b095a0a0c15a42ad8366189c39286e1024212b414182430b1506ae3f587ed1e761c5c7e983fa83531b542cb85330aa212c40d483b7100e061431c9135048e096c2c5851f0a2e06cc2348421035617ac2298235220a039c87480af017a12d4265856f1efe1faa0d5c4030ba21c5c30487ed055906a62cb82590352096c0d9858b0aa2135c24a41a98b2e15442b083b9207a3f640d481ab0d0218ac2c58117015e13843dd828301d512c62cb85330aa2158c2a68d0907c6096c0d984b104b218e42c584690ade1fac3f68f8f0e2e100c2f59105015e159a258c1b31a12154425843e3830215841dc903d1fb22a3c0d585990fd218d41f144b1892a162a1f8cb19092a2e0a16cc7eb0fda3cec38b862707e105562a881550ade0b643f581211e762c847e98b9884ff3e3c3c587f504fe159a121c55108d6090c16c44ad8daa43ba24ac52f0e81124623481f913e112364f98151175910960d981da86830f4c23c8061206a20cc7ec903d068218d47df43c3938606cc4d48807206a20cc4e98117047f0f244f6422388f202ac311883b047e088c06e41bd837a26d2061c1bd13ad01860618dfb00c2036a0edc313009626620aac671179611ac5ec4029825200a200cc623015609ac5fe801881b3022c1e182c1206a15841dc8a8f018602fc09281290fbe01d40ed910b0c16)))) (q (q (q (ReplayFast.packedGroup 6 0x2f22133c00f176509960078ba884c3003c56e425f801e2db212ec00f13c5096e0078b7484b3003c5bc4253801e2d7a122c00f16f9090e0078a1a847f003c4f5423b801e287a11ac00f1401088e0078ae6843f003c58641fb801e28da0fcc00f160507c60078afe83df003c57941ed801e26c20f5c00f159507a60078a9e83b7003c54a41d3801e2a2a0e1c00f145107060078aa4837b003c56641bb801e2b020dbc00f157906ce0078470835b003c5f641ab801e2b220d4c00f168d069e0078b2c8343003c508419d801e2dc20c4c00f150905660078bd68277003c5b34123801e2cd2063c00f15f102ae353857a804f2f1c007813b176a02ac5318027179211ec09180c709f904ee0078bc90156243c53140ab977a003c05589fb023615640918bc912da04ec59787db0e56078209dc00f09962f2426386810d0604ec5c54123801e43545e440c7801e41645e440ab801e2f2423d855d222e449c1ec852d176a2f0c23f800f17562f244b68b2f0ab22ef42008421016e119c671829c804f003c2148bc908f6157c86083d9178640f42048bbd0fd22eac1fc8026814b0dec7b38884812307641c88f650512205a047c391068a0d64167885d0be20abc088405f801e002c00b809115e62cb4530800317921aac5e28b5f00be2e244b1818880bf112c007800b002e023c5d9800f08f22d7c5e2805f1782081c04e910b1561017e0078ab108f2073416383b301160cfc052910b06da0acc0ce8c010b2a017a047c00f0016005c0488af314c22cb40018bc916be27f40478bc08123003c5968a6116be2f140488b8912c60afa048c00f089602445d9847901560862048c00f1776000c5e4853f0d562f145af8421011e2f0415487950f89023e0078b5f178a000c5e4865f1776108405b85590a7e0e045d4870908ce11743dc87bf0e2e20743958cc903c2045c032808b067e144c255817901da12a40c984351df901960078ab0802f002c007801701b22ac200bc00f000609ca005c00f0016005c00186d117e9005e00580c7048202442ae81ed002e25b419686d115062d240d8808e802f1b445bd400b801e031c120806500060e5c005800f0006048c00b800f0006048c0ac86d100222b3200bc6d1150a005c5cf41898d0604840fa4159801e0cb400186d1150a2d2c0d8869117d9048e0078cbc80cb031c12080650123157c00581ed072d019606381230aba11ec4b690d5222e449c0f683d9099614b4368809102b206c42158a7314fe11fc0324159865a09d45a2825f17b9048e2ae86d103da292c4b69127162e2dbc2988b72818f069c0c880c7001e1b445fa8b0b08f615741ec822317d619e45f8876b17aa2f843318158818f003c0d381910da206245868123150a036456640ab8766188c05580c7159e1b22091c00f036209d45f983e1173e07342ac839f04d62f8c5eb81a908ca2fb421081a1169608d409180af1f521bfa0d4c00f076606a45a58bed034315647e9842108ce02dc7d441898da2069c0c881ab031211ec86a903501be04940d041ab88f615741ec81ab160e091451c41aba24e11ec20081ab040e0e3c13a809d036216ac52a41ab94fe2f745e88be7036211320d4c639046a43a41238021010a06620d3c00f03221b445be8adf08f6157413583d916de2ddc3b58b6916e6100401341a184e6066603a80dc8323003c89b8002831f063c523865d1495063e32f85b08317003c12e8bc082cb003c1e28ab082ab003c6024151801e1b44542413d801e1b4453040118c720edc008411f801e2e241f08a60821b003c39940f7822e07d2061c4d1021902ce0078bba81230e7c203408d88f20b12041c34d07a5004e2ef83168023112c0ff833f052206b411d8082801f0244007801320fe004405989e1011a3e540fc4091801e0eb47c8800f002641fc00880910aa6030c36784f103a611ac5ea40c380220be2009c00f075a3e44008800f0166004c13340b390860a3a046c0110d9e2dea009c01307a6003a02cd145204500a604c852a8027003c09e800f056e0044009834d089620cc17e80591f2a00a404680911fa61c8c38b8583135d02460088746811b00442e94059801e09c400882fd0ac607e450389cf141e26943678495143a126c15c82648027003c00891210a66004c0b880c300b200a6008821e8027004400791210a6642e415b83dd0052004c02cc0590022171c56382b51575004e00791210022004c02cc6cf1cf100a6008800f224215ac0d985d30027003c89090b922660eb42b18561207a10b41f1903500262bf43f486510afa15347db81eb096e111c048400f8daa004402c808d0bfa2d741478807001e31e47ee85f915e22ec468480291771023602c8011011a02cc15d818b177e297c648840b0e2a2e1c79d8705076902ce5d8852f072a2ee423480b30a921d945788283005102ce6848165177d023600885fc80b3016400885fd03160a2a02cc011016600442fe828b100e1cdc54782c100b202bc04640b99cf610cc76140b393ee05445d8408f891e19b43cc408d97620ec45df40498712046c23f80f3187e3e9438a8f3b0fa206642c040298a6607a2008c011005242f4014801121b200440248028809741fc09e40498e8a42941b183d3075206840c286390bb60a4410d880c8053004485c8011011a00a426c81f91f2a012c41981bb0166) (ReplayFast.packedGroup 6 0x1a5c57d8bcb013e358a0d4c0030da205620c6cba1174e250c5d1415f82be097407c82b082bf03c412d403f82be2e4401f86d116fd057e89b82ba807f0aec0af803f1721057e15d896d1636057c5c6818d0856293c1d283ad21724124571869f169d063615d83d321aa11ec0af8b8d0abe0eac82b8f7915fa41242a08ae3219a07242c6415fa24e0aea05cc639031a0ce41d7824702be081407e80b905560ebc14a8363047a314424f418d88ca11e43a281a9031902e63638301061e02e20d4c15f040a0ebc0c28639220a0c0418782470171057e1d7815f0c723dda0afc47908ca057c3a280c1031b000c005826b0166099c0f7825302820f420afc74500060f5a05cc0cf02f205f405e84f68143024436881a6812302440ef82d2812304fc15b818d01420b1432f83830a7e135407880910eee1dc43b981af0dca1c44409882121720b5c0c986b505b240f481a824d049e048c340811709fe13cc0af86a9082e02e20c6c83305ae44cc0d4853f05a6046c26f832f035e06320dec1c103b606ac1b681c3225e07aa0dac3811325066e30e81e50ce636320aec18307b905061a0826681d70df41c381ee81ab40d403382c081470e041bd825281430b14191843a812b201c3f8407b8006025403d823b01aa028415a82890d06201c0c483d90242189c39286e10145028613580eb03120f641bd82cf056a0e6c0de808b014202bc08e821f04660a641778760823b0d1461a860d00d23b4a050c2b5059e06f41a2808b035a127405b87290142087c61a8f93064e363a050c29918860282075c2c10fe202fc2068cdb03790356001809504d601ec005823a8147028c0ac4095800601ec11d83d3068e06f203dc003012a09ac03d8189027e0efc15a8289023a0604192839b0ac23f6481e88070c6218d40d68681059e06f40ae82d505ee09141518141043e03ac0ec83910fa203520a0c37b056a0e6c144811d064a0ddc156813f0532123c1f6879d058e1c3c2a387e90d12219c0a0866b02c303b4140415d823a1e0c3ec80eb88aa0562051c4550359025603d800303120ad47bc821f1be20914190838101e2201c7ec903d058240d4167862b0d0202bc08b83a103ea24f4284877d0f021c5c3b8875f0326028c1249018812332cc26a407b80f606bc00182b52152000c1228195035a156c7ea80950e461c9c34087170dc606140278569012218ac283846280f70e5400182b50232009c0da807b226a06142a782890d023f5426f80eb0e4901ee001802706f6000c01381b5056a0c94167819b0f32123c08c807b05460f0c0de83f10e4a07641c8877f01aa1a0c14440d590221c2c192800301aa07cc0ac84f302ba0584076807305ca08ac32c90fa833706d40018f3b078501ee00182cf056a009c1ad8119036a0c941cd819b04fa1e6403d435b80060ad4013839b06b614342698288872b000c01381b5056a09141f08288834b0e5410f40f5876e03d40d2420b84161da220dcfd301e23eb2203c407085a106c69844718a8a000a236c1af04e510d66b28f19086a3bd2235c5f10b9511a60dc80a488b704ec32f815884b703cc12d444d84a60ae420582ae888f0cdc72b4433974e156408d8fa4885b101c20d84191a65106e20e841b1e2d101e6978f0d083e3c3a00fc407099a223400f41098722078c0844329835e0ca2212c1f7175d101e2668ef7082234ca1b8c0bf081905ee1b8817a841f146c10743fb8016138a017c02f22590bce19782f287f303c40d78fa486370c6c281818c87e7151446e43ef817e0b021efc0cf05810efe13581b904750c2608384f68607348c76484151d810bfe6918ec9083e3b2a17ed0811749020e824808284f706e41bd88fc845311d432640a3854a03c46554091800602dc16783d3014602440efd07f03b5028e05b855b035e084438a8f3b1faa028c19d81da8397067413980b70875028e13d80b70589024616980b705e9022623c8088811f02440ec808f1cae028c24583be80df01bc13680030da208ea037c13f06060bf4198832f04a604fc18e869501660a2c0408271023601bc0d381e10e4a1b8422a826480df02041d982ab0c7201bc17f408183960202037d12507be0d8c1b8806e810340f47ec87b70ac20aac60785f303be0204114406f855618e40ff82ff07de0c24149806f18a10d76043835c87e3087c36881ee87c71b4413643dd87220dcc42b8039014e0f221d8cc3907610f660c481b104d50f5e0de83d58da201921e7ccfd20450f261b08c22878b1b4416343c39fa606b21dec07f011608321dac70920563ffa1d8c6c1058d0e5634881ac87171b441bcc1a71fa602ca1bac3bb00150ca62ac811b0651003e007893e86db003c29c4359801e1262001c00f0005068e00781a28683003c1de432d801e3fea195c00f11690c4e0078cb68623003c4b14303801e26da17ec00f12a50be600789aa85eb003c4d342eb801e270216cc00f15a90b5e0078a3e85a7003c4e842cf801e2d2a163c00f17c50b160078b1e857f003c5c942bb801e2e3a15cc00f17110ad60078b9e8567003c53e42b1801e285a157c00f17810ab60078bf28553003c5f4429d801e2f4a14bc00f15010a3e0078bde8517003c5e24289801e2fd20dfc00f037d0a0e0078a6884ff003c538427b801e294a139c00f149109c60078a6084db003c4fc426b801e)) (q (ReplayFast.packedGroup 6 0x48a16bcaad0cba2aca16acd931b2a07ac6c842c58a3e120c34486cc84f743141c683690b3907ce0f98d1482a71ea43188152823f047c129411d823a2eda048c091087507ce72f82691ca5066666a8f7d10c9047603e8bac8183000c11d400980120ffa006c3450116442c67585ad0182003404980568093424444c80da80170aec368800b02f60b1a005d1090da2002c1dc847b222e17542bd80d50a82045c5ee827b034604940b6819880171b448848a7303621b448848a7312da2cf423d8bd91fa61c943708ac303e62e5400581a300921a0c5f0400b88f60eec005808b023a33aa024c6d10232012402e8be0857707c4368913716010ace1d280d9835e0362143c0f3018509f61d38286831f0acc23d855d04fa28d415d8a5d11060c141d68a6f209229fc53a809f0842063c127899c84fb0acc85c8a5d221209f215dc2b308f644c413e420b87660aac10542b585f2019214ec03b042a090a14acc731bed0a0e08a83508503027c304843881a319440684029a06a3f6481e82c101d200a213ec6d114fd09d624b86ca84cb397c72e82651ca500fe20a803e84d3105c01f4265882600fa12dc3e9007d093e233803e8493104401f4235881e00fa114c4dd007d085626d803e8427107c01f41f5883a00fa0f5c419007d03ee2ac80fa811f0cfc04741e586de0f6a0efc3f30005075e01f83031f8a0bfa09dc27104a602cc15c826d0ab604ea050c0a1087507261ac81d2829b1afc0a686b8836f14a431941a984d609c40fe819ba0860de20c6c01f1b06192a0bdd1090005058e8988002814b029401f401b803600540644159a1220ed20a2c35310ad04ee1d1811907f1048e1d782e681230244167411189be16ca07bcafd069d031e2b480f102c5029e22785010cf2043c189815f1bc5029676e90c31da90256203803e803f007c01f408186aa00fa03ec3e7007d0176263850b09890126279803f810202945d38081014a099401f804902f6295a024c081014a2e8c2ab8265007e025403e805d175614fc2ae80a713de137c0248ba5018e2c8c7e983a509d21c8c2198b5502a61c5c076863108061ea40cd8ae8818f0204052896d04c9029e04080a504ca029c4b68b22814f02040528ba30aae0254214807d00ba2eac35582650aba3f4c395818d05f900fe01f807d014a020402e8bab0712099405389ef13d220245d285410102029488b8264814f1a0c03e80a5010209942ae80a714ae0bec17e40a7814a02045d18081014a099481a8117012a01745d5809907d62e9204cc4d1014d025604080a5012a2e8203ec081014a09942ae82f1015e10ac02e8bab0a7e1aac7ec862b0132441c03e857b174215042328ba5174610845d3847f0425026604080a504ca02648938ba081330294040842b207a40d45d384cb0d02045c132855d00ba2eac04c85790a822e945d180a788fe10842ab85ec8133020405282650aba0bc42158fd90852026481e9035174e132c3408117030201745d5853f0d5615cc2958ba308fa422202ec081014a09942ae85451062029c5d0805d085601f41788579206a3f6481e84cb015e026423281170c561a045d1852b174e10842ab847d08c244fc261405d810202940538ba10a7a09940638fdd16aa03dc26584f513de2e9c02e831f007d031e04080a5174a04440638b54822302040528265028a0ecc1dc803f14ae0bec5d340f7810202948718264818f02040528275174d029e0408095014b0294053842b0756412409d83d3063a3de4063800302b21aac81e8833100e40d4340803f01ee048a06cc0f105e5029e05380a5814a0852053c0a70276029411a800302b20c5438c877301b200fc22d84d481b3029411a80a70276000c0ac83150e2a3cec3a2883302460a0c674829c814f12ec0db40a587a60d1c1a18a9b07a60cf401f8347014a029c55c838f1575029e2a084f507d601f451383e11575029683f81b6812b449c1324081835211ec0d491310222029c06c809503520eec0e486d115f62f440528a030016449c5e583ed063a075c1938abf14d6020401f41d783be2cdc2988bcc814b0cc405241c983be06a41ce839f1e9e28f40bdc47b218202aa053c0d9022205ec0d4847b012a1b440f98bd1007e029c193840b14062da41a28e36822306a423d8110814f0cc404a80a5073a029a0bdc6d1157d044683281a881b307940f581df01b21b4459b40a783be06a41cf8f4f147a16ac05381d681b306a42ae809505321b4457d8abf03e600fc0fa864b0392193431a8bcb0c0604445e6800104521b0c3298bd501b229ac17d83e117a22da42a0839102f61ffa114c1a90aba02541dd903d0d9229ac1b48fd30e461c5c3608763013a3d945b4800b1fc507d60d4820503e600fc2ae809503ea40f436486c5179a29ac1af83690c7a3f4c86382690e462f2c04e87aa840b1854318864883eb1a042f985f1064e06a42ae8095004a222c3288bd501b229ac17d862719b22f443928b6921021c3c1c881d91406304443340d981b202aa0f9c55d0fdd07ae0f291310351079623d81a883bf25b40d441c98c4608a204ac095035206e489381a2812b10ac1dc81a90776002c0a2842b01aa0b0405f83bb001603f481a812503ce117c0d490c1012a157c01f83270772243c84086cb0d921fa42f0847b21aa336c3bc85f503322bf462f8ce70da2) (ReplayFast.packedGroup 6 0x424080410d83620ae4157828b0166108407d4109800a03e422980e92172040409e86b107161c8c38b81fd1872027407684cf07ad04061ba844c81f342e400740e9800a03a4079c0030512062403d826b066a1d14899824501220acc17740e980f60eec00740c5902a022c57b402986221ac4189810d0da20abc15c80f9054a0664432808b013a1ddc06e87b308f2062c02b8262800b000c00280c503410016014813f000a003c0dc80e900f5001601482af000609ac09f903d01e6003c275865d206a000c44784fb1aa200146f140e9871201bc36882af0572202414540c5800615840c08a8f206a0b0406a8125017e079c81e80e90b3204c40624029877241242b08029038e05c405340298ac20604001854d0051036606c8f1081fb0d941b1835f04560b3411640f58d66009a01fcf1d1a6e00fc77e40ef8e0e000a073c2bb15d503862d4888281b33be41248d34819b2ab45578207153102360468f1281833c9c1248d3c816b08d41348d3a80a73fe402940a39e3e34d41098f18814334d477c803f1e31026e63a82e319fa17d2046cefd049234da043c2750d9101de7058e0703d63822031ce5b1cbe08d47294057855e01f4133403d83920192017c0a1059d003e007803d00ae000c547802d00c6023403b8a8f00060ecc0aa815108960dd4155833907220b6424e87230e2e0ec40768c51005e021c7dc408d878a05540a883f1033e14c40d6406d82aa0a641f8402f86720ecc036868704120334017406d876601b47aa808782261a1415583b3022a1f8c31881b6805f0e4419c82ab041608340c1802f0b2608dc3de80fd021228ca03bc00f011e01dc0074063801e2a3c001803d0362054202bc03d001e015c04d837505560ce43ee80fd08f2018a02bc03d001e0ecc22583750672021c7aa8fb900ae01b2043c0890c6211e422580030d0a0454043864d0be60f5a044c44b1f821a14044403d801e00f403bc02d00bd018e05481cd024e03ba01ec03d0c72114c22581850d0a022402dc0f501cd00f60078a8f04e20a2c2ac81a7016602dc02d81ef00c6006639386e30032099c210803c80c7003c04783390766078408b8f550ed2018c03b405b8166112c0d3800f06722a3c138805b03c2045c3b483bd00ef05e4184817c80b7003c09f8a8f034e08cc138800301660e941458559067209ac29f83890d560ecc391872b0e2e1d3c40e86db00b6064c070806500ae099c304851509f2095c23f803480b7003c120800306720ecc0a0805707ad00f6127845c801f003c016c0030896061431c868507ae10dc0ff90bf047a10fc23586470c9617140c3400f80de00b401e800f000608ec12283bf206a045c14484df156a0c6a007c03d001e000c135400f807a00b400780030489003e01e80c1001e000c0c480d9051100f601e802d102a1b44136827104a6066c108403d8a7e1ac401680a3034201dc0dc903504a6045c14580f1011a064c04e81a10516137c1609035025e117c12980f1081202cc1ab844b1fb240f402d8685198a043c1fb80b501ba0d7401e8267049e372205ac4790c7e099c27f8434811b137c38a87d1207a1a0402e40778d62068401686d104a60c5438c870f051601dc088402d800602d4016808d03421b440dc83570006087c1678299073a0fb423482c7055a11e4142408d805a000c05a881502aa054436881a4805b02d4001826d005a2054046826708f209c41bc81a905161c9404e811b09be1c3c1bf408d868206a2016c0b500063ccc13581ef034e08cc016825506ae112c81e840901661a140808267010e0232080cfd904da0a2c26f8609020204ce12784ff1e19040631f84ff1e3100b6136828b09be14fc15784fb01e60a1c32e87cb0f9e1f242c6844b207a1d4c38f882104ce1a140c986b5010e11e404e824d005a05fa05ac003016a09b413586ab0a7e0594138828d02020a2c41d82af04ce0a1c3e281330165059600180b504d6069c136839105560ecc0ca81af074a112c0d4828b013a0ca47ba8473055e2adc14140b580061b441df823b016a0624001828902ca089205ac00306f60e44146810105120ab405a847f05be0cdc1eb416587ae03b4223414f8452017202bc08b08f209448858d010126053c02b411f8a7602cc210828081eb201c40a827104ce000c01381ef0c1205041c486ab0a7a061489a80b30d02147c28b854f051610840068465133a0a044c486590f5a1ed423f8f8f0fa21c7c157845d0326065c076888900b900361db81850c72099c001802703de182400086490c9615f42d385b901ea0094006839703ca3fca006c807001a21ca073c003004e099c059842101ce07bc127815e81cf000c013828b030a18e47ec83b71eee114c08f830104a6039c185865f02ca393a0afc53d08064144140410f8cf2057c08783131ba106860d0816107c506860d1890f0475058617882d3075a0584824825c82c342e4175823305de08fc173823b070e1aac0d0824303460adc152865f064644bc17a81810ac240f47ec87e9202618d41c78689196a0ac4329876f0a8e14ac0b082c885e30ea4177823f05ce06841218807030a18e417a81370656412411d81a304ba039c32f83f51c4a116423c8e1c85df0f4c19d81ec85cf3e540d142d98da206b2005c00b04cd008e31c81850fd21664011405b8c62016a091c33b03fe))) (q (q (ReplayFast.packedGroup 6 0xb0481e8aa7017e01ac0f380951e921c34018403987de012c0168df10ac20ee403780f7056a011c0028001100e060403c80d51c6e00f41c8815d03c600e40a28f630472087421384a280df011c01681dd09fe0dc41604047810200b4023834509fd011e02588070fe200b46f88227011601bc0234081805a01866f8805b80960f5403d402d805a0004025805b00c2001481a83d320fe3f6481e863509fe3edc4478fbf0fd201b60958cd280b7012c18880170696011e2048e48805b012c03d802d008e0f5402583ab069a3dca023c02d100e42e402f402d806a005c01681e8806b000402583ab000a3f6481e8635206a0f4c058808300630b0405f9035025205ac0b38faf15260372016c04b00f614fc1c486ab100e074c0e081db03da08cc38e4023a1ba326432640138bea21cc009400b808e0372000c47b0006008c00080d308f600c40118003001e00b429f800b0912000403683f101d61aac23c846504660e84368805b0166099c1a0811f0c1210843d687b502be26743c5871f0eae196415182a70326095c03280ed006a073c19682e51fb20f7c3f8864101f9016e36880b304ce0d041e88252805b1b4415c4023806211ec23c806d08ca008c858907f03a606ac0dd8421013e1bdc0f4402388f60eb40008003004641240484023804611e40d1847b00da119401681af00b607c40fc8223084202dc08c80ba80b711ec23c81a3005a06bc1d28023006214fc1c486ab08ca08cc854805b02be1a7c210819c80b7097c38e82be805b0eb48248479006211ec036802d04be09cc13086091fb20f7c20484ff0c8218fc051402d88f611e40d180f1006201b4016803f80b609fa016c47b09fe01b423c8003007e008c81e8fd907be40d43f486410102223c1fe402388f2068c23d80310a7e0004001806d08ca012c19a809100460424078802d00b707ec32f858c805b06bc016403188f6000c23c82c700f6012c0008189059e00c41359133066a068c122853d09d20a22018c06d08f6000c10f807b00020b3c0258189035a11e429882c6805b15a438a8f3b08f63f4c27482a8804711ec23c8003058e14fc4198335226609fc12f828f09d2068a000c47b0c72000401181230059008e0008639076e11ec005880700da11e40188363047a417c01185f108d61b1c1628651014e0edc31c86cb0a2e0d8c82f800b005212e47d98d1906ea016a011c47908f601b400180228063000431c83b700da11ec0018479052200c41e9887f043615f432340318c720edc00090d721d200c423d800b052201ec403806d000602e4321821b042e1b1c43f86550ca20dcc0808bff072d02e600083b70c720a44100847b00da000c23c80fb0c8d00061db8639000202e414885e3019d02e623d836320be00b431c83b70172306c31c80010c8d02e60008639076e191c83086c680530edc31c8247017a03fc082807f0051000631c83b708f6002c036800308f2169c2be86cb0d8e147c28b80cf087e17042e184b9000202e43f440cf876e18e423d80ce800311ec001847900da169c31c83b700020d8c067c80d0e8a00b2000c4790df60edc31c86cb0a2e147c036847b000600fc3638643100e417c0008293019e20540f940018c0600042d38639076e0434183880c821b002c11e84ff0949042602581a304be11b40ce81cb04e610841d282d081a705540d3405d82421a0c67782151f920172036c47b00da000c85c83d680db42e4069864108f611e403681a30c72003c05083df0fe21cd2036c0d308f6002c31c806d00bd040640a832b026e0a52074c3c10bed034e23d90b908f2003c7ec80d3220a114c05780e906ea094c13882b907ea0a2a069cfd9020211ec00180d3005d04067ec826f08f642e423c80d300be03a600780a681a711ec85c800f08f2002c03680a78346028640a8099826e0cac27f803b1be501b60458345020e1834321857480af42ec027404b9066003a01fc709213220640a540298c720edc123872d01a5002e014800b014e42a4025400b801600a41a183390201002e02184f708f200a4074900f0db2015c00580a107a9002e02b8029008613dc00280e9201e003c09e847901320434084800b0db21ac43208819007e075c1db806c821b03a4014900f00ae022c1ea40578052010c23c86d9201e13dc074806f089e3b5c3688056821300a4807800f008613dc321802908f21b6407486b10016169c3848265201e001409e81b1013103ee2be86890d8d02860458159010100fe35888190d8e1fa46a885db0bea022c05086b3007d0266157828b01660ae4133868302420262021c0290086029e19a800e808700a408490b109ee010c05380e9000a04f4355853f0da20abc14580b3057213440fb80fb08ae3baa021c109014e0ad427b80428213029c002832b026e13ec2278e0f146201ba053c0a7215200a2025c0050095040601480e9000a0f541a2804b89f6113c02540a781d200a4358800f014e0d141eb40a7869e113c27d8029000a0cdc025c32b026e04046f9402981d21ac4025802920fe029a014c04b01d21ac40078029014d012e07486b1014e0dd402583d300c9012e18e8005021244cc02581bc8213003c1a44101800a2052005d0b90016001440a800b09f6001407c8137065603a46f986d10799002e07c824101d21aac00290b90a7e0864005813d021a) (ReplayFast.packedGroup 6 0x4017876b02ee036c0b78347068600f40c6802d00b2023400d85b910e6005a00dc00101b6063402580dd012609ec211400580020f9400e8005003a000432680290032007402383e5000200dc01a804300760d0c00d404380d608842d785f50bb200fa01dc03502ea007400c8047005200dc12483e500d2039c0bd801b068a0f3c6c640358052007400c804700920f9401b800d0492345469383d307822ebc12d80351a3a01a47f58e16806b00a400e8019008e0f9401b800d07a6092468a8d2707822ec400080dd01b6024c6058045007605e468880430aee0bb401a8d208087007400c8047005200dc00080db01ba024c1f2800d07a6092468a8d2707822ec4022803b02f203b40358baf08fe132c547801314b2085c2ac83170d0212fc3e987c70d363d74061808d0a5a009c328814c80772ebc05780670252008452c812703ee15da01bc17702da022c1e980371c0a37bc01d8e0c806f05dc0b9813f00a616ec63a80431b56398c01b8e48808705dc04583d3003200040b183fb00863b3a029c08b000218bc2fa404980123984766817701163b8c1e9803b87822aa2014c019003a011c217843100fa00247308d6902da032c70c81571b2e065c0c7401d805e006400e824f00fa00a40458ac480530f9400080db005200b40c6402987ca00341248d15078e000400f801d049e006431e80290239007612483e50032000401d80db003a00b42dc800d1a2a0f1c31e803320fe2ebc0b1803f176a1de432e808c807700040bb808b007601241e982351d96397c021c0e9155100ee04580338b7218f4439803e803b00040c6401b8002017c004842f06ea092400080dd013a00b40218057003a00ec1e9801b02ea343200ecbb1175e081c5ab401b8cf2167c04640178d1601b200aced50492349a006cec10492348a004c00d0012000406c80650015003600080091a6a3c440fa8f1e8013000440c8009016a0302004c00d002a005c40c805d2176056c8158eb3212a388400e874b0de2002425481d11bc9005e00688191e11005600688191a7900360068d2d00ba002425380171a7d00360fa8073002a01742378033001a00242548ddf0286425470d401583ea084c00a8f2520563ac484a90bb08de226470f815b0886366c00e80531ad900560fa8033002a003400484a71e52005e85d868c80131c242028587001100560d1801907950036006801b087a005c29584050e120054243407383ea000478040719bba08d46e9406f9e2a01b669c82491dfd0106000804080d712bc2df801e80d3348c69a824b1a39005e00b801b094101960038019008101867898efd046a3c8202fc049003d0176000800680073e34001405b82a6000a02bc1490005013e8798002809725b400140478802000a021c20f000501060558002807f0a6c001403d9fbe000a01dc445000500e68228002805f449c00140299f9e000a00dc5710005006627a8002802f1504001400f8aba000a006c5730005001e2bd8002800b0384001c019001e01ec01c8005005200f401f832b026e058400188190076012a001c001001a00a401c800f00f618e400c803d007e058400281370656193400384ff000600bc00d80d7028e005a00dc9cb212200ec16a807704ee380a003c005001e04dc1958019001a18e4003801b0216026401d84ff08da03c46cf403f800a04ea01ec019001a18e483f805e805300640068639001e00e4002806507a60c740de4019a15200e41458005007209c40068639034e02cc05b800f00ba0ae2006c001001e192c02180570072013c0068517226a1b2c362805f06ce0d7c2ed86890ca2041c02082e0801b00e4027828b001e015c15c800504e2003400c8453220a094c05783f480330a2c00c81a6801b0034000800f0c92192c2dc804300ae013c0018629007a02a40148185090a176c34486510bea12e4224910a807b0004021800f0072017c023803c801b00e4007804f05720a2c34180010c92015c00282050c261664006802b0d8e017c1b3835f018a019406d80dd068a00fa02bc04f007209b400780050141013e02b80010c96013c2ed86490b7241fc2fa4057800a003c09b832b00ae0a74025c4ff1c2900f6083803d00c9011e02f803900830d140324019800a09c405980b70ab60064677403f812631fa007c00f000a44cc01f83d30676114201fc039000a03cc29f838922660bbc00183350e8a024407c803f074a010413c866f02361c8c3928261033a1c5c40e86e10806097c044862b029e04d4616403f80720014079853f071244cc1778003066a1d1404880f903f60a5c139832f09be0c5432f80f1018e1c5438c871f036a00fc03987590ee6209c04482cb199218ac0e181cf0496180c19d822f04fa1f0c038404184b2106c154403d811600140bc8f2304a100e61dd86d1001e01ea01ac0690b3500c6000864d01b60374186818c805b1774381401784563e4c04a40058062000402588070fe20b0405f80050116442c206804519b6089c1a38016800b00b481a804b01aa04e40728409006a000c0d08005000240f47ec85990fd2034409581b901660a2c13384df026500d681a80d5009600140188003097640f43f483d31f6e223c27f901300d900c6030803500b5002e81d8041001500b62048003005a068401c803b1cb900b601c83b90ac2001401680010096)) (q (ReplayFast.packedGroup 5 0x4600c8001001605dc1e98085011605cc001867900463a2c1fd83751bc2006c776400d80121a3c030400b805e000400c876b006200b4005808d0322004a005c6590016077c008400b803200043b58031005a002c001869b0d160294037816f02ea16bc0068dd91d1601541618d171a560f1c2498b5b226641fc1c24011800200643b58031005a004419c83450d160e140374013803219e41e783450023007c05280110d360f3c0464011803e029434d86950be602343bc806e801b384c68882491c2100260048edc801700040068ec680133b5411a8ee0800b0b8417183910881000e0008019000a000c0088013001600b41e9801502e6022c1c2801d0fce005c2ec8008803b00040058edb003a3b141e0802a803b0f4c00b85db1dfd005e2fa90230b7e005c63a801c802b000c1e98001002600b400c800b0022001406e80db1ca6003400a809307821a5403685db0fd21a243288873001e00bc0b19135011a0754271822717ee07640564013803200040108031011605b40088003000a00041e9804700c63b5400980af02ae288c0cb8e108027000c1e980310116004400280190002018c76a8477005e037c5118aab049e2ec42128b808023000c00c80110026022c11784af004d004e00980290a2e016a014c0010071009e000805e8027004401885870022000c0028001003205cc18c8013004300bc3b54013800201c403184771daa1a9400080130b821932009c3d300023fdc74382e30035004600183d3000a0064000800b002205cc0b6808b002616ec63a85bf002e0dd400ec4e31bae3a2476c801b857a2a6200bc47111210046000802d0032002c00183d3151e001406e80db1ca6003400a80930782005c0bc80ed00360044064820309160c5c118836b020600740bd82db009d00762f88001005a002c00680150782037404e80db07a60ba409f8027120e1aac04684e3056e023c68085fb066625e41c483990c9e1e1c3c484290a7e1cc43b387c1032606fc150829f03661c541198f3b0f16078407181c48037004c2dc85bb011a03bc16b4017800200640058005005a394c0068003002a0f0406e80db012602741e98169025a049c0108045002e033440b83930135005e00080dd025a036c049812700420114547822703fe3062001c01700320004017876b02ee00c40168003068a00040b1867907f60232004c681007d000e0bb8019000200bc3b58031005a00340028e53002e006c1e380330002002400183cf01ea023200dc01700320004017876b02de05dc002802d00b2394c006808d0036002407783c701e9006e1a485b910e617d41e385df09c6025c02740178032) (ReplayFast.packedGroup 2 0x410002001c00081630022002c8488019000200bc3b58085011601fc0b9816d02ee000c01c85190a3a34140098005079e00540044005801e0d4c006800506c20d9c043400d8c9a192c026800d00a2171431a80251e2a195417040158b921de434a8f1480270004171809b0c9a3a6c03a83c905b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28475 : (runProg 6 (evenMask 217) (s28475,get4 s28475 0) p28475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h35 h60 h64 h72 h78 h80 h88 h100 h103 h107 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R Z5016 u100 100),Z969,Z969⟩,⟨Z1763,(R Z5970 u80 80),Z1763,Z1763⟩,⟨(R Z2731 u125 125),Z7318,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z173 72),Z4235,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1165,(R Z5298 u107 107),Z1165,Z1165⟩,⟨(R u45 Z2095 45),(R (R Z6302 u80 80) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2999,Z7519,Z2999,Z2999⟩⟩,⟨⟨Z495,Z4463,Z495,Z495⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨(R (R Z2294 u100 100) u124 124),Z6674,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3413,Z7743,Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4666,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5654,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2491 49),Z7084,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5194 u20 20),Z1030,Z1030⟩,⟨(R u45 Z1873 45),Z6046,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2775 120),Z7383,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4295 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5350 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,⟨(R u60 Z3068 60),Z7558,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z531,(R Z4524 u103 103),Z531,Z531⟩,⟨Z1416,Z5530,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z6809 u35 35),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R Z7784 u35 35),Z3460,Z3460⟩⟩,⟨⟨(R Z748 u13 13),(R Z4929 u103 103),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u29 Z1564 29),(R Z5708 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z7188 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4082 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5233,Z1095,Z1095⟩,⟨Z1962,(R Z6122 u88 88),Z1962,Z1962⟩,⟨(R u120 Z2872 120),(R (R Z7429 u80 80) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4340 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1323,(R Z5385 u20 20),Z1323,Z1323⟩,⟨(R Z2211 u35 35),(R Z6470 u88 88),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3209 u125 125),(R (R Z7643 u35 35) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z566,(R (R Z4559 u100 100) u103 103),Z566,Z566⟩,⟨Z1450,(R Z5564 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z6876,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1623,Z5733,Z1623,Z1623⟩,⟨(R u113 Z2553 113),(R Z7227 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4196,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨Z2001,Z6202,Z2001,Z2001⟩,⟨(R u60 Z2961 60),(R (R Z7456 u35 35) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨Z2253,(R Z6570 u35 35),Z2253,Z2253⟩,⟨Z3333,(R Z7699 u35 35),Z3333,Z3333⟩⟩,⟨⟨Z590,Z4603,Z590,Z590⟩,⟨(R u93 Z1485 93),Z5606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6986,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3542⟩,⟨⟨Z925,(R Z4985 u107 107),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5805 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z7269,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z5024,Z982,Z982⟩,⟨(R (R Z1815 u100 100) u107 107),Z5990,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2754,(R Z7336 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z181,Z4248,Z181,Z181⟩,⟨Z1172,(R Z5318 u20 20),Z1172,Z1172⟩,⟨Z2136,(R (R Z6315 u35 35) u80 80),Z2136,Z2136⟩,⟨(R (R Z3049 u107 107) u124 124),Z7528,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z505,Z4487,Z505,Z505⟩,⟨Z1402,(R Z5494 u107 107),Z1402,Z1402⟩,⟨(R u45 Z2300 45),Z6694,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3427,Z7754,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z684 14),(R Z4676 u107 107),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5658,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2507 113),Z7089,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),(R Z5203 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,Z6062,Z1924,Z1924⟩,⟨Z2785,(R (R Z7402 u35 35) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z286 72),Z4316,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1278,(R Z5364 u20 20),Z1278,Z1278⟩,⟨Z2177,(R Z6414 u35 35),Z2177,Z2177⟩,⟨(R u60 Z3076 60),(R Z7579 u35 35),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z543,(R Z4530 u107 107),Z543,Z543⟩,⟨(R u60 Z1423 60),Z5535,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),(R Z6839 u35 35),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7809,Z3465,Z3465⟩⟩,⟨⟨(R Z773 u80 80),Z4935,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5712 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R Z7192 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4091 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5242,Z1107,Z1107⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7435 u35 35) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z4362,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,(R (R Z5392 u20 20) u103 103),Z1330,Z1330⟩,⟨(R Z2215 u35 35),Z6494,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7653 u35 35) u88 88),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z571,(R (R Z4567 u100 100) u107 107),Z571,Z571⟩,⟨(R Z1461 u124 124),(R Z5575 u107 107),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2361 109),Z6912,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,Z5745,Z1627,Z1627⟩,⟨(R u113 Z2557 113),Z7240,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R Z5272 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,Z6222,Z2032,Z2032⟩,⟨Z2979,(R Z7471 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R Z4430 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R Z5454 u100 100),Z1360,Z1360⟩,⟨Z2257,(R Z6582 u35 35),Z2257,Z2257⟩,⟨Z3341,(R Z7703 u35 35),Z3341,Z3341⟩⟩,⟨⟨Z595,Z4616,Z595,Z595⟩,⟨(R u93 Z1490 93),(R Z5615 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2453,(R Z7004 u35 35),Z2453,Z2453⟩,Z3548⟩,⟨⟨Z930,(R Z4992 u100 100),Z930,Z930⟩,⟨Z1727,(R (R Z5823 u103 103) u107 107),Z1727,Z1727⟩,⟨(R u113 Z2616 113),Z7284,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R Z5031 u103 103),Z988,Z988⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R u120 Z2762 120),(R Z7353 u35 35),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z218 u13 13),(R Z4266 u20 20),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R Z1196 u88 88),(R Z5331 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2152,(R Z6330 u80 80),Z2152,Z2152⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7534 u35 35),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z509,Z4506,Z509,Z509⟩,⟨Z1407,(R Z5511 u100 100),Z1407,Z1407⟩,⟨(R u45 Z2307 45),(R Z6770 u35 35),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3437,(R Z7771 u35 35),Z3437,Z3437⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4703,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u93 Z1531 93),(R Z5670 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z7137 u35 35),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R Z5212 u100 100),Z1042,Z1042⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7409 u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z314,Z4327,Z314,Z314⟩,⟨(R u93 Z1292 93),(R Z5368 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,Z6434,Z2183,Z2183⟩,⟨Z3158,Z7613,Z3158,Z3158⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨(R u60 Z1432 60),(R Z5542 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2332 45),(R Z6849 u35 35),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3471,Z7844,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z780 14),(R Z4947 u20 20),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u93 Z1591 93),(R Z5719 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z7197 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4100 u107 107),Z88,Z88⟩,⟨Z1116,Z5249,Z1116,Z1116⟩,⟨Z1974,Z6170,Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R Z7442 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4378,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1344,Z5422,Z1344,Z1344⟩,⟨(R u60 Z2245 60),Z6518,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7668 u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z577,(R Z4584 u100 100),Z577,Z577⟩,⟨(R Z1465 u124 124),Z5589,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2383 45),(R Z6950 u35 35),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3530⟩,⟨⟨(R Z904 u20 20),Z4974,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5772 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2577 49),Z7245,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1149,Z5280,Z1149,Z1149⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6246 u88 88),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2991,(R Z7484 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u14 Z471 14),Z4442,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1380,(R Z5458 u107 107),Z1380,Z1380⟩,⟨(R u60 Z2261 60),(R Z6594 u35 35),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3357,Z7725,Z3357,Z3357⟩⟩,⟨⟨Z605,(R Z4642 u103 103),Z605,Z605⟩,⟨(R u93 Z1496 93),(R Z5627 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2466,Z7028,Z2466,Z2466⟩,Z3564⟩,⟨⟨Z934,Z5003,Z934,Z934⟩,⟨Z1755,(R Z5841 u107 107),Z1755,Z1755⟩,⟨(R u120 Z2661 120),(R Z7299 u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨(R u120 Z2771 120),(R Z7365 u35 35),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4280 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R Z5341 u20 20),Z1203,Z1203⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7544,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z518,Z4518,Z518,Z518⟩,⟨Z1411,Z5521,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6790 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R Z7777 u35 35),Z3454,Z3454⟩⟩,⟨⟨Z741,Z4924,Z741,Z741⟩,⟨Z1553,(R Z5685 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7149,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5220,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7424 u80 80) u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z321 u8 8),Z4334,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1315,(R (R Z5375 u20 20) u100 100),Z1315,Z1315⟩,⟨Z2187,(R Z6454 u88 88),Z2187,Z2187⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7634 u35 35) u88 88),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z562 u107 107),Z4548,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1442,(R Z5553 u107 107),Z1442,Z1442⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6854 u35 35),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3489⟩,⟨⟨(R u14 Z789 14),Z4957,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5726 u103 103) u107 107),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2549 113),(R Z7206 u35 35),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1127,Z5259,Z1127,Z1127⟩,⟨Z1987,Z6190,Z1987,Z1987⟩,⟨Z2946,(R Z7451 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4402,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1351,Z5432,Z1351,Z1351⟩,⟨Z2249,Z6546,Z2249,Z2249⟩,⟨Z3320,Z7694,Z3320,Z3320⟩⟩,⟨⟨Z584,Z4596,Z584,Z584⟩,⟨(R u29 Z1477 29),(R Z5600 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z6968,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩,⟨⟨Z920,(R Z4981 u100 100),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5794 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7257 u35 35),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4227,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1155,(R Z5287 u103 103),Z1155,Z1155⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6270,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R Z2995 u124 124),(R (R Z7503 u35 35) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4450,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1384,(R Z5468 u100 100),Z1384,Z1384⟩,⟨(R (R Z2290 u100 100) u107 107),Z6614,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3382,(R Z7736 u35 35),Z3382,Z3382⟩⟩,⟨⟨(R Z612 u80 80),(R Z4652 u107 107),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5638 u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7054,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3570⟩,⟨⟨(R Z957 u20 20),Z5007,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1759 u100 100),Z5954,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2708 113),(R Z7305 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R Z5019 u100 100),Z970,Z970⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z5974,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2734,Z7325,Z2734,Z2734⟩⟩,⟨⟨Z175,Z4236,Z175,Z175⟩,⟨Z1167,(R Z5301 u107 107),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z6303 u80 80) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3009 60),(R Z7522 u35 35),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z499,Z4470,Z499,Z499⟩,⟨Z1396,(R Z5483 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6678,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,Z7745,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4667,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5655 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z7085,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z5196 u20 20),Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z6050,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2776 120),Z7390,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4296 u20 20),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1254,(R (R Z5353 u20 20) u100 100),Z1254,Z1254⟩,⟨Z2165,Z6390,Z2165,Z2165⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7559,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z533,Z4526,Z533,Z533⟩,⟨(R u60 Z1417 60),(R Z5532 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R (R Z6820 u35 35) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z7789 u35 35),Z3462,Z3462⟩⟩,⟨⟨(R Z750 u13 13),Z4930,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1565 29),(R (R Z5709 u100 100) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z7189 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4084 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,Z5236,Z1096,Z1096⟩,⟨Z1963,(R Z6123 u88 88),Z1963,Z1963⟩,⟨(R u120 Z2878 120),(R (R Z7431 u80 80) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4350,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1327,(R Z5388 u20 20),Z1327,Z1327⟩,⟨Z2212,(R Z6474 u88 88),Z2212,Z2212⟩,⟨(R u127 Z3255 127),(R Z7645 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z567,(R (R Z4560 u100 100) u103 103),Z567,Z567⟩,⟨Z1451,Z5567,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6898,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4964,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),Z5736,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),(R Z7232 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4198,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5266,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2003 u35 35),Z6210,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u60 Z2962 60),(R (R Z7458 u35 35) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4426,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,(R Z5444 u100 100),Z1357,Z1357⟩,⟨(R u60 Z2254 60),(R Z6571 u35 35),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3335,(R Z7700 u35 35),Z3335,Z3335⟩⟩,⟨⟨Z591,Z4604,Z591,Z591⟩,⟨(R u93 Z1486 93),(R Z5608 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6989,Z2435,Z2435⟩,Z3545⟩,⟨⟨Z926,Z4986,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z7275,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,Z5027,Z983,Z983⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5994 u35 35),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2756 u56 56),(R Z7337 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4254 u20 20),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1190,(R Z5322 u20 20),Z1190,Z1190⟩,⟨Z2146,(R Z6318 u80 80),Z2146,Z2146⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7531 u35 35),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4494,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1403,(R Z5497 u107 107),Z1403,Z1403⟩,⟨(R u45 Z2302 45),(R Z6749 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,Z7761,Z3432,Z3432⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),(R Z4686 u107 107),(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u93 Z1527 93),Z5661,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z7092,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R Z5206 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1930,(R Z6066 u35 35),Z1930,Z1930⟩,⟨Z2787,(R Z7404 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),Z4318,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1281 93),(R (R Z5365 u20 20) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,Z6418,Z2178,Z2178⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7588 u35 35),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z544,(R Z4531 u107 107),Z544,Z544⟩,⟨Z1425,(R Z5536 u107 107),Z1425,Z1425⟩,⟨(R (R u109 Z2328 109) u125 125),Z6840,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3467,Z7810,Z3467,Z3467⟩⟩,⟨⟨(R Z774 u80 80),(R Z4938 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5715 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R (R Z7193 u35 35) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4092 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7436 u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4370,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1333,(R (R Z5403 u20 20) u107 107),Z1333,Z1333⟩,⟨Z2242,(R Z6498 u35 35),Z2242,Z2242⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7654 u35 35) u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z572,(R Z4571 u100 100),Z572,Z572⟩,⟨(R Z1462 u124 124),Z5579,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),(R Z6939 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4969 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5759 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7241,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,(R Z5275 u100 100),Z1146,Z1146⟩,⟨Z2035,(R Z6234 u80 80),Z2035,Z2035⟩,⟨Z2982,(R Z7472 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z455,(R Z4432 u100 100),Z455,Z455⟩,⟨Z1362,Z5455,Z1362,Z1362⟩,⟨(R u60 Z2258 60),(R Z6586 u35 35),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3351,Z7705,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z4627 u103 103) u107 107),Z599,Z599⟩,⟨(R u93 Z1491 93),Z5618,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2454 64),(R Z7006 u35 35),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3550⟩,⟨⟨Z931,Z4997,Z931,Z931⟩,⟨Z1735,(R (R Z5826 u103 103) u107 107),Z1735,Z1735⟩,⟨(R u113 Z2617 113),Z7285,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,(R Z5034 u103 103),Z1017,Z1017⟩,⟨Z1832,Z6010,Z1832,Z1832⟩,⟨(R u120 Z2763 120),(R Z7362 u35 35),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4270 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,(R Z6334 u80 80),Z2156,Z2156⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7535 u35 35),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4507,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1408,(R Z5513 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2309 45),(R Z6779 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R Z7773 u35 35),Z3439,Z3439⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4704,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1533 93),Z5675,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z7138 u35 35),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z5213,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6086,Z1940,Z1940⟩,⟨(R u120 Z2817 120),(R (R Z7414 u35 35) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z316,Z4328,Z316,Z316⟩,⟨(R u93 Z1293 93),(R Z5371 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,Z6438,Z2184,Z2184⟩,⟨(R u64 Z3169 64),Z7618,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z559,Z4536,Z559,Z559⟩,⟨(R Z1434 u20 20),(R (R Z5543 u100 100) u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6850 u35 35),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3472,Z7846,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z781 14),Z4953,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5720,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2530 49),(R Z7198 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4102,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,Z5253,Z1117,Z1117⟩,⟨Z1975,Z6178,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R Z7444 u35 35) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4379,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1347,(R Z5425 u107 107),Z1347,Z1347⟩,⟨Z2246,(R Z6534 u35 35),Z2246,Z2246⟩,⟨(R u64 Z3280 64),(R Z7680 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z579,(R Z4590 u103 103),Z579,Z579⟩,⟨(R u29 Z1472 29),Z5593,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2384 45),Z6952,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3531⟩,⟨⟨(R Z905 u20 20),Z4977,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5774 u100 100) u107 107),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2579 49),(R Z7248 u35 35),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3718⟩⟩,⟨⟨⟨Z141,(R Z4222 u103 103),Z141,Z141⟩,⟨Z1151,Z5283,Z1151,Z1151⟩,⟨(R (R Z2056 u8 8) u56 56),Z6254,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2992,(R Z7486 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z472 14),Z4443,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨(R u60 Z2262 60),Z6602,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3359,(R Z7733 u35 35),Z3359,Z3359⟩⟩,⟨⟨Z606,(R Z4643 u103 103),Z606,Z606⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5630 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2472,Z7029,Z2472,Z2472⟩,Z3566⟩,⟨⟨Z936,(R Z5004 u103 103),Z936,Z936⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨(R u120 Z2667 120),(R Z7300 u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R Z5042 u107 107),Z1024,Z1024⟩,⟨Z1836,Z6034,Z1836,Z1836⟩,⟨(R u120 Z2772 120),Z7372,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z244,(R Z4286 u20 20),Z244,Z244⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5342 u20 20) u100 100),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2160,Z6362,Z2160,Z2160⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7546,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z519,Z4519,Z519,Z519⟩,⟨Z1412,(R Z5522 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z6791 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7778 u35 35),Z3455,Z3455⟩⟩,⟨⟨(R Z745 u13 13),Z4926,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u29 Z1554 29),Z5688,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z7153,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,(R Z6110 u80 80),Z1949,Z1949⟩,⟨(R u127 Z2831 127),(R (R (R Z7425 u35 35) u80 80) u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z323 u8 8),Z4336,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1316,(R (R (R Z5376 u20 20) u100 100) u107 107),Z1316,Z1316⟩,⟨Z2188,(R (R Z6458 u35 35) u88 88),Z2188,Z2188⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7635 u88 88),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z563 u107 107),(R Z4555 u100 100),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨Z1444,Z5554,Z1444,Z1444⟩,⟨(R u45 Z2337 45),Z6858,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3491⟩,⟨⟨(R u14 Z790 14),(R Z4958 u103 103),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1606,(R Z5727 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7210,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4115,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,(R Z5260 u103 103),Z1128,Z1128⟩,⟨(R Z1998 u35 35),Z6191,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u60 Z2950 60),(R (R Z7453 u35 35) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4403,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u60 Z2250 60),Z6550,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3325,Z7695,Z3325,Z3325⟩⟩,⟨⟨Z585,(R Z4599 u107 107),Z585,Z585⟩,⟨(R u29 Z1481 29),Z5601,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2397 45),(R Z6975 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3538⟩,⟨⟨Z921,Z4982,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5797,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7258 u35 35),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4231 u107 107),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1158,(R Z5290 u103 103),Z1158,Z1158⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6274,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R Z2996 u124 124),(R Z7505 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,Z4451,Z483,Z483⟩,⟨Z1385,(R Z5471 u100 100),Z1385,Z1385⟩,⟨(R (R Z2291 u107 107) u124 124),Z6634,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3385,(R Z7737 u35 35),Z3385,Z3385⟩⟩,⟨⟨(R Z614 u80 80),Z4654,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5641 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7068 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3572⟩,⟨⟨(R Z959 u20 20),Z5010,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u100 100),Z5958,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2713 113),Z7309,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,Z5022,Z979,Z979⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5978,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2744,(R (R Z7334 u35 35) u88 88),Z2744,Z2744⟩⟩,⟨⟨(R u72 Z178 72),Z4246,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1169,Z5305,Z1169,Z1169⟩,⟨(R u109 Z2116 109),(R Z6310 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3038 127),Z7524,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z500,Z4471,Z500,Z500⟩,⟨Z1400,Z5489,Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z6690,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,Z7749,Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4668,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5656,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2505 49),(R Z7086 u35 35),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R Z5197 u20 20),Z1035,Z1035⟩,⟨(R u109 Z1906 109),(R Z6054 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z7392,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z277 72),(R Z4306 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1255 29),(R Z5358 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2174,(R Z6402 u88 88),Z2174,Z2174⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7561,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z539,Z4527,Z539,Z539⟩,⟨Z1419,Z5533,Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R Z6826 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,Z7798,Z3463,Z3463⟩⟩,⟨⟨(R Z771 u80 80),(R Z4931 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5710 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z7190 u80 80) u88 88),Z2522,Z2522⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R Z5239 u103 103),Z1101,Z1101⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7432 u80 80) u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),Z4351,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1328,(R (R Z5390 u20 20) u103 103),Z1328,Z1328⟩,⟨(R Z2213 u35 35),(R Z6478 u88 88),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7650 u88 88),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z568,(R Z4563 u100 100),Z568,Z568⟩,⟨Z1453,Z5570,Z1453,Z1453⟩,⟨(R u109 Z2358 109),(R Z6902 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4966,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1625 64),(R Z5738 u107 107),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2555 113),(R Z7233 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R Z5268 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨Z2965,(R (R Z7459 u35 35) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4427,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨Z2255,(R Z6574 u35 35),Z2255,Z2255⟩,⟨Z3337,(R Z7701 u35 35),Z3337,Z3337⟩⟩,⟨⟨Z593,Z4614,Z593,Z593⟩,⟨(R u93 Z1487 93),(R Z5610 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u64 Z2451 64),(R Z7002 u35 35),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3546⟩,⟨⟨Z927,Z4989,Z927,Z927⟩,⟨Z1712,(R Z5818 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7278,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z5029 u103 103),Z985,Z985⟩,⟨Z1829,Z5998,Z1829,Z1829⟩,⟨(R Z2757 u56 56),(R Z7344 u35 35),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4256 u20 20),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1193,(R Z5325 u20 20),Z1193,Z1193⟩,⟨Z2150,(R Z6323 u80 80),Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R Z7532 u35 35),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4495,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1404,Z5501,Z1404,Z1404⟩,⟨(R u45 Z2304 45),(R Z6755 u35 35),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3433,(R Z7769 u35 35),Z3433,Z3433⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),(R Z4687 u107 107),(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u93 Z1528 93),(R Z5663 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z7093,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),Z5209,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R Z2810 u56 56),(R Z7406 u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4322,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),(R Z5366 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2181,Z6426,Z2181,Z2181⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7598 u35 35),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z546,(R Z4532 u107 107),Z546,Z546⟩,⟨(R u60 Z1426 60),Z5537,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3469,Z7825,Z3469,Z3469⟩⟩,⟨⟨Z776,(R (R Z4942 u20 20) u100 100),Z776,Z776⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5717 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2526 49),(R Z7195 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4098 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,Z5247,Z1111,Z1111⟩,⟨Z1972,Z6150,Z1972,Z1972⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7437 u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4372,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1335,(R Z5410 u20 20),Z1335,Z1335⟩,⟨Z2243,Z6502,Z2243,Z2243⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7655 u35 35) u88 88),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z573,(R Z4572 u100 100),Z573,Z573⟩,⟨(R Z1463 u124 124),Z5587,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2381 u78 78),(R Z6941 u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4972,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5766 u100 100) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2575,Z7242,Z2575,Z2575⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R Z5277 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z6238,Z2041,Z2041⟩,⟨Z2989,(R Z7477 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z459,Z4434,Z459,Z459⟩,⟨Z1368,(R Z5456 u103 103),Z1368,Z1368⟩,⟨(R u60 Z2259 60),(R Z6587 u35 35),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3352,Z7709,Z3352,Z3352⟩⟩,⟨⟨Z600,(R (R Z4628 u103 103) u107 107),Z600,Z600⟩,⟨(R u93 Z1493 93),Z5620,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 Z2455 64),Z7017,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3553⟩,⟨⟨Z932,Z5000,Z932,Z932⟩,⟨Z1736,(R Z5830 u103 103),Z1736,Z1736⟩,⟨Z2628,(R Z7296 u80 80),Z2628,Z2628⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z5036 u107 107),Z1018,Z1018⟩,⟨Z1833,Z6014,Z1833,Z1833⟩,⟨(R u120 Z2764 120),(R Z7363 u35 35),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4272 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R Z5335 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7536 u35 35),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4515 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1409,Z5516,Z1409,Z1409⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6784 u35 35) u80 80),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3451,(R Z7774 u35 35),Z3451,Z3451⟩⟩,⟨⟨Z724,(R Z4921 u20 20),Z724,Z724⟩,⟨(R u93 Z1535 93),Z5678,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R Z7139 u35 35),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z5215,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6090,Z1943,Z1943⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7421 u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z319,(R Z4330 u100 100),Z319,Z319⟩,⟨Z1304,(R (R Z5373 u20 20) u100 100),Z1304,Z1304⟩,⟨Z2185,Z6442,Z2185,Z2185⟩,⟨Z3183,Z7625,Z3183,Z3183⟩⟩,⟨⟨(R Z560 u107 107),Z4546,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1440,(R Z5546 u100 100),Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R Z6851 u35 35),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3473⟩,⟨⟨Z783,Z4955,Z783,Z783⟩,⟨(R u93 Z1593 93),Z5723,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z7199 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z1976,Z6182,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R Z7445 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4380,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2247,Z6538,Z2247,Z2247⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7688 u35 35),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z580,(R Z4591 u103 103),Z580,Z580⟩,⟨(R u29 Z1473 29),(R Z5598 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6954,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3533⟩,⟨⟨(R Z906 u20 20),Z4979,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5777 u100 100) u107 107),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2588 49),Z7250,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4223 u103 103),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1153,(R Z5285 u103 103),Z1153,Z1153⟩,⟨(R u120 Z2070 120),(R Z6258 u35 35),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2993 u124 124),(R Z7492 u35 35),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z475,(R Z4446 u107 107),Z475,Z475⟩,⟨Z1382,Z5462,Z1382,Z1382⟩,⟨Z2281,Z6606,Z2281,Z2281⟩,⟨Z3361,(R Z7734 u35 35),Z3361,Z3361⟩⟩,⟨⟨Z607,(R Z4644 u103 103),Z607,Z607⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨(R Z2483 u80 80),(R Z7038 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3568⟩,⟨⟨Z953,Z5005,Z953,Z953⟩,⟨Z1757,(R Z5855 u107 107),Z1757,Z1757⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7302 u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5045 u107 107),Z1025,Z1025⟩,⟨Z1837,Z6038,Z1837,Z1837⟩,⟨(R u120 Z2773 120),Z7374,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z247,(R (R Z4290 u20 20) u107 107),Z247,Z247⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5345 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2161,(R Z6366 u35 35),Z2161,Z2161⟩,⟨(R u60 Z3066 60),Z7547,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z522,Z4520,Z522,Z522⟩,⟨Z1413,(R Z5524 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R Z6797 u35 35),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R Z7779 u35 35),Z3456,Z3456⟩⟩,⟨⟨(R Z746 u13 13),(R Z4927 u100 100),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u29 Z1555 29),(R Z5693 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z7165,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R Z5225 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨(R u120 Z2867 120),(R (R Z7426 u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4338 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1321,(R (R Z5377 u20 20) u100 100),Z1321,Z1321⟩,⟨Z2199,(R Z6462 u88 88),Z2199,Z2199⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7636 u88 88),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z564 u107 107),(R Z4556 u100 100),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1445,Z5557,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6869,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3493⟩,⟨⟨(R u14 Z793 14),Z4959,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u64 Z1615 64),(R Z5730 u103 103),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4190 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,Z5261,Z1138,Z1138⟩,⟨(R Z1999 u35 35),Z6194,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u60 Z2958 60),(R (R Z7454 u35 35) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4404,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨Z2251,Z6554,Z2251,Z2251⟩,⟨Z3327,(R Z7697 u35 35),Z3327,Z3327⟩⟩,⟨⟨Z588,(R Z4600 u107 107),Z588,Z588⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5602 u107 107),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6979 u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3539⟩,⟨⟨Z923,(R Z4983 u103 103),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5800,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7259 u35 35),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4233,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1160,Z5293,Z1160,Z1160⟩,⟨Z2083,(R Z6294 u80 80),Z2083,Z2083⟩,⟨Z2997,(R Z7509 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨Z1389,Z5474,Z1389,Z1389⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6654,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3388,(R Z7738 u35 35),Z3388,Z3388⟩⟩,⟨⟨(R Z616 u80 80),Z4655,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1504 29),Z5645,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7080 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3574⟩,⟨⟨(R Z960 u20 20),(R Z5012 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1761 u100 100),Z5962,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2719 113),(R Z7311 u35 35),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5023 u107 107),Z980,Z980⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5982 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2753,(R Z7335 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z179 72),Z4247,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1170,(R Z5313 u20 20),Z1170,Z1170⟩,⟨(R Z2133 u107 107),(R (R Z6314 u35 35) u80 80),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u127 Z3043 127),Z7525,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z501,Z4472,Z501,Z501⟩,⟨Z1401,Z5492,Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z6691,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3424,Z7751,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z682 14),(R Z4675 u107 107),(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u29 Z1509 29),(R Z5657 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z7088,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R Z1036 u88 88),(R (R Z5198 u20 20) u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1920 u103 103),Z6058,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R (R Z7399 u80 80) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z285 72),Z4314,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1266 29),(R (R Z5363 u20 20) u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2176,Z6410,Z2176,Z2176⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7575 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z541,Z4528,Z541,Z541⟩,⟨(R u60 Z1420 60),(R Z5534 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),(R Z6830 u35 35),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z7803,Z3464,Z3464⟩⟩,⟨⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5711 u100 100) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z7191 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨Z1968,(R Z6134 u35 35),Z1968,Z1968⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7434 u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),Z4352,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1329,(R (R (R Z5391 u20 20) u103 103) u107 107),Z1329,Z1329⟩,⟨(R Z2214 u35 35),(R Z6482 u88 88),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7652 u35 35) u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z570,(R Z4564 u100 100),Z570,Z570⟩,⟨Z1456,(R Z5572 u107 107),Z1456,Z1456⟩,⟨(R u109 Z2360 109),Z6907,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4967,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),(R Z5741 u107 107),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2556 113),(R Z7235 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R Z5270 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2031,Z6218,Z2031,Z2031⟩,⟨Z2978,(R Z7466 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4428,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5449,Z1359,Z1359⟩,⟨(R u60 Z2256 60),(R Z6578 u35 35),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,(R Z7702 u35 35),Z3339,Z3339⟩⟩,⟨⟨Z594,Z4615,Z594,Z594⟩,⟨(R u93 Z1489 93),(R Z5612 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u64 Z2452 64),(R Z7003 u35 35),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3547⟩,⟨⟨Z928,Z4991,Z928,Z928⟩,⟨Z1723,(R Z5821 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z7280,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R (R Z5030 u103 103) u107 107),Z986,Z986⟩,⟨Z1830,Z6002,Z1830,Z1830⟩,⟨(R Z2760 u56 56),Z7346,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4262 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R Z5330 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,(R Z6326 u80 80),Z2151,Z2151⟩,⟨(R u60 Z3056 60),(R Z7533 u35 35),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4496,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1406,Z5510,Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6761,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R Z7770 u35 35),Z3434,Z3434⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4702,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u93 Z1530 93),(R Z5667 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R Z7119 u35 35),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),Z5211,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1936,Z6078,Z1936,Z1936⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z7408 u80 80),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R Z5367 u20 20) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6430,Z2182,Z2182⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7599 u35 35),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z550,Z4534,Z550,Z550⟩,⟨(R u60 Z1429 60),Z5540,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),(R Z6848 u35 35),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩,⟨⟨(R u14 Z778 14),(R (R Z4946 u20 20) u107 107),(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u93 Z1590 93),Z5718,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z7196 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R Z4099 u107 107),Z87,Z87⟩,⟨Z1114,(R Z5248 u100 100),Z1114,Z1114⟩,⟨Z1973,Z6154,Z1973,Z1973⟩,⟨Z2893,(R Z7441 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z386 72),Z4374,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1342,(R Z5421 u100 100),Z1342,Z1342⟩,⟨Z2244,Z6514,Z2244,Z2244⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7657 u35 35) u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z576,(R Z4583 u100 100),Z576,Z576⟩,⟨(R Z1464 u124 124),(R Z5588 u100 100),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2382,(R Z6944 u80 80),Z2382,Z2382⟩,Z3528⟩,⟨⟨Z883,(R Z4973 u107 107),Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5769 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2576 49),Z7243,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4215 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5278,Z1148,Z1148⟩,⟨(R (R Z2053 u8 8) u56 56),Z6242,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2990,(R Z7481 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z465 14),(R Z4439 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1374,Z5457,Z1374,Z1374⟩,⟨Z2260,(R Z6590 u35 35),Z2260,Z2260⟩,⟨Z3353,Z7724,Z3353,Z3353⟩⟩,⟨⟨Z601,(R Z4631 u103 103),Z601,Z601⟩,⟨(R u93 Z1494 93),Z5623,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2457,Z7024,Z2457,Z2457⟩,Z3563⟩,⟨⟨Z933,(R Z5002 u100 100),Z933,Z933⟩,⟨Z1737,(R Z5838 u107 107),Z1737,Z1737⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7298 u35 35) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z5037,Z1019,Z1019⟩,⟨Z1834,Z6022,Z1834,Z1834⟩,⟨Z2769,(R Z7364 u35 35),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R Z4278 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R Z5338 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2158,(R Z6354 u88 88),Z2158,Z2158⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7540,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z512,(R Z4516 u100 100),Z512,Z512⟩,⟨Z1410,Z5519,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z6785 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R Z7776 u35 35),Z3452,Z3452⟩⟩,⟨⟨Z729,Z4922,Z729,Z729⟩,⟨(R Z1552 u78 78),(R Z5682 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2514 113),(R Z7140 u35 35),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z5217,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z6094,Z1946,Z1946⟩,⟨(R u120 Z2820 120),(R (R Z7423 u80 80) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z320,(R Z4332 u100 100),Z320,Z320⟩,⟨Z1307,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1307,Z1307⟩,⟨Z2186,(R Z6450 u88 88),Z2186,Z2186⟩,⟨Z3202,(R Z7633 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z561 u107 107),Z4547,(R Z561 u107 107),(R Z561 u107 107)⟩,⟨Z1441,(R Z5549 u100 100),Z1441,Z1441⟩,⟨(R u45 Z2335 45),(R Z6853 u35 35),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩,⟨⟨Z784,(R Z4956 u100 100),Z784,Z784⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5725 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2532 49),(R Z7200 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,(R Z5258 u100 100),Z1120,Z1120⟩,⟨Z1981,(R Z6186 u88 88),Z1981,Z1981⟩,⟨(R Z2942 u125 125),(R Z7450 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4382 u100 100),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1349,Z5431,Z1349,Z1349⟩,⟨(R u60 Z2248 60),Z6543,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3319,Z7690,Z3319,Z3319⟩⟩,⟨⟨Z582,(R Z4592 u103 103),Z582,Z582⟩,⟨(R u29 Z1476 29),Z5599,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),Z6956,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3534⟩,⟨⟨(R Z907 u20 20),Z4980,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5781 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z7254,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3721⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4224 u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1154,(R (R Z5286 u103 103) u107 107),Z1154,Z1154⟩,⟨(R u72 Z2071 72),Z6262,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2994 u124 124),Z7498,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4447 u107 107),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1383,(R Z5464 u100 100),Z1383,Z1383⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6610,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3375,(R Z7735 u35 35),Z3375,Z3375⟩⟩,⟨⟨Z611,(R Z4651 u107 107),Z611,Z611⟩,⟨(R u29 Z1501 29),Z5636,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7050,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3569⟩,⟨⟨Z954,(R Z5006 u107 107),Z954,Z954⟩,⟨Z1758,Z5915,Z1758,Z1758⟩,⟨(R u49 Z2682 49),(R Z7304 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,Z5049,Z1029,Z1029⟩,⟨Z1838,(R Z6042 u80 80),Z1838,Z1838⟩,⟨(R u120 Z2774 120),Z7378,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4294 u20 20),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5347 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2162,Z6382,Z2162,Z2162⟩,⟨(R u60 Z3067 60),Z7554,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z528,(R Z4523 u103 103),Z528,Z528⟩,⟨Z1414,Z5527,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6803,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R Z7782 u35 35),Z3458,Z3458⟩⟩,⟨⟨(R Z747 u13 13),Z4928,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u29 Z1556 29),Z5700,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z7181,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨Z1960,Z6118,Z1960,Z1960⟩,⟨(R u120 Z2869 120),(R (R Z7427 u80 80) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4339 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1322,(R (R Z5380 u20 20) u100 100),Z1322,Z1322⟩,⟨(R Z2210 u35 35),(R Z6466 u88 88),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7640 u88 88),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z565,(R (R Z4558 u100 100) u103 103),Z565,Z565⟩,⟨Z1447,(R (R Z5560 u103 103) u107 107),Z1447,Z1447⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6875,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3495⟩,⟨⟨(R Z802 u8 8),(R Z4960 u107 107),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u64 Z1616 64),(R Z5732 u107 107),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2552 113),Z7224,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R Z5262 u107 107),Z1139,Z1139⟩,⟨(R Z2000 u35 35),(R Z6198 u35 35),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u60 Z2959 60),(R (R Z7455 u35 35) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4414,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u60 Z2252 60),Z6562,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3328,(R Z7698 u35 35),Z3328,Z3328⟩⟩,⟨⟨Z589,Z4602,Z589,Z589⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6984,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩,⟨⟨Z924,Z4984,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5802 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z7267,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4234,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1164,Z5296,Z1164,Z1164⟩,⟨(R u45 Z2084 45),(R Z6298 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2998 u124 124),(R Z7513 u35 35),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z489,Z4462,Z489,Z489⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6658,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3390,(R Z7739 u35 35),Z3390,Z3390⟩⟩,⟨⟨(R Z617 u80 80),Z4656,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5653 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R Z7083 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩,⟨⟨Z967,(R Z5014 u100 100),Z967,Z967⟩,⟨(R Z1762 u100 100),Z5966,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2720 113),Z7317,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28475 ok28475)
