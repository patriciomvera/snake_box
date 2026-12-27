import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s42290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 134154378182736) (lf 57349)) (node (lf 100617059360903) (lf 1116991674574110772) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 810742496698466348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1130538759688732742) (lf 1925283) (lf 1925283))) (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 123155906297886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738501) (lf 1130485978969063432) (lf 14832738501) (lf 14832738501)) (node (lf 128108474212521) (lf 7674728314962298044424) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206178758790) (lf 3383707) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 972862741193359374) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 8781623034677966864398) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 878300893987373086) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559213) (lf 92369580638238) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 828753601303609382) (lf 1810525) (lf 1810525)) (node (lf 13872496542763149099064) (lf 8560181053094384680996) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 918844280247222307) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 8265042160611307880494) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876165) (lf 1130531064315183192) (lf 1876165) (lf 1876165))) (node (node (lf 2885787659) (lf 3391835) (lf 2885787659) (lf 2885787659)) (node (lf 16308936883) (lf 17047027838) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423588385046542) (lf 1071941932593037320) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16175161549) (lf 9076842994153359736840) (lf 16175161549) (lf 16175161549))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695604) (lf 14227783764) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 47834326425623) (lf 828747553519894548) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706483601589) (lf 7305793440084505690132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 122606218043535) (lf 98967321337908) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 1080958479844114476) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1107976778201088038) (lf 14832738461) (lf 14832738461)) (node (lf 1121530463204868280) (lf 114360350015526) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 1144030866671910996) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 8265096207105371308084) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 15570526312) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121271134789636) (lf 3342691) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101716973740181) (lf 109962840309806) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 1130504670935449612) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 6051198666989325418510) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283269) (lf 13690830915) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 8264852999531353325596) (lf 516147) (lf 516147)) (node (lf 66526963769429) (lf 16845537300) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975260727) (lf 9076536757075279380502) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 417827) (lf 900814494413422636) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 1008905283852566580) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 1130537659237564472) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 135252279214136) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 3154436111) (lf 116558702215196) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 9150666034429723279432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196226605860044900) (lf 78074452492296) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 136351522422836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 10403020812) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788341934) (lf 90169483231246) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615985488019) (lf 16644333688) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 810733700605444124) (lf 1400987) (lf 1400987)) (node (lf 12765570287955020955674) (lf 1107970730551590934) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1144050661371723958) (lf 8560226081394077073430) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 125906229436549) (lf 918829986596020270) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747322053) (lf 954875282463555660) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 1130537660042870852) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 134154915053656) (lf 155659)) (node (lf 6715398561535624495238) (lf 900827140072210486) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 8855337969871575646252) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130522267685158992) (lf 1876069) (lf 1876069))) (node (node (lf 1188989884648439812) (lf 3342675) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7583834157) (lf 11544100908) (lf 7583834157) (lf 7583834157)) (node (lf 5436432455) (lf 1130494775062216712) (lf 5436432455) (lf 5436432455)) (node (lf 136904835670185) (lf 7674737322161552801800) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171593) (lf 3506559) (lf 1171593) (lf 1171593)) (node (lf 7010591510958326464662) (lf 116561655005256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 134149948997646) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312397) (lf 107212987613214) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 810734800117071902) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 891803996086911014) (lf 6510321693) (lf 6510321693)) (node (lf 136905775456473) (lf 108862657576996) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 1117002669690388552) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 8855355985369596788782) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 1130537661385048152) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3539291) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 1130538755527983112) (lf 5436448841) (lf 5436448841)) (node (lf 16175112365) (lf 135249057988616) (lf 16175112365) (lf 16175112365))) (node (node (lf 29139004465171) (lf 12080930868) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719529) (lf 139652204838996) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151174) (lf 891797948303196180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 8560181044298291658772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15100797085) (lf 112163273637964) (lf 15100797085) (lf 15100797085)) (node (lf 17114341567) (lf 900815594260594734) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 882806692436803640) (lf 8523620447) (lf 8523620447)) (node (lf 25502318684) (lf 7674728341350577111096) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 139651063988310) (lf 3020251149) (lf 3020251149)) (node (lf 114912455598217) (lf 8855337975369133785142) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1108016360619688046) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3260777) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 936833944040112140) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 7305586271203111387150) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087049461892) (lf 14228676692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 900812294920405020) (lf 1564861) (lf 1564861)) (node (lf 136904298930389) (lf 1130504671606538262) (lf 136904298930389) (lf 136904298930389)) (node (lf 113039213249465437307715638) (lf 91269531746326) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1466531) (lf 1008900885470511148) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1080963977402253366) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 16845832248) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 108864805060676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810447) (lf 136349911810076) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 1144037459110920278) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860028488) (lf 81372987424776) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2080497675) (lf 3449251) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1130485979371716622) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 91268994875406) (lf 7584211049) (lf 7584211049))) (node (node (lf 100066162565266) (lf 17047249022) (lf 100066162565266) (lf 100066162565266)) (node (lf 1548349) (lf 864776896133988380) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 66528440393817) (lf 130851950936086) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1117009267095699540) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 16845930564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 9003056051943247773766) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 135255903092846) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1144014371850010678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 7379517380278345973806) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 1130534362313244752) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520455) (lf 3359063) (lf 11342520455) (lf 11342520455)) (node (lf 167133284139054) (lf 12886278208) (lf 167133284139054) (lf 167133284139054)) (node (lf 7449747527) (lf 891797947497889800) (lf 7449747527) (lf 7449747527)) (node (lf 9150634525732254580904) (lf 108860778528776) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026907785) (lf 10469531676) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651826838) (lf 136352864600136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 1130538755930636302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679221) (lf 9002686729286012026900) (lf 7852679221) (lf 7852679221))) (node (node (lf 10551816850382935736334) (lf 1144003926154002462) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 9371864810638310735902) (lf 4362592303) (lf 4362592303)) (node (lf 761933) (lf 972868789379727398) (lf 761933) (lf 761933)) (node (lf 136905641238713) (lf 118758262374436) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 954875284275494988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614661) (lf 819754093999734836) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 14496784472) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3440993) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412501) (lf 11543429164) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 698136016963354636) (lf 7583965257) (lf 7583965257)) (node (lf 131957100675244) (lf 7305649320498383061004) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 17046683734) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 1044920335634071572) (lf 1777753) (lf 1777753)) (node (lf 9150688575524852891828) (lf 114359142055956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1843357) (lf 136350717468792) (lf 1843357) (lf 1843357)) (node (lf 12819226783) (lf 1008901985317683246) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 936849887965347896) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 8560181064089500958776) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 11275567132) (lf 11611234445) (lf 11611234445)) (node (lf 128107668971721) (lf 1116992771199778870) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 1108019659154571380) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 1044920335097200652) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735783) (lf 6789140487533087719438) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650327059) (lf 1597526) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056381) (lf 1116985077034582044) (lf 2056381) (lf 2056381)) (node (lf 136354476007636) (lf 1130512368188047382) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204444672183) (lf 9076626829067826954262) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10773348927598900822020) (lf 864786796906020910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 1008911880922333248) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 1130517868833275972) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 8560262135479863541828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458500) (lf 138004682096667) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835915977) (lf 8559964864919107715080) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 828747553117241358) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 107761669537806) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 783715955829489692) (lf 1269787) (lf 1269787)) (node (lf 532541) (lf 1116978477548617756) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 1130512369127571492) (lf 2056415) (lf 2056415)) (node (lf 66528440164409) (lf 8781397866791225835556) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10847144907794593103878) (lf 819754099167117364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 1080987067146436704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1130522267014070342) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 135253218738246) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 107215269314624) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 9150404811357684154414) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 1130538760359821392) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 3178841) (lf 110512261111941) (lf 110512261111941)) (node (lf 3691405331) (lf 1376342) (lf 3691405331) (lf 3691405331)) (node (lf 7449698319) (lf 972862740790706184) (lf 7449698319) (lf 7449698319)) (node (lf 1958123) (lf 114358336749576) (lf 1958123) (lf 1958123))) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 123158993305676) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254343) (lf 1130485979774369812) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 7305649324896429572116) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572064459407374) (lf 95668787241006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 900814494748966956) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1071947981182058534) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933496) (lf 101166210285606) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 1117004870861127756) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 7527172400960118521908) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 1099005862830047336) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 738675560435449868) (lf 62128917192777) (lf 62128917192777)) (node (lf 131956697825452) (lf 108861046964236) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (node (lf 1116998273120780468) (lf 136355548954736) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348809) (lf 1098963531162615828) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511255) (lf 6789140491931134230550) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1335331) (lf 783720904101576748) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 864790095776448564) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 1130531062167699512) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884026638398) (lf 118759604551736) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 9150485886046581620800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 16509747227) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758734477) (lf 3195253) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1098963530625744908) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 8560027918612425900046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371463) (lf 15033983072) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056383) (lf 774704903586414620) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 1130531059885998102) (lf 778333) (lf 778333)) (node (lf 1144050661371822310) (lf 7969885235038023893014) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 99517145063557) (lf 900815587818102830) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 1008916278968844360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 1130531062973005892) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3416479) (lf 134153572876356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 109961766567966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980237) (lf 1130480481410842632) (lf 13758980237) (lf 13758980237)) (node (lf 132506789388489) (lf 7305658325498614562824) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 112163071557696) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530389) (lf 891797947900542990) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124957392) (lf 108861181181966) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302683) (lf 918841536836894748) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 783718704742776862) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667)) (node (lf 66527500640313) (lf 7969876235535350530084) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 96218610196615) (lf 918841538447507508) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839069255) (lf 1144046258022760560) (lf 5839069255) (lf 5839069255)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 118761215164496) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 135253889826896) (lf 155653)) (node (lf 127005875364007) (lf 1116999922052169780) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 8265006130714777223212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 13288824902) (lf 1990851) (lf 1990851))) (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 4362461229) (lf 131951999451166) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 738675560167014408) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 7969876220142187741192) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722761) (lf 3408255) (lf 9597722761) (lf 9597722761)) (node (lf 135801968418967) (lf 136352327729216) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 1130522263255973902) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 118756785979406) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164980977407000588) (lf 819744752982736926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 1080956280149770270) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1130504672680280102) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 8781541981979301953572) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 918844288233209928) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 8855337970971087274030) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876133) (lf 1071975468972752984) (lf 1876133) (lf 1876133))) (node (node (lf 5033271307) (lf 3440987) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407054862) (lf 1130534357481406472) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16175161517) (lf 127552476479496) (lf 16175161517) (lf 16175161517))) (node (node (lf 14161207443) (lf 11677319203) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 123159530176596) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 1130504671472320532) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205973) (lf 7674728321559367811092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8191210140077751713934) (lf 100066832859171) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 810743601713020974) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1130538757541249062) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 118758396592166) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 136350381572182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 9150593965840568942644) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 16846225512) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246859) (lf 3178857) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025331) (lf 112161863598126) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353741) (lf 882790748511567884) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 6051207674188580175886) (lf 7584210991) (lf 7584210991))) (node (node (lf 810733704834072708) (lf 13691805772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 774711505353801756) (lf 516123) (lf 516123)) (node (lf 66526963769417) (lf 738675561106538518) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975162423) (lf 90170020102166) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1351843) (lf 918828892922937388) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 1116991674909655092) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1107986673805738040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678910) (lf 7674737355146901635140) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 7449468967) (lf 10469687324) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443753096) (lf 9150593983432754987092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 7305577260705321746440) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980775231620) (lf 3277175) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 16845471756) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144045712696983726) (lf 6789149494732342476814) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 16644595832) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 8264952078723155656732) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130538756467507222) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 114359276273686) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412490009117514285188) (lf 918841538044854318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 1008918477992099916) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 1107993270875504708) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 8560262136579375169606) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 135254426697816) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 100066497577014) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 9150485875051465343020) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1044949473161969744) (lf 7852597349) (lf 7852597349))) (node (node (lf 1188989884648439812) (lf 3375445) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167130062766124) (lf 11678318638) (lf 167130062766124) (lf 167130062766124)) (node (lf 7449747531) (lf 1130504670667014152) (lf 7449747531) (lf 7449747531)) (node (lf 9150666052579048063176) (lf 7969885227341442498568) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14026924169) (lf 3539327) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 13422477384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 1130534357884059662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684861589) (lf 1008895937332641822) (lf 12684861589) (lf 12684861589)) (node (lf 864795044384964764) (lf 8264952079822667284510) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241820749) (lf 1130512369261789222) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456441) (lf 114360215797796) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 1117002671837872200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 9371864819434403758126) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1108004265991782488) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 9127026696) (lf 6510223437) (lf 6510223437)) (node (lf 16174915757) (lf 78074720927756) (lf 16174915757) (lf 16174915757))) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 15033172054) (lf 136902151184567) (lf 136902151184567)) (node (lf 103366625961301253300994070) (lf 1130512368053829652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1117027414004498644) (lf 9002902902068126203924) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1581215) (lf 116561320149076) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 918829992770109486) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1130511270958104632) (lf 6510338079) (lf 6510338079)) (node (lf 25502318652) (lf 8560172056890246201400) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 1117024657037197347) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906181) (lf 9150485880549023481910) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702859493557) (lf 131953073193006) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206729) (lf 1130517865075179532) (lf 15101206729) (lf 15101206729)) (node (lf 8523735087) (lf 9076473702282449567758) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957683957892) (lf 704547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 918826693429919772) (lf 1548467) (lf 1548467)) (node (lf 136903762026697) (lf 882790749182656534) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204444672243) (lf 7305739397988488773654) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1116992774421282870) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 891820488761327684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 7969930296323065118788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 9372063005305799114848) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803303) (lf 6124994647185017716744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 25840603750407) (lf 3506553) (lf 25840603750407) (lf 25840603750407)) (node (lf 30239992635415) (lf 116560447045686) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 9076626824669780443150) (lf 7584211025) (lf 7584211025))) (node (node (lf 100065692762246) (lf 878288799225069596) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575925) (lf 8265006121918684200988) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 134150485868566) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30239724199943) (lf 1080971124630487086) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377247941) (lf 131952670539862) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 936857584546742342) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 1144021519950659638) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 819750795464851502) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 1098992668690514000) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3424599) (lf 13490004103) (lf 13490004103)) (node (lf 167133284139052) (lf 13423149128) (lf 167133284139052) (lf 167133284139052)) (node (lf 5436399631) (lf 1130512367248523272) (lf 5436399631) (lf 5436399631)) (node (lf 9150666052579047833768) (lf 7969930263337716285448) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1712269) (lf 13087506460) (lf 1712269) (lf 1712269)) (node (lf 9076653868811560468630) (lf 139651399532616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 10403037198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 9076473705580984451092) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960965571011592206) (lf 1144021518340046878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 1144001175227121694) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 1130522264866586662) (lf 6241755165) (lf 6241755165)) (node (lf 136905641107641) (lf 8781695104366632828964) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 9150404814656219037748) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 16846094424) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3473761) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 698139315498287116) (lf 7584096337) (lf 7584096337)) (node (lf 1080992568731861164) (lf 7674584201973245181964) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10182981059645083369476) (lf 12885426211) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614280873) (lf 131956428636256) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348821) (lf 1130531059751780372) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 118757188632596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15101075613) (lf 136352529449080) (lf 15101075613) (lf 15101075613)) (node (lf 17114325167) (lf 1080959579355742254) (lf 17114325167) (lf 17114325167)) (node (lf 1040479) (lf 1130517868027969592) (lf 1040479) (lf 1040479)) (node (lf 1720444884563640414) (lf 108863999754296) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 94568469331996) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013001) (lf 9150593966940080570422) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 1130538762775740532) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3457393) (lf 13758472325) (lf 13758472325)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 7231862345302922264590) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836371475) (lf 15033172003) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 1144006674798854172) (lf 1564851) (lf 1564851)) (node (lf 136354006204616) (lf 936833944711200790) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905775440055) (lf 101165136543766) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274414894044026257412) (lf 878307492130979886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 918844286421270600) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 972885282054144068) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 118760409858116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 98966650126366) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052440094493458444) (lf 138005084799003) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835915945) (lf 82472499068936) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671480971) (lf 3391869) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 136351656640566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1130504671069667342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194321) (lf 7969885230639977381902) (lf 16175194321) (lf 16175194321))) (node (node (lf 237595) (lf 878297595318222876) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1144000075715493916) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 972867689868099620) (lf 1826971) (lf 1826971)) (node (lf 66528306077785) (lf 91270471270436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10847144912192639614982) (lf 878307492533633076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 1117015864165466208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 8560262142076933308496) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 1080969474624847936) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 9371765740242601426990) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 13959913552) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490266249) (lf 3277145) (lf 13490266249) (lf 13490266249)) (node (lf 92487031301390908245950482) (lf 15033761888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6375923727) (lf 1130522262853320712) (lf 6375923727) (lf 6375923727)) (node (lf 1925323) (lf 8560262102494514708488) (lf 1925323) (lf 1925323))) (node (node (lf 10134659219) (lf 1376419) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 131955086458956) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106488855) (lf 738675560972320788) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434528969722038816768052) (lf 9002758786880050085908) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546511) (lf 107214062026798) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 918828893258481708) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 1130534359494672422) (lf 15101304989) (lf 15101304989)) (node (lf 1121531563521802424) (lf 107763280150566) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 116561319477332) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 900818887292551220) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93091568025198314593337380) (lf 98967723868206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755400) (lf 747682759690207244) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 7969930265536739541004) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 13423108168) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116998273120780456) (lf 139654083887216) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769431) (lf 1130537656821645332) (lf 66526963769431) (lf 66526963769431)) (node (lf 69827109511223) (lf 7305649325995941199894) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 303139) (lf 783720897659125804) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 900818892795478068) (lf 4362575929) (lf 4362575929)) (node (lf 15101321375) (lf 1071957876786708536) (lf 15101321375) (lf 15101321375)) (node (lf 14093884494345342271550) (lf 127555697705016) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 1543577607) (lf 1543577607)) (node (lf 3154468903) (lf 105563585773596) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 954873077937373256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 16510050422) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293049477) (lf 3277173) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 12080300084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 8781388847497343172622) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47832447049751) (lf 16107462768) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 9150359765465805717532) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 1071941933532561430) (lf 761939) (lf 761939)) (node (lf 9372063017957968363702) (lf 8560181045397803286550) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229469349) (lf 900827139535339566) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 1080973873006903368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1071964473856475204) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 7969930297422576746566) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 112160789856286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432133) (lf 1130481580922486792) (lf 14027432133) (lf 14027432133)) (node (lf 132506789388457) (lf 91268592222216) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745353871) (lf 3506557) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130512367651176462) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 7969930266636251168782) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 1080971123422527516) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 819747501761806366) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 1107975678689460260) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 8560172045895129923620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005338443943) (lf 954870335466537012) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 1144050656069271672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1098987171132375110) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 9003056057440805912656) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 127557845188696) (lf 90119)) (node (lf 127005338427527) (lf 1144021519816441908) (lf 127005338427527) (lf 127005338427527)) (node (lf 126457193447558) (lf 7527172396562072010796) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990819) (lf 16845946950) (lf 1990819) (lf 1990819))) (node (node (lf 145136138895364) (lf 3457359) (lf 145136138895364) (lf 145136138895364)) (node (lf 7583686701) (lf 136350046027806) (lf 7583686701) (lf 7583686701)) (node (lf 13758931085) (lf 1130493675550572552) (lf 13758931085) (lf 13758931085)) (node (lf 136905372803241) (lf 8560172030501967134728) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171597) (lf 3441023) (lf 1171597) (lf 1171597)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771093) (lf 1044920335231418382) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 127552879132686) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606868) (lf 878307491057238046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1116985077168799774) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 882796796832153638) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554777) (lf 9002902910864219226148) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 954873085252239432) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 9150485876150976970798) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1130534362850115672) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879004368910) (lf 1098963530357309448) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15772262573) (lf 130851011411976) (lf 15772262573) (lf 15772262573))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 131955623329876) (lf 101717107974313) (lf 101717107974313)) (node (lf 65427317907527) (lf 882790749048438804) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641205941) (lf 8560172037099036901396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302685) (lf 100066833752118) (lf 1302685) (lf 1302685)) (node (lf 12953575599) (lf 819750800967778350) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 130853024677926) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 136352529055830) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 8265006136212335362102) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1099009161364930670) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 3211625) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 891797947766325260) (lf 15101206733) (lf 15101206733)) (node (lf 8523735147) (lf 6124994650483552600078) (lf 8523735147) (lf 8523735147))) (node (node (lf 954848892909928580) (lf 14228414548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 783718704608559132) (lf 417835) (lf 417835)) (node (lf 12691900403601495457864) (lf 747682760361295894) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975031351) (lf 6789149499130388987926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 918841537910636588) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 900819992307105846) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1130538758749208632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 7969885260326791331908) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 7449468943) (lf 123155772080156) (lf 7449468943) (lf 7449468943)) (node (lf 630859) (lf 9372062998708729348180) (lf 630859) (lf 630859)) (node (lf 13282196222757368004680) (lf 7674512142180183867400) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 3342711) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076869) (lf 698139315632504846) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974385) (lf 7674593210272011567118) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 17046683683) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056347) (lf 7084369465202851627036) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 10403102742) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 118757322850326) (lf 2039929) (lf 2039929))) (node (node (lf 8412526037914533249156) (lf 107214061355054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 1117004869049188428) (lf 112713432342661) (lf 112713432342661)) (node (lf 843811) (lf 1130538759554515012) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 8781623065464292442182) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 130857453863016) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1116992774085738550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181))) (node (node (lf 145140366778374) (lf 3424597) (lf 145140366778374) (lf 145140366778374)) (node (lf 167133283991596) (lf 12080971828) (lf 167133283991596) (lf 167133283991596)) (node (lf 5436432399) (lf 882790748243132424) (lf 5436432399) (lf 5436432399)) (node (lf 9150666052579048063144) (lf 8560181037701221892104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1712271) (lf 1335363) (lf 1712271) (lf 1712271)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 1098963530759962638) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 6051207677487115059220) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 1080953531370700830) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 9371765731446508404766) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 936839992360697894) (lf 761941) (lf 761941)) (node (lf 136905775325369) (lf 8560262117887677497380) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 1144024267454660680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 8855392014166615818286) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1130538760896692312) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 112161729380396) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965261) (lf 10402988040) (lf 7583965261) (lf 7583965261)) (node (lf 15369609389) (lf 6789077436038792790028) (lf 15369609389) (lf 15369609389))) (node (node (lf 46732801122323) (lf 12214255651) (lf 46732801122323) (lf 46732801122323)) (node (lf 136901614297257) (lf 16107044950) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038939215151126) (lf 936833944576983060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498612) (lf 108861583835156) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1843359) (lf 123156577935456) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 954858789789138990) (lf 12819292319) (lf 12819292319)) (node (lf 778327) (lf 891813891691561016) (lf 778327) (lf 778327)) (node (lf 208914994659388) (lf 107764488110136) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1144050655733727352) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 9371846809433940754486) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 15973179502) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 136351119769646) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 972862741059141644) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 82472901722126) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087519248516) (lf 1335382) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548459) (lf 1008898685977493532) (lf 1548459) (lf 1548459)) (node (lf 136904298930377) (lf 1130511268676403222) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775538359) (lf 7674674279463350894614) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773132750418740527108) (lf 878300895061114926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 900825489865244736) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 1130512371275055172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3187075) (lf 8560226106682844512324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 11275583518) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 9372063014101892137072) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 7305586267904576503816) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080497671) (lf 3187075) (lf 2080497671) (lf 2080497671)) (node (lf 65424633258007) (lf 12214517814) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 747682759824424974) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161873) (lf 101164599672846) (lf 7584161873) (lf 7584161873))) (node (node (lf 100066162565254) (lf 107213659275292) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362575917) (lf 7527172387765978988572) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 66528440295513) (lf 135249997512726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10846928735012479320070) (lf 1116999921649516590) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 136350717116502) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 1130517868967493702) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 900827140743299136) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 8264961095818015064110) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 1130537660848177232) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342520453) (lf 3490135) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 13691584588) (lf 1466419) (lf 1466419)) (node (lf 7449747471) (lf 936833943771676680) (lf 7449747471) (lf 7449747471)) (node (lf 9150666052578913616040) (lf 8560226073697495678984) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1712265) (lf 10940039198) (lf 1712265) (lf 1712265)) (node (lf 1515577) (lf 116561923440716) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 16845488142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121131061) (lf 82473304375316) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613777399830) (lf 94569275613228) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 9150593953745941037086) (lf 8523358271) (lf 8523358271)) (node (lf 761885) (lf 1044926383417786406) (lf 761885) (lf 761885)) (node (lf 136904835801273) (lf 9076870031144286797860) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 1008918479804039244) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 864790090273521716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 1071984265065775208) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888517) (lf 3490145) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864357) (lf 131952938975276) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 1130484879725854732) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957100478636) (lf 101164465455116) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 99516339626131) (lf 12886237248) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184553) (lf 136354475212896) (lf 136902151184553) (lf 136902151184553)) (node (lf 48934106603593) (lf 1071941933398343700) (lf 48934106603593) (lf 48934106603593)) (node (lf 1117027413064843444) (lf 134150351650836) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1843393) (lf 139649252352126) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 1144009974139043886) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1130522266074546232) (lf 778271) (lf 778271)) (node (lf 1720444884563640382) (lf 8560226100085774745656) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 95667980976156) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035209) (lf 9371954895824997842998) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 16375832692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611119757) (lf 3482023) (lf 11611119757) (lf 11611119757)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1071941932861472780) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 7305649321597894688782) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832446984211) (lf 15033720928) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 7084324429206577840156) (lf 1564843) (lf 1564843)) (node (lf 136354476007624) (lf 1130522263792844822) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310421687) (lf 107762206408726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413531813) (lf 900815587817930787) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 954873083440300104) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1130522266879852612) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 127556503011396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 100066161770526) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 2056219) (lf 13758980293) (lf 13758980293)) (node (lf 128108608430249) (lf 8560027915313891016712) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 882790748645785614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 8560181040999756775438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 878307490923020316) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 9371954881531346681884) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1044925283906158628) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 101166076067876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952352403462) (lf 900818892459933748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1144037461929738336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 9002983999846767853648) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 1080971125838446656) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 9371810776238875213870) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 16846028880) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 3342681) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282405043) (lf 16107503728) (lf 12282405043) (lf 12282405043)) (node (lf 7449665551) (lf 1044920334828765192) (lf 7449665551) (lf 7449665551)) (node (lf 1925291) (lf 118756383326216) (lf 1925291) (lf 1925291))) (node (node (lf 12013707411) (lf 1597608) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 136353133035596) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426915254295) (lf 747682760227078164) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320661) (lf 9076545763175022510100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12819095703) (lf 98967321215011) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 954857690277511212) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1098969578946330662) (lf 14832804045) (lf 14832804045)) (node (lf 9187586568371679461560) (lf 108862791794726) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 1008922877850550356) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 8855337974269622157364) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1108013062084804712) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1130494775330652172) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574827) (lf 114358605185036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (node (lf 1116998273120764072) (lf 139654620758136) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 66526426882121) (lf 1107970730417373204) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440148023) (lf 7969732112650693017622) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 918833291304992820) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 1130534360702631992) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388959) (lf 130854232637496) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 3154468879) (lf 109961632350236) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 1117002666804428872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 16846340214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 3342709) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 1107970729880502284) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 9002749776382260445198) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256632915856606773254) (lf 16107724912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466523) (lf 7379481341585722294300) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 1130534358420930582) (lf 761931) (lf 761931)) (node (lf 1144050661371822262) (lf 108861718052886) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 99517413499013) (lf 918829986595848227) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1117002670025932872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1130534361507938372) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 116558836432926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724033677) (lf 698139315229851656) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 101164197019656) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 12885606464) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 936833944174329870) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986913395) (lf 8781587005880947834894) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 1116982328255512604) (lf 1269899) (lf 1269899)) (node (lf 499741) (lf 864783498035593246) (lf 499741) (lf 499741)) (node (lf 1663131) (lf 11007123492) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164280) (lf 107763145932836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100616656707719) (lf 98966985949236) (lf 100616656707719) (lf 100616656707719)) (node (lf 126457260597442) (lf 6641611587432091074604) (lf 126457260597442) (lf 126457260597442)) (node (lf 1990891) (lf 1130537660177088582) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 127557308317776) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 130856380121176) (lf 155655)) (node (lf 127005875298439) (lf 900819991971561526) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 972891879123910736) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188989884648439812) (lf 3244369) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7583834159) (lf 139648580960286) (lf 7583834159) (lf 7583834159)) (node (lf 8117504253868195217548) (lf 747682759421771784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 107761266884616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14026924173) (lf 3473791) (lf 14026924173) (lf 14026924173)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1130531059349127182) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606860) (lf 900827138461597726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 7379481342685233922078) (lf 12685058205) (lf 12685058205)) (node (lf 794717) (lf 1130511269750145062) (lf 794717) (lf 794717)) (node (lf 136905775554745) (lf 9076689887159191650340) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 109964249710664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 9371846805035894243374) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1098997066737025112) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 16175112397) (lf 134149546344456) (lf 16175112397) (lf 16175112397))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 136353669906516) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426780905495) (lf 1130511268542185492) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641074869) (lf 7674737328758622568468) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12953313437) (lf 109964250382408) (lf 12953313437) (lf 12953313437)) (node (lf 12953575583) (lf 864786797241565230) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 16845684774) (lf 794719) (lf 794719)) (node (lf 2056427) (lf 7305793459875714990136) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 139648916504662) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 900819986804178998) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1130537662861443182) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 3228009) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447589) (lf 11677646894) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 1130512367516958732) (lf 16174948557) (lf 16174948557)) (node (lf 7449960495) (lf 6789077437138304417806) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087519248530) (lf 14227767363) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11584834534455200006170) (lf 810740302372831260) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622493385) (lf 1130494776001740822) (lf 123709622493385) (lf 123709622493385)) (node (lf 113038991888536552793096246) (lf 7305658333195195957270) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400995) (lf 954857689941966892) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 100066833121334) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 12349300792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 8560181070686570725444) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 1117015860944044118) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044872) (lf 8559955857719852957704) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 25840603750411) (lf 3424633) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133264076821) (lf 698140415144149006) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856913489) (lf 9076545759876487626766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86871553228934) (lf 17046986878) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224227824150015983770) (lf 7822284264148849655836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 16845553686) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 127553416003606) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113556504708) (lf 1008913530592428078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 1080980470076670036) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 13154607172) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 118760544075846) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 135255500439656) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1116999922186387510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 7527082325669036064814) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1071971070926241872) (lf 7047258149) (lf 7047258149))) (node (node (lf 145140366778372) (lf 3539285) (lf 145140366778372) (lf 145140366778372)) (node (lf 1369155863667130412) (lf 12215189558) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 6376005703) (lf 1130511267736879112) (lf 6376005703) (lf 6376005703)) (node (lf 8855486620552901755048) (lf 9002902895471056437256) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155209) (lf 10940022812) (lf 1155209) (lf 1155209)) (node (lf 9076626847213796245654) (lf 131954818023496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1107970730014720014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131123) (lf 6124994653782087483412) (lf 8121131123) (lf 8121131123))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 864777995645616158) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 1130517866820010022) (lf 6241820701) (lf 6241820701)) (node (lf 136905641238745) (lf 8781623046772594769956) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 1144024269602144328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 7379517383576880857140) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 14496235547) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 116559775957036) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 16845438984) (lf 6510223433) (lf 6510223433)) (node (lf 131957100675276) (lf 82472767504396) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 29139004465157) (lf 12215148598) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703145) (lf 16643981398) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215052822) (lf 1130522263658627092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117027414004367540) (lf 8560226080294565445652) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1581213) (lf 131954482937968) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 95668786610222) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130512370469748792) (lf 8523604055) (lf 8523604055)) (node (lf 25502122044) (lf 7674737348549831868472) (lf 25502122044) (lf 25502122044)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 86871887822876) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 1008906378532274230) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 16846274670) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 3457387) (lf 10537246853) (lf 10537246853)) (node (lf 134702591025317) (lf 139649654702126) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079633) (lf 1130522263121756172) (lf 16175079633) (lf 16175079633)) (node (lf 132507192090799) (lf 6125057700878335901710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 704579) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1080956280015552540) (lf 1548443) (lf 1548443)) (node (lf 123159866671304) (lf 891797948437413910) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204444672231) (lf 9002839852772854530070) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10773348923200854310916) (lf 878301994572759086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 105564391260224) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 936856485035114564) (lf 15101321433) (lf 15101321433)) (node (lf 3195139) (lf 114362363281476) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 137997836312584) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 7674521149379438624776) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3154370575) (lf 3219847) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 1130494775464869902) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657386792662138960) (lf 8781532962685419290638) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 819742003734659206) (lf 774708756574732316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 8855392004271011168284) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 7305658340891777351716) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10847144912193109418018) (lf 1144021519413788718) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 139649252048982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 972886381565771846) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 134153707094086) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 918841539252813888) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 8855256906177794457646) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 1107999867945271376) (lf 1908965) (lf 1908965))) (node (node (lf 13490004101) (lf 3539287) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 14228455508) (lf 3691421747) (lf 3691421747)) (node (lf 5033746447) (lf 1130517864806744072) (lf 5033746447) (lf 5033746447)) (node (lf 1630363545428901930) (lf 9002947931467330224136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 114358739894408) (lf 10603749406) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 13690912844) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254355) (lf 698140415546802196) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305913909) (lf 6125057704176870785044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777399822) (lf 107213927809068) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 783720904437121068) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1130531060959739942) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 130852890460196) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1080976073842098252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1130534363923857512) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 3514795) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325255864341) (lf 136350985551916) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 698140415009931276) (lf 62128917192781) (lf 62128917192781)) (node (lf 128658162942124) (lf 8560181039900245147660) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (node (lf 864792845495992488) (lf 139653010145376) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 66526426882133) (lf 1130534358286712852) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 123158188507292) (lf 783720896249823267) (lf 123158188507292) (lf 123158188507292)) (node (lf 9371810785588483047582) (lf 819754099502661684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523603999) (lf 1044936279022436408) (lf 8523603999) (lf 8523603999)) (node (lf 1720444884563509310) (lf 114361557975096) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 98966515908636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906121) (lf 7527172407557188288576) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 16846323828) (lf 1908841) (lf 1908841))) (node (node (lf 13758603405) (lf 3178869) (lf 13758603405) (lf 13758603405)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102158438002440724053245970) (lf 1130534357749841932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773485231) (lf 7969732108252646506510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327047) (lf 15033172035) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 7379472334386467536924) (lf 1564827) (lf 1564827)) (node (lf 1117015867454554312) (lf 1044920335768289302) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204310323383) (lf 7674737329858134196246) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 95119098552453) (lf 900815593925050414) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 109962437771336) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 1044942876092203076) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 130855037943876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 105563719991326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 698134917183275016) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 90169080578056) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671480967) (lf 3441021) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730988573316399126) (lf 109964048269376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307530437) (lf 1130511268139532302) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175145169) (lf 8781541969884674048014) (lf 16175145169) (lf 16175145169))) (node (node (lf 1286299) (lf 900827138327379996) (lf 1286299) (lf 1286299)) (node (lf 499765) (lf 774711505488019486) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403)) (node (lf 66528305946681) (lf 7305793448880598712356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100617059377319) (lf 900827139937992756) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 1117024660258488432) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 9076770976141740277840) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 1144021520621748288) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 7527172397661583638574) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 1044953871208480856) (lf 2007269) (lf 2007269))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 16644374648) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054918) (lf 1130531058946473992) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040943819) (lf 9003056017858387312648) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262908980) (lf 139651667968076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 65426781003847) (lf 1130494775867523092) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320629) (lf 101165002326036) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14966579351) (lf 98967322124340) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 1008900885806055468) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1130537658029604902) (lf 14832803997) (lf 14832803997)) (node (lf 1121531562716496056) (lf 8781587019075087368230) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 1117009268907638868) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 9150485879449511854132) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121270128132100) (lf 3309923) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 828747552983023628) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 118756651761676) (lf 8523751535) (lf 8523751535))) (node (node (lf 117110136348821) (lf 13423370312) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 7084261378811794538524) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 1130538756333289492) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260759) (lf 9002749780780306956310) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 352291) (lf 864785697394393132) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 954862088324022324) (lf 12953559225) (lf 12953559225)) (node (lf 139653010940062) (lf 1098979474550980664) (lf 139653010940062) (lf 139653010940062)) (node (lf 140204310388927) (lf 134152767569976) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 4228243495) (lf 112160655638556) (lf 4228243495) (lf 4228243495)) (node (lf 8560262138234951729288) (lf 1144024264971305032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 76974940848136) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552835717) (lf 3162487) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1130538755796418572) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 9076536752677232869390) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10256777044238822162438) (lf 16643981347) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 783712102841171996) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 1130537656955863062) (lf 778323) (lf 778323)) (node (lf 1117028513516142774) (lf 7969930271034297679894) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 1144024267790205000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 1098986071620747332) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 9002947965552190685254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 10603905054) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432077) (lf 1130484879457419272) (lf 14027432077) (lf 14027432077)) (node (lf 136904835899561) (lf 7305793433487435923464) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 123158187999296) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237781) (lf 1130517865209397262) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896979) (lf 114358739402766) (lf 7986896979) (lf 7986896979))) (node (node (lf 1286173) (lf 878297595452440606) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 900812295054622750) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543862660726840) (lf 7969885242734605287460) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 127004935774343) (lf 107214464008244) (lf 127004935774343) (lf 127004935774343)) (node (lf 109964519030918) (lf 7379481350381815316524) (lf 109964519030918) (lf 109964519030918)) (node (lf 1925315) (lf 1107994370387132486) (lf 1925315) (lf 1925315)) (node (lf 3162391) (lf 130855843250256) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p42290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3440a51bb84820d9a890d12110dd46e60199190a36f06f431e82ef03e546d632291b3879e46c621f8400a35b01448d651af837a18fc0f950cd8c8e43328d6c44b07e5469e0de82e503e6469c41551ab84c207c28d4c2590201469e47687e3011946961e3863b0a320fea8d1c6fd0e8d46168c28834a3430b943ba82b721da45c28cfc00d003a189428083f2a33b140c0a2519b915620ca8ccc6490ec617f43715197a1fa230a8cac26303e1464e2fe872aa3230f1430884e907b9442e1e784372215463e03f9094a31b1c043128606a31713ac1ee51898c4a14048865029879a40a28c3c2ef22e1461642f88cd0cc13ace018802d1d65460e28d8b0aa30318ec29383faa2ff45648bec05f22f7232c8bcc08b22ef22ac3f5517580de0272188c64f00e6100a187c30f06a60c428b9c6190f1e1a42878c1bb21e145c60de9164a2df096436f516d837a0b9c0f991190ccd45ae3e286e2a2d300440068164a2cf00340b351658c66019c0f951638e021e1c3af5161879e0ff28afc1bd02320b940f9915d82be456e418880391a2200a83bc07908010b860ec814105bb0b841a582dc82db01fc83b416982da00640b447358ea2431a397c11b02851ae639a85ef0e5d1ad635c85ed0d6945663188664a2af18a40f3515589f615fa8a9c7010e594546312872ca29f29dc539831714e945361d58308a297046c0b3514989ba15fa8a3c85f1199451608d8148a28704fc16d47618e021cc23aec75d0bee1d828a0c1c504231944108513f879a165c2cc83f490bb242c1a3886b10b944f617a8905920a2136474884ca2771cf439c8af4a273136438548d991de236289bc1c7047600a289ac2e703e544ce12c86dca263006c303512f878e01ac1fd512d904a236e46888daa2570a741b35129869e0d8412b5127838a193430351258dc21f8a47fc41511fd448e04488219042448647787e4a23f231c41ec8e110794476331911b83e2446637088c2a20f23b441c48ffa20e23fc0445117811221de43b88ff91da1f8a445c8ff1202222a88ac42d0826324a889c23904ed44463898bbea21f13cc47b888d91d22232886c3cd089a442e02383f2a213181c3d287050afd441e1e381bd105621dc0f9873d07f54416225868aa207190434641d3837641b40e948f38b2a44043ecc8f30fb222bc2e351018b2a1ea2473c36f07791f6e3ed88e6a1ff0dc43d543db878a0f6a87ec8ed10ed43ee2b5857d090d43e61738bc4839f06ec0e750f784ee1b7287ac3c50c1a107c1ed50f38fe6208a878c2b30c1e00ec0e850ef8c1a108c33250ed863e20ac4768850a1d7046c0a250e98b7a0ed43e350e78b3a0f8424350e582ea0e740778196a1c71e8c3a587c4a1c30dec3d74867916a22dc43350df8f460ea43e350dd8a5a436e8378816829b05cc2e384ed0309051e0a3801102991f460e180450c4e0b3c10f81e48f9f002c3e887cea1b31a7c235440580fa101286bc7a30e961f142b6870aa1ab1724869c7b921a3406c4564405879e193c20250cf8c3a085c34750cd838a0be410d820ea1971ba43168666a193183c0e750c7875e1f0a862c2a506cd430e393879ca1830a7418550bfa15a214a85ec8ed118542ee08d816a8f931e8c3e4485591a221521ffc3cf07fd42e61e681c300a600a285bc43520e142d611c82568ff723bc3fd50b39a1634242bf50b1a15a2312857c62900a60fc2439c8ab10e542b64778820a1570aac19c50a9862e2a321ffc43907fd429e21d90718c8a428a414c11d06cd1f5e3eb8828815b05f4056489b91a2226a409d071102542961e783fea1470f3c20050a18ca609e284ac3cf212942368468812a13f1aec13e509d8942426e3ee8818a1331a6436d50978f46084432686510f9142563298400a12719441075091838a0842847c11b02c9423648088aca11704f409b8028a11308e413e50878b3a1432842c3cf0809420e83a85c8a1030f3c3298404a0ff07143298210a0fb166425e84868fe723843f948839202220a3fec8d10ff941ee380872a908f166424347e18fc2211a83cc8ef10dd41de329820e9123240444848858f9a22ba3eec7dd110941d681288aea0e72244838c90111e1225645b8894a0df1f6c449506d90e622ac413480b908a23a4405506b847241123e1c7a30f8541a643788ef1189419e38a906586ee1eb2831d05720c31a64358505f908a23a447b505d847209e282dc6430d151a562f5875a8d271a4c2f58694a0b317dc2fe86daa0af17ac2f686daa0ab1f7c47d50538c921d6a469c7dd11a541461bc9038a09f406c478504da04a411e1ba9046a0970d6c1405049838e07241b350478b2a1c543d64837a0620ef2404c8630f9b23d440442378f9a20dc11b504583aa0e1412b504387a20f4c2bf50418a6e135427a503f862a0bd281ec4d50a5940ee093870d0a1d40e62ca87aea06f0a7481ac239070a0d9a819c1730b2a0612818d02510c540be18e8ad4a05b0a5c17a502b8b2a1eb2814c62507e5409e40f86e191da20aa36fc6df0bea1b82434c7e110d122ee3e688bb0bd1409647a88f2a0472184810c9011025407e2da81750d7e0e843dc8197203b242440dc8b71035406e48088fea0330d2c185480f91fe240443047df8fbe203a80bc4b3202b169c2e4501382e616241b781848b9b05d42d583930329172e2e685590b95) (q (ReplayFast.packedGroup 6 0x11a40564d719ade35c42bf526b86b60c4a7a0c2e505ce3d02934c46f07b5499e3c785129da73b542048ed2a4cb41a492d4f7b885210747bd50d9815211dc86c5263a4b6183401e88c520f20f72930cf811daa3dbc8b68633243e1b84461925b23b63dda92fc53b1615487e031921ea4bb18cc0f8525b8c1a198a92cced908263b5292bced9083e3b4a92aced708523b62927d24f1f15494e8cd91aea03340641e0525184920ab43e9524f80de42947c484931dc148e623790f4a46706b456e522588da11bc7bb920b8c420fc28fbc67f0f121e3c3858606a3db08a484a91048187030c01451dfa0b21d628c6c2e30ec5462e24984911db544168828f7f08263e328c0c64d041945fe8bf8f7f08123de28bfc41d08223dda8b6c6ed1f0144761718168a2371ff40055105885210447c048ff8c7a23fa0a6c589029943263288758a12f18cc8b64901883645fa47ac633223923be319911a91db18cc91948e988964822471c05d241523860e2909688fb0f3423e48d580f648e2468c4172449233e02c921e917f01748d548b780ce47b245ac3cd231922ae03591de91530f1c8c048a780d647da452c1bb2191228630d9104830b05cc0c2419182ea06420cbc175032d07360dd81cc83a306ec0e8418782e6061a0c1c17303050f661e283d887bf0f141ef419982ea06620cac1750329064e0ba819283eb06f40fa41ed837a07b21fdc3c707f507c60de81f083df06f40f7486b8846462a427c86b109d2076435881c902321ac4084859916e216242fc8b711691f5642f87d48fdb217c3f6487d915621f23fac8ab0fe91a5e46a869691032354440484591d22112420c8f510811f4e47a87d290b7240442d48499202212244fc8d111c5221e47088868fe323bc3f8429b91da0a6a3e5c8ed0f951a5e46786968bd322fc2f4456191521582444c8a50ac1216e44f856090b3229c2b048419142158226bc88909ad0d1e42d83468fa721641a3429b90820a6a005c7d300151f2e3e5800a8fab1f54005524d8bfa1ac2925c64b22c146be03591ae860b10641825077879e41da8abc1c322ad44e63d29138a1b30f4486c50e58b6a43921ffc07d07fd433e32390ce824b05ec092470b8f4a1c2a121c1c704851f063d187c08f8b1e8c3e247c78f461f1a106c1c50419082e0e2820a88d70f44235418d82ee06320f3c1c303cd07960e181e483c7070c0f14209838a08221fac3cd07e90aa60e482a8834705e40d143f1879a0fc21f7c3cd07dd424e03d9092a493193c20150cd80f64332874c7a321d141fe03f907ea15f0f34857447d88fa0fc2923c35b06aa0c2a922c6e50db5490e079802891cb108c472416d843205b2918c7010ec507ce31981bd246207ca91dc437214545962b083472476229a8adc067037a478c8ad9164a48301cc851518b807a462a91fc073247b192c85150bd88820c461e78310905718c441590bd22b1476e31091daa06f0eac81b523b916e216a91cc11b2471470e0388219239520d642f8834905706f441591c303e548e6183816aa23706f486582632235201637e852705de201288ec1bd04c61ba488e5237808e11348ba48e5807a43bc834918a900b057c3a388e5100948d61fc8ada91271584449852ca4671dbc89a9231a2321992849c1c5060e424a917c7cf10f148b60e282fb0ca2082a8e5c1c523950ff632783fca39f1e1c8e7518b878a18348c5522b8066022a910c3c72441455632882fb22c5141e283915487bb0f141ee52298f264802913c1bd03e547ae0de863323d5084603d81c5060e0842912c60b0ee645620b6c1c502d9488e017808aa443146c1fd5195837a4652451c5030aa5224e44988e9114505b617c816ca43f18cc8d5521d80f2421290dc60d0c5a1ba433151cf8e0218948e751cb8ca2472a90cc07f2101451e8a387eca42f449404247eb8fd60a34455883e918320d42f4885f1181485603e91b489f313e42bf44018c8a0f3c2004403879e01f4201515f80ce457a909c59d0a1d10062038400a1ab16a486a52118a7e2c9a907c047241b087404e520b85ce43b489a5209808e02723fbc8ed0fed457602f811922b9441e883828ca40f040412c828ca40b007c080515d85de149c8ae91aea407010c04e52018a02154a8d6c61b2359237641a871b10be23728ffc19b02cd46b628191ac90af240442b8346a35706f48d551fd8e021d628fdc6170d321bc435951f989e22efa8fbc2e5235d47d61e786450886100228ac1c502d9144628885650a29479603591e487e70f341f951f38bda1b728f8c35b04ed441e883882aa3df113c8e847ff91da1ffa8f6c5df0bb647ae17281f2a3b70f3402691daa3d30bf419d51e785920b041b351e5a34a466c89ac1bd2269478e08c815ea3c317e42fd8028a3bf0f1c1779181235e466e8cd887c90df21bc47791d2a3bb0f3c30b804d086a476e24283f08907120c23b857ea3630f3c32191b0a3b31b6c8ebc74b0c0d0c1602f91a486030c041828366a3ab1bc48e348e590be239245ec8ef117a17a2107c1c5041d237e47688dea3a71f9404351d18c361a428e7c50905a21cc28e6c1bd00ba44d631e9134811f1a64359408d811a000404751cb85f6083a8e4c3c500660f728e3c6990db9471637886410db9470e171816aa3831bc484c51ad879a46b28dfc6f10db9464e8c986aea37b) (ReplayFast.packedGroup 6 0x21729acc53b0b954d5e1d087b726ab40740cb53538c9e45829a8c6cb0f7142762da815b07f242740cc534fa0be0af29a6c903204a419a9a5c58d26931c4c3d653478b664cea9a2c71322014d0e82787aca6832164484485d90ba1eea99fc3a504f94cf63a287b6a6770e6c99cc73b0f6d4cde14b8856a66b413c3db533381f609f2998d0570c821a3a406c8811019225644a8908a65f0144905532d8a0a1ae2995c14f0e6e0c32994c1f704ed3d1e0778bb29cf301f48524e6b9e8e39e403580691cd539e67a38e7900ce39b27a3c05b00ba017c7a3532780ba106431f8877811621dc1fd53258c2a4a72991c61d264301140f150bfa56a0ad485f531f80b2021298ed29b263720840465319823642e298bc63f03e14c56891929c85534b5c334411d823a0aa2902c077241d05be1718259033601d4902816ea3ff01d48ff53138062448c97653118c66183c987c6ed0cc54c361da85bd0f894c2e2dc87c4a61301e491e53078dea1a3a758c4f11d6147b603b91eca60b027c0f680f102a21f3a981c7e30dc2233a980c02f084a496297fc04b03c54bf615981cca5bb18a496e51799066101c8bc52f38c260ae497952c5809e4b1297dc04b022d4be610b81e4a5ef18a40299242a5eb01ec17c820ea5e7074495e8826a5e3013c31382d503c94bbe2558b32900710cc40152ed8c1e4a72975c62900a60fd2974c83d05194b9e318841b00624b4630792d0a5cb183c31686e924ca4a72971c02d00b20222970c11b059a052296fc43321294b7602983f2a5b711b41ed52d9886211f296bc8cb25ab45dc04652d3859a050a968d17b0cc54b3e30692c8a59b175c2a752cb8c36111c23e524f80a6493a939c05124e511f6026847ca5930f741ed858b09aa11cc4408888a49f085c92751958c724652963c7e301094b16110861d25870b340f252c180fe42da95fc639117d4ad615a92b4a57b45dc04252bb80fa41c295cc46d256f18541ed52ab8c8a4aaa958c639005a4ac295ac61303a149a630a9268a5670a7418650bfa17e0c7a958c26b255f022489281f0a55b1e542288692a55710ec83b52a98c8a1e5421f8690a54f1e5434652a58ca60832951c6ed0826198a3f7c7cb0fde02fa950c2e5151d4a7e2eb8554a53b00dc12581cea53700f415981d0a533115c022822322e90c8642a8320a52f019c1729226a52b00fc20681d121624562949c29d07560c3288fc28d223e19a2948c04501394a3e2f581e2a51b01c404e528984460114038924ea50f18740f15265a15a23143315261844a027292cc4eb07b9495e28d841107f5495630a81cf20da0f72927c6470c3a490e107820d03ca40dc0f152398c52079291ac62903c547d603991f4a44b0c5418782e5178d488602e92229f2700f47c9520f84ea47be3269090a297046c921914aa3db09d48c051eba4ca3b0a770c3ad061913fe26e8707024913e627f84f88ccf01a491042519dc23e2c2498666814f094434e80a6a3c70e8c1e051df8b8e210445751a38ca20832333c6671f113e5615291389eef09043034f6f85f205a2333c66700e24202053c0a70485199e3338ee09db32ce429d8b2c9dab19248ef46678cce124c7c546679f16199c7b780731db1199e7c586671f12101c22084431eee01cc76a8f951dbd46162e081b6a2db415c88151058c82185c378868c9eff185c3464f779efe01cc7bb4f9580e6125476a90850eda193c3258f949f2713ac1ec4f8f875e0d9a7c6d0590ec53e1e31086ae9f0b01bc8a54f838c9642127c0c06723d53dde24a90850c963e3a7b8c85b100d3c662998a989dbf487c37686e124f53b761ad914c9db70ba428e8aec9db31254842864b1ee13b5e34c88b49dab1254842864b1f253b4e306877903e5199e770866700e2425476b4ed182720492767c60b0eea1992761c0392471199e7708f8b0926199a758c61107b9199e333926f1f11199e3338ee09007140c1f94667a4e2200c7c584931f023dbc930916d1d6218cc90f882f0dc2221c461925b0cc6199c7bb860b008e3e1491291890976497c7bf4ec18c1a23d2401cf8b1e32200c7678071212a3b4c90792589007493c78c8ec310063e2c76c926f1daa3b4c76d8ec10f2a47bc320918a9d833c647c58803249e3b0c76c926f1da646b476091891dba3b5476882dd056e48d276dd24f1e323b0c7c588031db249bc76991ad1d823b5431f82251da20fe48af4ed9a4b23b6492b8073062248f431991891dbe3b6c76e82ef0ece1b9c305918522e13de642a800a9e77011c30d83f09e3349c476bd2871f15200e7c58f191006495476b926f08223b5278ccf79008e01c484a809d043a4412401cf8b1ef2011c92791ed24e2441479d82250926186c94580611efe3dbc13092891f0e3e3417781f51062200c44f91e31f063c6432092730d223e143b291a2a517190c3c58690a51318ac31e86910f163e1a8f6cf8b23da4a1e2498f88a3db3de4023807320e247b404e5285a32e19a28fec6430f0647f2941c2a302494a062ed83daa4ff167493ec50d22ff15d42434f8d8a3614747c34f7b910e21c27bcd17f00e641c47bd8f79083e3e3293dc8c30cd319a42ed8666a4f3046401a9277813e1f3a93ac8c30cbd3e0e24a84931f0549ce2849028a4e301cc85250978ede425a937c07320e13cf62de81a29e773cf42088f3aa4db))) (q (ReplayFast.packedGroup 6 0x50bc6a2940119cd514612592ed2626208c02c805b107a0a3412c942f27ce339aa27c6e5199a5124a258cb90c1e00c4a2687e522ee41e485688cb03a2513c3318cc30c5a10cc91e8cd4a89f1b943348765055632e4018860f07ba137c38b86b919b15136044805b2899512ea2483cf02f605f40e18623217200a4661802b009e32cca259417289b50bc65b544b8fca45dc83c88cb1d62486c92d8cd919aa18bc319869919ba32ec3809126a89305ec0be8cc5288e18c402f90b9198600cca22d17b24b545f665694450de61b942be85730ad615e48be9447289235c49728df6a8931b949738d7ca88f32e466292e780be4b9a8bec6f302f605f485c944719863354662803322fa486aa23c17d02f642e437294491bb637dc3189446a89305f40bd90b90dca18b4a238dcb093a043467a5447805a496c465917725c6022402f810d19f1511637986e5195a329432b817b02fa51146668e230c5a4b946b990b91ba6496c465917725c6043468054458de6510e21c817906c205dc1ab817d099e131c85191e10ca609e408093e916ba2ea46108c1f045607640eb8c0d17fe0dd4239544180d623d2a1dc7c50db54c6e1f28028994b3294656943b1bce0d840bd834f02fa42e412b931b25ae05f40bd90b91972183c33490cb22b21bb466a8cc5199210c491e531ba63605f40bd90b90c4202348bb88cb0cd2432c3768d771f1650fe23d808ea6374c6c976543b82f605f43bc87730eda379c85c943f287633646df8d7926264b9402e80591c8a367468682fb241d50fe66e8d7b26264b9402e80591c923684a008d0ea87705f40bd90b9079a33846be931325ca0174a1d4ca5994a32b29f9d3f30c9a19246d053f39c9219446cc4ca5994a0234019876d0c1a1f948bb907911960f7490d853727e618c43198e03079e50fa9f9c7e321fa50dc70183cf22ee232c90d87e30dc21f9483c943f119e01740f8825927e550de02f83fa994b18340bd8177286e199447288c5119641e48569177011a31dc63e8039264a0f748c88c8309be329402782d5029550dea1b87e5011a32b2a1bd0790c6618c4317862d286e32b4a1fd1b9287b395472d943b8c3e1c047268da528731a648935437879e380aa1ac621285150ce317876d0cc950c688b88a8a85f05ec0bc8166a85b077412b542b8c421114a14c47b07e1509e02f808a93e30b9c4f851e182f605f48f0542586c20d5c0be81790c82191c13c8100a84717d435b4be189d62f82a10c6170dee1144345541f8a324c9aa0ec44b0f2a1a42a0dc6470d21506621c923ca82f016c0425415813e02faa09c6190f1e1a2aa08c875281f1fb4046540d80be05f40bc810104ea32eca05c63f27c550266eb8d8500ba18cc9f15407880e10b49848df2800b02fc0028084a80b50146f5842b1bdd501620a84191c0d500e38c81311a7150060be817927ff09d408053fd821209f29fdd0ad10754af614692bd107d4fe66a58da927ef0be48b453f58b564f129f9c17d02f2040468953f184ca0a329f7c57d0ae615ac2bc817d02f24c7c9f6c10121654fae086827ca7d34fa413282611b314fa62be85730ad615e4676826321654f9e0be817902014f966c2826119e94f7e0bd817d27bd4f8e0be81790202096495753e1a24a02229efc1e3038617c401449c587260ef24e1c17b02fa270c4e28028a7bb1b740868276a7b7026c11553d983f207ec842480d8172061a350c6a10d4e181a239c4ab0b0a02e40c3880d08e54f5e310861f0a154f562c388370f5d21961c782f1077a213443253d3838e071413b53d185aa09fa9e7c23f04f911ce2c28472a79b16a499c90d10b8d4f2e2fb85eb0e614f26231845b0c8a421299cc39b26714f1e44285c681bb03740c653c5832e4f0e84685c6a7833f3474a840f1fb94efe2a1853d1655023e379808ea77b07dc13d53bb8d3611aa9b7c34d069207e49b7427f8c4e079a13dc27f06aa09ea870c5850b8643829dcc1f7061d4ece36a93b290b321643d74c2fa77230fc18d8c2ea7730c7418b8c4aa76f07dc9238278a76b16e49d9c3b30f8d4ec68129344a75f161c83341998b6e0e843a28198a75b01dc1045395a72a23da9d5c6c127530e842db87b8a74f188c0f1535d824e4d729d2c5910f5d241648287ba8333056c3dd901d03314dde0779376a13f039484f53a38ea21f1282fd05f05754e860fb8278a67316a499c539f8b221eb29cec59121c14e6e38c934ea7331b5439a53978d0a08c2239c46508e514b626a85370a594e5644684f4a72708048a653918eaa1d5c9c7c6a90d46181a9b4c5af26d14e361ca87b6a6d716cc9b5538b91fa4d129c4c3770e321eb2475c85f11d5222e26a85370e7213d444587b6a66b16c41d08739266a4d12062c0d101894e1e11c83b304f94e162da83a126d54e0e0ea82d6a7031b043dc40c5818a00a29bfc1d5044d4df614e82da911f18841f9485990b223ea3f0c7e1111d4dee39b814f061d4de62db933a88e31194238534f86ee4d3c3d65377873216c40ad873d03320bd49bac84d102d4dce36a83b304f24dc603b827ca6df03e413b536d9022223a9b5c6bf0f714da639c87b6a6cf16d40778198a6cb095c9b1c62303c94d863249162a0730df481c535f83aa0b629aec70d05b5128e23284a28b8723ec42f85c2a6b7426c2514f8d8c923e3242ec745052e) (q (ReplayFast.packedGroup 6 0x33344f08cc4a563092c6bb8ceb256235a291eccdd1bc64c946bd51d980b222fc4199177214e445c044517d8dee11ec35a50f3a1e602fa610c32705b50ff634c86f307fa32946105117a22e10642078dd2a22f372c2128deea14300c40168cb89d674e8c36d4ca58c2e1ac2610c3fd287e02ec6688c9d1bae00b46108d75264a18544139177194a4c54971805d1a0a50046ca4ca5880e103c91e8df298431a643798c0f8c461ac25fec04f27a127de37088bf1a090ff605d83fd1c81278602f911706090ff632089e107fa1e24a1049e18ae61904379869906ae50ea1fec6410de60d3c1b082570c460ff434682170de61a64320836106ae4f721fec6410d321bcc1a7836104ae188c1fe817d02f642e40e1856b0af21e0c28586af13c200a44fb904509821a3a4fbc17b02ee07940a58689144a27dca01897693c319040e1801523b126de3a586da87fb05f40bd90b9080e48f46568de7081e380a05dc36102f60d3c0be83fd017626dc4ee90b904ae50fa4eec407247a277421784270836512a4eecc91081a32324dbc0bb07fa101c4db8c950826515464849b782fa05ec1fe89bb217202ec203842d083633247598f8b1bd64bb4984882719fa45dc98f40bb87fa05ec0be80bb136e42e44ddc9bb084e10b46e749bb992a107c64649b781760ff4656842f084e10b420d8dcf1c0e33247078f8b1bd61ba412592ed104620f4146826325be363243bd4171aa502ee1fe840706c20d3c6528257195a10bc213841b0176333465c8cc3198a00c4310847b265e0fbc6108cb30a0232c466c805925e502ee1b08357005a35f4610827d017635dc976882722ee4fba05dcc210dd226dc05d8d7310ee34024dbc6e91ada21dc67a40bb8dd230841a7835d0c4250ac23d805107de140416f80bb1a36339443bc24b25da4fec9f840bb86c20d5c610827d005a195c0bb80bb049633ac04f805904ca26ec05c8c0f136e21da4ddd451168926de05c812913ba27843e740bb8dd200b485087f1215a4bb4675809f00b2099405d89b713762ff409487cea14320ec14692df27d135f6016857d0ae615ac2bc8d711b9637dc6f7824b0c1e4bb4310847b07de1ba43168823104e42b4280883d22ee23146fd828d282e19843b3825904c6353c6ff82111b1132961fe8cad02fa05ec85c84271bcd30861b0835702fa05e408090a120ed21de3f2808487fb05ec0be8ca5195a4ffc6be90b910ee00b4a2483fd28ae18c402f80890fca45dc83c88cb28be04345ae8ddb0c1a0f7433284df0bae1d942a84b5da436233624e8cf487fb51246568ca527fe35f443b817d02f642e48be83fd28be23343f6810d285d0ff61e784a706c205dc2b9835702fa05e421c83fd21461f24329827902024fa42eb8c271842308c5c38b5d0d7e0e842c490d4a8bf388c90d8dd2a85f00b4971808900b650bc673545782fa05ec85c8df71b96514e96b921aa89332949ff944928a63e0c6f75453a832380aa25cdd32832372aa24cd7d02fa05ec85c8de7195a32949ff8d7d10ee00b402f80890fca41e4311917d0c1a0f6c23694118d321aba43bc17d02f642e46668cc30066512466a941928223314318805f10ed5126374944aa82300cc2539419282233126bed3ff094e32b46528361069e095ca2486e91afa333465c8cd500625064662863100be02243f190fd286e5044a27ccc3287f1884a1f541180be05c404485ad0fca503483c8cb1092e4b3a6bed4490dd24ffc6568ca5289e504402f93131af9513e2be85730ad615e4a2b94191aee4c4c02c810d216551269ff917d195a329432b9449005a513ca08945328af517c6b9545388722f6ca28d0950455513e318805f25ce02246b991771196198c92d86090c1635b46bc844508f6513628083eea893333465c860f0062511ca0c8cd50c5a198c8a3944ca7ff32b49ff8cc90dda5124a258cb90c1e00c4a2691771196515c33153ff995a513ca28946327fd51462be856b02fa05eca2790b9090e188c656917d28a21a64359824528a61f9c41e946128c71bb470d5461851a045ca2cc25927cd5146656944f28a21bb40be817b03860f3c014857d0ad642e4243917d02ee2a7458d8a6703ae02e455a545182fa05ec85c8e0f1b9e1ba4a2c544f995a513c97692e5104e51448bb86ed28a6383aa27ccad289e50448be8ca51ae63e2c37694611aee18b48f58d6d08662c3aa30cf8b194a35cc656944f2822514c3f290791d8635b42199455a612045aa27c02d02fa05e4318805f262651828beccad194a05f40bc86e522fa513c016945527fe5044318805f25ce51867c58491092635dc67593e3020209d46b454118cae15f42b9856b0af235c498992e500ba016402d8df71b1233e46a791ed241e0be411854099b964b9c6b653ff805a195c0bd817d02f242e4a088dcb1b9e12442498ddb19ea4ffca045411805a50446f5863100be5112a08d4111d85517e98992e500ba01647118d9128023402a2acca5195a45f4a27865728aa1be2a2ec5fd0d6d516e54a80b314a151660169459118a232c83c91771d86505ca178d52a8b3496ca2bc62b210951563729451079e00b40bd817d0d32192ca2987e522ee41e44658d7d0386188c85c94550c0e379c761925b1d6218bc70987011c2d51560bd817d038642e4014804f1a5a3b0c6925453805a4b8c044805d00b6) (ReplayFast.packedGroup 6 0x96417186e50de2177424880c10142356a2eec4911bb50f6632390cf0d1a1e5422d428f80be00b40be817b217236a40e1817701122e6c5a589a90fca00a483c804f03ba0f646908131177904ae02f821704423604249863f27c633c2058c08d0fc61b843f2824b048a00b41fe80bb139e028c30b828f0256124405884ef9aee0a6e34c86f10d6102c624883c720f20914016857d02f605dc2b9856b0af205f485c848723f6376c1ed85db0bbe1844722849317fa42cc69a93e31b32085c058412ba0f2092c122857d02f605dc2b5817d1ade42e42438dcb23f60f141ed8df70bbe18448ca8dfb1b122ff410b8d2901632d2c058812a851f0ff405d89cf014615f40bd856b02fa017c02e8d891ade42e410b8487152906060168086818335dc6dd92c51a69028e2be817b02ee15ac0be8cd1193a382c6f9802d082a0f1c02f80a30182092c6ba81c32172121c22e8dd716da288451180b10052013c69891d3025741e43e7812b07b103066688c9d1c1637cc051805f082a00b42be817b02ee15ac0be80c11aea070c85c848708ba375c5b68c05144600a402781dd1a6230e4098815d810e44841ec40c18146017c20a802d02fa05e42488089262a38d43f285db0fe2505468293e3020209d46ca40a380be1054016817b02fa05e42378dd7217235d412580890fce20f424984ad240e3412050c05b0232021c3f287e30fce41e43f887ff107a0f6c1ec80bf0182057c0ae828f0bba177c27784e10262028c05081810b620e4c14d916493cf10844f649cf8176390430b89cf07fa42dc4f3821b25524f2483849ef93de374c2108e0693df10942158dce93cf0ff4838843f069e0d5c1e0856b0ae617640bb8179036d274e10b868c939f273c20083fd13ce325463b89cf0c8a185c1e7857d02f615ac2bc817d17fe1a6437889d3038642e40148487191a013c4f786b308de31f421f81d7193214345f049d3939e2ffc378869907fa185c2be8361069e15ac12b89d3090e1aca5ffc9e7190e0ff464a8c77139e0d840bd834f06ae05f413c8ca104c61bac60f90b9086a095c641824b17fd307e64a8c770afa15ac2438c8d08de2eac60f86871851279e1fe89cf0c2e15f42b589e7197601748d98f93090e45f404487e30dc246545d68cd49f2746cc4f38cbb00ba273c0bd817d217210d47c990a119aa47660449125232946ce4f38cbb07fa33240bd817d080e108466190b91f2642847358cd493cf273c20089e69f270ff4a2a4e6b80ba485c8ca49ef8c2e0d840bd834f02fa1a6437886b30d1e095c0eb81c30051279e1fe89cf0c2e15f42b589e7090e27bc5d6c69917471bc435749ef805a0f3c0bd817d13d6070c014804f13de017404487e50fc641e437091951c1e376c69a846f1f2646d471149ef93d605f40bd83cf038600a402786451b1a361468e846f011a1f9483c8f93236636424f5c02d13d636346c28d6913db4c94836926893d700b402e80890fca1f8c85686e1232a35dc9928dda93cf42dc4e749d3886a51524e7c3f707fa02ec0bd817d19a232747058d95005a01744e78e3513a6375c85c8d75022e501c98a85db27c5274e02e802d08de108404487e50fc641e437083db0bb622fc0f894591a09273e02e802d02f605f43758263232a20bc419883d22ee0a34044824b084235d485c8dd687fb02ec1fe8e4093374fdc6ab497f888a51321feccad069e0d8473582570dee0ff41ab810d04fa274c4bf8451139e433c9f48ba892ff04341b083fd06ae09f40be817b069e39ac12b90b922fa1bdc2be85730ad615e44cd862b0c8e191432193e913b625fc3e491d9176a2ecc35f90b29337274c086836107fa0d5c13e817d02f60d3c7358257217245f40e186f70c2e05dc2b5857913de25fc10693e9133600a40ee804f0a1a276c02e8b45174602245d687e302621b8469a92bf19c9266e9f4899a93b736646c489cd893a33b24bfc3fd021a274c1b0835704fa05f40bd834f1cd6095c0e182450dee05dc0bc81d703aa085c046802927d21f9c4b9897f13d627344ed883d0982132c1ba86890516278c4f389ed0726164c18e83bd27a3219c80b49ef838605ec0be83cf087627ba4e9c17d02f60d3c1b08e6b04ae42e40e186f70c2e101c4e99117079e19144f7c02903ae1a3a4e9c3fd021a0d3c1b08e6b04ae1bdc20390cf27d20d5c13e817d02f642e430b835d27a2273c34786450c86478418581dd0782274c5d38ba3062e2e924e9cdad081e36a24e7c6f7069e0d84735825727a20ff408690cf27d20d5c13e81c30c2e05ec0bb857306ba05f40bc81d703aa4784014868b12e625fc4e6878906ea1f1c1e0830b0bae27bc4e989cf13ce0e8418b93d4a7d709e49f3532f8c2e1a3c2fa86aea5bf330c6628ccd2372469466c878319b945f60168033198539ae1fe836106ae4fac99793e707fa45f49f48e6aa2fb0d3c1ab8647041a086c1e04e6ba2fa32b496f83fd0982131485393e727de1bdc73593fb069e0d5c1e053fb8f2a1552735c61702f605f488b89db13ae2ea40148227066a416c73553efa7de445c56053ef8dee0d3c1ab83c127a30884956532fa5be05dc0bc84c5036d4b7e37b86b4a56337ec722849d1a1935ae65f8dad1b5235ac02f8615262939ae015817b02ee05e410d822127d206dc0b383b91cd602243f287e7215a20f4145923d2562)))) (q (q (ReplayFast.packedGroup 6 0x35d41258aac89df34142498df287fb193434c857306ae13ba0a5c0a3051e193434c857306ae052c10783fd19a213be3788eb322090ff6051828f029647b4658864d041a096400281c502f605f41fe804509dd0ff60e289971986107c3768cb102f605f41fe84ef80520f3c2498cc487fb32e40e28997198600fc306804319660ff48e58cdd0c5e496c93188c5118e13c427590ad107a336466681d105221e4c15583b906790ff60218cb319720d3c1ae8cbf05ae0acc04b8bba8297001405181c5132e330c10e8219042a334465f8cb9012a00fc306841f02f605dc0be8029079e331431892a3118a41e485683dd03a243c426f82ab029632ca147c57d000a028c2b581c5132e121c41f828f069e0d8410a8257012a270a147c83f000a028c0e2817b02fa0ff41478cc91c1e382c37484ef079e4a940148259008a3e2c411d2ed25d2208a277c28f1c1e00146f5849d021233f2147c00501460d841ab828f008a4784277428f800a028c41f83fd0afa15ac0e28997090e0d841a7825713860a3c32989cf812e428a147c57d0ad6121c14785dd08de025c6028409083e37ca2eec5dd1b95270e0bd817d005217c42ff86f90d650ff612289cf13860ff24e7c04527bd271e668824b1ae9270e4e190810161270e1fb828f049612446bb483f800a028c1b08357043a191c277d3fd04190ff6664828b84963e2a05dc3fd1985028e05d80a2816315f42b9856b0af233141258d7081470a2c1a7836109de095c70d800506ae09dc41f80b127d225c44cc8037049627049768823104e1fcc43980a31d864f92051c621008e028c04d83f108da505467c804723c248ea4e0cd0504c236524cccd6904c233aa4b8c699238902c641f835706c209dc145834f09de095c0028177016217ec4dc8971049602e46b789df247643ea1eccd69243e35d2058ce1b06ae0d8413b828b000a15f40bd856b02fa265c24380b107b200a24cbc17b02fa0f340238028907f0d5c1b082770516386c0028cc5197632c413083cf02f605f41ec91e1005220fc85143d98afa15ac0238487012e02545d484a917550a2e70d80bb07b20a2a3f5c09500510f661ab8361017609dc2be83d9069e13bc12b8e1b000a15ac3f58999090e0a6c237899712de092c04b8c04932f265c4e1499986ae0d8413b87eb02f605f402380291332026c4cb89c0933326544cbc24b12df124c675483f813626623f5c17b02fa102414d804723c200a430087eb237e4fa44dc824b23151fae1a7835d080e104c208888f1aea387c2808503049638e469882df057226f22efc36106ae4faa1ecc0bb07b10ff61258d6c87b317fc1a7836109de095c2f8857d0ad60f3424386b30dca386c1ab827705160f649f491fb07f913be70d80050afa0d840bd83570ad605f40e190b9008a121c8f08029016202ec13b828b07b24fa48e386e50de20ff61fe849319d90ff631f826119ea10248f58d0487b3278c237829b892633d2145c493196102ee084800481630f3c0028cc51b9611bc08483cf1b120d841ab827719f209844f140a382f605f44ca8997005100161fe8e1b195a0a6c00280bb07fa273c05184a901620f642378cc505160a3a1eccdcb00be12442498ddb19ea1a6437886410dba09d4a058d8481630014656829b095a12a41fe846d0176273c051857d06c205ec1a785730ad615e40be90b904ae47ec14783d91ae237dc12580b125aa20fa1ecc57d0ae615ac2bc817d02f2017c24884931aee42cc1258101011209643f5428f851e331214dc17b02fa428485c917c800b001465640a18c2e0a6a002c0bb07fa273c05186170afa0d840bd834f0ae615ac2bc817d014210542108cc51b9642e412b8d7104960014058829b1bed02c60be81790dd64fc414691a919f10016016883b107e1fc48bb800481430ff405d89cf014602840588cc4851f124466a40b182f605f40588cb9217245f42488cd50517124ca068cb08163185c1b0834f0396095c248829b19a9028605d83fd139e028c2be8361069e15ac01680a10396279c12b80b1090e372c8fd85dc81630ff405880a1069e0d840e5825705162ab41e6834f06c2072c12b83fd139e15f40bd817702fa0f64014896f1382045c87389c71c06051414743d9869e0d840e58257005a0ff44e7817700a20f941f68b57180e045c1478d290262023441081cc851f00b40be817900be124498a80890bb61f9485681cd02024f8c0988d1d1a6a07dc907428b82f605f44ca8b9b132e2e6498d90fa81430ff405d89cf014615f41b0834f0ae615ac2bc80a104ae35c430b849109dd0286058802d07fa02ec4e780a30afa05ec2b5817d2172121c0508a95042e08846c48dad00ba02243f287e30fce1fc4370883d282a4654145412b9bb604ac67a40a180be15f41fe856b02fa05ec85c8487016200b405d89cf0146028404484910fca1f9c3f8883d282a0a3c145c217038605ec0be80c10d321bc432091fb0dba075c0ea8259005227e41458a23063a1a2451c428f8afa0ff42b584870176273c051861702fa05e45e9845b022e50940808259051a1b94259868d0a9a2f8a095d1ed1b090286016812b051e02842b983570922124c06086990c8244143c587c50de21b6a060c57d06c215cc1ab856b0af205f40bc827927d902860be817b217200b430b81710c8e083410790cd07b2) (q (ReplayFast.packedGroup 6 0x7a43188623001a00741ae85790c1a496c1ed86e508da126c6e3821303ca0b3c5a5870b287239225a5d4112339126e767943c892f18c420d8171196232dc04687e50fc641e487e83fb0cce125c24d8493199a3324a15917d259e330a4d1c6310836001402b800d06c20d5c13b89a322fa00b46588cbb119e1274249883319aa332443e86990de650ac1fd8d21199a146466e49a381060014040841b00ae05e404487e30dc2268c5a58cec9347106c002805701121f8c370835706c209dc4d14b4ba23a46ba4d1c4930ae60d5c90f89db1b1a1a643798d8092df18341ed47cb83f21b7205dc5e3000a015c1b0835702f244a485087eb01121f943f190ad21fa25bc1e380bb04b209dc100827d00f607e43e58d7519a234146ab81bb262a092c04f87cf0bb62ddc0a983fa8f970f1c0028057214202243f187f721fa44a431883fb169633ac65c8d43013e03c40a9815b13461f2a5a5c00500ae183c973863102e24c4c3768cb1190e513c664496f9be602c44528d6e8177001405d8083045607fc02b85e30fd62d2c4b789c325ce4c4c3748cd492df1a6436e86e50de64b9c4b78f8a96970014041822b03fe01ec02b90a10bc61fac04487e321fa1f94856801b1aea33446828d57264a4c5424e88a91bae184c71a8e3d168b3b5c71c47eba252001400687eb0836271e4e384151c151fae2038df3198a10b4213842f1bd6372ca1f8d7c817744a42f18005001a020c0bc81170176271c0588cf90fd62e5a4e3c41b0832103c70f942b1bad02ee2f180bb0afa15cc0418117225205dc2b58579138e2d2c4e18d70938f2d145cb8ba9099613041bc89c69697001402b90a101121f948568b4b0d860a144528e34969744a4002805702f2277c989824b0fd634124e1cceb093a35da05dc0830bc6045c894943f0de605dc4e18b45172e2ecc1bc80b101760a242078ba7175206d426089c7976211cc5d549c3a25205e44e189df17422e0c1258f4719d5270e1428a888bc700140418079022e020c002807f0bc608ac1ab807906c209dc02b800d138210c44e18d951ad232ec4e38d84886310c4a1a49c3800a015c4e18e351aee33546ed89c7884e4c4a4e1d0a12252001402b9195106645dc044920f04d62e5c05d8427138d178e1ab800500f20d8403f827700fa015c0068083138608bc90389c1245a178c5a58d091a0a33b47608cf496972d2c3f191770dc2232c91d88cf257e38d291dcd951b32486c6c2522d886247124e0c6990c961bcc36e45e3880e47148be920f0bc6109c6c28d4b119e20cc8bb94168bc7483c8be8cd11aae36544e085e2a41f34142138cf4a40f020c00291e180f2045a641c09f1905178e04f85e298fb33f46a98cc91b1a2d2c016809f04c231f28d9c60b0e0234325a5c08925c60ff24e1c005001a188c0f1824506ae01e41b0807f04ee020c0bb817923664fa45bc8b45022e16d44e18bb323c22eac2c984a702ee2d141be90831762175c2658ba9238a2d2c7205083a1061eba8f0c4c5176216541be901723a741d43d751c588f642ba8d9c357000a01e41b0807f04ee1a6432586dd0de6045a8d4cd8d04c233f2105c36106ae01dc13e820aa317012c8c5519d86c20d5c9169371239521ee31083cd1ae610bc0e2857d02f615cc2b5857902fa014461c80291ae201ec3188d430a36199c43d889b233a223c1fa847b08c1467626f85090a8a1dcc6bc518b8c4609540f1511b8126028a883c103000942de006804100093e4e0a282de9d6705ec0be85ff0c0200a2051c115021e028a6c0c6df0f8a348632486dc99331bdc9564c8d80860512643c05f006602243f287e30936125c83c90fd259250da641c2610bc7178c9634c7d8bc61f8a63bc26105ca4c7c89281ec92ff18944bf4c3982f605f40e2807f005130a630a803f2246073a2f1c1bd0fee1b840f881ed01e2178c0a887ca983f03e40024c078b6e065a602c07927cd2ffe20a940697fb26eca228dce97c3383c8ca8d8c889337dc6ad8d990892388a5dec57317370d5c3e34b6d82b61d146b04b57a0460ef25a5c427085e374a51ccba901de2dfa510c9e7092a27e62498df693db01fc95249e78afa15cc2b5857919fa42cc2488cf893c705ec0bb919c9387001403f80790dca015c37989c327d200b495e49dfa88e33424e7c5d7036d270e0028057197633544d4c263220e465241fd11b02651fae0778b7689df185c34744498a364c9a1fec17b02ee00bc85092d31965052e01f861509de4c92095c621008e1124a1440058146045400240a39c36001405181c5132e05ec0be814b0256087410a83fd079e1faa1fec3fd1bae35d46f9846f0072092c30a81cf081213be83683da87fb15f42b9856b0af21bb414783fd1d8647ac43a86310fae4bb46b843fd9b9635b431892ed0c1e4992095c005014607144cb83fd107e04ac147c413083e372a095c83f01460a3c35d8005038a265c0f484ef1b96124c09544ef82fa05ec05181c509de00a40a5857d0ad600144cb848708de26a2277c83f07fa028c00281c5132e0a3c8f6814b06c20d3c022825709de3b0c43a87d725da33ac2498d6e907f028c00281c5051e19340bd817d079e273c01444ef808a02ec04b8b9887fb028c2be856b000a07144cb8487051e193410783fd23da052c1b0817b069e05f46eb846f09de0f3c014804504ae) (ReplayFast.packedGroup 6 0x30e41ec846d090a126c43d80890fca1f8c83c86e121ea35b46c281c3119e00a403c849690f705ec0be805700ba00a40e18d68893702e41fe83d901760f3c61c849b090a11b43f2917720f2232c87a93111b090f6605d83cf18720ff405c817702fa038c12283d9114a209c8bb849b8112017402c810519d90f660be817701c609541e78c391ad21bb402e863301121f8c8bb86e11196233c92e925b07b10ff605d83cf0172020c0bb817d005600cc018802f18721bb40b88621090a476c1fa80e30866091412a8d731a3635a42848d790ee63b7c88f83d9892e096460241719ada3494311918b04aa079c166822e817702e404180bb02e200ac0198031005e0ff41ec84a70936121414dc1050535126e0bb817d01c609546b68d1b0c42476c1fa850308c10f66041817702fa178c4d180e304aa3e2c6b68d1b0c420fd4a1585091ae621ec6bc83d9223223420b8c9c70936277c02f80890fca41e40b889e388da25bc2f1417180be02243f290ad20f21a64057817702fa038c1228255114a05c47c58d6d0de63e1a4efc17702fa37ac23f810701c633e4122825500b235bc04488211149271e24d89c70fca022402f8059020a33e24e3c6ed015e15f40bb85730ad615e40be9079215a277c4e390f508da038c1228255114a05c46b849df894e020c2be81770ae615ac2bc817d0c4212148ed83f501c61184280824504aa22946b88d7900be18c43058089228e4a8a4e3d4091b96072c2eec1050926125a24dc69901a2034c0258049009a02bc0bc849b0fca022402f805d00b6372c6948d6f1b12353c306931d27ee36b224dd0ad09363494a048d6d0dca183c0e886b30572187c6ef449ba15a41e430683dd09be05c46948d6f263a3ac443581d11b5a37ec6f782ab0f26187c04687310d6645dc38086e5119637fc317925a82e305c402f863101121f8c8bb90fd1196277c1fd40bb817202ec0e285dd093637dc31686e928a605ec0be8dcb079a013401483fd00ae4b4224dc0af02e205dc0be805f0c6202243f287e322ee41e485690fd11960fec4e389e313be376c24d8485114a091407149df8b5a18c430692a313be0f6a4f1c5ad0c6202bc0b8804d0096376c6bb860d256e4a8c4efc4652591271e374849d0922486c97389a3009a012ca0449a38bc605dc0be849701c6041c3f5c2551f15178e23f84851b9d17760e2817b02ee05f401580330062126c37483fd093a125c03b8029079a502412a80e308fe12446e743fd8afa05dc2b9856b0af205f46b883fd1b95126e0bb817d1bb60ff46bb449782ee05f467a8ceb07fb121412fc25501c5030602e800d00564f8a05dc0bb00ba02e412f83fd001a00ac044930301810ff612f805d02ee05f41fe847f01c6041c12a8d091aee00c4247d30301110ff612f8df70afa15cc2b585791c1e124c08290b285d7121422e425f80ba05dc0be86e9232a23d44d488330c1a09148bb80890056038c23f84850bba373a05dc0b902ee05f46c48d990dd24b9c6b482550096038c23f84911b1902e6002800d00ae178c05d807700ea02e412f83fd05d632ec6c48d451b3200b43188491011236343f1917721fa232c333923b28563642175c005017601dc05c85e304be0ff403a80570c66123c8be802d005e331465b82eb19aa32cca2091a70c1632fc8e78cd8891f001402b80890fc61b8492e8263000a015c31980890fc61b8491382e306ae01dc03a85731bee356c22488ab234e39246dd878d0f8e1d721fec00500ae33446ca8e35005a476212fc005001a1fac12f89c71be5097e20d8496817302ec08680b90d32001405d807500ee178c12f8c1f07fa37cc6ca8d571156348471e43fd8bc602ec12f800500ea015c00683fd106645dc43e808922fa00b40178cc5196e32cc4f186310cce33321fec5e3017602e412f8c1f0d32001403a8077238e34841fe8d891a9e461c6ff43fd800a02ec03a807700ae00341fe86ed1b1a354c4558e1684bf2ffc705841b1bd502e634c8005017601d403b85e300ae0034379848f017203e412f40b98dca001405d80770bc6006c00e808302ee1a8430386210c461aa422e87eb0456277c5a48b9901722f4a247c6f30dca19241fe8df3198a36246a78deb1bfe00b421693e1230d0ff6175802d07fa271c6ca8d57115638f21fec62b08364b9c04487e322ee43f446586690cc6496c3b2860b07fa35146a988ff1ac10ff631588a90cce35ec6d08e2b1bc639448d385011b860b3c9e542eb99a232dc65d8cdd083622aa12fc005017601d403b85e300ae0034701825f005a334465b8cbb083618c48d383fd197d097e00280570bc602ec03b80750de6380c006817102ee05e44d189c71b2a355c70580890c7e122424787e30dc243f40f891af07f6096c12f82eb02b6148424d49a38bee1b9434c800500ae15cc1ab841b0c6202248bb88cb0dc6198c3e2860b0e02395224dca4f0b2a0df48b240bb8bc602ec7014497885a37ac2038427238a372a05dc0bb0bc6001402b800d1c82106c31889a300f6125c01680890fca1f8c8bb907921fa232c5a58ce70cce340424d89e71a1250ac5ae449b80ae01ec67388a91a1e18c4311801d0d761a6424d912723664a8a5a5c00500f6124c24e8d65093718c402b86231152199c24d8e1b1696388c6e986990de62dde23d86ae96970034a158de68937))) (q (ReplayFast.packedGroup 6 0x2e40068005011e185c04185e5025a1cc624b81e9005600342ef89e700ba07a404487e30dc246544fc8be0825b0034002804b0c2e1bdc23f84510259179600680050096013430b8083080e030437b847f025b4cbc1138795284217d406886b28183030420784211bd503066e584151b9d02e60068005011e02e406091b500ba19140258049009a00ac009800d002a185c4f7812d0bca346c0448c290fca1f8c12290790dc24adc8ca846d23f634d22f2c04d13de0174025802b24461f943f190790dc246542f2930107b635cc711846d185209148fd45e5809618546bb849b8c2e125e34c86f108031abc06f86b0825b27bc02e8d251ada488c73592f30fc6376c6ef86e10d32181c3808de30c7a22fc9f18cf4817304b405c43d98c2a4c720b8c615253504b60069080817302e4047800d000a012c024804d0056361468e8d690c2a02343f2907924b246d46c840c1801a429a05dc21b255102e60068401011f020c05c808f080e476c05d841b085a109c4dd85e31b960304006802b13ba376c73590951b0903061e7817702fa30e40718d85020e091412a863319ea35b445f8031204e229205dc08f0172101c8ed8dd70842044c705408f817202ec0b88dd70066023c6ca812d1be60f6431f805d011203044fb87e287b302ec0478d9500ba02e40b88dd70066020c1ec80891aea1f94311918b04aa079c83c822f059a0b3c6988eb11c7104b605d808f1b2a017405c81711bae00cc0bb817d025a003403c83d91a0a02246ba87e50fc6095483c86e101c646ac1fec46d250104b61e780bb017205ec0be812d1aea070c0258028825b02e404780bb1b2a01740b88dd7006602243f290ad20f2020c0bb81cb0c2a0f6411583dd03a20124698813114a1023e05d80b902e2375c0bc83fd079e30e4024804b1a6235d430a931d011e36dc02d899a811f02ec05c81711bae0ff41e78c39009635d430a81bb009234c403f8033078a020c0448c29263a1f941228db720f242b41ed83dd1d6249640e8846d09be38e470f82ab026204b430f87930e6217f43598497011e510a24bc07f0df2500424d8d0487fb05dc0be8df307fa35d412a804b01c611fc7058105091f124c68243fd80be05c46eb83d9009234c430a805f006605e4044931d0fca1f8c6db9079215a43f41ee8eb124b2074426f8e391c3e0aac30f87930e621c0471e88a913350f660b88dd705231854019817702fa022461487e5048a41e496d80e282e305ec0bb817d079a1884026848523b60fd4071824504aa35d401881711b2a071461c80291be6015c03b807b011234146ab87e50fc642b487e81cf093a22a43098e351c7a4fcc5a241718062020c02e80890fca1f8c85686e1039e176c30988bf03e238e468282590a02041c6028460817702e4041817702fa02ec1e7829107b200ac0198031005e30e42f1817101c6233c3f543d9852202ec05c83d907fa123c4d183fd0bc60f3c61c9401009a01240258cf51b9e34946b6805901121f9497990ad092e377a247c0b901760f641e7848f18720134024804b1bb61ba443d448f817202ec14883d907fa05ec0be848f2172233c7c58e0f1b1a183c3b0448f9b0a179402e848f0111233e31092d8891f4fa446743fd801a015c03f8079091e10c40448d85260633d21ecc291017602e41b0817706ae05f41ea83fd07b2003402b807904ee123c23f89c101c6091412a808918522664467448f891e36321ecc3fd052202ec05c83d91347271c6c6805d1345271e1b083571382041c13b49a38c66268c9f1848f891e33f24d1c36106ae27049f1827687b30ff430683d5052202e42f293e907b2016404488cf8fc645dc37088cb24ba48ea1eccced07b21d8602e88f48bcb020c07283d9020e18b43748d8d00ba2ff21fec0b901760f3c61c804b009201fc14892d707fa346c696921b08fe34d4a0086f319ca016461482450d690ff605d83cf187202e402592d700fe0a4404687e520f242b44f18eb110d60ff434c94010ec23e2c70988a50c3e091435986e50bc91d86a0c8d731c4e125e452861f048a023a1fec07f07aa486ca2f8e0f087242521ecc57d0ae615ac2bc90b3020e383a148c0bb01720ff41ec800d009a012402584970dda1d84a00887b0c1a4b5c90d925b0cd235dc69a862f0eca4c747248dbb05f6450412c88cf10e221d441e87d7052207441dc90aa919f486c75891551c8921ee0bc8d6d1a4a183c6ed862d0cc6231446590ad22ee43c4a0b93f88ec31bb4026804b00920f3c3b08d6d1a4a33d4307805901121f948bb90ad1196074433182b90c5e18b46ef8de3119e376a3b0c6ed009601243b0817910ea41e43f688c50112496c02c805b0c5e339c687830722d11d8637687610fca02323b0d2d7215a18341ee84df24b619a431787650bca346c69e81d105561c5c69c861f0ec11796334876524b618bc2f2921b0c1a0f741e78eb110f635dc6bd8d79119f1a64380861f224d21ee85684df0c1a0f140e8931d055604c4096887b0d7236fa43dc49b1a1e4554686449b82ee05e4527805901d21f3a24bc08d01720f640258049009a004c1fe80bb22ee232c24b849b22ee232c3f29079079e361491d8d1d0dda1a643258eb124b63674317861f1b421c04303449ba2ee232c98844979ada35a430686ed0c66198a1ecc3fd01760f3c05c817b02fa) (q (ReplayFast.packedGroup 6 0x190c3ca87c90616023a096c02b1959030601f8615039d0106015800502aa010409680c082ab001405c861700563acc357847f02f902e601583610ae60d5c1ae86f10f8e02e432386430cde09e40aa8005195a01b4037831327d2023e0bc8b79011e2ed20aac6f10dee00ac0aa40b98de21bdc01580b902fb00140aac10f0183324464a8491194102e637883570ae61f1c30b802b195a01b403893e906ae01c41b0806d04ee01bc0488691176a1e243ca817906ae0d8413b8b7906ba0c24047cba516da2eba015c17b02fa020c047802b02aa101c14880b9038a082c37b80c1079a476c0148077022d082e01581550522023c14d80b90c8e101c30b8083069e0d5c347821b0782097c03b84010416045a200c40723b6030423f840084bf101c0028eb30d5e476c23f80c08173023c015815505220a6c20386170106097c3788641092e0284347868b0172001212fc02b02aa0a44047825f0537445c1ec940484bf00ac0aa82910536101c047808304be03048ed91ad000a015c08b8075089220cc8bb843b005a00bc6594449a32a2f8420a8d88887721dc20a94171a9d0ff624e8dea84bf055404784070bae097c2aa429b9bee103c20a84191bb6383ca158e228523023c0aa8645080e458212fc34f06ae1e541e0820b82ee05e44e741558056023c1b0817b06ae05f414d825f02aa0f3c61c843b255609dc4e093e913ae00a402b807d02260d5c1b0827727d227544ec80890fca1f8c37087f7041646546d2420b8afa15cc2b5857919aa366485993051ab50556047802b0536097c1ec86f702aa185c6e58291000a015c04487e50fc641e4370820b00ee36248ca8df70d32190436e82590d5e0ff40f8420b8ae605542b5857d0af2023c015829b07b2372c1488cc504be001402b80890fca42b49928d710fd221543f186e10dee185c2248df7232a3624323821725f2082c34682ab05c60c9c3b2831f1b590a460bb817d08fe041c0718cf904aa01641488d6e85370554701829b020a0f3c0158c3909a2017402c8cec89a30d5c1e7802b18720d8413b817d02f6177401481c31d660a6c04791dd0c8a46fc26845dd8536023c8ee83cf005630e41b0817706ae05f402b807d00f209dc2ee93e909a2462c12a822101c611b42f1803301121f943f190790dc20f6c2ed81f11b49178e6a58d851bb636a431c91a68bbb19148ea44d18bba13446e78be100664f822eec17702fa35dc6ed80311852022412287e501c641e495c44d182ee05f437584d1048a038c23685dd232a20cc8bb8089092a00cc67a45dd9ad23614018886f256d13464d48d691852361214dc083000a47840158155000a134414d8057011e185c0418cc5005a02243f186e1022e01dc6c49195175a37da268c057003a37ac6648c3900fa01e40168d8d1aa631f467e8c771b610a6e002808309a24784002805702aa023c6628497005a02243f186e10535134687d8155011e10d4701429b80ae37dc8ca8d8900ee28820aac29b02aa00b4670429b811e00ac0aa825f006200cc14d85dd1f150a6e0158155006605dc0be825501c6121414d85e284bf00c4019817702fa0f648be8d6d08fe097a0aac05f0056023c0bb817d02aa13442f283d908fe041c071824504aa270c61488a48bcb13440aa83f7020a279c510849d1c1d13460aa808f0c2e1a6437886af01b21ac2228c01d22610556002808f0056055422480770c821a64378805f01121f8c37086dd04b24c5c6d244498c821a64378836106ae43dc002801b0c2e190400e86990c0e1bc41ae857908924414228870b0e3e4be489486b088a3006c30b8641003a1a6430386f1136d112632086f10d321f2c00241558bca017c04487e30dc20014047815509a201ec22486371c99112602f80890fc643f42be85730ad615e41fd84492166356c249851b1c1e114471144498922127467e8ce708a2146c680415580be02243f190fd0dc2001403b80750e620fec0aa8491232a36346a284510a3636420aac05f01121f8c87e800500ee1cc41fd80750dc21f941fb83c70afa05dc2b58d99089233546ad81bd235e4a5c225845102aa36ec24389eb0f9e0884a2d47318c6e18fc6cc45e580be02243f186e1000a023c04184970bca045c03b807517c2124487e86e100be05e46cc8d5b0c7e46bc1fd815b14f117960478005092e017c04487e30dc200ac30b86f707b20434268864700be02243f190fd219e270c3f290ad20f20fdc347868b043635ac95a92b128261e0c96f923d264a27846e944d187ee276c9f49316892f006c00e86170d321bc432086070d16125c36d449b83f209da24bc57306ae438a200c6f70bae13421ecc447286902e63ca8255044d00ae006800500960124026802b011e0d841ab80b90802191c24b849b0bca09f4106821b07b2017c3f5887b114a1cc44e148a5919a376a43dc00d000a012469a849d19c91fae6dd849d19e11cc6891817087b3372c6948d6f07b236b22f2c00d0bbf0414002449b801a001402680c10dee11fc06886b4892f023c006849b0009100620080b9001a00140478617092e00346c48d990bbe2732200c0b9001a0014026808f03d201742f291170e6210042ef93e90fd61f8c370919503e218fc6fb47eb8056022a200c6f7001a001430b869908011cc60068005009a02e42f29117011e185c39845e583d2) (ReplayFast.packedGroup 6 0x167c67047418e821d0c45d92749b870a746c890370f4a370a6ebc3ab03aa0c940fb905d0de208a2696d0332202049c6964dd3a25a1c6a470c5bd076a23826e7c3710f59372e0a7819484cf099c3da4dc3853a40dc1d587a7196d36fe32487629b771cdc35d87ba9b6f1c940ed82dc8af343a436685789ad702bc0c348e191c235ac6724db18b664d426d6ccd1121536a64e68da5a03a06526d0c9cd265606526cec20320b936361ca8d8c9b334ea484f8c069b2b1ebc82a8730847b1e9c11e83669b230e140ef872505b1363647888fd1337266c6684d3181c234c26c4c1df0e4a0b721a2c70d17690bce34281d50451099e1a2826705e5361681287ae9b0305ec14f90349afb16541be8d7d0309354e07f8d5282773e847b182e51f6d037609d80dc909f213c47e4d7da0aa44026bdc70d0f5935e603d820c9aef1cac16d4d75826a04ec0144d73875e0a743418d3d0e6a1d4469a86cd0da24c34185830d08a2449c01381669ae32cd418d8aee9adf0e1c8a148e18422238403b856a9adb17ac8f94d6ba40a238403d81a29ac30f8c6764d2186b60d341b08d209ab72cac0ad8a809aaf0d6c1a682d89aa703f40144d4f85421c2a6a5c2d905b6351602781e29a7b0a8438f90d69a730a7c0144d358e4a1e62698c5a1031934b638682de99b31d5c66c4d2983f203fc13d4d1b84f2346c13e424388ce11a41214d2587661e8c3ab87551a4341247bb83669a3701dc1074d138676343e0ea822a9a1b1a0c37c4d0985420d9a682c3cd079e11620c8c15b032134062f785eb0ebd33f61b39049047a181a67cc04d07e933d600f816a99e31c143034ced88c611640399084841301c41044ceb8b6a065a673c2bf06cd33962de83b50f91338609f818c99bb1b643034cd98eaa181a65cc54b197133561c7883699a321a41de4ccf8b62065a666c393032d33261d68366998b056c661c5b1032932fe1c2813f01c2063265dc1db046132e61f08510996f181c6598203061532ce3a687530c0d32c614e8ee0995b07541184ca18d9e1b4c3034c9187324272643c03b25e5277e2cf89de892f103424b447f807611fa148c63f05210a3e10a828e98ef017463b4c7d86e24f52239c37908e530e620c942693c310644f04c298c2a4a52610c6312545307e20f91ea980b108c76949db8e4e276a5ffc39f2701233e2cf88ce8fd716943f5417d8c1605f20aac61302a928862538a2097fb00bca0b4be18c3650725e9c5b726ad2ed61c2935e976310bc9104baf80764bf25d6c06924ad2e9e01f92549743150c92f4b9780c646aa26bc3cb09ad08de0df8236901b0de440649cd8b6e27324e0c39b13811cc61be8730970700fc95b4b7980d64c5a5b6c58d27112d7621291b8969700f47584b4586f64e7a401c051100522a603488a889df188c2774a3980a648d24fcc223264527de2278f3a93df014c8ab49eba70a434480b49e38b0a12dc2e4480d8b2620324efd18b0c4607944eec13d0319276e14e813f184127662db88f12042406c0cb89cf84ca4ea24e6c3a10f6d271e1be85950f9a40940c2935d2201270e0fb914c938316bc99e49bb8e9a1d4c35049b78b720ebc3e249a38b32130c2ec499b8b6e408480d819505d21eda4ccc5a90b8d233e09f87270a1d23361c2817701aa40dc2b4818c8ae71a142b948bf8b4a16242e348a58daa43a243dcccf199a15fa43bd0dd032920fe04f8035107d21be2e387f7a1a21eda3f5c53320791f3e1d593288f970dc49a547318b2a061a2f2c3b30daa1f0a28fc51f1081178e2da87c50f820e3435d935b032d17763a791d68af30ed42de90e90f8a1b448eb457381aa0e240ea8333208a08c41ad8091012a0b5c09a91368ad70ed479e44ef809609540f3448188ea12042bf44d18c3e50e224bc0330c1a18c404589010fca1f8c83c90fd07ba14dca1b448f8062183c480447f89da0ae4099444980ba497221dc44f24dd1006038821d11d10d76263868e869f190c3c48690853701bc85d42918cce466c94b428f80e2194497b425f8d32082e32586da839f187c8c9417d8c5e1d9c332415585720742096c4f105722efa058c3e108c5028e3b986648083183421188f4805700ac656804100da441a020c0410162028c039815507aa045409641558082028c03981551bde34046e9812b0926381a0aac0b1014601c4048806f00e604541ab836104ee05546f591a91aa6146c5d74155880e10442148cf91be6125c24a8df6825b04b46f78deb083a372a096c12d1ba610446e7412d8816102470340b18146024c0488a92808304b402080730145010609680a3022a42dc020815506c20d3c1ab835d02f201c40368277039e36246f58cf9243e0984376882f02fa20f4147828d0c42462488691db048a02c428181e303ce087c16d41cf80da344c0aa8041022a0d5c038836100da09dc037805702f205f41e3840d0826373c6c68d530c4244348ed81bd243e140c664882d24f234b20bec09114710106020802b193a04540208df30056327470580a300da123a0aac02b223632b2047c63f00d61b8489981f0808300ac04780408173191c10d92a6811f115c65640418c2e00ac05c80410c8e1a3c10e8cac808302e430b80410c82125c050868f0d16001412a8795021e089a020c0b906c215cc1ab835d04f20104096806d00de4fa404884ef0d26))))) (q (q (q (ReplayFast.packedGroup 6 0xebc3e443ef8c420fba5c2c62119f12df602182de96f72df45c2831b16f54fb61d7875525f142368468194a78716ac9e18194a7d30b9485f4ce7a7d214ec2a08b20858f0b1c6734f8f8f460a747c753eb951e2a7c18d8a90a7d32cbc2998b26a7cf18b433153e586b60d3416f4d39a09234e41b353e390be17229f0c5f70bd61caa9efc7cb06e220da9ead02527394f2e2d58393278b17248468196a7472d5c0cb539f956e14ec558539b85062a2a9c5c5ab07264f129c4cba1165e14e45884d7785b61c0488e8d7699eb005c67a53818c0617e43af4d99a036408411c83ab1b31319e93291bd19891c7638e8c66a6eb0d243e2506da09e1eba6adcd5b15dd05c68368170a6e3189c3964c418e2a31029b5cf031e0a1de4776535f865a07dc92387cea6bb188c0f34db7866636da9abc59f0a194d566ef816a99e3410c678857ea6a30724012801b02ce0c4a9a6c29705eb0e6417a4b4182e605d45a0533d8c3e1cca99bc15b227934c61c48d3093bb167c1c480db13b94cbe1c092cea65706349788256a2cb0e6c8b25275875649d2620c7131881202e14b880aa653013c12b532785464c42991c4ef04614c761b887ae85e3096c17851098c9e4422279c3d709e54c6e40a9317846a0dcc3e953138bd6188c8305311865a270a967c3a3259d36a610e879e83af0eac0fb83a10b6e270c6d4830a81bf075c06f5023a046497a982c32d06154c0e91a88149c8b19ec72253018c461aba405c3751016499297fc59d0afe11dc28952fd872e4cda06fc0df04ad4ac61d492b0a4df0e9493752f9854a0c2a979c1f70756378a974c1f7075641726d6c3951b59137626e870a920b0e6c48282f690cb0a5c43252318f3e48c43d052e792161ee28d3c3b10bf6180436d91a690cb0c5c43252e38f4a0a9c1b352dfa042406c6cc40b18d12152c05851658b5e459296dc7cd24c94b56932905516d9242e1be890312164b4e91a8cd0a5a3070c0e28228a59f0cac1e0480b8262202a964c633244d40ce478880706ea40cc158910084cf099c47852c7872a4b1618e83bca57f0bbc4e652bd90c2406c9b452b98d760a0295bc23303d209da958c33507814ab6098871705794aa63228606a54f0d2c18652a58d1208ba951c0e5029e4a6e94d87cea0330e8c3a89018a5370d6c4e1523586fa48d294ac54b0f4144f61cd8745227a2702940c70d0f310bfe17f8276a4f70a9493cc71d227149d6810901b1b420d6c6cc526f8472497448188151b3146e68dc857521cd413682688148e471c8c38e8cdca4d31c8c3d0526586ea163c0988184a4c71654098939aa4bf0e3c1de525d86fa16546c24d9987423662662c399198949664789066a4af0ef438690b6a4ab16549a69378a47b0e6c9b5523b8f9a061291cc053247148d63e690252066393615b910085eb056c2d882f526ea0652635c6190e59202e40582bc98cf1c8c3034c558b2a0df4726873080970f4c1e6850a8093012c02482d6989f319c6278c5498cf319c635873d18d1319e39d874518cd48861ca936a99bb1b5c66e520f8d32193436d52078c1e07428fdc00d028947ce8759192a3df0b6c02782d8a3d7010c1134fc18eba3f028f0c5b707420652603c3a1180d4766370840724f5475e8c9804505ad2e0e2038b829ae335c457f51d58ada068a8e7c4931dd9032e11f80cb24d946fe35d80e504f546ee2fe85f50ebd46e61f09086a36b058c9c951b38c3e1ac28d5c1e105b946a6328875ea10319ac8404dad9b5a1ee28d3c1c7038a09e28cec201272601d413d5133870e1d0c09f9132a3374ea41d085b726a9464e16b911d03c545f60fd827aa2cb1d143dd51578f4e46ea850c3a5214145560b181610051450e8a0807b04ed0bb61cd85b7139a0bb40ca4d098f4a34228a0c27d04ee22ee326820e8e1f1c3c45d40dd8b420e1c06e46958e021a543954a33946628d40145133a23a4bfc16b513191e21eba894d025269536862db83a12042406c6d05123875e4e8a88ec2d70c4e0b6a88dc70d0f41445e1d6830aa20f01f40b54cc9853a3322881cd8510290d1e40d8346a1ef0b643118d4aa1c70dec9a550dd92121eea830c229046201c4848424384860d9a424c62320c1099e1cb901b1092099c42b50d78ea20c3285cc6830f4142de8189100a1570dfc76b50a186fe0f0284fc64f0eb539364088e4ca13b1b443e150958aee15a42864e418c823902840c6510f3140f640483bc9eef1cf47a3c4d510ef16c443b4f3d80da01c413b4f3b849e0b62771c3f525d6013412b4ee1874a0f0276fc5f90bfe1b6a76bc3a9078136a639b814f1b513b4e39c8bd29d8b0df48194ec19dc60ba47624da58e3e353a629c3a10b6e36949d44c4f98a61ce46274eb3881a3a226f1c3a11bc53ac619783c09ca30a741844d2d86fa34b270bc0af1c2d36561be85951b29393647e87ac9c9323c480d89c09c8b19bc3034e418c861f2265fc59f197d38f634691030c861f0a71cc12705ad38d6321875a9c570df481988112715389e2d883a11382056c6d24e23873e4da270fc2c506cd385e3ef87309c270a743a8830a9c0f01bc0b54de3847209dc82e80e50d76378c6034dff80e2468a6fdc27d04ee19346f9c071041d37be118822900e245026f5c07123dd378e80e93a89bbf1d449864ddb89d23eb25ffc5af17fd33861d890348e87) (q (ReplayFast.packedGroup 6 0x190c34786e523ba1bc43558e5f1d4a4e9c4d4824b1ced0d76203868f02760fc41ae841108320f6474c435d9d3a10542638ff8827704ec74e840f1fa504ee20584191d0d000e3c48003027604540f2c1e51fa610247fc41e587ee1044a49416fa8fe3e4209dc0030c2e190c203868f0f1204ec7e48fe7083a1bdca49413b8c86101c92040038c2e190c203868f07e2000c08786ab291a1e0c7f786170c861a3c1f883f3079a01644fc813b056a184c75c803709be1d9495a882511b61c6c37d809d00361a8209dc43b1f11000e08787890c86185c203868f07e2000c75f83cd0dca04ec7d1806b0de21aac80389f91352092c7c8413b838a26ec6f94003880e10448ba878b0c8605bc7b1851b00060b8c6f9813a80071e0c3c5861703ca3d8c80080590eca01a470d8e1d063e214c42890ad0dc21ffc453815f1f42000c94492b51f15079615581e5290105be30b83f10c860d72043c02d1cd5016604384550f161e247dc8617080e05bc73e842b08323edc7d992d9255649249608eb51dda3d4c7cc802d00b2320a0b7c43b1f6610440958fb6810f11543c587831f7e1e2430b80871cfa011c4fb844f08760fcc7d9816f1ea601bc2238223043a3dd47cc86130fd2046c44d8eb5253a207c37091af113b0b8c703489b88763ecc9658103239e3eda3f4cfbf1e3e484c0aa84db02d6207c31bc2e30dc246ba223c06f089e48220b7c78b08aa021c73e843b1f66185c3c48fb90f063efc22789f7008e190c0b7868f013a01b477684c709263eda0b7c51b044608747ba8f990c2618fc897887910fe42b441a929d172e3ad40818eec810f1e2c0b78f5300b6227475a802d010e1e243c58fb902de3d4ca4d8fb30a3611543c18fbf0c2e1d943f187e921fa226c89786670a8a3e6431b93151f7a111c34494971f6d22763c5949b1f6611549658fb7239e1e2c22a87891f7205bc7a9949b1f661e0c7df86170eca527c98a948b281e2272a4fc78b08aa4b2c7db87891f7205bc7a9949b1f66146c3418689293e3e648f68fbd0dd62faaa4fd12f293b503c43f549b88aa10d4a4cc64322c14c5626f84ed07e6014478f416f88aa1e2c0b78fb3086a49220b7c78b00be4c540b78f98a62b11543c587831f7e424c34482171eea184c018931523b63ad20b7c4550f1652643f186e10c7e1e2c5cb91af16f205bc776549980be526c7db92cb2931526e02f84931dda0414a4cc1811d69522e28d854488ab1e2c7d687891f721e0c7df84551cfa2d7443a87ed0066522c6ed8f99010e017c02d8fb31ea6492434490929bb7017404444558f1611546ed8fb6a92f47b48e7512f8c7e44ba6edd1f51f66124c0848eec88ab185c32184551bb6525637b868e9bb7522c3c1878b0f123ee46ed8fad04463dd45d3824b02223ad2a45c78b1f5a1e247dc8643080e522aa49cfcf08163f82a48c71b0bc24a5a896d12d03a1429e03990a6a91f49744814ddb9bb63efaa46c073013951462d494512719522e20584251cfa49047d954898b2e142a2b3c5750ace142aa43c5970a1652162b685d88fef16a43fb54838b3a142a0e9c1d307bd52067c59001056a3eda8fdc01923f551fe7c4840b1ef946f676291bd032951f62d48371072a172445688af1172406c8128869271a1eb41de87370e1a0c543ce547b86e2266443788af1172409443488d39b9e1dac1de48b391a622caa3cc3b30f8551de3229160a8eb152c3388458a8e70e849b452c586d64b12a38c0ef26b551be2d2853b0b8d4e565b687192729384e1ba81849b630c9c7094d73864e35ca179c33305e5125e02f8496987300c461c4191873206424edc39f1b6113761c389da82ab00ec0aa42a7854e1372415c06b105521661b88858911716bc445485d87362172912c14f2449452e03a914aa3ef19cc8fb480580d6201247fc06b11fd51b62c39082a07b0dbc81e52e382f64b8a4ecc39113b1434e2d490d30b8d2f3e5e68539179d51ae5898539166151a654b853f1525519ea1293ef28cb3a0c20f8e9aa423150c908546385b249cc16b546186f61eb25a9c5c7115a22bc80d87cd0f66060c5a9545f9b1a4e726c2c3711b09005e00b800d01c540f681e8186972716a42d585a51725517682a939c91cf0e4c473545b84ca301aa2cc8af0b91515e84685c8a8ab194c3034b85890a2e12a13d4251d06509c74d540ba816144aa29c5750ace143aa28d3e312111fde3fb85c8a89f16a49c6544d80ba425aa25c7270a25047e08f8144a893152c230544788ba0f341f18606a88b0e5486a544386b60a7468d543da0fe08baa1dc011053e04e48c94743870e1d0a768c4db1da144e61509138a86b109c7e54cc982f23322a17cbfb0a862f7aa14c36f030d5096a128fd1081e3f8aa13c40d1d15509620d84271f89508e31186b6a83b0e849fa54198c32187416c54178c360fca5adc36f06da2d6aa09cafb0a662bf2a08c5850b0628c2437c5a910dd50362f7945ca7ff0b349ff53f383864fcaa05d0af05b9012602480e2a813034c0145407853a0ebc18453ffa15e4ffa768c29f1da150162f986010d6d4c863119320a80717aca1151d786b60d348eb5401a12609ea9ffc2cf0a254ff639482d8a2731c8489c42d59472143416a850aa7f74f5c35b53f98e42352a9fbc38505b533f61c28cfca7e7071411353ef9fb63fcc20d8e9299f3) (ReplayFast.packedGroup 6 0x181a37dc0450f4e15ec3d283650ae215a40e186fb079e1ff431491090c0e18ac32587f51d9e10c43bc876f1c5a462472944318cd2432c37684311c211fd66e287f502fa36d48c48dc08ffb1e9c3d187fd1b0636ac319921b24b636f4372820a8ffb0f3c3d3857b0f4a0d942b885690386188c88486070c56192c3fe8ddd1bca1dbc86547fd8c1a486c332876f1c951bee02287a70f461bec3fe88211b9220946c387ff24b6192492248259c0a37a403587a30c1a496c23f88ed0dca1d9476a8e5c904318c43198d8a8fff362c6c38da30ede11fa3fec0450f4e1e940e183cd0c52181c31586490ffa360c6d1876f0cd204ac3768d8e8ffb1ff43fa87790cd21bb43ff91e5025637b23ffc12b1c311fd66e2876d0cd21bb43fa47fd8ffa01ac3ff8db51b8a46240be8dc08fff3b3c3ff87e91c5a1bb484b47ff889a46241f88e5308f6425c3768e148ffb36bc6f88ecf231237f237dc36306b209e437d8daf1b1637e431c90cb24363b3c3bc8dcd1bfa46246f846fb9c9e18c486586e92436198c304860b1bd21d9437486fb0922098c3fa87790fd211348c483f11846385426185548feb04ac6d947e98256382237dcd831b3e1de48c48d928d1f1b8490f8d9b093a362a2f3cdf51bb2103c64f45e18c1a182c6f040c18c7e2e5c81380c08bb70cc477044fb896e51b223fc60d081a4562162c4e90c221c6a08ec2c5023911563198664888f16748bf8512887716dc1cf90e50d96206c86e42ff86b60bfa1ddc3950b0e51ea1aec6c121a90c861bd946c85ef16ac2c393c4846f16aca3642118c2e190c347414d8f9a409442f814d2201074e18d925e83430cf4186416f8c2a074a004c385206a08f436e400780de480a001c7890006001c004816f0342087408a8fa083431e2400381a1027704ec3f48e908343000c3c18059080e1a14003816f0f1204ec22381a1255608448c78e7a8423101c01984250df640247d1931f219e1f947c890ad256906867ec8f9b1d0e3f2486792ab1efa3bc4018931f10424ad20b7c789000e05bc0048fcf080e045409d93531f9105be3b287890f06016400180070012068420384250816084492481e51d223fbc111861109d205bc01f82b5256a207c41286e111b61c6c2f08b9702163be2108c7650f121e0c02c8003000e00240d0840b084a101c11b82110446115211bc7650f121e0c02c8003000e00240d0840b084a3fbc80090a71d4d08463b287890f06016400180070012068420584e9042205bc7ae82b5046d08463b287890f0601640018007001206842748611084a084401f82b5256a08dc40f88251ec61b8446d92ab0e363b342f08b968423101c32192411ced06860f484071fa640247fc81a102763a747f3924925561ffc37d41a184463e4401f92b5103e1b840d092491fce18fc5cb810b1e0506869f48f648013129c22391f503c9001e0018789000e002410881a11f450846108841105ee31dc10e8f9c85ef10ec21592c11cf508467d081a1843a4b0463b4009800e000c20380590c2e1e2c3c187890eca0bdc63b8047044627dc1f984df0b3a06848008f8b29023f843098009046e3d8c14d82e3235e20b4856929d021e3af2004d00109be1d9428784db046e002444e8f6283431e2400382f718ee27dc30b8407008e0fcc2ce8003044601643c181a120123f9c7c886130422207c37091af114e0b8c7b2829b0a1e136c7034211a53a476c75f41a18f12001c17b8c7713ee185c0018223042201643c187650822101c7c48fef056a184c1ae881f0dc231dc02383f309be209446d871b0bc24a5c7ae88550b3a068428784db113a0c7a0d0c4071f120ad4309835d18ee011c1f984df03420c821aed29d23b63ae20d0c81f104a1b8446d871b0bc24a5c5cb8f5d1df206847c24321880e31dc02383f309f6120470d8e03082238c217bc40729310a6637589a8846f0b9418f8851046e1b8445b423790a6214446c86e12921084600387891c6638742158411195e47d47024007880e52640034087806e092ca0a80870fea176c413929c800f04543c487830eca01640018685000e1e2c20391c5044d021e5cb94150fe620ba004d0ed235d001e9658407043a433c44d835d000e01441ec4007810e08440038e691cbe00d40aa90bf104a002419040078062001c95a42119d3a3f9c799805f190d00261c7882511b61ff440f861303d21cdc0038cab1cd2397c1dd84ed08fe092c38d800902320a642f38e7305ee08444258259046e1f4a003c82722ee20943fe8c391e5a11fc0038c8686bb402475384191fdd000e3c4800306ba011c00686170c86101c34786f7080e428c63bcc7719063f9c20a8ff8990710642158fe098ef3a7474c84111d21226e73b8f9108323e221aec003001a190c203878906ba428c0f2c1e51fc23f2420e8fe686bb185c32184072929021e15982b51e69000e30b8643080e1e24001808706ba11549a987e88fff10940198fa318ee3d923f4cfc9084a3f9a37dcf03084a3bc222ad3531d21111e2238e871d3a107474c4447888e10ac2128fce888f3f4c2108ff8810f1e24321861700060d74203868f07e2111c74e8fe725823e8c24286f11d7e021c8034447880e185c1f887890c86000c1ae868f088e10ac23d84850de23f8475e8fff258200b47358fa0888f3a449608e7b249239cc033861707e2))) (q (ReplayFast.packedGroup 6 0xd641af8de9081e28941858e5d141e1a2450482e71b4d283e1af835906161e8c6d382e71426283c39c8d3a944b37a420785690aee35243c187890d12142c5128e3309d2395a6a4c7a50f461d6269dd253225d348e0858cae9a331e9c3d283cf255130c63d3857b06ca15c42b48de51b9a0f3c8844c19805a00bc65a4c1780fa10cc8524c158eca1d9c4288dc10a024f82483c05d11bb232c8bb87e890a7363c6c3922d1b15082e3d387a3041520166f88dd51c4a192c3fa47e9884e48aa388ce210836326a347c36306b209e43d18d8b1bf20b9c1318c1918261ce460d43119c0a087e6f4840f195d07b60f68c9b1be2103c6ea41ed83da323c20c8dcc83db102c2128c928217085410f810b080e07b4483871106221a3c1af83590612101c02283630f4a1e8c42987630c520fc43248279100a1fa46c58d511bf237c417286e904c610a460b8c131bda130c29c8c14900b36d420b8dae8d1f101c85e88dd0fea4b748c485030d1e36bc6c58d3b1aa11a3e85e88dd2312104c3478804916f1d943ae480586be192441083590612201446186e11862360c6de88b7232930c66d3806b114e46546ae48dd9c0a10346f4489f8a0a1caa402c7a50f461d743b187650c9215743304711920e07b40858407043e08541118e77104239f438888db100a3814203840d1a9a361c6d58f8105ca149c3b785d71062457c2a7889f1a4e1d1c28286fd1bc12016700840d1bc91c4696e918909be140c3888dc51b46358c69f91a11ca51c461a8835f05b620841ac83090e22360c6a48daf1a46370408c876710091c4641087111a8e362c68f8d9f05d2149c15b8c308e231dbc17387111abe34646a8860b056e1bf446e91ae8e231dbc7c08831113e1c442938d3b9bfa4684695471185ce457c61887470e2234ea73ec82106be0d64184840710a61fa46f892dd1b5e362c6a88e01189a0b9428e915f18a234ac284879c9cef042c20392709cd318a44014cab9b92320e3b78e5c920f042c2038e79120d31363b687791b89241e0f688390215236e46d8413083e373246dcded081a37423f4c41708261fa2429c853081a105c6ea48539be2108c6e648399c0a209620986fb822a3872347c60b0bc204ac70a4639851a20e441e86e1118e2de4330860b1b3d15763748e4e83db088c72141eb8f4e1e8c429410b8446042c0f681eb1be907b60858223104a1b8410a8d970f4601ac31f8b79235e46545cb825905c6320c8cc8e3683d7042c11188250dc2087c6dc82151b2e1e943d181eb1a0e09840318b9703da44d431582e30ec638fa0f5c223042a087c08583cf104a1b846dc8d970f4e15ec1b285710ad2070c2ae8e370c72098c0f7862305ce442471f410b904a1b8410f82150f4e0d643d1835f03d60c240858633243e1bec34787a50f463524674806d120e358c46d8d5100d61d8c8ca86491ab9241e6aa82e723ca07bc6a882631f06357237dd21f0c661bec6a48ce9120e358c17391af03de3544131844126123572483c7a3217a35440358b79232a09648cc8d5c8df718cc3d387a30d1f019c94b918703e246546de8dc504b21ffa085c21506be0d6410f81eb0612209487e87a50f46351c37d8d8b1152368c3b186490d1e366c67784910216363a37dc1eb042a351c10f8d8306be0d64184882511be0d8c37d864f0c96368c13c8d9b05d2241c76d8d92920f11046088265120d1bee37d8073079e1e9c3d281c30c0e189c6cf87751896368c17486fd0e8e147485184411b25312e3d287a30ec51bee3d287a30c5618bc3b18da283d7085410f86fb118a41e40f5862b0c66312c41041eb904a1b840f58c4d243e32ac6414e5f8c9e1d8a655c6e1232a489c171921f0af61e942b885690f4615dc3b18649021242ca641c21f190604246794c83904a1b8489a81091a2131360f58215043e20941ac835f189a32ac417830b190520be3d3836306b21e8c324882f0dc532ae34789069907085414d8d1f1b16087c6c188250df6231446c907921fa368c8d28d9302d2026c6418d870c1a00f41ee84df035a153a641c76f25ba462426f8d9f0c161bf415b871a989b085410f8d8306b20d7c46d830b1b461dbc14d8d1f189a361c21b8e78989b23944258d9298970d7c1ac8215043e236c18583cf0f4e1e940e187f50c0e361c3138d9f16960a6c68f48db879e1e9c2bd83650ae215a40e18623221107ae0f588db0136492246dc8250dc2312c08488da989708546c58065120f042467741eb842a209437081eb0212236c6c5806519dd236e90f806b19f522de6d7806b1b05226e6c7806b1bd907ae08481ea8abb026c98441eb8aba08541b1835904ee07ac04d8ac083d707ac45b455d86be0d6410a821f0616209437087a706c61e8c2ae8277113622dc90f826310a6342a45bc7a70f4633bc13288531b3515761e7835f06b2085410f830b0f4e0d8c3d281c30aba226c13c889d8c96188c303489b813630422aec2150f4e1e8c12c855d1b46098c72588538c961b8a2aec35f06b2085410f830b10961e8c428855d01364c2462686cb1b3521463b7876d1b69157604d8223042a087c131835f06b20c2c42580e507ee1e8c6268c4b0f3a1c342d989db1206241c81287dd094a15743d4484b888249c2417c10904ed20961118215043e230c37d8e428fff192437147f58f4e1e940e183cd0c52) (q (ReplayFast.packedGroup 6 0x1e9c3d283cf28a9084e2c3947c82171e9c60786af04aa11b463c803912dd02360858caf011a028c10b8e42811b028c3d387a5083602341e686290fea449c32882131202320c3d386690dca1bb48658b771c21240620d92d68427028c04687f50ca21e9c3d28629079a449c029841b042636f46e286e9182a19a446190fd060a12446da942b1b65023605182131b92347c0468e570c1a00cc02f87a50c4e1fa448087e50eca41e439584df0415023620d8631293a50dc68f8de10c4e028c20d8d471a9a358c6f2876f08361e943d1808d22ee232c33490cb0dca377476f94389ac71e943d18651060e1d8a6a3c7a50f46146c4548dd51bca1e148644d1f883618c405182131a3e36ac96b8ece9a3f028c109841b00be237468f4d238f4a1e8c8644d1f8c623b3c6e440a38146369a665c7a50f461e340c04c218ae20f340e186290ad21e9c2bd83652212368c2168c211b2633dc2198e691b3e347c0be802f119645dc04480572149308621687f50c96366c2b883cd038618a42b487a70af60d948848da30eda4b5c8654a09941215746c74a0999ee367c305841b00be1fd402984911842366c46188cb0c9243f48bb8da3115202246a3802f1a3e0b342819144900b1e943d1909e887310345a543d98f4a348a110c7a70dca1bb45bb8c968147042c0518cae8303193c3ac41078ee643ba051ca0907b2041c416907904423cd450481070dc2230c051841b044220cc8bb805d030218cc3d385e10cc61b9421c817d100a336a21cca09020e1b8446180a3083618cc33186e522b21d9402e83d911ea20cc8bb81810f4610e4665875d0c920c942778cd699971e9c66f880584aa303a21cc7a70f461b6c6a48e4a84430f645048107106645dc37088c30146106c21c805d030208844688cdb1ac613ba110ca090af615c42b48577100a088466584ef10f508863b287f507ee28241ec82210f460c940ea8d630eba182c3b38655184250fc70c4ccb8aba332c610860b09de336a665c4ef1995201650491590cd2182c37687339c52157470a44398c521e94167873319ee14247de8e328147041c37088c3106645dc4169079141218cc1ec87a50872028c7be83d50c523e6c167873326e214243b28fbd1c12201421690ca9f7b2ec46a04f9b8fea18a41e687a70af60d942b8856903863ccc3058e771bfa38a421686ed221219a43b68e528147028c7becf350bc201747be87e91f0b37843b98dd49efb18cc22a8661085e109c37488049e6b1e9416786270e66137c6f4820b8c1a109c8e440a3894e1e940518e77059e4dc43b2820b0cd2101c8e240a38c661e9405182cf26e21d941058660814718cc91691c51bfa37c420380a28873041c37088c3106645dc504863307b2070c67b8439079a18a43fa8f350aba3cca79ac05d0c1639dc6fe842d030210cc8ed8cda9e673ccc216930e9e671e9c2bd83650ae215a46f68e152212192c70c8e110ece241e374866088730f6467b81070dc2230c41991771412178421c8907085a109c6e849078c66198c48386ed1ba1241e02e922a88730f6467b81070dc2230c4199177105a41e402e8a090c661e9c4838407087237340c0803312de331c236862304aa1ada483c5e11bd2109c8e4866509be1d942eb8556820f01745048107080e10b4217842708363ccc4834eb5a43e465475a4f33a43e465475a855d1b9a284c6ee4eb59c2237b49848cfe8abb014ca15420b8dca15741058e049cef182c70a922d1bf933de3d282cf0f264dc2483d1951009041e50483d9020e241c6f480331449241e50481071cee241c02e8a09020e232c8bb9195243e18cc91382e30892096467b8eb5230e353403a90bb011200bc6934eb59bba1e9c3d187ff1bc939de2f0805d232a18cc91382e30892096433186650dca1d9473b817d1d6a00cc6ed87e520f21c4c8e44eb58f4a1e8c6f290531bb939de3d186df1c8d289630687a5059e189c399937109be1d941ee906908a9041e02e8a090c660f648ca8107144a38443768e77059e0b347238d370c1600bc73ec663228e376a73bc05d232a18cc91382e30f4639dc725808d116f45dc46588b70cd139de02e91950f4a13bc66b818122ee232c0be86691c8e1d949b84d638c521e9c16781d519b6121435b4a2594120f64319805d244e041c3fa8649144a112412c808d1a7718cc3d287a30fc645dc87e88cb225e1b7c37286690cc61d9439e860b1a46394a512c7f50c92192c90f87a519f638046f691870dda35445129177119605f43348dfd0eca348e1679370944b01d402e81810112331c01780a5263234aa083ca09243e01748ca8d23119645dc0c08107089209643d18a24820f342c0838cd69a4701748ca87f50c52014c1e68a0907b2088408587a70af61e941b285710ad2070c6918649221237e4a15847b1c4a1adc4688d0f1c8e1e1c9b84d238fea34ec3258d229a771fd491686549a471fd422482590f461954512c6f30dbd284e3d3836306b21e8c325930904ee1b8a504c3d90442390a347c7f50c9638dc122805d135248b43758e0c87b3042c1178d231b92042c1a8835906be282433986430cea190418583d907821a3a507c7391cb91a3e5888ae706362bda1ecc35f06b20c2c0e1861d1a320c441ec868f1c010f6620a805307b23872504c1c30c3a34646918dc90f4e1e943fa86071c0a) (ReplayFast.packedGroup 6 0x2f12428cbd50e322eea21cc31107ee226c372885111da10e47108c7b08bd10e6476885111361b9431d83110146023467b84531bd2237464f8ca70c1a1d9c32f88c520f210e463f8bc58c46320246ec89b1bd20c44721805f0c76183446e8c9691db21444768c1b1789325e37280a30cc5306e26f92cc978b023467b80a30ad215dc3118c810a262c22476c0a3011a23b46aa852717ad23b66ea889b0dca0c4471088510146023431d87a324b62f7c5eb88c30e8a1b848d78bc505f2364a428c89b0622028c04688ed099a388442887370f3e2f72476c8db1bd2226c6e480a30c761b9492d88c321fa22a430688ed119645dc60d849d021a345260dc0a3011a393c6b38da711ae47b46578c1b245523b603588ec98f701146ea860d0c76028c2b485770fa2142c71487670cbe2314461907921fa10e44548d2f25c2355260dc08d00be01a40328d0318f633a446bc04508a645d244dc89b0622390c7278de90c1a028c04687a70f46462c31186af181e338c236824500720f6c43688710dc21fcca0a8d1523da1b7c6d3825916f1226e46d86e911b638cc046889b183633dc46b8bf698370c4404683c517ed226e188889b0bd6236c31d8737014602343b28c1b0bc21e6432f88c520f23204641ce571bd210e46a04c81809e4b0a60dc765113617ac46d863b014602343d392f11bd23504306803d0cbe231483c83db08da1aba509c04508a64a3246dc3111c85226e311889a91af1cdc655489b83861e943d38607011a028c3d386af0982269a1e2ce430ece395a188c61d062213041e24733811a1e9497890950e551c4672392f11a6d0c46388808d0c3a0c4405187a706c61e941ac81c3134e181c32382790d1e369a388c08d0c3a0c44727468f84c62ea232cc115195d179e33886068147101c32c80a3215e1a3a1e2c7a70dee1aba188c641260d028e32c83c5080e028c96e831083db02342bd85692316121a051c659078a0c440f680a30cb20f1420391ad238a1c446498ded085637c20f6c0a3080e02340f686932316179a388c711192e104464d4711882a1064704468f878a0c422f3c08d0af615a43558a390dee121a0f6c0a30cb20f1404685690aee157491c926703d915761a8856906be15dc393850f0f2a0b6a051c0a30cb20f142f38c9f1bea106420a87110aba3832051c3c50cb2196c0518c93082e103464d855d191d028e1e286590cb6109c20d842f0145196e88a8c97083637b232cc08d008a4d8c347806d078a045400e87a70f4a070c64088db0cb237b467d8df50c3a181c3208a128cb31a3c1e281151902236c32c806f00e201b400e8407011a1e9c3d285690aee070c39989f90c3a091430388d718361b9444d93ff0cb5226e33585528cb717ac46d865906b20d8c13b840706be0c2432d84091bb235341a786411135320608a868f078a101c0468a39215e306e1ac836300da01c413b87a30d561b7c46b8c159bda33ec509c4951bf1235e1ac836304ee1e8c36f88d719fe241e2488d0a91af1e8c36f849d0926384244dc8d719de33cc44d8d1091af235c6c18da31b36149c17482651825235e24e8dbd1c96226e29392248e6737642048e0c8d1f101c6a3465b9c1a363c44d86411352384232cc6590cb637c42048e088cb710742058dec8cb337346e884111ba90f1620383c50cb20f660468c82878b0f145bb83d91bb218265bb81c30c5209546cb808d0d1e28e21ecc3c5080e10b421786090cb61d9446b87f5120e1dbc3b38c1507b21cca483c571079e070c2b487a70af60d9431491091c5a157470c48d78eca1e943d188c103023792460c7650ede1d9c6d583d91bc1214e1e787a70af60d942b885690386377431492dd2212140472587671c8d196e1e783f7011a1e9c2bd83650ae215a40e18de90c5248e43fa92dd04aa4424155864b09be214c32d8e111c4a392c2808e470dfa1c6c46b86e1230e0ffc6ae465b8fea18ac483805d11861b841fb922d1d6918261e283cf07ee101c3d3857b06ca15c42b481c30c12196c12a910910a637a4046835906be48e496e8e77059e1c9c280830b1b6a38b439fc2e7179519661e28b77080e023464f8c8f147248e485792dd0e7e182c32c865b194e1aac3938bf68e7f070c1e28c8f0c521fd43258ca30ae20f3c2b487a70af60d948848ca916ee327c39f922d192d1cfe20392dd09be1fd4315808d24720aac21486e71936140465387670dfa1c6c46c88c50cc10f161e787a706c615ec3d283650ae20d642b487a306be070c1e28a130c1a109c31182552212181c315864b1ab2015c03e807900e63204189828118f632246548ca305de09ac0de8c13183607d4362873f1181356650984270386188c12a84070846107c6a38c890f4a1e9c1e786070c9615c42b4857b06ca44246548c97193602341ac835f07fe320418982ef1a3f328c644836306b2347a6a3c08d2521018e37480631351284e0468b771426327c2038c8380e64a425bbc1c30c3a3462509c4250842101c046836306b238347108b77199638fc1ff8d59190614546cb82ef142638dc68fc27904c62e92641cccb06b20d7c8c7831296ef101c1ff8db9011a0d641af8d59231e365c18492a092df1e943d18e5e814737c42ae8dcc811b02340518e049203016c3f440a38386028c3118254855337e46d78df51c021ba43b782a884ab)))) (q (q (ReplayFast.packedGroup 6 0x366a149c65700021fd404680a30c92125c02f82931b46462c166808913c245dc6c988cb141219a43b78d82852700043fa864909c6028c1498dda89c7195c046918b05990a4e00087f50c92023451c824501461f8c3f391770dc243f441e88cb235e2de489782930cd2096418d873d1a763712166c0010c52028c046802d18323204166449780021fd432486bb078e18ac0469239055628e41228629014631bc6448ca9037a01ac84b8c8b059e32046538c7f0dfa1d9c0be860b0c722314461825b11b222f487e871b225e1634271852509121a5c44443118926241a166ccd3197a337ca268cc083db3204287410b9c9e124470240418c661bb473e400186221ff45bb83cf0002042c25381ed014602343d281c32316188c2f38851271e0954325804108de334c66b8cbd0c1a1d82020c1c30ffa188c12a8b7700020b340518dd9008230c46c388c100ba23ba188c7fd0216129c0f6808d06c60d640e183110082188c35d825504f2361c1318baa86231ff45bb83cf0002042c25381ed01461e940e180330622188c2f38851271e0954315864b1b2e38dc229c2630e210c4600080330ffa042c25381ed0146183487a9079118a179c18886e527cd0006166800116ee3812000c001059a37d41668dcd0216129c0f680a3011a462c2f38851198e1b94122803908de3b0c43890790fe62314a0a8cfb08a647b490d8df888a7208460f40018216129c0f6808d11ae0004647918b0bce0c4463c86e50c5a307a000c00100820c461e7810b094e07b404687a70f4a070c8c586230bce181c372862b0c96307c66b4041879e1e9c3d281c3113a3772000c10b094e07b416680a303861b9c000862310a2095461882451b0e2304131911e800318b408586e70146023430688c908a6197c46290791d860104435800106224bc44764041811a15ec2b885690aee125a000c0a30c5a042c373860d1192114c32f88c520f23b0c04681c3232200048c5862304aa010465e4453879e042c25381ed0f4a070c3b2845311b61dcc3b68e530bce224c42848db879e1e9c2bd83650ae215a40e18e290c461d9c8848e2c919301cc022808d1191235e1e7810b094e07b404687a706c61e941ac81c31bb2462c3118cd304aa181c2378d970c9638dc13c826315852326220809c83d709640f548a78ece1dcc3ba8ca91936332c645489b8ee61de46e0410b8216387243dc25904c627b464447fd859a3812085c2cd1c0a028c04687a70f4a070c1e78b77021637648c5862319a6095430380391b2e18ac3258e3704c61c4408a8c9e8e230174957410b879e1e9c3d281c3113a042a083d19120d2041a085c71102161e9c60784c710a11c4616680a3011a0d8c1ac81c31bba188c12a8c311b0e09e4460826311de2ea402e843d191d042e1e780a3011a1e9c2bd83650ae215a40e1810b2436462c3118cd704aa442401c8d9b0ffa392c512817d1c8d042e46186e1118a41e41e780a3011a1e9c2bd83650ae215a40e1810b2316188c66b8255221200e46cd8e4b230e35741ff8e2510d64644388410b918a41e430680a3011a1ba443d8bdb087a188c2f3810b08da00cc1ed48938c9e4e3a43dc8c30dc221ec1e787a50386194c9c7487b86c60d6413c80a3011a369c1318449175210f465748518f4e508a3f4c7a70c821e8c36d47338f4e2e8a387c7a706c60d643d186db0dbe193413b46598c9a1b8a313c4911c9d179e3d39300859b0b346f445e18bc226bc2f38bf68bc31a0c33689b30c0d125e8c5887a887310e45ee854917b110e62a5854717e50c46046918b19b50b3618882cd1c390c46046831108de462c6714311811a0b340f68a94860b1a0c68242cd811a10e429888db0c620b3497884530eca0c144728d40860b0b343138439011a4bc40e180a30622349c08a853107ee117c647805f24461f8c87e89a7060a3792166c8db0c6210e4298831107ee028c04687a50ad21e8c2bb81c30a16178424b8f851bc2199446188c921fa215432c84ed1a4e045422f8c8f10a20c1415582cd1bca36ac4d3831f0bd6463232cc5310aee15a42858658892f236c21c84970e1e13a408a8ca68e1f10e429885770ad2142c18883f70cb3028c0468bd50b17045422f44538c4e1cca21cc8db08a61c3c6e4877518ea37a430586310872028c33288c51186232c83c90fd22ee162c32c445391b6114c3068de888a71c3c21c80a3011a1fa446288c3119641e437090fd22ee38cc2298dc118e637842c58ca711ae357c4538a131b3d162e318803323922404a1b83db09aa16b4232858b1125114e21c80a3011a070c31392f11136379469389a708a6323c02f9222934f1b843d387a50f46269c5ef86070ca219246c38ddd0d962de244dc08d25e2189c05187a511361cac26f83dd007a00e4476d18b1969226e3c28e5c8fd338cc318870f014602343d28e570c4e4bc433287650e56137c6f48dc91a8200f41ee886d10ea1b843f687e9195e235c6b388a71426369a3f4c05f0fd11c3e7198cf71cae10e472e8e3319ee0c44051808d0f1a226c3878bc51a651c3e6ec861111ba365c035863f037a0f1c2b487a30aee049c2788b4b0a2621b43708d490c9238dc3ae82e303ea1b2c363870f18c9226e3c688dd1136369a46ec7a50f46194417d875a913733dc3c687a311361d7417191af105a41e4641489b811a) (q (ReplayFast.packedGroup 6 0x137c3958963079a1c4c7ec4609895649743b04525927e122431684a70c121acc29285950d2e14c43b746b38912129c2a386b31461149651e8a350b3a1492304c62d127e18243b0c8af0ec21224298859512b21dbe2d385c68ec3129c35989428913129c24486b30ec218b44a14761894e0f3c1e6845b0e373f24388c10909263bc2387c3950779122624489588d671664292469d92ba12b44a144898b4e122434bd25d115d19a64b1853b12a118de4a4854112c5122625386371292122432fc4ab128518e625584b3146d18de2ca85c7094e0f341e784590a82258c259868312b918b62378d948c4f415481c46098f9a409476284f1220117861e683d30b2e178428685e78e1a049c6be45e1879a0f4ca44455d8f4616e4821452587a20f3424384e7815e3652271c4e909d635f224bc3cd1bce37a42e8904289130f441e683d30b3a142c243870d015e3152229c3cf079a10ac20c8fc287bf1e44396428b822a043c0b8c28b1d7500f601e861502e20f7a21cc69908631a7413e43dd8bd617d435943d985ce098c0f742c58c2600fc89682c4859f183c33142cd80b650c2149c37b0b0e1eba110c771063d042e237814a811b1dd485f4063807e0f72000c0631c3a0234000847b099a179a051cdc90ef2390a046d1c50001018e000808d1472014c1108063089a42bc04e806d00e61aac387810a80c700043fa80a30ca2192432782930442023451c824502120c4467d8d8b00c637e214cc37d03db20dc81c40a3852607b47198c4d0532023400092390cae430c25380a30ae215a45ee83e117ca17642558bf283db0a6411080010c5202342b485770fa207b2154c43724e10a661498221011a000451c82450fea18a41e680a30f4e1e943d1910b25d6443414c91270ca21bb43558be717f22fac15484910d9637c429b911e855337e472585191c490a6600092eb0c52088488582930cae1fd40468a3906c60d6414c86ed04f2195435587370f462f9c5fc8bb317d616342d986cb073e13546fc8c710f7612249a0429980024bac3148221221a442c14987f5011a48e451c80a30f46192414c8df11b2638b435586ed00d62fac84b8bf90e721d146da8bf7064e2f2214cc0010c520884885910d0fea192497582930cae023451c8299059a0aa49788c8111361e7437686ab17ed0a6600092eb0526023414c8a38859b0004314822122164bac149808d14720d641af84e709da0b343e8830b0d561e8c3768beb17922fe44e0904f0f510aa669582a91a7d0b366fe8e5305531aac376851917d50a6635586ed17cd0a4e1108001011a18a451c83cd0ad215dc14c82a9089e113471082cd0fa2320471d850f1a664bac27686ab05260b3c084870e859f365c1b1835904f238dc375826318590a4e6fa87a70f4a0a4a166c22100020aa4227844d1c420a646fa87f50c520f3405187a70f4a36e41668d970527449c14942a984420a6400087f5011a28e402980a306b20d7c85782a9059e37d46d786ab0c82190c3238df91c020c2c6c586eb05ce3122167c09d00da1aac3878310859b47942488e3f0c9238da154c00125ba42bc1108299011a48e43148a3900a6320404e806d0d561c3c1548df51a0e127471b42a98aba1a4a14cc001086e0f62110c0010c520234110829919020aa4166860900021fd431580a31bea34ac3208647005e37e42298d8a859b0aa404680010c520a646409239059e088425387f50c5628e412283cd01461e9c3d281c3059a37f4695860b005e1bb40208f331b16231c4659127107a45dc6fc828d27e22ff412c8cfb1aa20be49d642cd83860004314825505520a6461080010fea192c376808d24720aa40e1862904aa15c41e685690f4e15ec1b2910905320b3c11084a70c5628e412283d501460174271808922ee232c7cd8669086626a442942a9811a000491c8299059e088451c82450fea028c6498ca716ee192c64f86ed1946229c43d911e8533088400087f50c520f3404687a70af60d942b883590ad20d7c0e182991926322c12a91090c9632241858ca905ce347a14cc22100021fd431483cd01461e9c3d282990c8e194c893865105510a66110808d000228e412287f5059a18246fa8d8b0c82017414c8df8859b088400087f50c56028c046918b059a331c6d78d8b005a1bb4388805d212e098c70086491bf10b3632b80010fea18ac0468a39048a18a402983cd01461e9c2bd83650ae215a40e191090c961bb416684311b7a114c6c144318872368c3b792d7086110e602e90971352392a149c4911c6d08863d38001079a1e943148221224e189a110c0010fea18a4149843904421bac64f8641194510e614986e500021fd4051808d0dda1bac24b8e371b36190c8c585251c9600b44f088ff09663894225843925b9125e00087f50c56028c04687a30c82365c8c58cd3005a45bc3884293814600043fa82930c5a017c1fb84a70c56023451c87a3092e19043248d971c7e462c16680890e2223fc3f182590dc243f436f91af225e1aac3a290af25d651245fd4497892e00043fa8629011a28e405187a70f4a070c2488e372316190c2928e4b005a23fc2f090af0d562f6a316cc9f0c8218da149c2930c5a18de2488ca28c5b195c1fb80010fea195404680a30f46017c24b862d011200b48c585248c5b1f8c31b88b68a4b124466b44978922) (ReplayFast.packedGroup 6 0x121c253946c8dc71b8c1938a368dc7009c00e81670dc628de0118a370966257251bc5a70b0e1724456902112322544662893094630dfc2c54913810e244a515c399140b056c7a349ff86e2263e2d284fa92e70f3c1e68973278210344c0c41b1d0125ce1e783cd1f86214c7ee402389e226bc01181a51231008e2d585870046250c25593cb0b92039407788af124e409436a9387273a24824b6c1a509e125ae1d9896c90cf219c1de43d389561722011c02307a613342e08555113923fe0d5891887a70f4c49c462d827e23fa1e9c023022a28ac48e402392720f4c01185c10aa228143348ff88b030dfc1988ed6804724e401183d38356009c00e8167142624742fc86850c5a0cd437c86d520c1008e49c81af0be2009c00a8603079a0f4c2c0802302861cb42894023927206bc0d5801d0046280c51886d5020225ac49c81af140a021c4b980ef1dfd25ae043896a8b0324e41d481af035628142b185810b3a437c9d987c50d76260450193809303169c2f88027002a180c1e681430e5a144429885c5115e40944ff896b131e411c4c04a35915a40846624a3187524e043e14a2b866a1a143168230944b05dc2d0904294270ebc1958751254e4b3a504c59d0a2528165028939122706bc4894a05895e1aca501c323215527fe2d58943124e439423280ef09564d6a4bcc5890b0a25e24fdc001248527b62c7871720812786932936d09e926ce18e871506e2419c9a788fd068233424d7c3d1079a168426389ab81ae121a4d3c0d70e85261e82793a892db1b5413e4963a0622712483c9c520622d1247fc3cd07a6167ca2548ef8b42035c0c648ed81aa4112363c3950d8d236e1e683d326ad21b619191e29013078c16e46e3853a0ebc86b46c786d64af49634611901206122f4c4ab21c116ee1cf90d283eb07d4821817709e3021c48944e988a6151c2dd41f589d20f346f4800106a20d7c013801503ea137c27888db1a8205140a482d90bd2154438987a30c0617e43ac8e5d079e3814013801d148a149c6b381a902cd17a60008d7f079e38141e68de90eca1e546148e4287870e5443741f589d223b40fa8a3f0f4629042fc860314761d6450741f591da0f346f480011afe00fc308835106be0f4c28981f505560b6409f83c3080e018c43a87d703a10f0e2dd83cf1c0a0f346f4801d002a103410f92611c8507d60fa87a3140a280c2fc86030eb2283c4ff41f5800235fc0dd83cd1bd218441e78e050f4617fc2fc83c3004e007430182b51b9223bc20380630eb221b44398e5d0dc243f431d86fd115217a46b3816b05f20b8c6d3806b03ea096436386e31c9d23be4778715145523b6476854b127e23be1e78e05079a37a420486fb043d23b6000835106be236c4fd82d9066626aa46dc0011afe009c00a82ab057205246a044e9879a37a41e9850b09d238ca46cc3d107a6395472b857e91af12cc4bd48c9915e40945b648c7875e36c22c5c3310781122644e84890b161a1c48e44978b721762244c4890f46007424b84890b7217642cc88c18bfe229e2f886ae89c705dc2cd855c891317fc2fc86db0bc2229c46088c7091228bc51185bb0d7e12b42cd8e1109c512262f0858b114e0f3c1e6845b0912232434481b112d923262f885f90d1b026c34648c78bc212240d8897a9183229c2f885ff0d620f342cc83d1116f036424348a78bfe17c426286ae892f229c24b458b879a0f3c44e858b08b1229e0898004913b178449f45bb810e25da271c89d079e410c2dd8fff09c63fb244ec3cf02f2383c2718df69137413c3e54893874a444a2f0c5e1079a0f3c0f245e1822a1782444c78b26192086a128419085e10947e347118816105c742416f807e05ba316c5f1002a20dc958837f03cd13a627489488bc30f341e7813a8bab108c746449787a20f4c24b45d18b560e64a2b44e3945e261c24984912335021e271808708a7114c1e783d107a6174429285cf0ba610247018e050afd174622983cf0baa1744718840b1c05175622983cf1c66102c70245d1879e0f441e683d303ca125e2ea85d10afd114e1e783cd092e129c0f283cd0b9e174c6f48de72085021e27183cf079a2084043853103c9021e22984e3079e1c442f084210c5a1024748841f08120f3c04382231fd5021e204841f0212043c1e78893007e1854043821d1111021e2048893010e0f3c7ce4893879e3e22043c409010d222677a8eb7013e092c43dd0f32539021e084810f079e3be40438eb88bc317844ac4853884e3aca388c821079a3f3c1e783cd1f92138c1e684150e223a1a229c4e3080e007400a809d1042138c229885290d710742058e8890a73a641e7885308123a42429c3cd1d0d114e41084e3079e0f344ac925d115e114c2e58421082a3f22229c42508a5189e3138ec490a30a741c29382904320844ac483da8ba203241bc3812561208625387608ffb06fc0e087d28bb70dfc2ed45e18d2e172a271c6b312b2122624484e30a4b175c2e785d31c36387482144e3891224fc2658ff90bc2149427189488bc324fc3fe85470bc11ff635989588ec3165434b90148d671a5c24485952029149624483cd0a4a3f3a304c6970b91149649f85ff0be2133426086ae892f14942ea84968a4b0f347e74489927e149424486090d6615344ac46b38d66252424486090a8e2562359c5f10c06))) (q (ReplayFast.packedGroup 6 0x20c442a8e05044216fc727849d03dd17c6208840b1c3a17860958de88bbf00043d287a3174a30446f780031c6908860f48e331b9200046bf835906be397418582e70536350415982208b7f07a441743d98c92312a0f5c1eb1c0a18fc5cb81ef821234520f5d2491cba18f417383d903de07ac727459b800235fc30787a50f4642f4702806b0922393c3248d490eca46340f9455d86b20d7c39b830b21f1149611c83ab00560d9a274c02b206d138e1ad834d05ad127e1258822819f001406394088187001406780c289132a44229ca9f063a2a321feca971e322a6a1e7d41315fd0c16002862328710576019815c836700448b341a9800a4fb466e408793b64074872404b862a49d2013c36f03a5008e39c938c803b1c4c2c6888a800b25b4002401581f60ec48444005803a1e8c0028913002a012c0bb84e30b3e410c4ac80230dc6168c33480270dba18e42e588ad204224e448c895d072643941448197124e24840729386804f009c49f404b800a244c0db84e90911009e00e85e108a625643718554803b24640028913002a00740258531004e25640db85bf02ee167c82183fd06b20d8c07280ef04fa2792013c54708a6289a00ec04b000a00744ac854708a624fa00ec5b1009614c4013801d02ce001448985c1036e16fc0bb859f2086021c316854b13e626bc2c387b30b8e22b480d81a912d2166c46b8d991255021e2fc83cf0c061d647028d670a4e3972025c005122617c4301848912b206dc46d804b027e1cb44f98305113900160028959010e169c0d984c72822129c26689310b8a22bc6c281a88367021c0028959036606a42d385870b8e22bc812800512b20f462c3931c879b12747ff41b3893e18da0d4c913127100162ff85f107a20f3424485d30bae173c0d490430366041400284870d6d06ce00a81b2835312242eb801d0bbe06a2043c015010e149424485d30b9e2e6c2ae452592b2021c3718637122625242c1801512722574292891927160394077892705124e1c490452592f6021e04381ad12d2122400a83cf12ba246435f8525203e124c7f647bd87624cca043c9590f7a161c4898a1f010e28744ba81a513d626123dec96d12b2244c0db895d0f7a0dc427d8a37128526ae9c5826521a5264e2dc87c08dbb130436e4305899a0c124c4c36f0e1d25ee00a90e892f30ebc3e348ff874623fa1aec39f06b925de1d2905c92e7035412b4951899a3432498c531113923fe19192b291b31c4ca3048d79286438449048b3866a4e5a44fc6830f3d197e833853b0b85166e4b489db124d13c61bd912887fb29242c3941c868716a42c3837b06231f643d741f5882610b473f41b383660c44708849d19fd06ce00a83cf182906a600a83cf1442279c1fe8e0e802b0d0c4ac84f1036600540d4834312b213c42cd8177113e410c24485f1079e180c1e681f51bd2381470e8409116628520d4c34312b213c40d4865f113e0d0c4ac84f10b36138c24485f10c06114c51781f51167151c2a6872a8cbf0e5444f834312b213c42cd86bb03ea1c3487f88f12036197a44fc34312b2173c24441f583ea236200ac34312b2133c00a40058912174c082801d000a410c1a883630ddf000412b465fa7521ee42d78988893f14c42f08305127d0d0e44f8343113e1bbc4bc865f093e1aec46b43438dde25e432f849f0b520d0c2e4489f835e24e432f849f0dde1aec45989428f6712ac2578a228cbf1bbc32f451f913e0b5a24fc015004625a21a1c6bb115a22bc80d88830f721ecc1a18395142e2864232851f093d21b61bf886c91af43541d088fe918316a43d948b38b0a5112377c4f1135e0052166ce87059a3a4234ed06d2751047607d9140802b021c34e8959023a005425388d70dbb0f441e689308d3b3b7c08e85990056157208ec69d002b005408e42cd881a3a8a08ec5ff0be21ac200ac0150dde3b7c27189590dc60e240bb87a3059a17fc2fc86030dba0ecc11c83671166154406a818d0e86095c0868277023a07dc4ef48b38bfe17c42d086ae914f03540c646ef8bfe00544a888a6802b3b7c2ff85f9132625643718977132600540db46b381ca02bc08b401593563b7c1d988c1132625644bd87a3059a14c435d83cf079a1acc00a845d0cae172c45986ee802b04241c0823900291ace1c082390766256437187a30bf217c434586b312e6042400ac10f002a09da4d5c5ff0bf21b724bbc3b50dba08e407d856b04ee4c341839380918325dc26088c092ef264c76f89590dc6155416646b38d6625da00ac5f90be2007400a8005022e095c10a924292f7021c4bd49938a4a0b32346c127015e060a166c2cd0d1a17844608087098225da166c5ff0bf20b3436d47bd8b5216ac4c942cd89122564371868d022a069433487a30bfe17c474e82cd144a1aba166c3cd1fa600cc1e78fe70bc2009c00e87bd02ce402c1668f648d1b12244ac85f90be20f3c1e68edf0dc6227422d868d08b125461e883cd0b42038424349318b4226aa025c59f00951b8e37180230bfe17e449886dd21d124c63718027003a03ec9aa856a923b0dc49d246e3923a1b8c4898919127224ae498892b12a20c5c1b590231989247601185ff0bf2009c00e83af0ea21f0c0b386dd123a28ee19693b893e713c451d837106ee27ca51dc5a7146e257427d8942946f0f441e680d70b42) (q (ReplayFast.packedGroup 6 0x32bc0e7918f091e38120e7c07f1cba073c3cc8e431b9200046bf806d195e369c11691cd0aba20b421390ad1bd243c40f5d2731a81073e03f8e43011a028c0368caf000235fc2478e05039e08c428a41cf814637240008da7045a1cfa03fc08d014637240008d7f00da32bc1a8835f00fe38cc0e78e5d03d6395c16c879b056a1bf461f8a0111c60b1420c8da71bd2381430d825483d700140e78e5d00da32bc03f8e33000235fc01887a70f4a18640f586071a32191c702941f1b4d07ae0e78e5d00da32bc6e4807f1c66023405180011afe07146d382e711c6281c15984251a8249cc6f441cf800a02346e480011afe1e9c3d2835106be190c2cd86170f06000c3038e5705b20ad44fa407f811a01fc72e87890b3501fe002808d00fe37240008d7f00da32bc01887a706be15dc0e7878f1cae4ad440f86e1239a369c0e2864723ee083a0e7c0051b9211fc04680a300da00043d387a506a20d7c28f82d9187e30cc50082e705d2369c6b386470806181c702861b043d028e6e487650146166c72e876b0ee2395c28f8e3281471d946e480010f4a0d443d1835f1c86028c3ba8cab1c66395c3ad86950bd617e2046c06d195e07fc72181cf038a07ac7028255000235fc6e4803105c6023430f8e5683ff073c0e281eb1c0a0954329807f1b9200046bf806d195e00c41ac835f0c32186c72b8de9256a209c4398b5d1c6646c4201830c83d700140e781c50f4e1e940f58e430c8e185c30341eb839e00046bf806d195e1e941ac87a306be07ac186848f0eca43220f5c0011afe01b465781cf060e32ac24741cf85c637240008d7f00da32bc01883590f460d7c6d3830b061249240ff407f9b9200046bf806d195e00c41ac87a306be073c17181eb00fe369c184807d03ff38148d7882d106642b48bb92b51872395c71991fd0b7e481c721407f839e01b465787a70f4a15c41ac87a300ee07f403f807b040e08040d18e0508a207fc721841b17be2ea40438b7e83ff37240008d7f00da0d441af86190c36506472b821f056a2eea0f5c35906be0c2c03d830c839f37240368caf0f4e1e940e7807f00f638146b381eb1cba0ba42938bc7188e07fc10f841b08a2186c72141eb80fe381465780011afe1e9c3d287a30ca211443ad86170eca123c72141cf839e39740f5820b92de38120f5c1cf1cba369c6e487a70f4618fc0f5883316f24a5c12c8d6700ea345413587ff1c9d07ae6d3863f039e39746e480011afe01b465780310f4a1e8c8bb8873187238cc0f58e57256a207c3708b79252e359c03a8d150ec609ac3248e4e83d71e8c3c28695233e166c26f8de90416390a0e7cdc9000235fc0368caf0062369c02b9217226901b66e4836306b20d7c0e7806d00e201cc0378d1504ee369c7028d670612098417285df1cba149c60941cf800237241a8835906be07ac0e7847f0522180c3c4878f06160b6410e8a8c8c0737240f581cf08fe0a4400083510ad20d7c2bb851f1cae0b643018401043a480c5e185132221180e3d283590f460d7c18585ff8c861d6228fc0010f4a0d441af851e88ff00046bf87a505560ad472b878f18d50a460e781eb00020d441ac83c10f4a0d7c148847f0a3f186428f8c6a88ff166c72e8dc900020d441af8e5705b211fc10e8da70bc31dac1738c328b371e943d18e3488ff2edc5dc831b17850a460e781eb000237241a8856906be15dc3c78e5705b20a4490188e91a8237a428991f8852300143c48e5d0f4e0d7c2bb821d23ee27c46d341cf83d600046e487a506a21e8c1af8e43052242f470285bf039e17843b2878508fe0b6470e86ed0826166c61e8da721021d8a2f0cdc903d60a442df81cf00021e941a887a306be1d6c2f085eb27c217e68a9850505ad16fe0008d7f05560ad41598e571a821e1499641cf9c8607ac14890bd1c0a18c40008d7f0c1e16fc2f091891bd200fc20681d1104e42b443988c500c60f6c33184df08da1b940e745e19c8607ac14890bd1c0a3724000835106be395c16c877508fe30fc2098e1c8b7f001472181eb052242f470280011afe0d441af87650f0a11fc61482d91c3a37a43768413008e30f44fa89bb24150a4672181eb1b9232ac14887990b7e46246f487a50bf2350428285e105564cf22f0c0010bc235fa2fcc0011afe0acc2f0cc29231e38122dfce5d000235fc6e4835106b20d7c6d3822906160b9c9018d4105ae0acc5db42919c8632ac72e80011b920d641af82911b4e08a4185873e852300147218cab06a20d641e087a5231e381423f8e1d05221bb42098c2518c2316414186f918161aa4a1c447f8b7e42b4462847f0bc116fe0008d7f25da04446714291800a390c0008dc906a20d641e087a506be3874376841318c22f7462c86f903ee30bc26882d883d707ac6d3918f1c66381411082911b92358c72e87710a3231746d48bd68523381471991831acd088600281c50f4e1e9420b840b1c8637a4323861b0c0d07ae7198dc903d6359c1108e050be20a42110c0051ace019c6e482e506b20d7c0f483090f4e1e9411088050c9e16fc0018617140e181a2dfc1e91c6600046e487a71c8608a43d08c05134a22d46f442219ace07a471980011b92397428e9071045248920f5c1e91c6600046e4835906be07ac9248e5d06161dc4173907104521e7c5e541ef821e338a0f5cdc903d6) (ReplayFast.packedGroup 6 0xc4c11282ef178d022e03180590082390c01f8e0500da43346d3808d0d262fb439d91af105a42b40458e33083217c4657408b80b200fc7028555011637a420484cf1c39022e0368001011635fa046c0411c8600fc702806d000235fc1b1835106be0894657821f0832105430d8e331c3a48a4451847d1cae350416f8ce304ae0ae41258c00811748a44518e5702aa350203ac7a50f4617fa031c03f1c0a0fe402cc0411c8600fc702806d0f46016403f80631b4e086c6918bdf141e2f72031c00500da00fc70280411c86016403f87a70f4a1e8c0318e4f0c82185c3038075145901fe3c587951cba146471940758f4a1e8c3ac8a0f1451018e03186bb03d20d8c1ac82790d1d018e00286bb03d2010472187a706c61e941ac87a304f2098c4eb8c270d7e391461140598082390c01f8e0500da00046bf8bd7043608946d38caf225e00c443f87ed1bb5010601f8e05078e01b40008d7f03761e8c30780411c66105c02c8e4f00c6397428c876d18be31745eb832d0d7e1b143a08c4680c70164727803f1c0a0104719806d00c623746d3803f1c0a016472780411c66105c0008d7f0c1e5102031c4170c6200046bf860f0eca1e1c3328e57118a230c85690fd02aa199c24e8d411ace345408d82fd00ea05aa02cc03f1c0a0104719806d0f4a1e8c02c8da70c9a018c17d876280c700143d287a7007e38140208e3300b2369c893864d038a105c32b806d062a397428c876d18ba1e5c392870d0e3a189461d8c5b1bd21394275934f052e311c1968bd680b3105c0008d7f0c1e01ac02c8e5d2866465c8d2405980d600046bf84170c1e19246a4876503e60b8c1ec404180da01043c6803f1c0a35243248e4f09224a7c70e4041807e38140208caf083600046bf8e5d0c62183c32b805922b20b3c3b283c50dca00046bf87a70f4a187c8d9872b048a137c2808ba71bd1016620d80011afe017c018917a80833974036836306b20104037805904320be48ba8209023a45a202cc03f1c0a369c035806d000235fc30787a706c60d4402c88f51c9e018c6f481031c3a0444671825702964c94379846d103e0f74047406380de00046bf860f0cae462472b83c502fa20ac462811b215a018c6a04059807e20e2020ce5d007e38146b385270082369c41288aa808300fc702806d043201c45eb809d081a011c6f4403f800a016472e806d0f4e1e941ac835f00fe38cc01f80411c86191490a861b1ace02ec3038da706260bbc4974041807e01fc71980591cba01b40008d7f0cae183c31780410116350403190ad118a023470e842d195e46241e286ed0cc10236036807f1c6600fc0008d7f0c1e022c6a08063215a231402c8e5d08f618bc0008d7f0c1e195c3d3897f078a19843728f86811700fc03f808d1c6501060008d7f0c1e00fc03f8e3300b2397403680411ace022c0318d41011b1884401408b903e42b437088c5230e05f46d38e57038a189412a4063800235fc01d87a503a205541558e570f264542020c07f1c6600fc02c8e5d00da00046bf84030bd648a44018e571a8205f48588154807f01fc71980591cba01b46f4808d011632bc02080a31c8600fc1ff8d66807f240431780011afe185401f87e522ee41e485688cb00c607440be866509be0aac72b87650d71028e3228795284101060458caf011a00046bf8de90c2a00fc03f8e330082390c90a8d6700b602243f2907907b611b403f8e3300da1e5432287a70c2e1a2c05d87330d6e1b946d38e4f048a26a2020c08b195e387404680011afe37a430a803f008209aa045c08d1bd2022c72180a31c3a040e0008d7f021607ba051c0011afe48fc0888e4f25ca338a046cde9000235fc0468e43084e107c6578e1d247e393c0888ce32482194c6d386e904c6127a046cde900fe38cc03686450f2a022c657842128423872045c6451bd201fc719806d000235fc1a8856906be15dc0398225240645cc6a082df1cae144c096407f80b239741ac835f00fe37a40458d670a3a463c6d3831305de311c21184251c8647d4657408b80fe016472e808b2576390a045c0011afe37a430a803f00da1e94317876d0846041c47290ef1cae350446282d120f2018c26f933c80ff01fc3228e43011610bc21486fb195d022e02c807f0ca61914045807d000235fc721860f1b4e3974a1980a3118a230c65790ad0dc20232045ce5d1c861db46d3853106b20d7c6b383130a3a0bbc628915b03d61e5a03fc0591cba00046bf807f1c86183c045943311861b840818d67230e09aa081c0591cba01fc72180011afe183c045943311861b8446290ad00fa023465780a31b4e07143108254814700046bf8e5d1c86183ca1988c5215a00c40e882ab119645dc46186e10c5e14c4036805d1762489c6a082e324e60144397908f0f2e069c19c408d80da00046bf816d1b4e487c9768d150206338a045c07f1c8610bc2148caf0256387203fc7a70f4a186c22890a280b301b418a807f1c8601643d187a5030101fe327807f248232ba03fd2491ace01b46658e33000235fc018805b085e022c3f186e100fe1d9446e88051b4e0b8c964407f80da332c71992491ace00046bf8031085e016c04591771196183c22a826a80db01b4657808d014601fc72181cf03fe082a135d18f1b4d07fe000848f1afd073e0008d7f00fe390c04680a300da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5412383310b1608dc1a483a3035e059234ac2370752259c1238695065e246a34ac1c3046e0d2412381c905ae049c16c870d0b160e9c1c685f30c0a1cac09f89150b6e1a546be897c8d2b1cec3db8903204a247c487837b2055162e11b83a3125d091e11b83a7122a091c11b83a912cd091e11b858b046e0e8c34a892f071a24a40ba82468d2b071411b85b712060e3440a819701ca0e341a887b88d1f1b2c07781988b170e94492435184ca098c7744247852e4c5c48f4237848e162c31e858b0be6181411b82470e5a395a123c351066a265411b858b06ae0d4419a832b0f46070c4cf89b5135a26941bb8587052e0e6c63a8d7f048e19a642b913086a308dc1a883c08b1708dc1a8858b046e0d44758823706a20f0411b83231362269430287a30bf61d6c4da873b1cb908de015823720910efe07d8276846f19a448d838306fe0da41df890f046e06d44aa809b035624ec4b0863d122a150c2d588f2846f4b44344868506ae06ac49d895512b6245425c82368cd307140e1891b077e089a333c1c5003600940e48167222e05aa264c4c91a1919961c9839513210ede2d7948f27190d5e01281b1035a06d400d8929121e24d448a83750726059c4a685b106ae0ffc497863702b6166a1abc935122a0e4c4878929038a07244b3890b1c4e2734497873706260eac0438924856b165c2a485d884cf12f42ec419d899217620b2c65b12520ad41ab86650cce24d41c7890f06ea05cc14b82b5004a071400d819d12ce0ed41d98165122a24944a6815b198a20543e9825b1e8906763338935121e0ad40e2819d124a0ec448a85b7071e0dd4485859b257e3e620cec7b10cce09641db819d121e0ad401280130cb6050c1334667921e0ad401280130cb6050c00d8667074e0e941d48165124a259c133c37502e60a5c0e281c31e3e3e647ba8f5305720bbc13391008ccf0d5c332cdc920910ad6012865b06ae006c0e182b502ca18dc1d390490cca24a41598d7e8ccb009400981431a8118de494831712690ad632d8637125200940098143038a070c48d86671e1e3c3417382b51e2619947884667923607140e182e505d23c5c78e82b50cca3c6a31bc65b038a070c31b82e512520acc7b946378cb607140e186371e6e0acc4944637838618dc15b82b312363cfc7a086658f064b4231bc65b12510d5e009802502ee196c0a186371252009400d817906ae05946e381c5038619941598d4305ca35a2332cd1d05ca345a31bc92f06af0d5c0bc81c5003600940e486368cb7004c01281c903860b6416b8727028918fe2fd81c50c0a0724184830f075e1d6231ec9610e2a24a231cc5b9276518de0b383088c5b0d241844625862e4d3230cc1ef218d036e18b880a81930eac11c827d02ee0e241b382a3054a0c1406480db0051128e25684a28c231b543e4460783ee4302301c4ab152917fe2e084b325de2c6a2fcc27d02fa09da2fbc4b328d917c6410946710d6177e3888e7e8bbb0a7427487a5000205b416c45c582b60c6439e8399205916fe29b8f768b372d5c0ca45798b2e0f8483e85470aea14322b9c74f0db251e22aec6bb18a5147e2d283d88a3302bc82244eba6d2203c4c444e58b52160c3ec8b6c860b08e418244d184721276844830584ee0c1412b448f86de18444c4447f8f9a4094762903b0f5911f681090e488f751c487244558b1e04c44f0425385f20822127c24f04a60d9a228c6430e0e023a201c4170eda4a148d2412b8bea0c9c14e85f70bd604aa1ffc751136d0f7e03c90a487bb1534341879687b3160c2e343c7832e0f16762883f0e610d7e34286f886b316ac84685c4859f1d7c7c7875881531a6c054846a800b001467e42c5800a34e2148c0051ae909ae002871c84ab00148aa4221800a337210fc0050e45082e0028d5283ff001469041f3800a15e20f8c0051b8507be0028cd883d700149c841cf800a34920ddc0050bb9060600289ba82fb0014a1c416d800a13420a5c0050ae504b6002938e8257001465b411d800a3282088c0051965042e00286a0820f001484540c5800a0312081c005229502ee002913681470014893408f800a181a014c005005102360468f0109263f92046c491092a3bca045c5870b520c4203fc58d272901d680d89da80db0c5c92f40638c8e08746f940598cb6383464f84151be901062ca903c807f0104721803f1c0a01b402c80630f161e5403f8e33011a10642058caf1bd20894023917480c701640208e43007e381403687a300c601d40458e33083210446578e1d044a27dc3498bfb285e130c29e8c68811701b401f8e050082390c047821b1b4e18fc045408f8082390c036803f1c0a016403a861b0f464a2c72e808f1ace149c5f740759bd2087c204840b044a387464c8e3280c70104721807500c5023e91b8caf082a326470e408b807e381403580590082390c03680011afe1e8c1128caf043e00c420a861b235a387423e8d4119c6092c045881f0dc207c48ca82591c9e1bd436f408b800235fc3d28155039a395c15583de80c7397403180590082390c01f8e0500da022c6b3808d1c66023c10d82251b4e32bc10f915d11463502047c06d007e38140208e4300b2018c72e808b011a38cc1ac835f0d262fb439d8bc70626191c5f08de9081238742678554811b359c72e835906be10641108caf1b4e) (q (ReplayFast.packedGroup 6 0x26843988ec51312301c04f8119006a0c7c0308f78904f08e43e78aa0904b08e43e78a6c8f5708e43e7882514da0eac9e9823904ee0804268882300560d9c1c08369019242242ee87cf0f562d1c1c98765207223f4434848907791eae38a831d138a218c81287aa904b0eac9e9823904ee0804268882300560d9c1c087cf1521208e1d587a50f4642243d3823904ee028c354905689a30eac1a582a3054a031426845dd870a1772405c31d02b120166c2881490070eac1ad82a50bf1093e000824e8b7f0e642df40238b52008a3fac13113d91ece0bc8ce08e2310643884793883e214a17fc35305fd0a3e000828e8f0b0004927445180ba46520e4c1c908a11e0e1c08ee08c230ecc30841ff86aa07fa054c47901510b260008c8483170b240c581468e570e2499546fb8b5e2172332c3532885196e1b588648c6f185c98941f1864e07c2292c7f525ed0b1e00082c689d70cac80c41ff86c607fa1a8c2a50e150ab69ac90d128e5096e93a8860848f2a740e3ca91038b0a24544415990ce171a00dc47d1159004e48f801b002500961a88f0704c23e9200dc381038e070c12b80d50702071c0e18257015e0092009c013123e006c49a40259b2a243a00dc9250386071c31e8391121e0dbc0b981c5038640e414c88f111f60c543ef81591d8a24a415682b310ae096c7b940138026247c0e281c7038624d41c0863f1125004e48f81c7038618f4487836f0036004c4e2925d10c5004e1b781c3038e18f437d8013131649742ca8863115e0ef433284eb202e263200dc91b062a070c0e3863d0df60ee40e2801b004a07249f9809b007e091c31b81672299091e18a81c9070a149432d82468e3b0ecc1b3463f820a095a31ec38912e518063c189c48bf7273c6034037806e21ea2f9c297266d13ae0e281c709d517c61b78593030913ae1d9872a878f14e445f4357a036513a123c961063624ba11bc395053106e692e881482b30e143d940138026243c0d680250036059c1b781b912c224344a68915072616c41238237138a4f7c2cd82ab10c2218c0a9815920421f341e3424792c20c5418d863f125d08de2ca836f046e23f431e87ac846f0dbc43489c51229004e27585b9121e17ec00980250392070c1ab9123035a17c42f982370f8a1f1c38e91630c02051412382de8c0318042fd81c5038e165c9ee85d88e3b17c41ab865b048f0e14123891e846f0ecc1a483b906ae17cc2dc91230e3a071c0e1865b062a1e140898257046d1e161b78013004a07240e185d90b2e051492b82de8be716e42f993750f2517ce009802503861e122f8c4eb0b720d5c0098025038617c41a483850f8a17cc3c2c549028a1e122f9c787280917c626783570b7217ec2f98013003600940e481c30cb60ccc3c985d90b2e44fc0a282df0f2233b4842809d0be224ea3c9c65b002600940e481c30a921e4c7c947858f1a1e1416e460789aa1152302c3250c0d13ae27583570c0a0c5432d83850042246a3d9c1c903861ba616c86678bce0b5a302c4eb06ae17ec0e2801b004a18140e486670ec60c9c32d8349061206b40b3466789d60d5c333890f06de25340d6866512ce0ef4430901b0dd1199e0e283270ccd13ae48787b309d625823f6d303032913ae30285fb0eb2071427583150ccf199c18744eb92ce0e5430285fb0eb20dbc0e281c903861654275876b091e1c3438a812713fa0b7c1a481ad26a113ae1ca84ea8fb321a44c447b3921e1ecc5238a11149a009c4309021198a06b44c847b3872a1f644c4886120361ecc9b4934714151f664b0831b14160ede39c83b68f67290c4e08a0c8f0f16e44d1478390c2408480d86dc8eb70dc466a87ac8e5b161c37ac371063a258c83346a18b0e1dd434dd07528dd1a5629d93c280431a5418a869b0e1a1d6c0d281b100420ccc19689550d421c7437a878280431a6c2f9860500421cb20b2c58507a500860b289350d2a1a6c165875b05a223bc19281b1034a1c3418a80130036009401083710f0e262c4e4890714651e1e38e8783877a218c81287758b0e373a3adc69b0e1a1a5418a8165126a0dc43ba892f0eb6243a3bac5f30c0a0c94196872c8ed742dc1de475ba16e497a2dfc15b0b7d1b7660391bf27511a6e350869b0df61b7448f47418a820f6239fc4a7022d1cce81293ae8e3b0e4c1c789828d371a8434d8695062a247c1b6891512c20e4c4e28863204a1ccc0d889550b0e4f7c6e789450c7a0e1c38e4733922a0e4c14c890e8e571b5413c47238b0e171a38ec1c9038604fc16f469b82ca1a6c49a46fb838a071c1d883be8d371a541998357065a0c5434d89550dea24bc48a838f0b56166c0ad894c8deb0dac1b689bc8dc716a43dc469b8d2a0ccc0d2817902ca0e2c371869b02f206940b2869506660e2c1ab8955062a07140e381c903861a14115809b007e0d9c1c68c7c8de71e3498646e9938224ba371c7a3076a4122350c16512691a5634a93f3013624ea34ad3f30d2a059449a86a1123d1b7614189248d43258400d85fb004a18144a686a1035a059c48a863f125e1d7c18d873d02b63d42350c961129a14f420381c30aaa2554257828a8d2b4b4434286948d37469c11b46378c6e24ba34ac6010be61ac22c5c5ab06f613ea123c28912b508de11b89b913a20a244f44237846e26fc14389ca846f0a0c1428a1a82cb) (ReplayFast.packedGroup 6 0x26f61b89235138926ee6c6931c86030c0438391a88fb322bc45c92350fb126e61ba8186936b17bc92642118f3608443d049838722260a4d8c2cf06b600224d7c5870b9241d49ce49ad9026439202ac3e500a926a635d835e934b1a143cc49a38b1a4c724d0c5b31b59267e3d290c4905707bc98640f781ee20aa1e2c0f70789002e07b800a8fab03dc3ea48bd81ee22f24cec23b04a9265e842887a932b153485c49918b3212f42a68496931b0cb494d498b87c2152c46e49899616261629f8b2093070e3c609497f8d0a430a4bec4bf07c21be43698cec92f70f842aa9452859f3424167497591c64e224b9c37709f525be14e89c6928b0c8c4a2496d9db24fd23d4cd570e1a1ea24b4c74f13250bc640a88170fa6213417844a38b6a128a474c68511d21e7a3d5c5490f55128e36180ef21ca426c25149678b5212ac23290e501de1b2c9ad496390c6009a374c38503aa0a74374496184724ba43e786bb01ca128a4aec12112b50f4e2c383d28e834d2c83a874092b701ec0b549598c92471a4abc11d04f9255625586cb2889253e25986bf2889253625983208fdf1f3481287ee85ef0e7425980ef05ed1dde43088ad11e20ef439187770ee90f4e9ce907507a525261ce90e5102a40844a3d033262d1fbe07b837d0b2a3b140c393a5023200d43f742ed874205d4810901b05da215a4a2c37f053a271c47f4943853a0c940eb494186e24cec40781d2927f08e41d58de31a12080c096492991e240e248cc32f214120061aa8da082bf03dc38a8061208e35f447d8119025e1f7c0af873124ee200247fc815120627348f08737029e23fa488c3e527910f2e2ce80cf07da49f21e4c64f127d03de48c80f70b4e244407b858902e60f2c1e4892923bd24f647893a4923324441be80f70b1205cc1e583c9129e16948ef885b123214c429c8807115a23c4093893d0e62172405784a7274a46e44a0493fa10a101403c856a92771e6433b8351011d24e613587990cee49ec0474937847e095249ac32321412466488817307960f2448c493186de056c2d8859a8ed31da43d6491787264f7a453c389114d244607b8917122124be24a85c892570f842608567090d24a64a38533129d245e48b858707960f240ba85ab10b623c498e81af126d249e3418212924b169c2f44717871e056207bc71712ad03ce07b80f30051245e0d2891692430ddc045469b8b0e1a6c83348b1a0de22c42e3491f8c420fd248dd3a9092a301a48ccec50b2a3dc248ace410d15225e2d888969227436c29548598a3a273238bc1ad10b1115638b845491c70f84471870d0ace139c873490f86364f7a486c0af2371216642c89168163026c058489586e2271242cc5b5121a05d444a885884cf1664133490d836a24da42cc3cb0792216244bc15b0a56225c40e8cc490ef1cf41cc815b10ed22562ca81b1122114a6294889528e5234e1b8839311a5062640a90e482930624994814885af191c047420b8416068a126c743027e0e1c899824d05ad241e1d581f704f218041ad831503ad24064808fd5081e3faa480c42708363f222fdd021203617ea47ac5e50e9e1d2c09648e983aa37ba2acc3ab276d14a62ad85590e7214a2472c37d28d9238e2ce8d7d2202049c47d8e1724f9237634184bf08c5236e18d831915a5235e5708317160522d66208c430e32318a3b8c39506e20eec2c383bd0ee21ddc9a1944e915717748ba48a9847e02b2451c29d27ed22761a9904a91270ecc82e488b81f609ea268c7450785074615c8dd303a103f610a84d08027004c07e461980261862095c0130255030e00980c2819f004c06741a9802606a243dc013288d21ce0098cf08523004c148426b802609aa12ac01304a908860098220843f004c10f420b8026082a0f9c01303e507c600981f083df004c0f741eb802607aa0ddc013037506060098180825b004c096411d80260472088c013022121ae00989968217004c08541078026041a062c0130189040e0098102811f004c0474029802600a2433c24f03c5019e03391b690cb1354887402195ca2a9c1418abc8027246c01082450025170e2c385430b4e12bc2e1906690bb1a1c9ed485390be405a41fc09f006d06762cb819c9063406c81085b71062065241cc3851f1d20ce9a1947290634dec4e640ff8d321be207ec0ff01fa00a412a9326905f1a14106c22f008a08a20e1c1c3005208fc05d928f041920ae08c922f1151209e3268275238d208e3148c808fdb1d34152830c8f57185c93445618b2211942b0419d8a8e06722eec011001a05aa268c045251903261d593d3047209dc1008823019242242ee84d10d761f3c015836707021eac0d687ed154229445488a8d153620961ca85a925cd1fb63d581ad07564f4c11c827704021344411802b06ce1f3c4b58a9b0b4e2a741b485f68f570eac9e9823904ee0804268882300560d9c1c087cf15221eac41283ab27a608e413b820109a2208c015836706d2032484485dd0f9e209c41587ed029e0c343a88a9e8fdb0e4c417883107fe1fb45e1483187262f043f6c5b50fda166a417c595100a1732415c39316a20ffc3a885b5169a0c342c388051b95209e1d593d3047209dc100882301921f3c52883ab27a608e413b90890bba080426886bb0f9e209c1c982e318a64ea46d089091216201c430881b133a))) (q (ReplayFast.packedGroup 6 0x4c72634cc69166231ae535893b83723312459ca1111660e846348af114b224ec5724c699c4e247457e4a11950629dc5438a4f072a20f46ca829914de0a1c057914f14e241ac53649bb907a36544ec8aa7015e2af48358a8e92772b444859384923b16441b889ba918f247457f48b3960a29ac508861992020a62275caf9163e297c574877714f5073e18181ce861719dc19981db1bdd09fe891856d0ea20cac997873507521b4436a86cd14264b3c275893b127206cc1a58d7904fe0c2c45986138136153a0e8c61303a109362f5861881871d0c082827b277a080412680c305f23b4230cc6d10c3108ee14e81dd070a08ea004c75119ca231c326829d02f20ebc3d1800898cb08fc014496f864e25ba631c0e509390636148818c98c309ac2a58796926f0a741d787510e6a35cc19385e50d9a1b4449c854f06150eb61c28179075a0c9c14e937d23de0b6411e8d9105a6044449b4c5f903624248b24c5d8e4e4a5262dd11d03dd18462de86110daa03ec44583070ad531661da895d0ad5256e1da81790f4608e46c080fb206e15ac4ad827698af1aa40f94bbd8daa005250ec23d03dd266e2d383d2800b077400242c58f460ecc6c08239070a25ac9b980f500560314a1682c4912712ac50e430184720e041d487a30daa224c5de87c311ea0c0438e423ba04a1f3469641dd83aa0772002c7a3070a332411d83af053a05e411e81df05be1c84394800503de1b4467241df828204e412a80f30ad507763d18385199208ec1d7829d02f208f40ef81dd03de0954672899b0ad50b3e32482ce98a3035419281d5208a138c11d8291012207f49bf46ef870a08e437787b2989b0d6c1a682da933b14640c34937933a32c2009c32d03ee20bc00987cf126e4a6a4bbc20312ed1a360ea8a290d1a0b72625c093022d0c2e3cf830d06161a143358d789823408449e477786e21dc66c690388ed32c1c6098a9486cb07c41b284e887770dc41ca85a907761dc43bb8863203640943b4944e97230e541c98b908b3f08fc1a6859f031a304407c810682bf411c478902123c2057c60347338e6622ba624c4d310b5311e0ec82309887026c08b4c41851229ba60dc1af149d04f609e8c1b182130fe1448a5a987b2adc4068a6898770c5493a8aa698730a2446d8af098672ad44068a6698634c745804c2fa072296a616c36f11b5059692e88af02c930ae369917c98530eac8954c278df2185c35b4c25899a1a0c07f93fa984713345ebc6d317ad1abe61186ae840b081413d4c23871208e406a8a24984308e431e499f875605dc1c4823901aa28944cf812d023a367260fc13d183704dc60cc0f501f200a260ac1f724d61f3a609c32d03ee026c952449d875605dc1c4823901aa267c24e4c11875609ec9e78201020d233646682d30c79302e1939292980b4f5440a493d86fa24f2288c3e70a21300696f925897f70df48de81271af60b6a5fcc37b0e812fde0d78a5e97e7161c5f6d10321c92fae36584af21a92f9635f8aca84c74e74537426184c209941318ee497c31ca40a091aa97bf025408b4bd9a73a2ad22a1cac10a862b321ebcb1307ae2ca25ebc66d0df12f2e45689e98b4e0592130cf9f04c23bf22a0d2111622150458440e187120382498c399126124ae2ce892a90cf188c43342d385a627a228fc5330a3d2f262d3894c849b0d6c1264a11872628425e3c2390f9d094e10c82528c0b0eac302412b875604aa3b5c36f0ed5166e1c9859a978b0e3c5784bc1804e293a5ddc4af160d2ede2c38bb697730c546d64bb786e205625d9c9d926392ec61c8839518552eae1b8808a974f12ac2578c56974b4e745544ba381aa1d0a4aac58512a92e6e1418a6e972f0a1c5414a1d873a28725c6c28716ff0a0c55a4b77954620f452a4b5d9546203452a4b5785062ae25a8cacb24422b3a5a5c28716752d1e1438b38949b0a1c5334a4986fa061a50dc585143516ee36085ba948f016c6434a4584d61e72513c6170d15038669880e1144d0f965228a9e813302641f2845c81bf08e406f82390d5a07e411092e3017529165289345152d290e05593ba948348141174a3f83aa28f62719044946f1cc452a4a33887e1104a1e4a0d845e28341134a2f84720e049b24a2d874a08e41c08a2508721aba414c17b105128a60ea8d572089073685681cc944f095c6408a258c46095a511c99f13e5288682f9064943f10bc2118e808bc7119407785e2829b0df40a64a1d81de27f250dc4b706b90536481814d1211006e00d9016943311640238460942f1be4335812c942b0dc446d497f866625fa4f3c72913cd28461ca838f1719283e18a89c4941b18743454a0b98ee011c0f240cd915e22e443489bc817702ec06680288e3b1e8c11c871c940f0e4c9624a0181ca27f62d593c491af27f446b8ae493fb235c579831d15a1266e8f689f491b70e54456899b1171235e46d88d693eb0a7418949f38d5a1a9404740bb817600a24f8c469020d13d638984f493db0b1c12b49e98002387a4c0d3c10f2626047e1490195ea0c5c571467d8ce219f4047420b8762082a166c9010599279e1f59482817702ec93649e58b06161458a406d86d601b24f0c7150e322c9a4efc0a90afd275e99c8aec93a3339c59549cf897a0f842a3845a93972cbc18e8ada92bb257413b49c98e9608824dfc3ab2741) (q (ReplayFast.packedGroup 6 0x2acc9ce88f120424784603814f01ca263454d414b83ba2bfc58c80c91592052c1418ab318ae2cdc0d28c3114c9052e57f859115922a043ad828315662ee40a58adc84d309a4176414b9592439440a87cd15361a140a5833314ca23a43468cad0e4e184a5dccaef052e0c5c540817506e20e448728d5b05e11d6e540859115921d6c0438b368eb705d439a875122461aec36886cd1656168c23290e508f620542548841161a13543418c61164507760648b1915fe07745dc82390b222f1c07d8bbd166e0e543ad87cf15352f1e57f8a8107261d6c4cf81b69773077459a8aff15660db42c8883d273a00ac53288f111fa21a40e98aef0756069454086f5112a2b7418a8a9b070e181414e927503ee455c59b81ef03b619ec11441dd95fe2b241c88bc717722acc2c8875b034a07745328b371863523c4ed475b966a2bfc5778d7118621d6c38a8adc83bb2cd457f8371034a29944408add04760e1414e800503ba218c59183bd1c560c5471c4c69834a29925e3caff15920e4459a8a8117722acc2c886f515ba2f1c618cb3515fe0dc45778d7103a64f7c4318b2324ba2e8c5324bc7836e314454d4bb995fe0a0c56446c1998a1b0462f47c983de1f2251ec943153928de1428aa8945b06b452749cb862e29624ddc593285126760d68a8492c306b4543493b810e2afa139c23903f209cc97180c491f33f347f984251d2914361ef850c859b0b3454948c78cba2a7a2efd4271042177a441ca5b10a32bec0988ad28a432b141438afa8a1b192c8c7827a89d7118c322845a895b064c54544a3801a040206dcabf14aa2af455d80db1589064e1438a90819313ac58c80c903262acc250c83d035e29920c9c0c9035e13ac5328b33163240e46ca80af11e203240d58a810946220c81084eb019206ac5408175163216445998a2d01ca119425685b50942216c0c985211655128e2518ac889d706d406444e9957211c641e8a6a820f041c56c42658362296a064c47101922ccc58c88c711e223f44418869050e2b2413284e91502069407d8a65107a2acc5e38a9a89d30a1c56482890b6a2acc4b08a9a84cb0a1c5648aef00da0a2454d8add156607541c282391842095c2738a64819311c413287a301922c6c27583ff163a31bc3d581b114be165437a8ad709d2143241cc119078913ae2758c6e8f570a2455644eb86e206c452f859509d61eba286c2871585032613284710a1a03243d581ad14de20f40d88a4e8f570ffc0d887ab10722ce45658a8314ce0e444288adf11031c5418e876a90a30e4414e823b10c6214241cc2870f011eae1b881ad15064e94478888314da25842d68a7e819303243d5883916fe2b2a41cc289050e2a8a3d5c3ff10720e4c2c88371274a0a244788ab720421bd45448aa503ee0c94a0385b51b9503261c983ff0b2206c406487ab1672299c37a8adf053a21444319025186121461c28371077a0c5454e8bb503aa199a3d5c3930b220dc49d288fb11fa0a1c3ef886914aa2b345458185077a1bd4093831510a22aea064c39306e21e8c9d2802b11e223f481b902110d20ef418a80c901ca065c2d889ca8a1b0994238850d0f5622ca41ccab5107a06c453347ab95e206c4533893b165914362c88371274a23ec47e87df10d20a1c275850d0f0306b4538450d835a29d492f8289229e29bc536838503aa06c485a8d6b149d13ae47e8869050e23ec3ef83710512225418a84eb157a2a8c5dc8a8b00da295451b8abb030a02bc0ea8127147913ae478902109d62a9c6628ab089d70dc447e8869112a23ec3ef81b1047213ac3b2831b11ae29644ce8a8e89d708e41b888fd10d2225447d87df11e240842758185030e049c057850d11ae411454f450d87660c542dc93b50f8a1b5c0dd8d890a1a4b5418b87ab15d514365688cc515b513ae52c8cc514c513860bb83890e3911c61328aff160206c452d8c7115f216441be903911f61f7c0c288f9110223dc3ed88f1107a2aa40b984eb024e220c8108239005616d423284ad08e2216c1ea84d309c22bec2cb85130a1a1c3429885490a8e2c0c57e8af7198a197457287811072258424444eb89462afa132c26509d606c459b44eb84ca13ac0d88afe89d713ac13289bb03622c624ddc1a5072a0a241b893a511e20a1c47e8869077a0c544dd81b11502247457749bb977226ec93a81b115012ee60d88ac889d709940d88b3284cb13ac1328b37160a2c7c5358b3b207220f44788ab920420a1c56781ad150e0e4c5508bc701ca33aa132c4eb04ca2ee457f8af914b640e441e88f1155231a4638c1ad14ed31a680d8d9927562afa5dccbb916320a245568c6918df06b453d4c69850e2b0c9798a9497730dc49d28a1191e2406c91049bb937606b407d80c9156526ee0d68ac884cb13ac58d8b3304ca22ce0d68a8284cb299c41e8ab50b222c041b883950b6e2cb45088adf053a0e144598acb13b2373c38689bb16721ce49b48bd3120609945dc89c6942322cc5658a110bf62182508c39512164ea44de881528b526ee14e8327176a2a72459d2f3153913ae27588b3035a2c62459c8b309d626ec0d68a64937726ec0d68aee9377284481c88fd10d226ec6ca80af107a0a1c0d68ab3153641ac56449bb937628460d68afe937701b491948b389d606b459944eb89d62844459859118d22bd452c8ae51376) (ReplayFast.packedGroup 6 0x139c40c455f967a2a1c535839311022b8c2af8dd71541178e534894114b1157e59e8a6b15ea0f5e92e896281b702cc06d81b114be2b0c1468c6e81b702cc064826501b60f5a279c08716090f5e63883d7094324ec582447f86fa11fa1ebcc710362296c1be8abf07ae17ec2af43d7957e2c0c0d88a5b06fa164423290e501de205481281eb15ca0f5c57b84a919222bf21ebc5b9033a4d2457d41eb83d626da0e6c35f0d76199a096c68501fe1aa41eb40db8166032413284a101b617c43b58a8a81b712840e680db12c21aa40f98a6c81b712840e681b109e62a840ba85fb0d521a8c09685e303762af44c9930b0b6a1bc41a9927901b61c7c6a78ac709a6331440e856081b70cdc94080da8bc717ec1b8855f8d521a8c09681bb0bc64c2a279c3ff154112860e684cf0d0a0d7c35d84a1072a16441b8931d11e223dc47e901b111a21a43dc87b5077a157c2d78737062a1e7c3cc85310a9215343868b2109e62c2a333c987263912860e684cf0d461aa41af8685036212841b883d70fba199c4b086a30d5217ec0f981bb025a29d4539914f26160a5c1a9926324f229f2333ca6b03e6293a250c1cd099e1a8c354835f0d0a0dc425083d70fba199c5678abd157617ec0dd8297062e04b4985926306a649e4562466786e2199c48082b08fbb1a1419982f31bd632b2333c6a30d521e8c2dc85fb037645ac09685e386a616440ba84650b6a439440a902510821eb4269870d0e150f5e2c883ff065a04443cc879f0e1a14c42a4854d0f5a2cc459483d710c9128626786a30d521a140d88a5514d616e42fd81bb025a4c2c2f184a906a60d241aa8a5d24f2153404d8ee308c507360d881cd0cce12842f8c1ad14d912862508087159912863c08a8b0b6e25041b8859113b212843d685f10e1a049c11b831508a6228c5474781810e2952333c667133a199c0d88a2d0f020e44354829915420c6c5368a8f261a43a436681ee8ccf2a7c0d88a510b221bd41b88a8d0cce497443181d3151d199e354838500560a7455089b7075e2872158c393053107360e682b1133a0ac433384e705620e5433388810fba20662f383150531179e0ea90451452179c27147dd835a29ca333c1b114590ac62c88371056211c456642b18b2206c41588667015e26ec40387cd1022406c43188fd11a62732333c5b71282164437a876b157a2aec192829d070a07543338a288ed716445d9447193b21eba158c5b712821bd41b88a5514ae29644ec8325053a0d143d641cd839a25840e6899d039a06c415880af035a365452742f583de26da158c1cd05620e443c042b1836228b444085910d521a8c98e829911f60c543ef85f1024e28fc539882b11ad07360d881cd0b2236541b88bed14a907360d881cd159a29a4146c1b921c9073605783710b2206c426786e50dea0ac45f6824514aa2b0455d828d016e12a40ea883b039a3e2a158c393099e026c08b80e5263a23c48108cea84cb02cc06482f504ca2be455684710c722c7c0d68a7b02ea0db45c88b171c4e2ba41d581b114be24a42ca927525be0c5419382330ed6123c56b82b110ad11c631c8b1f035a29ec57c8b1d08e22c5a2c9c92914bd11c62db894115d21b1c56b8943152909962388aa9107a0992238c1ad0c7211c455c8a6f0362294c2c987dd156e133c55888190a9223a42cb85d90ada3092474cab115560fe42548fe10a1b14348b04819835a29bc31c8ab91c4e2a9c55792d5154a0c9c93a89288fbb16dc37a8941154a2a9c4a18a8888e306b40d884710b224c7441e88f1149e408480d8a510eb61b740fb8a5888e318e4238468d940a2aba2fdc6d112d10bd605981ad0bf606c417a462586e2440c66242f596ee189455482f514ed18961418a6f14a63044872461385062a222fdcaf9155a0a0c56144a58506294a250c5fb100d11ee1418ab685eb296c406847d100d0ade53b81dd94de0a0c53841579606052e55b8283159903de5588283158d02ce064814b03ba02cc0d781ab14ca2a04180926f166d02ce0a581ab15922a041ce8b190b22052c0ee838112a60adc56e82f515de128459a8331035e16045188a65166e0d4c1be85b708ca439436580ef0876205440c847b0f9a40943ee84a9030e06145fd84a5016e02cc0ab80f689432a0456e82f515de254c2508b3726f21cec481890917a61f34812881b01d647840a881af14ca4d141e244a187023b5c1978a9a85eb06bc5018a65128a2cda15bcac915020e742c8837709424cbc0d78aef14ca0a5c3098b37150216dc57782971656356c6628745237a205417a9025056e4192309d32f15de2b24540839d02ea0e0476b8b2b1ab60c541788cc489432cd438a859121ca2054812906483bb2acc0a584a11631052e58c80c915fe07740a5861315de189447a8239166e24745408179076216cc3468add0f871aa41c28d09023a0052346c91d15020dc418b868c8c4b2c645598625107a31a2312cab30c262bbc57f8b191502189459b875b86da517a312c1750c262bbc0a581dd15fe2c6406486d507664ecc3e18b2b0ada158c2d18737198a16442328625102a2b743e69025108220345a284d514ca1c34591813f119e25443c6940a8c27052c0ee80c90c26004c54d468d9b5a1aec00a4613819207740a59399166e2a0430992f31535184e54080c903ba052c9cc8b371632)))) (q (q (ReplayFast.packedGroup 6 0x28a6457902507c9285e6198b1a91b32bec55488d9160525d629d8b0291c323840ea8333045225c487448b58a7622d2474c00511d206ac0d28a5a92c316a43a0493f8a662982474c0050b1206ac582837d20da276a2bdcaf3268a2baa121c57b04851dbe0d58b04875b14cc59441658a6214e44718b12804714c44ba40058046001455d4023800a04b40028023000a059456b823b8d2e27a20b2c2830d562a92096c28715bd008e0d28a56800b001409683ad02ca05fc3098ac7158622fc45688af1172406c3e6886900462d740138acf04762af20b2c1a502ca2952309c53b158d05963b781650eca23a46738613115e40943e58ac491d31dbc514861311d21d5c98648e9917221a40138abc8edf23a4563412d800a1dbc566812d075b069452a412d86de2b0c56385a5025a2b3c1d6883d127e2a8a1d6c4fb159504b6563858902fe0eb450e88bf078622bc09687cd16ba0e144b743ad8e4e20f449e8aa320360eb44e08abc8edf06940028a55000a1dbc50b8acd12c20024516cacb17922a8a4b0c8e115962f245458961154528a651684c114522b1a50bc76f12562b323b7c76f0b12285c80b8aca8edf131c51b8a1d0edd28de516876f928e1dba516c531158e238c514c5391581287e76881390246484a50ecac50a662b1a3b7c589115e1dba50bc8ad20362d42309c5890edd00160028612940b12cc5b749598a76298a48ec28716590016002891d02cb4c344ac90e8800b0e4448e8165034a169c531858706e21d0429d815914c20a0c18d8a53000a29620b2c5a702ca26c62c486970b8d05964d885a70a76059458b49b18b12131c2d389871353171c4c6c947115d261e3b285311742238c673496985064e7a48ec391034a161c48e8a6b14c64da44818947a04a0f4248ec3bb16621b8e34b946e8c271b8c3098947123a2d1c00481a511c20dc44b48a5f14c6263c533496992c62586199937f021e258248ec947070a184c1da87a302f22474874930d0c9226c248ec91d01b225844b1c2871539258619985e6928f184c5c649458982238a309c613127f069462b86ab0b0e2c7453485a709561822309c47b1bbe07cc986830b0c2524ee0b08ed0879705041e5492b8d4e07ca48ec1a514991b8e371891d034a29aa48ec6e3123a0dbc4958b1f167a2cc42d284fb16762a8419986850bce043c656492b8dc624743558b4a81e703cc08b8e0703451b8e48e86e3034a24ac4aa8a5e92570a1c3558a668dc70e44365948f0dc524760d284a5171a24741418aad12aa2ae248ec5890722131c14185a71572276c365814d21a643545578531095e238c55548e98a7622fc456901b00462b3a469c587077522d639c886e9147161c1dd8a6891371d143fb473183ee0eac196875127da4d7c9dc8559260a088407a80f9024219fc1068028849305d41cc8cc5102a1f343e982490e611d5e3ab8755021521961ce936690af1d4439a87990d9a1b4413548558daa179437c8d012376131c35b46c58d8a1b2445e48418a96439c23391b3125520ee07480610fdd20ce481901b128d20ae41588319062287c47c4831883a10a42158e84905f3a549f784171d1120aea328e928947003c2514819812e024c0144801916a3efa2fdc649011d050e006814283fb40842fd8831180e07f407280cf24da00a2333c373046a199a3fac0f5279d18b61a5862c8ed70e843b547e183ee0cb4342882f26ba08a23b5d0212036301c8f080e5029e4ef46dd876a8fbb09cc04747bb8136130408b455b8ab614aa3dad0590f79178e3fa87e10bc51dae1d58c14862747c418946a386b60a842fc425b84b60ef2333c6cb0df5002e42a800a8bf70d6c40045e386ea4ab222ac8131989070626a853708a906fe0df81c110ad14b62d787390a5a41cc9a545918d7e1a722afc71506ee20ca27aca4f02b62962273c74515e512a61be837b14a50d161bb837d14ad0bce26a84f485d30e5444d936885631cec57642a5854a2dfc58042a5850e28da132c29d068a373a0e6d26f14b104b655e8745158d032652c874514c502ce06481b50165036e55b87391561032605980c904ca036c0968af90b2218e458284cf035a06c453b8a5b039a0a9457282b10d7617c457e42b195ca29dc4a88af709520bcc57e42a58c722c142c881ad14ee06c452d81cd099e1aa41d085b702ea0d94569846505621aec367811d02220a9493c8afb24ca04c440391bd2036216c3dd852315f90ac61b28ad30756422450b80e50e9a0a940cb9279102a4b6c57d4273875607dc196811125f1073658181cd15ca523c9bc41cd84720eac6008ad3070a00ac49f412d8c7204b458f81ad036229ec52f85b70b2a073458e82b11282178c574412d8abe133c0d681b10b2204b41ca81cd149e16cc2738395121629b44d487b8839b06c426785b7039a09cc2fd8a5124ba240c40a938d23c20ba45474619a1522a3a2fdc5b706e208dc2cd8a5902b6298a139cd9911e24c72096c55f0c722a840d68639150e0e4c0d88a6b06e2133c354812d06be047413986188be3317c66242f38a1a05a40ad83f91ead09ce11c8385208a09cc179455f8c7206b40d8855f072a17c45428a4f1102139e53984e714d917c631c81ad0362157c2db82b10bc62a7c4a08a8e8bc7366443088950056114c1c2893e856316dc1ca92f30bc6139c46b82b089cf) (q (ReplayFast.packedGroup 6 0x14c429c87270f421a0c4d58a7884cb22b4457902104ca33144e38a5886bb17bc2f5876281cf00140048893016e054c2c0837f0c0606bc2c380e706ba006c360414d963e059453540e78b0e0dfc0a680e70d832cec4c68a6681cf0dfc07388ff0b7625bc49f40e792ca29ac1d680e6829b16945418a87149e29f40a68bfe8c0716940d7858712d20d7430186c10a6214e41be89ab128a2f1c49e84fb204226c66628af093572c4c7138ae686bb161c5418a87149e286c1ae85bb14f6129c25c853111c629e24b4c6a10a3e14cc456860320362a0c5ff8a868f532a0c34acbc914dd054e05b886d02a515ee2e3946f1db2278c58e4265938e293a0a9c0b711260024002857b0f520e742c381af02a6137c1328e2702b61a5459e47a9950a29d4543839716891a865dc8a7c8c4b2bcc7138b3c8c070e742d285c7278622b40ad901b15e22ffc57a457b800a224c05b8009065e06bc2bd858714da0e740a984df04ca056c30185d08af70014004857b073a054c26f8265198a408445680238b0e008a2bdca850b0e1b8c527447d8b4a2a0c53d84fb06fa306a132c92d15e6296429d85871439054e67380eb0b0e4f0c45784f502b640942bd402382a6129c2d2946f0b8e008c53441538b4a161c2e440eb8b4a339c39140b788fa02dc4498009000a1704075815304ca189426e81b68c4b224c004847d02a6189407580b704ca161c3508ba30f522ecc57a47a99c4e31aa350c009112611f40a9862516ae389c3504625816e03ac0028009112611f40a982650b822dfc4498009016e11f407581530b8224dc31286a185062a9a312c5870c49099613286a1010e0eb2350c587072216949e189ab0506056c5508ab913622bd46288a6a84cb16942e089370b0e0dc413285310a6614e45758b09198a056c34188150b36409418a911b1b9d09962c38b5082a70014075847d016e224c2d2854314fa1ea429c8a790d0631741998a6c81d70014004889308fa09942e08c1501d6054c0db8ba312d1054e4af858709be0e4450e828314d22e8c55b40eb86e2161c26f81750722169429d86a128de2edc9c593c30e1a22bc18a828304ba03ac0a987cd0ffa1f4c1e282951ade294c5da8a50982b169467387a884cb1694542853b0722161c3918bb7115e0c5418d8283204a29d4536826514dd2dfe5d181b688fb00240028a77016e224c2e0847d16fe14e41e78af70d0631741998a9088fb0e742c3897508f930465728e27160930161c388ee928f1a2411840b7928e224c00480050b8202dc0db431f94ee331457240b7974602dc1ce831f164a160c299847c863f2e8c05b82870b822c041e7831e98032c945fdc289155d0a4e2e08b0115520c8425b858705262be447d89a710be0f3c2e346c194d6299c3608a58978f2ba47138b1e9743160c2998ba097732bac7138b2897434f0c0ad8af115ca0a245534947854a0022449c00500122e844a3858714fe1aac4498b16928f0024002894714fe0dfc5dc8bfb178e0cc451883530313271c0c44bfb962e2fb641e8ab0978f2e445bf4bb994c606bc4a34ba18012001459682f714fd2e462e0853113a225149c44b8da78e20325bfc39d0b0e11f25b9c6f916df19ac085496194de29f44b08a86865f0dfc1974947801200144a38a7f16cf16144494947928e2c5a50ec37d0b564fd49e185c7110a12b24a3c009143a2bf4872894710292d765b883bb16e5290652086f896a303bc9c54a1d943a00145a8800896ab00148c24b5194ee1aac5cd4a1d965a28740044b4ba4ba299a3f7c9a7036d039e2c4839d0b564f0c9fa85c700c2039c457902520a21fba50ec28715f911f607793f4863f11f445684b30b9502de5cb8a7680170dbc2c483930b56278c25b88ad115e22e49e590210f9a21a42e68cc513760ef40308153063e027c05b800a931b25bc47f48398dd61a722a1c98d0a3d12b603088390309002655d84ad001200145388581159e2b1c713886d157912b600285c1036e00145388abf001212b45a58543157e2d2c53885c1126e2af450e8743134e2b1c56180d5198a30145514b4b94e216ac3d4c98d0e45150e5678ac7143a389c26e8abc895b00142568acb14e216ac55f837109f62b0c4d38a1c895b29c456585ab157e0e4c5a5858706e21c8c5db84fb115e0c5456184ad204a035c0ea87a9208907f61d081fc801300240d7854293ff056c2e846138b1227aa2a1cacd0c2629542c4800514e216ac004837f0b8e22bc2a18abd053a0c8c4e345438b12001453885ab0b8e22b48108cc5158d0cbe1978ed68013001455f8543158e2b0c2d280090b0a26a22a1cabf13fe131c5388b5d0b56269c52a89b10a62238c2a149ff96a22afc5638acb13fe2b0a5a8c5c116a22afc5aa8b5d94e22b3456285ab06e21d025aaccbf036d2d4655f8b4b95962d1e1448aa291d71c8408540098c262b32002c005001206ac55f477f91d61dfa4b0c37b12c100260d58009000a2b4a5a2c58711690836114820d26b92c663c492790a9d23a61e48f8319c90026474800500110c2e529828514cd002600481ab034a296c57e8b030b121b8a004c1ab0616315c580800903250c2e0d58aa9050a2c040f98ddf261a0c2c54848e196aa2d9c5b4829320ea147a004c00911c1293633c8d6092f715d44bd4a3f89f62ab251bc1db27f925ee2ce897b0a25) (ReplayFast.packedGroup 6 0xc2618492190ff1101615580b701f60cc40ec83e5000e1cec2d285c10a621012246cf65201627d429392191fcd0f2e49d80fb02c6033c0a983cb04a91016202855483b3076405f44058b3a0f8422f84d90e42144c09391390e6e17bc49d84c70d5606ac0d280fb114a0ec46a28405034615bc87380af019e080413d86bb0b0e2d4a202d09323d21b021f2c331000e131c15580b70d5606ac0d280fb114a1cec2d285c10aa2339c2c385c7115a22bc80d902511b20f9439b8405289e02fc55043e599ce161c2e388af204a0aac05b860507c9101607d84050ff10cc600384c7055602dc07d88a50e7617043ae83312272117c9c485550a1a1fe2198c75d0b4a17042a88ce70b0e3c0c7178ff92016171c45687f906621234842885b00fa148c7b2445f897e2f5c08540658f9a019221cc04525f50da661e8b1c860b3b1452f423d98ca4502013ca5f163a2ba40138af8840b50042b541df8da608120c2c35b146e07fa078cbcd17ba1f2c5ea406594a22a544068a88800f0aac05b80fb034a0aac05b80070e7616941d880650ad6068c5da80bf0eba03c47689139030a077c0248239070a0054182849b0189077e2b183b114362d420c2c5c10ddd03c62e0855119ce142205fc3252535019615580b7000e076403290e9261a256c36b8d010d61028e3d58af880cb019415580b707621cec003891903b2257405f80a301e238cc3d986b481e3169429d897506e20de2051c73b055602dc00381d90eba44e41d8895d0b4a05e42e08555009208e41c28015206a08f413b80a30aee15a40fc872907ce42ec28940bf80ca1cec15580b7000e170448c8a1b01e202fc0c289751db20a249cf40bf83b21d7489c83b10aaa026c1f08bb508ba10e433a8681011d019615580b707621cec00385c1123207644ae814f0aa2339c71981df0f664c342c085cb0e6e22b445788910f9a1fac0328a1717f62bea032c46d1e063f9c03290e90dae38cc3d9818f04b202fc3fc41d983ee1f3c0b1832502c208fc0ec802883bf339c2e085511c660aac05b83b112ba1ecc35a82ab016e03c467385c10aa206165da87f8800f069400340eba4322ecc13d4007855602dc07d80070ad64c340d591e9055602dc87486d7140a1b643d187b30762424c13b834d047e03ac0c281df18b5061668093f90ebd001e15580b701f61cec2d282ab016e0ec40bc8007009208e41c2801504ee342482b817c800f0aac05b83b1000e2ed40d58a1b01e206141b4834d08bd1bbe9c485550a133d947f3852720150da61d88a1b0346158c2b68bb502f217041b4829d22ae1ac49eb83eb127e15521b4c33b06d20d6c22fd06304f90da64b490f6830b17042a88ce70ff101262548184800f1cec2d2800700920da41c2818486f32ce427d8b1c830b161c2ff85c9115e1f348128a17274a2f245564049800e161c0cf81ab055602dc024829d02c605840c280c50ddd061600386b481d71cec51480ea80930aac05b83b1067625740c280490472450a024c73b19ea17742d282ab016e0ec40249193287603cc09384a70b9222bc3e68378830b0ec44ae81790b8215446738b451c6640d2003c2ab016e0ec450d80f1000e0d3413b827d00f619348a092f502c2033c0a9811704aa4c84021896905b9001e15580b703562d3c50d80f1076205e45da8185053a058c0b09157019e25a4607887b022e001c16f40f18b8213042aa80f0830b0aac05b8bb503562d3c50d83b10676177467a895d2876464c0148e07024e01ec13d85871686415c8b6837d1a9606142828509102203c40f2845f11fa23aa5a7ca1b076205e42e0855119ce2d1471980f1053a058c0b08c29019e08fc08b82552642010c4b482de968b0cec5a24a0586b60a7462c45cb8a3e22fc50285ca83b307648f584e2969307ec33a822e96872d3c5e48b42968b17748f9895d86b6257239dc1ab0e7523ae5a490511731224e5f38bc917390de6528818506f22a2239dc2ab016e224c4758b17114a2bf459884ab165e16141ca80fb0fee511439d86bb15da4ef454c48eb855602dc44980fb0b8206942638587114a169c5ae8b9106fa171c45787cd030a061c09380af022e23ac7818ff90ff201cc5a248eb898e15442aa844d184623ac2234b5d8b0e2d745b448939126161c57e8b2f07762cc25dac0fb076248644458bb384ee416482b864b03fd2d461f0893e968b0cc484240f181f60ec40c782590982143421c80f0943703ec1d8817904720e1400a80d91a120c124c6d21912df3e0c4454969887246ca43dc3e102a6439c23389b523661ac422385eb0c2e050409c887b04aa381a49fc4c10ade121c0878439194a117247fc239070a50b2449c1a5055602dc4ad889311d32c5c5f68a6291270aac05b895b01f615ac986840521d21b5c0c78259112603c43fc8ed917924e7a3fccf031fce124c7fc40f188da13049c48f031fce019405fc113022a3afc74e809f005a03c43fc87f1017e092c6078f9091270aac05b85c121d2154444987290e420882449c2ab016e256c98690e90dae1b6407d856b076226d4607875f05fa0c1c360cd5704ed180e08b8047090d160603e88e8879b12cc59d4331892a124c803864b1fcd09961e68efe82a708fc93640e782b62a3a05bc0b706fe224c2d2800502a60cc42c080e710da06bc518858706a6099428f85c70d42))) (q (ReplayFast.packedGroup 6 0xec407d80eb02e20ccc15f82d3895e2a4a15fc049000e169c19981a511ca2d0a105c2bf10cd07c62ce83ed028217748ea851282e3152c1f084c108b2116c0318674806f2a4c54c85391df63fcc7fa81711d76027c305803680930aac05b8007008603ec39383b103b6078c024856b140a07c48748d3d044228dc6db936f217507c615580b703b307c48a1404987621c9c07d81db03c60764024835b053e257413b81a303f215bc01480cf015901261d8872701f6076c0f18049027232e416e82db069a09dc13e90cf0415012607d804926de054a024c3b102f2455c16d82d905a608fc01480910091078e07d829d127646d40a9c153005107660f187bd06b60d340ec41e38142082a0edc59d07da05045f086c10a2613642fc41d99a96172c1ae8d34809334a40f186da80870aac05b8049091a001c452804303b61ef435d86d303b20bac2c38333134a1cdc1ec81a507ca23a21ecc5a707b20f221f2c51f162a298441e8aae87b322b480d88c109562c7a1e4c5c9115a406c4608247848e2ae200bd1411bf60a2c00b873e83b7010c15580b7009212341758007066603ec61581d91aae076c16f42eb834a010c15580b7009212342c385a7093617041fe42df84821ada165c5870b4e001c15580b7076219c43ce85310935012615580b700920ec411c80fb002a256c153d20f04ed0a2e1f285c88093010c2d381a50091091e4d78b1e84173e343cc41e383f619cc117419b9ff23d8c28d8fe08087001c15580b70b82066c07d80430d0a0ccc61580450a9e1e840ecc7250e3e07fc08e87bc8303365452e404586661a1404d822f27b21012021c1a50336131c15580b701f61aac00383b103b206040218327048e37ec1ad834d059602748fd932105bd010e021809d23f6475c79e4043808a010c16e84e30d4e1c7c2fc418183b2001c0cd81a5098e0aac05b80fb0d56176c45283b10b82025c0498181062a0c9c1238dfb047a0d6c1a681e3041609ec8e1921926420b7c09390eb05160f3c2848c7d072a0eb2145c08d0515082e15580b7048e078c2e08f830a5d078e3c682a708bd060615580b7000e066c0ec868301f61aac1d881e3041637ec0c0879883b3066c26382ab016e001c2e081d90a9e143463b8a92850310547f142478e4a1c7c3c8811d0df1076626380fb022e034c34181e3048e0764242846283b30c9c341878d08be0a9c6a784850ada076422e424781f6078c34184c7022e1aac1d8820b04ee4864175420b86b607c61a690f683c71c7c22f41d9a20e082a0cdc19b261a0aac05b80fb0ad60ec40038d3d21d208846ef85dd034a43ac6db8a1b0356185c39283c9140a450c1a682df14720a0445584e683370aac05b800703c60a740f89311033607620f8c007055602dc0bc81e3035607c41234281898228e4990845c842f1e3c16e41e3834a085c00381e30f2a0a0415580b706660f6407d8bb50ad119d607d83b1111609dc32082410db515a62e0852f87fa1fe21ecc0fb09824cc43de827b06b60d3432390cf041e47ec16f41e385020aac05b8007042e286c19983d90f2e0d747c680fb0f7a09ec1ad834d239600348fd81e287b30aac05b85c1000e085c50d80fb06660ec4298854f098214bc1ec8dfb1be609042f586b087b3045c057858707b114be50d80fb0762222c13b824120ae1ac21eccb431126169c1be8187110a0f62165c04516f90a0615580b7042e286c1d8817905960b0c8ab91b2842f0aac05b8a1b034a0aac05b8281000e170429786890ce6153c2b4879b0ec619d410b8d570f6919d682c888a8a5f0a0415580b70b82246407d80070b0e0ec433a89690f421e64298854f0e6e026c3dd8b49046208bc05780c70ec600040fc80290e0a14bc0d184ff0b46049c2e388af0f9a060c47083c314d514be260853102f2053c0cf848308ba0fdc37785a5116214ba377cafd07862cc20a9c0cf02a519d604a8c4685030694140467186ba352c1ad82a11b7e09f228ac27b04ee19040ff4281855602dc50d8007055602dc1d880fb0ad2145405082810aef0d6c1a685ca8a2b0aac05b80fb0762001c2b485770346168c2b185870b821e843cc85310a9e171c45786750a2a194449f820f147247ec16e45778aee177487586708d830d6c1a691ee8aef1e641ae85dd0aed19d615580b704ee0d6c1a689c7168515a615580b7076203ec1558969016d0a061408569041e00348fd8671a50e0b722e5d4191a9515de875880889cf17042a784e715ee2aac1448b0e8ad319c499886470501078e0f182de85173d7c1458fdb1fee149c55845099662298c2c4848e89cf509c29c8984880b1304344809b05d61eea1e5caa713822ae21abc5330a722c22184c75d06620f2a003c2ab016e001c452873b034a06ac1848405091a0d5c29d939f107a2c721abc73b0b4a001c15580b701f606ac18488a5034a0d5c246858703b2126e1f285c6891b0ec40bc82390f85101653588a314b50f9603288ae86af16943ae83310b0e0f94805853b12ea29a458e8b3d06ae24f21f2c75d0b8214c42aa85c7099a22e480188690956009a1e5c5c10aa2339c8054331a276139c59e43098356069415580b701f6001c452873b07621aac263833107ca07642c38023115a22bc80d9025080a0f2c184853b12ea2d6c3d74309853a123439b830905f609ec35d88c11541) (q (ReplayFast.packedGroup 6 0x40840798cc5153105765428a6f21c629f2078c58701e22e4c0ae83a110de0d0c06d417f8b5603cc18d889482bb2cf455c8bf9165103ce5758bf9154d03c64b08a848147000c0db409f87661b5469e84c716e500de001803701e603c404f80a316362a0c5808ab517b220f42a188f114ce2c9481084dd1361028e00180f301e2027c2d280a305260dc41448a3e814712a427d80a281e703cc0ae85ab01e2269c1498c0102fe150c596417f82ba16ac07980f10526269c1c98c010b06301409a80dd006e0aac05b8289100a2ac42e68ba1029e02b414e8327272600a2021c3a1008505760018a8300061a52079c0030b8206dc078c2ab016e176c01b40eb978e2c5a069cc1115f900de00180370b0e027c2d28057115e409407580d3263a0a4a075c0030b8206dc069c0370b0e000c04f8057115e409405c88ad2042331406382ab126a02da063cae9273a2a9a05cc26314f5027e53f8b17165a162c55840578b4a15ea024c39307322b9201bc03727120aac05b85c1000601244d381b7123200dc34982590aaa401402b8e9d0212043c08a932104a23afc7fc80818dda127a02bca93083614347f34037855602dc2e080030092269c0db8935123202b41f084c102d23b4440c80370a6213ac7bf8462806f012400182ab016e17044d381b7126a05a476880ad1032027c067805707c2101c26f846d006e3a740ae8fd2806f0aac05b80490b82000c4d381b7074a0dfc1e080ad126a05a47688819013e034c08280af09820f8448c8081006e169c22e921904ee0d845a180f3041602f4386812727c902060248003055602dc2e089a7036e24d41d2837f078205a476880ad1032027c067810509820f84075808108ba185c05c40bd8b124f1c0c1409f8982439c08b8467136a1ac430b80f90bd6265a024c2ab016e02b400185c1009224d40db817f070e035c4778291040203e423685c101ea155c2a08ebf1e063e8c04f80c70d26401490f850d105a1fe43f88115017a00b474e40c7840203e413d8605064a02443248a0c809317040018169055602dc05680c7036e0e1c477829101f2035c07a80f101f20122078c5410b82155c19d86931f7240145bd85ab0b0e171c457902501e205c64638a9c81eb130462540c7855602dc2d38ce7123206bc022c5870089015605688190982045c07c8055005102b611f80f508d2031c05641418982439a089c0f90d4503ce2d388f31685012628681d8808b28a42e3404387322bd201bc6171c79005e2b7856301a6180a001c003055602dc07d895b091a00541d8800784720a9a001c007006e0ccc19380430006161c15580b70e4e0ec407d81a511d2169400b828b047e129c0228ed105be0124071823d022e024c2558bba809305040f093e4808b08fc0d280fb06660c9c39383b10bba067c07180f3022e04e445582df0a96144201bc2ab016e03ec02180070092000c2c382ab016e229439383b1034a23a42d28045053a04ac49d91b5006e302c3f681a3210a1cdc2b78171005208fc3fa80ad0d760474089810f07b20f2433b94490b8e12ac0c0c539160d05c65f086c112ad00de022829d055602dc8da80070092010c49d812b0e4e0ec401b8029047e1fd413b86cf060e24e201bcbe10d8209dc13e8307006d011600180490086001c0d288e9055602dc452872707620114170868502e2068c2b68563030225fc285835d07e2133404d92a5243211820c0c5a50b0e1c9c298854b0b8e502c45688af024e406c3e683cb0bd20c120b8c2ab016e01240228c2b000e1a14021872705c2000c0d288e90b4a161c45283b119ea25740c080e304ee09f403d86bb0d9e05ac09c82dd1b6e0854047811724f2129c39b83c8808b000c0248043000e069447485a50b0e0aac05b88a50e4e0ec400b834d0aee0b2a01bd1390239000e02482ab016e010c2ce846d000e1c9c1d8817900060c9c19980fb098e07c410580451da2068c11e856d0ae2077c0b8850f02a6279c16091e707c207fc93c878b090a045c12882d3006d05c63c69139021501160bc83b10e4e0ccc19380fb03e2131c105914306c64f9485d829b03be045c0cf804502a611dc283415382e2520a022c47909f1000e02482ab016e001c021872700060b8407d8045007e14340c28ed102a6076604881f90101061607d8c2b0d0a004c39383b112ba060413b807b02d6136c09c84c702f20b7410a8117033e4bfa0c0c727069a061416d927905362354117400380920aac05b80430b3a001c2ed88a50e4e0ec407d84c703b6078c0c081a30ada07644f3948305aa0f846ab850d04fa37ec08e82a124f20b4c39b82cd00062a4a166ca930b0e4fbc5e7853928a22fba0ecc2ab016e01242e08007008603ec1d8872703b6078c0c08ed1047a077c2a5850d0d4e4e9c08586a305ba355c58c85031bf60b320c0c2ab016e010c00383b10e4e03ec0ed81e312ba07620b8c4d90215012602486b4827748ec4574049800e01240b88889055602dc003804301f605c42b58049064e1c9c3798a1f1c0e0ccc87486d70b020afc0c081bb07d604ec549418180860aac05b80fb02e215ac003858100921bcc15f832706661c9c50f8e0721d2069489c822107d60f941758117015e0602175c4a705d50f96a1385df10421c442ea42eb8ec22d0a15fc3e1098211620b8c2ab016e001c0218049064e) (ReplayFast.packedGroup 6 0xaac05b82390006002c02285870bfe169c2e488af004e035435784e1208a17d436b8664804f40942c38057263a02f2005c0270eca010c01b82ab016e08e400180b900162e4c06a904514da03ac069837109f62a7205cc5c1004e00dc15580b70472036482280a3197e168406580e10e56153c10840a38b82010c0514027806e0aac05b823901720ecc02285ff0b4e009c06a86af208a17d436b8d1a8173010c2e08037000602e45c980f116fe0c2205cc0430b8200dc15580b70472000c06c9045230a32fc06586930a82155c80281711525002e2c380b901e603ac069800b02b6389c2e884b7167503ce05c858714f62a0c5438a7714ea12dc1ca889a81732e4c53f8b1715fa2bb45968b3114c630b44f1402781e2010c01b82ab016e08e400185870b9222b445788b920421f34434831f004e02e46628a591376146454740f1808600dc15580b70472000c53f8b17165e2bf45768b2d0636278c45c886911ce298c4768a98808700dc15580b7070a08e400185db074a42840d780430d520b14078875d06620c2472d9139058e18fc2fc4043806e0aac05b81af0b0e000c02180450bfe169c2e488ad115e4084812805708fa331481c8a5880af49745314043806e0aac05b81af0b0e176c001804302d21d740788057066222bc7b6925d09e903c653f8a6324de2cc2061ca8709a229d2005c92d14b2002c57840bd863e06e452d40b9950a2f0453a40458f460ecc6c08385008a00ac38e4045870a08e406c80ad11fe2894089802880870e1411c83a52142036401589ec806f00dc0228003055602dc2e080bd008602e429880c30bb64ecc2b688cf036d02e60228037017a010c2c382ab016e169c36a80030b8e04ac45688af11720a745019021204a21a405c80c7112a1dd42e6938b062a1c340a780e512d64a6c8ce94071da2355c36081c2818f2e9457c40c3827e169c9cf853b07a62c72021c0bd008a010c06184dd018e13a458f40c7808a02f402180c309ba000c0638327053a0aac05b83ab0b0e368447884a90f5d031e53d8a6f107a293a061c043055602dc2ed80450006030c29880c70a7203c407580d3135603cc55c8af508aa4e72079c0370d0612ac10940f181722a1c7248a74818f29fc58b8b3101ea2bf2061c0430b0e000c5c980f10b8e2a1c04fcb31146a2bd2021c045000602f415580b700864e7c04f80c70a762a1458e8b3d107a4e740618a68818f027c05e804500060aac05b8a7f11d22cc406380c3818623c204fc0430006027c29d86251509027e0228587000629fc4748b2f166206bc1dd80d2808701140018b93017a137c15580b70086161c2e388ad115e406c3e690250172057404f80c3163e4e7455c40c3a03640841d592df0dba09b406140c7962e4e74558409f86d223a4a39817e808701140018b930b0e171c45688af2042409405c80c70086331404f8b30817b00dc02280030b82279405e85a701e624dc095813f0a662c541e98aae827f169c58b83d3156104ae2d385c7115a22bc81090250172031c662812a81e701142d389e519ce171c457902501e60f4446c412b962e249455840f399ce03ca05ec2ab016e02f42ed813f055602dc05e85db008a000c4f285c101e20f3c0a8812b07560a741938da111e20f42095c15101d6061407acab10eb62bb2078c2ab016e176c02280031726171c45688af2036409405c83a1278627340a787371816034c50a80c6817b000c67380f0813f03ac2c285c710de22b4198901b13ae2cba022c037008a0aac05b809f017a00dc23681db134e03d4598814d0a7212fc58940f5806e011405e81db00060aac05b85db134e14c409581e301ea0a740f0874d24f103d606980f50a72060a0f1ca7f0a7229e2095c727097e0f84471815314c6293c0958e2714b10786095810a83b702f415580b703be076c06583571311077e1d68b3083b70aac05b80450bb602f42e083cf000605440ed894307f9076e0a88183030b14cc350418394c61ddc576415194fa14cc53f40f595ce1ddc52e40bd808a170400182ab016e176c3f78037055602dc022809f055602dc00180450bb6169c2c380bd01ea04fe5948b050a862cc207ac5c7115e40944569021055602dc1d0886f23c21cdc0a78c0b07a2034a05eca6f06862a1a022c0450a6200dc05e89a7271212fc07a88e314d103d64c38958819702b460280d7052203e407a40bd99ce01162e0804500061fbc01b82ab016e054436a80cb0b5601142ce837f065e437c5018ed70ada15bc18a85e50d4e1cdc0c186570dee190c94590e722c60f840578513024e04fc05e858714d21dfc2e34183940621520a8c5c1008a000c0a887ee82ff161c582896514d60e4c50e4151819601140ae804309be0aac0a8895f0b0e28740d78a6882bb161c191829d055602dc1bf85ab0b8e22b44579275204a2ae4a3089c70e1a35bc53541518b0e137c15581af0b56171c45787cd00864f0c9fa806102ba4f340a88965078a29aa0aec92d143a2962065c00314de161c1bd85a7062101162c385a70b8e22bc81280f311b201145938543165d01162c38037055602dc00180f10b4e171c457902502ba03cc46c938b01ca22e443486d502fe4ef40228c0501960a44100827a81e7000c2c380f10b4e171c457902502ba22b4810832f140603cc5978cc515e503ce2c385c7115a))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac9cc8247156e0f444d7424785c2031c09683b300ca0e4c84483d1140104b61538247000604b40044247854e01942d5824705d60972153c06505620b8403283930006031c2d582a715862b5c1b582cb0582002c58e8b1515d21d4439a824d0d9a24e418a80ef27450a9e03282a716ce0022153c0650b560dac00580c7054e0b841b5839305960b3439a8751049a1b345b382e106d60e4c16582cd0b560f142e482c111722b144348a0f12710a9e1538064859b0b841b483d104b90ac65638b67162d0a9e5b38abc851700245b38ad6818f01942d580030562031c58f8b0515c60a2c4b98b3a851701942d58b3100062b8c1b5800b15ea2c7c2c2839305962cf41458ab9059a2c4c6098aa0851701942d58b3100062b8c1b5800b15ea2c7c4cf828b14d5031e03282a715f2161406389eb1601031e00182a715a62bf40328377018e0a9c0328afd1c4e2b9457c82b11b32267c49e8a5a854f0ac400180650b560b841538ad7162e03ac1b586c7163a115445685c70a721da2232ce27058a2bc222ac17f24ea0c540ac41f983f24c72025ce2702fe05640258c3a854f0ac400182a708aa2b6a153c06506d611544f488ad11b62a6480d82a715d9115603284ab0b0a0e842d5817508c90ac6032847700ca0ac425040c783f2031a158c06508aa0194158808705c2019456385ab02ea0f14232c5c90fee1194456885b2042148c2e64477963e2d9c5674455810e2b0a0c1c18305a9019603281af000611545398a4f06ea29ec2c291d313d111560d58064880b2cb44b98b1680cb000c2028a7b14fe29cc2d2806512e62a0a032c40508aa29c453d800314e629fc0328a870d362a1447a899b14dd0196202845514e2000c5398a7714fe29ec03280e10d8e29d4542899f14de0b3453c8c1314d911562028a77172e101453f8a7b0b0a000c5398a7706d603b4542839108aa2a1c1608a7d13d222e44348a6d00da0ef43428a75062a215a22ac40514f6255453b4405834a01921e4c2c115f501962e081b7000601941e48ad314ae2b7c56b8adb06de263a1e4c58707920ff62d382eb0c11001e00a83b101f6001a1e4ca5f14c6299c2d2897286af24745634247848e2b0a1a1c3570b91091e4b98aca80cb161c001834300ca2b4c52b8ad7048e0eb641e8aa4848f000c00a8bbd0d762b8c255944480cb229420280fb06ee0ff447485a50b0e01941e48173048e12ac58f8395091624a448583110f6e216c28b8722848f091c3ec85c880cb297c5318a6b075a27a407086bb115e29649de8064880b00545de86bb06ee0f2457c823b14b50f262c383ad079212ac4128b1e8793169c84143ad8b0e29ac1d694448687161c1b083c906ee23a42d283fd068610141c880ed094a0f9423d85c91bbe12ac07a8ae8880b2ddc56143fd95f22aa441e8a5a87930f241a143eb8d362c0a1eccac70d362b321e4c3c90b4e161c2e488b910d20f641f58afd06ae298a1f5c5a70b0e1724457902506ee30bc1f2c8b910d20d5c076806d14d2377c52c43d9957e0da40368ddf15790f261e48c570d360f462558b1c8687161c2d383cf0b920eb41e289e9163e2be45d88342879f22b480d815113b62c141ab8a6a82a322e443488af06ee2afc52a8151159d0f2e5638abf159e1b1c56643698b4e0f141b441138b4e0b845568113156d0f262558b16878b12ac56143ad8956297a1b4cacd0cbe2b1a1b0c0b7000a29ca1abc39106210d0e48589da86230dd445792d3117103b61c882ca8187030c43140e9893203b4074885b0faa148c37f84d686130e44182d2c520624eba157c9ad16d909762c383930b5605d41b593cb0b92097445788b90fa640944348dcf055e2712162c3710b560b14a3642cd8b4a0b32179c58d05e5076607c81d885e314c441842738bde09ca175c5ff01650ac61c982b081a3034447f424d8bea0932170c587016502de15580b681bf09d406f41d1872e0bc20a4c149028d00ee01d81d082bf49540af42df86ea160c098813b8b5604ec2e342d58b5616145c642cd896a0b32169c5a50b562e3a166c53921c105662d481588597169429d880a858b161c41c42c19192147a0acc39502b10ac61d0839d18390a9e9d486bb120d0a4e26386d50bca1d2c5b9428b819a27a2131c38f01e9090e1d0858902e643542e489fd115a22bc24c8c4908fd08f640387cd03be51620a6c58902e6172445788b90f9a21a4809814d2851084614b83471989082e1ce90e5052e4c6a0fcc8f103e305fc04541e1873e2faa0efd0212036246a0edc5390115070e25989fe830b0e7407784af13f9060e403817fa042406c42c91e080170c5c005417187d608820aec297062e44f20a8d2350e1d05361b9839524a21c3a089c4ab0cbd03d618b829881e705cc33340f18bd62932070c9c1101e01b206ac2970632178a069c53915f9032e2be824281871f3405ed02102ea065c0df84ac817300ac240404b87260db42d585c702b202e402588ac81730db42d58c390b8d028e14e89c280af0e8445a40438cfe32ea01bc4f70901002e0ad859a800700dc15580b7000617040058935036e0eac11c81771199002e01b82ab016e000c021800b058a161c5c980a31746015c02480d318fa0dc43d788f111f6408480d885f0b9a171c76d89cd03bd015e53f8a7702a2030a013cb2f05622cc2005c043006e) (q (ReplayFast.packedGroup 6 0x29ac594816523a622fa083c3770582041c2c3817f1241041e06381ab00ae06bc5278a8714fa03b404540cd82e620ca011c05714d22c9c34b8022818f000c02b84c70b4a031c56980cd15c604fc06b81a514e60dc40c080e501de002405686d5052625ac08b827b15c20d340388741020e23ba0c0c39306e2161c2d29103032d04fe0638003019a2b8c02b8a570b122d5414980eb8dc62b82066c003018e2b4c02b80cd01d61aac552836d034a29cc7138ad10b0e115489840eb86c2021c00440cd8006031c5698a570b120dbc06680eb14e6389c5688455125103ae063800315a60e5452b8589116a2b8406685a501f624a480d938d13821cdc568935f151903365aa80c780ae03ac06680c705261aac09f8aa914ee2afc1b98bf2827f015c06680c70d560a4c07585a506d604fc06b85870582077400581810042060c1418ac483071cd43a8824d0d9a09ac7ca810a8303015c355829315462a9c5579123030a15bc0a08aaa818f03ac0638b0514ee161c1bb808b02ff05fc898414d894229da063c0cd01d6000c2d2805706d6031c0a68a8700162bd40968aa0829b161c1b580e103f205320a8cae7025a2a4a0a6c057000629d4536812d8d561f82063c057018e2b3c3558b56818f0b0409680c7010e2b12063c58706d6015c26380c708e20dac02b8aa303b64e6c0588ac0825b29c40638b9a81db14c44a281e2819b0fac07580ed0006169402b836b019a035c0a683d907661b54160869b164e2a141c9800b025a167c13e827901ca07dc22993a2829b015c34d82830d562ada066c057029a0b0434d8b27150a0334011414d949e1cb453440ed81d603b45818b0512ea29dc39c83a1055a2f4c43784930a5103b607680eb0b4a015c1b582a701c21b1c0968a850b0e019422a88ad03b61c8c54f8b110a621a1c4be413f8b8203ac0db40ed81d60f2c07684f314ed03b61e580eb054e1b1c0438a8481d703ac45280ec825b1a6c57940ed80ae03ac0d280ed06ee04fc52d8b0505822bec04585310a7204b209fc0570b0e131c2d2813f029a0b045948165135105360b985a5072a06042988539029a14cc5848683125220944858183042505362d2805703020e540b986ab02a2053449488251216060ea2785170916216a0c0c3950622171a0a8c5a500ae0c442e383c70a622514555413f94d6038452c801314a103b60d283eb054e015c07683950622008c03240ed94d61b1c53440eb80ae03ac49581a501d60ddc1ec83eb00ae161c1f280ed0a3e008c59340eb834a169402b858701d6296c1608afb079e171c1e38531025b251457b40eb834a031c07584a516ae04ae365882481d7169402b8a550b12054428f85c7078e2b1429889451581031e355805680cb0aac2e086b919ce15444f0900880af01942d580eb162e015c596800312e62b6a02bc0eb162e015c0638065027e0c040c140eb818e04ac5fb80eb05c20ff2095c0eb0006031c03285ab02562b7c27d81af068904ae07582e1018e01942d581af05d6172445789731695044e34d8b3881d7000c02b82e1018e01940c785c101d60c0436a811315ae1a6c58e827f12a20604095411380ae031c0758301035e000c0328bcb204233140968113075a295a096c05701d61b54063830100060b84032818f0b8209fc4a8812b0a722b9a089c99b022503ae00180650516031c0d7806501d62b0c1468a5e81d7015c063800305c201940c785c101d609fc5b383c513fe2af2075cb6707b1015e063806500ae2cc40758ac7035e23a49378a6281d7031c0328057166206bc2d5800315b60ddc1d0894b162e23a4531815f127a2cbc810901b265e065c9d4826915d9015e00182e1018e0194075805715ae2b8c1d08e27116a2b44570832b24ea2f2a02bc0c7035e031c075806500ae2c7c11d8a6a80af0e9402b812d039a2f2c2c941cd874a0b840c792df02fe0d34967812a825b389c99781cc80af000c1708057048e0a9c11c83a1116a4b7c49e8a6881d7000c17080c700ca04b457183a1116a2b840d780ea825b031c0d780c700ca07c40758b1f14d624f441e9021157233149978af481d7031c00182e100ca04b407583a3259e0cac1a2834b1b4244c2096c0c700ca04b41d1932f259e0cac1a58da111e24e7449e8a52825b0194713812c83e3000c17083d9048e0e7415388b514d20d140f8893c854f1a6c59e424785c22b5c58f855f1639060e5b38ac680af161c02b8247167a29a455b81831879015e58f80571639091e29d946f115a406ca398a6b05aa2ae2096caf512ce2af2063c0650b56000c0968af915a6031c4b98b00818f000c0968ad315fa2be406380650b56091c55f86d50d362c0c47a895115522e9c4d74247825a2be45b38064825b000c03282e1054e2b5c56d812d15a2056c25585d0825b031c09682a700062b5c03285ab06e213ec56f86d515b60b841c99399048e14ec9fa8bb701ca4ef422942a785c204b40328393018e16ac1b582a7080a0b2c005837905622ba43988a94856301942d5836b054e101400582b112e62bc2158c0650b560a9c1b582e1072610141658379025a031c398897315390a9e1b582e1025a01941c980c70b560ac4165800b054e2c749cc8ae885631cb459788f5027d0a9e063812d06d60b8403283930b560b2c005824715e623d41e98aa6848f031c09686d500ca) (ReplayFast.packedGroup 6 0x31c3b280f7026e161c083816701ea405c188838f15321cc457641678162087c533413780ca041c1ab80f7801201940838afc80cb02c403240dfa5aa29f2058c0c70352015c058802305261aac07b40b1834a015c0d482ab0162037c0e180bb06ad037e05880570b4206a415587a301be0ecc0a481c281bf037c5418b25055e2b2a06fc5870302082c5b640b180ae06a41b580c70556169411d80b101761ea400580df0512076c57840df818e2a9c3988a8881770ecc2d08389114e27746108239183e4d8c13b80df270d02c6063823b035202c405d8287145902c62c3805715062b2c12e8185094e2c3c0588962817706a40b380570b42229c09b89dd018e16942c381a9072620140fc8195199a1d440a780e50176091c18a830f03e2081c4f942478b0e0dac9e889c484770b042d280570b4206a415587a304762c941d78c01030205261c48149114d08ee1b58a7d00162baa0f8c3af0fd906a60d281f103510846260884083e300240118afc83530024169800906ee17dc5804149847220a40a44167850e29c20a0c8a7183e1272063c587018e05041c4805711de049c0b389b3165e031c0a0816700ae06942c3838911de049c4d98a850b560ddc011800b15e6201466680e5093a07c41ec416780ae161c0048b03275e23ec42f90170d562c02063c00902ce2adc5e48b39018e2cba0b3c58702821a6c0b386f502e3069453f41678d36002457e414182ce0504531416782ce09642c3800906ee01949868737020e05c45978715275e0c7444088f711f60d0442287db0fbe217c15d877d1492405c24f417196061a6c57e41678012059c52d8a55061229a20b3c065020e002457e8b2f11020e441ec4065a30a0026032800900ae06ac0d78171008a04340d48a7315be16ac1a285f6821b03640b3823907021a9412b8a25008a0ea441b81bb0f8a28bc91c85630ade0034243810d228106a6004805702e203640b3802b07020ea43d1823906ce0a5412b81cb035e161c0d48a6914b20c641bb8715144106a603281af03522cb41ba820d8b4e17da0d4c5a5041a23940a041678752059c36c897682e3019410881a900ca070c0b8821f8966161c2d385c9115e40941bb87ae82e306bc004806502e2299a0d4c1a900ca08460018aa517922b7a0d4c0650352070c106c4b30225070e5588bc9165906a62d38587064217243998ab6830f4ba40fb81a882cf08e41c0802b144500260d58587030e29c40328acb02ce00249978ac703862af2004c009041a2b320c3c187016e059c108883705ee29b2108c58704220bdc5394211841a0bdc542420da75e082e42988fa830f02dc0b3838100ca2b7c541818716724ac454e4187935a4eba0b3c1ab0422000c03287a9145a087c11a820b0b0e0dec0c3820d02ce006c56f420b80ca082c3d4828d1459087e17b8ab4830f006c5964167873a061c0b38af0842301940d785870416000c1088009154a0a1456f42118f5216ac1088acb129a2a8a108c01b21ca413459c41f183e20e7400d80ef12d901960d78064841b0e0c96741f18d362a12032c1ab00ca000c2e08057004609fc26382930d5607c454c4065800606ac03241418d3629a2032c20d04224ecc2b7802314c6015c59785c300ca365458580af02810836106821180462b6a106c02314fe008c1068b5f16e2161c1ce80ef12b24fd2106c28d07b10746323830e82cf2af41428aa680df01bc0b3418782ea08420bfc10904a105c60d58573055605fc195873522461d4499792cf14261b5c2b68563069606cc397818703a2087c93c81710a2507462e08b250a66181c38683510f321e6c33e854e830f2c6c2398ab482ff2a0c57883750b1205cc14b8c670732056c6628b25102a205c3e6906f030e02bc106817f03a22c3a106ccc5102e213440a87cd103a056c1cc85a516360bac50b856106b21e0c28b903e84170c2c52a41f1866a1a1437c820d0c9a07c20fcccc521ca2af20f8d061041a18dc0f3800d2121074629c81d083bb1b4437c41d18b4a12bc1fc855b06b1073634184c701ae262c1f0854b21ce0afc03989f124fd065e3a7909c82ff05041f0854b08ce09ac2b34107834a041c00183450046073456f4107834a07440cb85a5020e05fc34d802301ea0ddc2fb40f594ce2ce40ed8af1178a03d20edc731153905fe0e8817e83030a1c562417f8b0e008c2d2805714ce2b2c96a839106862c9418884af02fe1c8a083c1a50046041c0c081d186ee07362d285f6832f008c0c0c1ab1601041e2c380230b4a041c09f83b101f606042c38bc9129e405c55c831104720e3c13b8af503ee2a820c0c2c10046169402b8b3b164a0e541888723078e05fe2988945161d04fe2c3810707720f3c2e483cd072a209448589db17c9041e533894f14d503ae1448b3a8047015c00180c7035e161c0118a5701d6041c571829306c20a34004410780ae031c0d780230006295c1a281db01162b542988533128a2b62075c00301d5008e0638057035e041c09f829305821a6c011413f818e041c02b81af0b0e000c2e082c10d36008c35581ab04fe04fc0ba817f0302060c4a48abc83070ddc14b8248830305d41bb8aa3154e43940ad8297102a48d40e8417f82ea2954529820b14b104fe1bb8a4f14e229bc53a8173046a0e5c14b8668820f015c06381af0b0e131c1bb82c1020e))) (q (ReplayFast.packedGroup 6 0x76c0c083d702b108ee2ca855e8177011405d42339006075a10fc44f008e0fca000c0011ab5084e0008b40842300046b8420d80022a02105c0011565081e0008ac883f3000425d41f1800231120f1c001164507860008b8a83bf00045ca41db80022bfa0e6c00115b9070e0008c36837f00044a941a980022caa0c0c00115dd05c60008b3682cf00045994165800229920acc001166905460008b0c82930004601414180022a6a09fc001173d04ee0008bd0826f00045b5412f80022dd2096c00116c504ae0008bf4825300045a6411380022f8a083c00117e103de7918f2f081a3c9a07ad149183101061ca804081db04740ff827c81d31e943d3808e8167000405940c38186034a06fc001132202ca069c3b32615030e4e493b4816b18744e9409f90760652045c5af02e6165449490212036478460389cd2752148c24c885a80cb166445b4057872616541b788e70b36030c430404b8b6a3332011c82b05e2008c47c84211fa1008e21694348037000435c880080171c4c38a8bbe80131d341a8400582ea0ddc14b83470321000e627800180060004011800515b5000600081ab0011000600d800515be29cc30980008013001400080090b12002c5694001800a000452b400980122b8a00dc00915c6001600d804b0116001403285a900ae14c44a2859d00460dd42c48b0b095e172412188af117229fc91a886903561c3c069406582ce022a002c04b25aa16240048b290b52001458484af0c110016004804b25aa2ca42d4808b0036008c2c48173080e001457d839507762094485944f0622151436485c91132122c46f892904c61d1c37f885a800b002402592d5165216a400283750b1205cc0d580df047a49bc4dc8e13155e02d409480651251022e0258057003614c404589450b4e027c29c8b2d0972239204fc09f161e2c2c083861303c5027e004946a8117012c96a8b2500122ca42d484b311c9012e000821f14ce008c531401b8036022c04f80f50096006c2d480ed073600040748a5a81db16a40008b65072a03a64e58bb68037012c04f801b06ea16240048af5150e06ac2d38b0512021c5a04fc04b013e03a41d085ab0002001452c85870b8e434c9fa8377115a236c35d80e505da296c119933e81d316ac0ba858906ea0b7c09d85c7025e04a403288ac813f012c2d580090036162404f85c6809703b4025808b86ea022a032d01b20420e8460391e1275227340df80e88097012c03280f5800203d2032c005009603b42d480f700ca03b207bc32b24ea22b4391404b81da00042c3804a81eb06ac52740ed803600245988697117d01962d485870b8e22bc8129067000229a2025ca5b072a0dac0008005078605648698737062a294435d85588037000409b400b929e2b7a000c00102e2161c001804b00ae01941b8801b01da073400585a901ea236c07b85c9095e2b5207ac0030096001402b806506e2006c07681cd001616a40a884af210501962c3806481db002c02583950b52015c00180d7003603d407686ab06e2044c56c8bab0a6214fc5468ad50f76026c07288dd274627bc18a89468227015c005804b01ea0014001858701da0dc400d80f7025604b43428aeb17562db4298811311e104ae54b84e516da14c4a34818111e1044e0ef821281ef0e542d4831711b636b449793a281db161c2d4800315be03b459240f58b0e253a076cb6d11e2070c47d40758122045a032c001165a002c4a7804b80ea000600580570b42000c0d78005020e008c0008a7314ee2a0c07080f714ea0a240a08a6e8003008c00580570b42035c00d800500020194232814106e2084407685390b0e012a076c2c5161d0196011800b035e2c042c389ea8003008c00580570b42000c0d780050b0e03b423283ab00020dc40328c0080033084000814881db000c1e48ad2809700140258998816f0a245554065800a147c025c04b1159002e0048b310012000c57181af160a0dac00285a5020e008c5438b3b00162bd42c38805051233346318ab8803700240d7800300362b8c57088d315a5006e0d7801b00ca2cbc0d7801b00ca01d41ca830480eb06bc57e4065820e008c089869b150a0b14581401b835e002459e8b050e5a0694543400580360014563401b820e006a002c0050356006a002c06500ea006c00280b700ae03b409584a481db006c00280090b521aac09f40b7873e0aac52d86cb13b6015c2c490d521a6240c0f084a70a621f3457b8e131372049c486888280eb01d4004876f003501d602b8009003600140328a6b25aa2ca42c3839106222cc42d388bf0b92129c0b24065834a006e00d8a7100ca006c05b807501ea293c2c3805714fe008c54180ed0b7503d600d8065016e01d42c38057035e29dc14383bb15062a140e681e114f101d65398a7d16da01d4478406581ea006e00d81a900c9070e0ef93e28353161c4f58acb00462b1a0c2d39b154506060ef892680cb019400dc0870036059e01180091661006e2c3800900362cea09bc00914d5037e06f8a7281ef29f41608a7281eb00245434065959e002600180090046019456d400980060022063c239076603ec13b856b060e4c32004c06515be00241b8820c81770ecc3d185a101760522004c00900ca2b4a058cb5f05062d62032c0650162031c00480f51bbe008c57e8a6304c62bb207ac0650162) (q (ReplayFast.packedGroup 6 0x46c8a1820f0472000c0bd9474800706ac0d682050676000a08dc1ad000e059c07d83b102f230ac04d868708c2093427e83e107ce094c09a4059834a06ac0d6823d01c601ec0b581232432177400d819f035a001c0b380fb076205e402c827d06c6046c0a9c4812415046e12080b700f605ac091811b0bba054c135866b18560b020a9ca090165016605b80e300f605ac091811b243206b4003816701f6006c0cf81790d9e1b4c13688bb04d61a1402c810f042a086416e8211035a001c0b388a500f605ac091811b0bba0ec407d895d19ea054c3ce921306ba0fc20a9c19f09fa00fc0d281ab035a001c0b380fb076205e41b3857f07161aac1294059822e04fc02c81f509fa43642bf40e38bba0ec40d6800702ce03ec4ae8cf50036067c0d281ab02f2222c1df86cf0da60d8c11c81e5016e39e4169826b02ba45d408b80e3048619dc28a84d924f2120c3c48152848704fc0fa850309ee4bfa0aec6d30d9e09ac11c868502ba08bc114829b021e31344f78211888e02ca0aec6d5029e0ccc0ae41e5835a001c0b383b1077e08e444586d50bba33d400d81a5035603ec03e809b059a091c071898b0eba0ce489c845e80fb06b40a0401b835a001c0b383b1003615442a7807d0bba084408781e5077e08e40a092a510ba0ccc9ae41e58a9e15443419219170a093203ec163131a01f40d6800702ce006c2a881610a9e1a0c12682df103101f60d6801b01f605840b1854f089a090c08b401b803602dc73c81e51416223a00dc1ad000e059c00d86830422043c230921900fa25ba108c1ad000e059c07d82cd0281006e0a781a5035a001c0b380fb07620b4c308816302c2006c00a83bf047208fc12a88190872244442e8112803706b40d580dd034a001c0b38fb900362744246821085a706ac0d681a5047908460b884a902b214b40f1415d839a076c0b8818102ba06a2001c21100063f02162cfb705a63bb2102c00702ce03ec36a82052619093622e81f5016d06361c3818c83fb076c2cb85b903fa17620a8c757136d02de05b815115ed073e9d8881482a306d40a840b781660cd41438335049a0c445c3834114ba02dc4ea83050dca0ee404f889506160c5460681cf0589027e144886110c6408404f43418362054219ac31115822c3c1418aab06431aac059431186420a240a8831106090c86182815103620c82185c15100da281c18543218642218c1268a7914ba0dbc0a88639138a0cd405b8c08866b0544022902f16220ffc573806d15a90c8652e81510c722c3c1268a7906420e4c1894321816e011456a4313a46a0a6204fc5b50726027c66643118c722c3a185cb1107fe2b9a182c30516250c2619286e8860b0c140a881b114ba022c585430582a206b453c430188da02ca0d0c34b0692068217bc4cf06bd0bc666192a3199d02f61b88395077a21842db859b10c61f349ef8595110202f2177c565290903de07b82ef1e52102479242ef8826107c79042038cd61d4c36982030ca9094e235869f086105ee1f09402802b48647b782ef219a0054230824c802b433417c807b0432381c6f9825302d222ec455817b0246005422c87bd06c6500c0cf848085df433417c8407027e086445542ed820a1d0a175c4c701650b867db86ed1f750b4e2498fb2859b1334621415f8476057a0e1c0791f05011602280b282930dc41bd8148825b0b340e1836f02590b361b58375026d0b2e1778ec68503049c4bd41e7863624c414a413f85960b3414082d31d1504a60da8141065207dc43683a507821e0c1a5834d0356270c3e78109045e089c30e81b303cd002e0058be90e322f0a089c13f025220f408942df815a02ca12ec3ab062509262378ec31ef607e2063c66b0cee03a2003c007035609a2003c2490416031c372800683d30e540b840c781f6031c12481e904ba082a0f4c0c70302092416f81cd01f615ac0a783b10cb607a41058239077d092614482de818f0b7c063824885bf06ac0ed42d596762b2c0438a8285a70b342098e9a859b0b2c140842908223a32140c42d08560a02165c82f27de10bc20c8fdc858b2f345d4828717b501962628064858345d40fa42bf95a61c6457d42bb875e1f22156c1b322e907d615689810f2607d209dc12b027604a42ca848e855b2604156842108123a32156ce85082a3f1a145d16126a6192c4c941c18516299c59282a702ce0ab42df81c115be2cec57882bb147a2b2a15dc2a702ce0ab459d873908750ab63b282ad080e154c158c5b9055f02cc0bbc59902ed0ab61458a67054e2c3c592836f099616c42c7934b11e223ec81087df153a3334a14809b0d650a9e4598166852b299c145c1b102cd09e672688e684d3076c143820684bb15ac1da87a302f2257481a41f1a47a07c2126c1ad02a107f626280b282ef13142ec413581d215fa081c20701de083206ec3150422050405981db02b20c740e6824d02ee31441c381a501ba269c602820b041a078c09a90e305120a0c4788167040e07f40818170849b05040ed831502b20c740e68165042206dc05981cf041609340b3892920360974131c283040d097612e861102e24da40d4425d87220e54103861102e1093605981cf04930a2410541cf81b2179a081c29d0daa07dc4e18605039e09ec081911c848f1a1c1174107827604fc14481068487033c059423d82ca) (ReplayFast.packedGroup 6 0xc7418d8ae31542028c57a42c185062c12151c1391ff90a7e0da8170853708e40da81b1160a29ac05980d912ca027c44a8aa1208a240213cc0e506ca2b8c9978279072606c453585b506262054666427d82ce23d40b8427983b60ffc5824277988229da139c70b011d09b631c854d0d062f5c918411d823a26fa135c2f50d9a25e205fc22f0462463c05f426189aa225a042c085224a019a0fec261158d07ae25f80b2832300341f9415f9d3e3fec0b18fe8824f16d40cf84d502b6004c489819081a3403c80186e720210326596927102b6004c764406d8166063c1d080c900da03440da812712164ea4355815f1b32201c43088f104f23b120afc7b10d7e0b52068c0c900da06c40438a5525e62942064c1b102be07ac0d8815f14ae02cc06c80c90f024bcc068415f82be03240fe808715764bcc54641fd874216dc0c7830903fa523c3dc41fd8166036406887b10d7e1aac16a40d1853a0e14015823901a20eac433825682bf16541be81b501661aac2c88b0080db06c40af8a59036a4974093890300d9057e1bb815f036a1dc409341eb836a296a0afce270362298a064c1b10192389c3bb8a62819302cc0d88a5924ba1aac481938515e101b64e680b303620324431806d270a1aac57840c9a4ba0322093c127160609ac63841278362296c82388f120362bf40938b0528e6388c53b8003157d049e0d685b90362296c96a8afb02be2bf429880b301b21c546be81270af2411c47b87db11e2408418f83af03d61f14580873702721dea0afc1b114b64b5457d8933035a29dc0af81fd160909ae0d88a5b031e02cc262859925aa2bec2a4925d092e240c40a8b052752301c35d80e5029a2bf484483ab063d009e198802684b72a5c54c8a9f154229b499a8a5084a744e412982da84ab1e843cf82430df1094e08f8d4e849313242a689950d32090c44f424780b21404126408d80260232121c7010bf508fe16787c6811b02347ed4089880e022211ec4070cc507e620381f8843f101c1ed4219880e0fea05bc425016d085621380b68423108c05b4205896202da0fac421016d079620f80b683b310ac05b41a38a7a02da0cfc535016d05fe20d80b682f7106405b416b882e02da0b1c415016d058620980b682bb104405b4149881e02da0a3c40d016d051620580b68287102405b413f885a02da09dc429016d04e632e80b6803b14dc00e400587320012078c4bf01e104de20f8248822b04540bf40b58c8e02d209ac5fd04e504be30d821e825b06b4003412b86fa12b2091c3a104b5046e2db876a822303a443940fb804a061207bc619152103b693894770035006600c814281c3107405b40c584c6082a00fc4a3003e051205fd2dd0499028605080bf1d960b9477540bf85ce0b2a050cec11dcd01f635f812a803b007417987130b1a0cfc44688f70f5901ee689833880870a945a34041812a024401440118022006404e40238a8e462428280b724e203da00fc01f0032040200dc02308c602da00bc813199d004e1fc80b6800706b4003816705d606ac0d680fb0762006c00980dd002e0104001833d1f6e3bb42498fb324323b741df4041835a03ec00d8013000e059c0208687016e143416985552536089463b4041835a06ac0d28017025a03ec00d856b002603741d881a30b4615bc2b6800702ce1be435d80c5008202bc08b88a917be024401482d3054604940938626802f06b407d801b0356004c0d28017017e08f200bc1ad0356069407d801b0ad6004c06e8017015e010200bc1ad002606ac07d801b0ad6056400180dd0762068c2b7856d034a045c454804323ea005c9418819016e15549df87f8808703ec1d8801b034615bc45481ad022e004c0d5856b02b2000c06e856d00864a0c40c80b70a1a15549df8fe7200a104c7fc4043834a06ac0d68017824e04ea009c3b101f6006c0d1856d0ad606b400381670086004c246811b0da6005c14f81250272050405f868506660b342a79230802f03ec1d8801b034615bc02188a9035a045c40c850d002e07640a04013835a06ac0ed81ad000e059c07d801b0ad601f40098171035207340708180808703ec00d856b034a06ac0d6800702ce02bc087804300f601060ed81710082059203dc31502821a149914043821e0ec407d801b0346168c2b6856b034a06ac0d6800702ce123408d86cf0da6044405083150282010c076807b1b4904461938e512526486408886770c420932050c1670142046e13e86f912a20d6c1a686850cd619dc076871f1a9e4a2c2e540a1829202bc08d407b814236fca068485049a48649a9807b0f1a118a08dc6bb1b2a0312089c1db01c7060418b81cc80b3118402c40cf828e0492062c1371b5a04ba03dc22f0281005e05980ad002e00a202cc13f016d006e00d805900f639e406281ad000e059c101801301f60bfc0d283b1019e222c1df86cf0472038c3a6810b0225038e93c808f0d4e044a067c2ff05f20c1c93c89390bda03b2062c05900f639e416f8255016e06b42aa8a0a80f701640b181ad000e059c00d80fb076201ec3fa823f0d9e1b4c7c1827705f20c1c06286830a962912062c1ab035a03ec06e82c480f701640b08163035a001c0b3801b034a03ec12a881907d2045c06280cf1846421412686870225016667a801b033e03ec1d880e300f648640b5812300b2)))) (q (q (ReplayFast.packedGroup 6 0x180443086bb03ee080496f87f5048201f419e8291180a309c083407d875607a41b883bd10c24b7c30081f70b6a36b4089807d02cd044e1b8834d0c0208040fb8dad0d7602cc06b88ef022e254490140f981560c5406e814126be4a6c18181d6819f001c10640ab83b601d600381b7019e02ac17580b304160a0c06b85a1040e05040568113031a03e403a4113822606040b88007041a07342f981a8819f0c84055c37102ce0a1c14481710282081c2d980ab0d7e240c1058239019e18f40ea81131b5906ae00381b6834f081c05986ab0506082a08ec1ff023906963d880488157059c91081f0814b02ac052907c833f03cc0e8868a833307640ae80e11cfd03ce30b905a819303cc06441979eba14747f8418f897a166422784570bb2043c2b7907c831321c444381f882e7056430b83b320b605cc3e0418381fe09520acc617122904c610e941a81873eec7d681471f65001e050800303b6031419080068117030c530407f9da6022c534401d81421354061807f05d22b84098801c80ff2b4c428807e8187028452d82e914d1007626a801d00fe2b82002c0050142030c06e81db03c6056448b820c800b1ec400241798d4e02ca0b9c6411ada1a2a0add1d9243d052602e917908a100c60188088816f02dc7e58e8102f63f0a05bc15b016e05247ed415b9d120514749412d8df2070c12641299f9e3a6410a8ffc824f399c0b08e6282431e5410b410d9ffe3a94806816328ee3fb2081c1b114a503ce079814302c63a1a079ce9103ea3f22075c23f0f89038e33d8cba81ab030c0db40cd9f6a3ea40a38fae81933f3c74c81491fc1001e0038056818706940b2837d0006081c3d88049035603740ed839103d902860da8017802e06040d480a100ae04b406a40a1802e0604050820b0352033406480c3040d033600b818103520334103800301ab083466281af102a033e92e8164819b005c0c081a902b21cf4050820b019e073406681710eba396433340cf8356005c0c081a9041a1a3c051832f028103363d181590142082c11a801703020dec0d480b305560a5c38a831926ee08340bc81a70b7a4c3487481651a02454c368817301aa1d7c97e81e30e0a210c2ce857f05020af2064c0050d1e08341d381a71462059407981cc8187005c0c083a51462073414b81a9000a1d14050820b06f616b40d780030426083400080c30d76066437d890501ca4ada061c0b3098e1be43428140802f005c1bf8323053a06bc09481ab02ca081c0c4820c802f06a40e680c30092056438a8129040e06bc0d58165041a040c880839d002d030e0e680a104160324061839f035e03340b240c993b6030e0948206814306a40508171035e05940618181025230c410340c3835e05940b8948f1381028619080570f6201240ac81a9035e001c0b2820d0142060400080c3039a411c42785c48187001c1068045040e06e443240a1800e08340d7816502520a3410340578142030c064805701450326541816701921cdc4e6901b036224a453340c98f622cb40648b3905aa2a0c7138af1153a0eac19681f714764c14923814f0242314c8ff92b881931ec454180c316021b1c56f82d51c4e28f457840c3836a059a02bc057054d02860d6816680af2c043d8804916720e4c14a888115be028426f8b2d0b62079c02b8af1062a2a7418482a512522b2c81082f081432c043d88049167207045964043854a010c55f406590ee2b92024c0a301d60014010c0b30042012435680c2809302cc262802101a61cdc05986390b720ffc2cc8497056a14c402481b50083010457e8ae514ee28ac57d404995e22a0c5968a2b16490106620804905122ac43468aa68043010403283ff036a00842dc80b3098a0ad40da899101422bf455f8afb01de049a050c0b30b32131424b85310b720ad44c880a1158e2b140098260814303bc1418ab1024e2aba032c041036a0ada020c5b9016606c426282b5036a0ffc0b489910d56036435286ad0376264c985835306920d5412b92dd00ca15d4234828b238e25c4326824d0212010453680e301922a3c0508193062a2afc563893114a903260648af080834114067804081c703bc545400581d6028c071820b021a081c11a820d0352056c1d48a31039a040c002818104fe0a140b3415b84c6076a086c20b021a076c10580b305260a240b3410d876606a410681af025228c40b2818103060732071c0a301d6056c13e815b016606a410681bf017601140868165039a076c04f88e7072626f418a80e302822054178415b81661aac0b38141106e09a2075c0a3035a02cc1da800702ce07cc0cb85ef0215028e0518a87035a05c2051c0b301462ae407586ab167503ae14f8b0502e2028c55c81b114d602cc06c8393050e2a84567823905361f3c8228ae304f2220459e40a395420a7c58280eb053e028c1608ace8147067c0ad8b3d031e29ac494925d2042218c2da80a2831f06c40b8415b82e202cc261818f0d0a15241af8b3101fe25f436986a72496004c3ee8af502d2056c7ab8f5902763d6a0cfc29f160a067c1418ace833f2ca40b880b3098616d4162835f03622cc434c86d30d4e29ac26a87dd25aa2bd4571815b198a0ccc40b826d20de067c009852a858b16d4594829f160a2cf43e588f111fa408443480a3853e2c141c98895032a053c14f8b05062a) (q (ReplayFast.packedGroup 6 0x3f1a083cfcd028a3f72082c10302d608447e1410382063f2c7e281611fa1040e0818fdb028e3fca081c14303ca3f8a000c18f000103e60bb800081eb054400040df84d6000206ec24900010366423800081af099c00040238046000206ac2f70001034e177800081a3037c00040c5932a000205dc993000102d624b8000815b067400040aba6160002052c6390001027e3c3800081330f740004093a90e000203cc9b7000101b62a4800080af151c000404f8b2e0002022c54d0001010e2dc80008083176400040218ba60002003c5990001000e02b80010042000c3d881b500920104003813905122c0a003c0010166008400384c5040a3ff2020c021040a000400187b1009200840218139156e2a7c4ce800100061ec402480b3036a1ab44af8b0300820a1c04f8acd112a011418a818711ad010e0008007016613147fe40418002000c3d880490166008400384c5040a01cc1518a68800700040da8001008202ec00180a3009e010c0d88c3e809f00040d8804e8087000408180418142028c05d80030d7e0df42ca869d2072284453b4021800206b401080430082028c0368a6c809f00040368a4e8083000402082b0808700040da81c7004300040598041000e131404d801b004208bc18a82670b72028c00081ad036a06c405984c5090a045c072901f14ee293c35f836f1341010600081ad036a008400385310a9a151c021804f013608ac1178079064a343c013804080f300040da80a3035a02cc26284ef022e039480f8a7d14ee2a1402ac2e914fd013e000854d0086151c0d681b104b5010e00081b5009e2a4400085cf01661314003854d036a013c0218979136e19243aa89f30389013e00085cf0a9a06d401080070dca026c117822b0c46015403d804e80ab00044bc869905e9013e1158849181e46ec3e040218002013c01085470a9a06b40d88055017607dc12d40558002008405980a1009e173c3728979136e193434c91c703de07dc35681c6809f000401092190142151c2a68531000e02cc2628029035a010c04d8099049a0f8c00080b3098a4864003824d0142010c2cc86e5090a11d40158117104e01dc02a80e9212203d40274055800219440fd89930175013e00080a1016642444f98041276a009a021d3eb06760b82014c5cf000100860008007016613140d68021012e026c0498043036a0154104820f015a19440149479009e15b40b480d1004e1e7c3cb833705a20b0c09240558002010c01080930136015405d91a30b7233e202ac0010086008408481b501360eac84481c68087000400380b3098a193467680b307c605f400080b3098a16643728042809f0abc00040438002125c82c40218002001c05984c52432016200ec03f006d001e00080070042007405986e504ce16e406240078002008400e80b3098a013c0038043021e121422d4043800213140c78116800f000400e80b302ee000400380e50086000c2dc80a30d7e466c536400780020084059804f0212001c072801d0086000c34480550b72028c35f919b200e29f4542853714fd0156000801d055d013e02186450063487490c827a80431b94010804300621ec406240218042010c37286bf0063000405180490b720352010c001003a02cc2629477200e3ffc0ae8fec803b000402180b3098a008400e93b501461afc1028ffe803b0004225843f0a8e153422b80210dca02cc02184c508da4ed4051801d016a013c35f8fd71fda3e5c02f8b83224200c2027cea50dd63a6200ec001276a028c29886bf000209ec08280e501424ed405181b10006466c13b8a7d14fe29b411c90450039008600086e50166010c00184c50c821fa40108a271142115c2a380c507661b5c027811721f609bc13a8617220a034c11082f5039205a41b38055049e212202ac227031613fc02a404f800202cc06c80430dca19040018021018a1b5c51380d300021cdc05085470a6201040f78681038d008600080210189010e4b8800100861b9405d87b10b7201240b94043800202cc05d85b901be06b40da81b10dca010c05586ad0d4a01e415d804f03260a1c04d8a5b14ee2c0c00390e5039e1482027c923159a2afc5388a55157a0dc40274079800213148fa8435022e029403c810081ab0ecc0ac4037806e223a062c641213102ee00080a3036a06b405d8287029902ee00081ad036a29c455f828900da2a8a055c6e5016603640214075835a0002039c1b10001012e0398f82802f175c0004007939e000600b80b3000e083403a800102ce012c13480bb028202ac97980a2809700040b3820b002e012a03ac0170355013e04f81d280970a240ed400580e24602000c14100021a14025832d000a304c09a81f70a1a08a410186230239001619080c50009012e00283b90002069403a4005802e076a000c01703b602cc1dc804b02e203540d382eb0772012c0b8800501ba001c06b89a70d56000407c875702d20ce46808ead22a6082c1258f3926ba27bc027844681f3012c0b885e5034d000600289a701ae1b54003814f00021d5c09e859f11de26fc0d040cf8cde077203ec3711341012e1dc80dd0f620dc41ca82eb000e01f41de80e510c2218c81090250096077c9ef8a7d053243fc0b2871505da078203ec007041a01f4043820680fb06ac1b881e901560eac24e80cf0b6a03e409183bd1b5a) (ReplayFast.packedGroup 6 0x27600f86cd0da2023c15086f10086037c02480a106764fac03e816900561e8c0f587bf04861c1404e83850d6e008424081110152027c084844101170234045409f825a045a04ec04301d63cec6a5401f8092028402180df067601cc03e80ad014a07ac05d87c70df20d4c1a4845720f635dc16c801f2316045a04cc0010165023654c80e714d9022e7a68f4b09263b1a03ec09f01650126068808b011a0cb403e808b062a02640248237152101f618a89510d7601cc0458099009201f452d409986560236062861f01b9022e0f580090d06022c1ae895103061aec18a808d00fa028a046c9510d7601d405081350145022e03a80990e1a022c051808d00121a0c3cf831512a21aec03e408d814201cc4a886bb18aa2d945b485f1167d022e0598009011607ac07886830142026c4a881830d760c540708048811702bc341800903d6016408b81c312a101b62ca837d0b6205d439c83a104764cd4a398bd3120624243e687fd103604ac0ca404582be01140bf81611d2d0116747813f1fbd01067f08feb03ca3f22011c62f0cc24464033400d80460102004c01700121e54022806d001a212c0458ffd1d32085404e8fce8117018c04e801080c707d40f28ea280233a1c09f8fd4801b002402280170f2a0074036808b0079002600b80bf0092023402280b300da000c355800d28ee03244fc80730d0a0044646812100ea0ab41ca86770cd61ec43c4878f0142043c08480d90aea119c0078009023a018c07b889d004a0a6452a40bf808a02cc03680030d560234342807328ee1e3c00680a115fa004c064801113f2323409082bf11063caa004c30f00120b5a046c045011a028403680bf0092000c5488a970df20dc42c680750d761a74536408d90960114006803c809b3d8c0f28f66801b00340594041811a39b2011c0231eb604fc7ab400d80da022c006801701f2011400e400d80ea0032007c64123810036022806d0186005c022806d282e01340108049025e0104006800f235a4b740908789005200ac05081170006040406386850cd62dbc2bf870901f60c3c07b8a99151e29b42f98a8c81f7083c138830c81f301b4022809c81eb044c7ae4041836601140369417008103368f782528127015c049404180da4b7400b8041045a06cc0b4830720521e62046ce7102c239ba037c08d00de3ca40b18f2e80df0234037813f1e4d030e23a83ee8083010473c9237003900f6061803c808339e402080c381f2050c0f28fea808339e401ecfcf02063ff2011c16302fe3d8200ec023008200740b18ea280473ff47f0817f1d3100760b08040800b02cc00e805700da048c050813901f6033409e8109020a02cc09380d908ce15d407a80712406282430f80230df20014121816d0756200c18687210679008e02b806d0246028409c80fb024e02cc06c8575027a03d403892031412008c07e811508ce11b426f91b3048a03e401e816f0236030a07ccfcf1f9205847ea40f580ae01b409180a1027203ec06680b301f203d400140f980ae01b40508139027a042407d80f90246033408280b300ea05043558125027a02cc09180fb00da015c0828109014204e406680f902821a9c35d8803229a0c540708aa082831b7c76a825c81f3048c37c8002819b0cec9f580f901990496092814c81f704f4084806d00ae1a4c05986f10c2e1a44323827b0d5600a41a787c100ea028407d814c827b048c09c80570191049e09381398246015ca3b800324961be2093c10f0246015c064801d016504969cd8a8882370aac19e40f986764fac07c410782460322081c1471fc100761f68057005200ac00e40f981f2050c0f28fb0817f048c05f40f99f5605847d340d58d0e000a04ed0a522c217ac0c8408d824e3992045c44d008e223a037c17f02c23992020cfeb027e3a42013c0b30082048c08180f90c42010c2d18047021201cc050807524e2023400180a30df21aac07f811b0306009c037809d020a4c84038830f024a18b432487590e0e518c244406f8d76028c09c83950f72240c81280d500de40e40454027804e1d7408340d5a5361ffc06a41398146053453b82330269046e046812301f2000c37c86bb0086028c2d18073014201d418a81250272296c0a68a77026a046c494413986e236b209aca7715fa17c45724125811a048c00186f90d76038603e8a908117028c5278a6314d2314c04586c7029e3b4452b40d5a5361964187408d82060234320804113ee1bc40918007016a4262046c041020627dc03a804701c2000c04f810904f6028c0468087958e021c53f408d820601044fb80030212027c051804701c209ec06a807523ea02340d18acd150a1b2c07780131ded0236081810923ea048c04640d580060104081804701c204240128041020627dc06a86ab008e0384084827b0142061455f41038082048c08191db022d040e1ef8123020604940ec817b1fc10496748815d1d31040e74e83df1fce058c0918ff881db1854125810281c301c490640418082048c08780b728ee0382020c123008202ca070c12301da0382091c2eb000504763c7867704e5044e7aa81431ec5040e237883e81c303840814041800e121c2b78040820b01d415640b7816e066405b81051d06050c7454107a016400c0ae8ff0820b02dc0b181f51f890386070813b02090386083815d01c2))) (q (q (ReplayFast.packedGroup 6 0x124c7ce8fe70c66487c0ad86e10ee61de44618fef1f6608f43e8860f04a100f6019803c801f00cc007803d9e0a008e2498fea801f00cc003845900e221ac000803d00463be400780690c62124410c8f0710f2026c32690ad0a4a4bb408a4023807a00cc003845900e221ac50c809b00ea010c24980471f1218a44fd864d0045011e04080ef1701010e003809b00e221ac01986ed092601f41478dff022a096424f403d807a043c755403d8066124c01dc10f1d7100ce003843d088600be21b801b8006006c37c402d800e3edc015c779003f000c0248a9e800f001c938801e8043048c7e48fe11df203b475c401f8246007c00380211fc2010400181091df21bc4011c4951fd90086091801f000e00f408480030de20294132401f800e0aa4006c01f001a000a00fc03f1c06005e0138009008e008427b802902a5003e781851b1df1001e0138017000e003c32b91610039004e0048552801f001c32b801d004e0004315864b0ca6193c05d8013042a04fc7e78fff1f42400c00781bd2002019c051860b0dfa1d9c41680230d7a22f2009c657003a193c329864b1d323a9473d8ea903ca1b9c743800f1d4e182c3b38022801f00249004007800e3a8c74c80270012003c51380131d2241dc73084950de23a92009c0071d46009c004800f001a289a007ce990c82191475284911d21001e0138001000e3ff400791ad1e6251dc7f080132006007c323915d1f41007e004800d1141004ea3b8fe100120034079400f80023f3c0648033231e4d4c7d0900300b60212003c027000e003c00480c900f619140fa90771de212543788fd6801f009c000800302c646b4a3b8e031e5a00bc00486f11fda125477c8e6b23b63e7475c864700ee47443c2821b1f122ff47d9824b0fca42b45d74007803a0f7c9258f05092a0432000c00102463d8a000c0b300023d54003800f0c36004c7ae815d02c63d947398009235a10048c4808f1e2a3d247b5800d044a088c0798f53033e3d0c16e8f6d05661782009c00f000e51da007c00700023d542538f67027e058409d8e731eba3d948c490bd001248fc0098f6b1eda3da430587670c6a1bf437386610df2231452586c518d9001e0008f55000e39cc1548f5d09260424766400788da00047aa83e10056035c0038f670086129c041805924323d2402e800f1d5e00b404487e30fce1b84443844903f21b0c372825f1ed1003e0008b851ea9001e0008f55086a3d7401580d7008612440078f68800300ec02580d5007602cc00384a700023da4882808d001d000601d80b30096000473980330922052400f8f5c809700ec1ea84a703ea03d48fa8e728037006c0258458808b015c069908680770134022803a809b3d9c01b8eae808b1bb47b3403b821e129c0268f671ce602cc019846d031243d201bc6ed026d00ae2258f6708663d74059846d088a3d8c2268e7300be00ac78a802f01121f9c44386ed03f100ae02b8051123e015c02880291aca359c2408073023d007e90c8f488027010c85e923f0f810036013801305d60fdc015824d0052014c00682c9003e058464a80371f15007e1648c9d006e39d2006c05307ee00ac00982eb00f20084013824d0a0601bc1238045000a137c0e582b902aa08c4115881f062a237c0488161003e0b8c192832905f60be47508075001a18ec37e8527007601cc61a8b610e9202f45c4401f85d6093401386f9240a007c08b409180260bac74c805387ee00ac00982eb00f20084013824d0a0601bc1238045000a00a40b1817f1c1a382c01b8f8b046208ac523800d00ea3dba01bc027215e014c01b402b80260bac01583f7019100ae03c8021004e0014027802909ee185c33780e9005615fc05c82eb0026007c5218116802701e40108027000a0244009886b09ee0254014803f02a5004e08483f705d600f403c8021004e001410e86f100260bac13d81fd014b050c24884931ddd019608580650172144a04fc079150a028c1db8a7e80ab028453b80a5014e29f402a809e814f01cc01380b3128a293a052c0270016028a04fc07915090276336810a810f021c051408f889e04bc0028026811b002405a408b88b602da03ec1971fcd01ee3228a2680f30124004802680cb002426c85528043154c013401f970a015c8ed400b80ea007c0508043015a012401086790d0e037c19e84890015008602180ad003e01d4050804900fa008403c833911ae02c4005c1690d72002c0468f4e804307ac37c86d101fe00ac0218073003e028405287bf0166001c35386ab021604441c587070195007e03a807d0142010c05680a5009207ac00f868701361be404780b1004201ec83f92050139008603e801f0136023c05883150d0e07ac06780ff0056010c0398531014202b405287a30092008405986a702ae022c23a84810222134c03280aa81170c540158073049a027c90c80a9014e08ac2bf82c709a601961c6806514fa29d44878a7680cb019404593df10ee2baa032c06515f902c604d8687008602b405281eb1466290404ec24d170a0b32047c04301be0c94071408b93060a64058401f82f200ac021807300fa028405680a50f4601240f580df0676007c36686d10de2023c150809d01560d240668703011602fc08b802113bd02fe01584a3025a12041fa408b8882042402480a106764fac0b481eb0115) (ReplayFast.packedGroup 4 0x3c7fc8ffd1d7a00540008033005a018422c8fe1033618c410c88790ff642b49768f8b104648e43e88f310556400401a811909da04ca00ac009029e048c03a80270006002c37c80550aba028a007c00d001e008c0918009005e009a007c1230012009c084800f001a026c01780270142048c24986ed1fce00540158fb2802b3f9c00a8f9d02b61d943b691e91fe10036091800902123bfc00b800f001a3c1200bc00900490036091800902123bfc0878075004e026c32b8017086e3be400f800d02d1007e32b802726d6007a006ceff0dda3c0c00a82fd1dd23c2c0358402801304240068009089a115c04b809b0246043c0108ffd1f9e3bfc75e830100721834091821f10e221d43f987d7282a4bb412293a71f15008624980179e0a3aac01b8ef0801b0024220844d08ae048c7f08fc91fd600dc01d40098246001c9388009001a0f540a1804125323e24084810f00410036938800d24e21c6c004c1230012005c7e740098246001c9388fe10012051c7fe92991f16043c75e803d1fc2051c7fe824b01823e8430b8130802f048c70d803f002d00f60848efe804b0264013400f806600f4007800100863be47818ee900d218c43768bad080621fc43e8f0b106a232c7c08b7922e22344776802505c64d8478440438066001c01e800f0dda)) (q (ReplayFast.packedGroup 3 0x28c03980750246000404f800900ae3654057800e801301d40018123000a027c00086ab0092028c0398007001200345c2800f822e03946038bd300fe205406d8b2109e22cba006c003000a048c5eb80010036022c3788030801301d4001809f01460014024814b00da021a003c003000a048c1f080070126006c390809c800f00141f0805700e6048c000804500324f22002c001000a51dc0034005800a048c09480630021001e0008107000b001c002812300020072003c027182e001a002c0030166002402780270a02001433791ad0052186c07480648013004c01340018012009c04c800d0246002408780270136) (ReplayFast.packedGroup 2 0x598001014201d453b80010142001c002800315fa002c02480a300da2c0a003c001014201cc52d400180020014001800b0092001c03980750146293c5348a61072a16dc4a089a327be296447889d9062a49d452a4007800a015c0034001800a000400580028003000c35580050092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42290 : (runProg 6 (evenMask 217) (s42290,get4 s42290 0) p42290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h62 h64 h72 h76 h80 h88 h103 h107 h118 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s42290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,(R (R Z7816 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z979,Z4458,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5437 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z139,Z3675,Z139,Z139⟩,⟨Z1200,(R (R Z4932 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u118 Z1967 118),Z5968,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2670,Z6840,Z2670,Z2670⟩⟩,⟨⟨(R Z352 u103 103),Z3881,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1401,(R (R Z5008 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7154,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z688,Z4204,Z688,Z688⟩,⟨(R u93 Z1528 93),(R (R Z5202 u20 20) u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨(R Z3078 u64 64),Z7533,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z4553,Z1030,Z1030⟩,⟨Z1831,Z5546,Z1831,Z1831⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6632,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4951 u12 12) u20 20) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1999 39),Z6014,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u118 Z2763 118),Z6872,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4064 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z5036 u12 12) u76 76) u107 107),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨Z2982,Z7248,Z2982,Z2982⟩⟩,⟨⟨Z768,(R Z4263 u20 20),Z768,Z768⟩,⟨(R u29 Z1569 29),(R Z5323 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),Z6442,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3104 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4672,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z5633,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3774,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1336,(R (R Z4969 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u72 Z2069 72),Z6060,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2796,Z7039,Z2796,Z2796⟩⟩,⟨⟨Z505,(R (R Z4087 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1473 29),Z5068,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2254,(R (R Z6232 u64 64) u128 128),Z2254,Z2254⟩,⟨Z3012,Z7318,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4330,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5347 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,⟨(R Z3258 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1154 24),(R (R Z4914 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,Z5783,Z1869,Z1869⟩,⟨(R Z2650 u20 20),(R (R Z6747 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z1359,(R (R Z4988 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2145,(R (R Z6098 u64 64) u128 128),Z2145,Z2145⟩,⟨(R Z2838 u103 103),(R (R Z7094 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z550,(R (R Z4110 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1496 93),(R Z5121 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6286,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3050 u107 107),Z7371,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨Z929,Z4387,Z929,Z929⟩,⟨Z1749,(R Z5383 u20 20),Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z6560,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R (R Z7775 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R (R Z7831 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z983,Z4476,Z983,Z983⟩,⟨Z1819,Z5469,Z1819,Z1819⟩,⟨Z2522,Z6604,Z2522,Z2522⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3706,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1216 24),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u39 Z1978 39),Z5980,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2674,Z6848,Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3885,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1407,(R (R Z5014 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4232 u107 107),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1534 93),(R Z5241 u107 107),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),Z6414,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3086,(R (R Z7538 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z4578,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,Z5555,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z6644,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R Z4955 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u39 Z2031 39),Z6024,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u118 Z2773 118),(R (R Z6883 u64 64) u128 128),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z465,(R (R Z4070 u12 12) u76 76),Z465,Z465⟩,⟨Z1444,(R (R Z5041 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2210,Z6198,Z2210,Z2210⟩,⟨Z2992,Z7259,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z807 80),(R Z4280 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1583 93),(R Z5330 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6494,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),Z7689,(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1098 24),(R Z4692 u107 107),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1857,Z5668,Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z6694,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3797,Z281,Z281⟩,⟨Z1345,(R (R Z4974 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2073,Z6070,Z2073,Z2073⟩,⟨(R u39 Z2804 39),Z7059,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4096 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5078 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2280,Z6252,Z2280,Z2280⟩,⟨Z3025,(R (R Z7331 u64 64) u128 128),Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4350,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5359 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7740 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1164,(R (R Z4918 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u109 Z1906 109),(R Z5856 u107 107),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2654 u20 20),(R (R Z6763 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u39 Z315 39),Z3861,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1370,(R (R Z4993 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2150,Z6108,Z2150,Z2150⟩,⟨(R u24 Z2847 24),(R (R Z7106 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R Z4120 u12 12) u76 76),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨Z1500,(R Z5142 u107 107),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3055,(R (R Z7394 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z936,Z4406,Z936,Z936⟩,⟨Z1753,(R Z5400 u20 20),Z1753,Z1753⟩,⟨(R u49 Z2505 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,Z7784,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7851 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z988,Z4510,Z988,Z988⟩,⟨Z1823,Z5522,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z6616,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3716,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u39 Z1983 39),Z5994,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2678,(R (R Z6855 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4051 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1411,(R (R Z5018 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2186,Z6164,Z2186,Z2186⟩,⟨(R u62 Z2953 62),Z7185,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z745 u16 16),Z4250,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5284,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6422,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3093,(R (R Z7551 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z4596,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1845,(R Z5592 u107 107),Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3760,Z255,Z255⟩,⟨Z1317,(R (R (R Z4960 u12 12) u76 76) u107 107),Z1317,Z1317⟩,⟨(R u39 Z2036 39),Z6030,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R (R u118 Z2782 118) u126 126),Z6950,(R (R u118 Z2782 118) u126 126),(R (R u118 Z2782 118) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4076 u12 12) u76 76),Z478,Z478⟩,⟨Z1452,(R (R (R Z5046 u12 12) u76 76) u107 107),Z1452,Z1452⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨Z2996,(R (R Z7271 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4302 u20 20),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1593 93),(R Z5335 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6502,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,Z7699,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1861,(R Z5695 u107 107),Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6702,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3823,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1349,(R (R Z4979 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2077 u103 103),Z6078,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2818,Z7084,Z2818,Z2818⟩⟩,⟨⟨Z524,(R (R (R Z4100 u12 12) u76 76) u107 107),Z524,Z524⟩,⟨(R u93 Z1488 93),(R Z5085 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6260,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3032,Z7351,Z3032,Z3032⟩⟩,⟨⟨(R Z907 u20 20),Z4378,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5368 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2470 80),Z6540,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3320,Z7748,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,(R (R Z4923 u12 12) u76 76),Z1191,Z1191⟩,⟨(R Z1945 u54 54),Z5938,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2662,Z6773,Z2662,Z2662⟩⟩,⟨⟨(R Z321 u8 8),Z3873,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1381,(R (R Z4998 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2156,Z6126,Z2156,Z2156⟩,⟨(R u118 Z2867 118),(R (R Z7136 u64 64) u128 128),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5180 u107 107),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3062,Z7497,Z3062,Z3062⟩⟩,⟨⟨(R Z959 u20 20),Z4422,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1761,(R Z5408 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6576,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R (R Z7796 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z4532 u107 107),Z1023,Z1023⟩,⟨Z1827,Z5529,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z6624,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,Z3725,Z183,Z183⟩,⟨(R u29 Z1266 29),(R (R (R (R Z4946 u12 12) u20 20) u76 76) u107 107),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1993 39),Z6002,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6862 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4056 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1417,(R (R Z5024 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2197,Z6172,Z2197,Z2197⟩,⟨(R u62 Z2965 62),Z7206,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z750,(R Z4258 u20 20),Z750,Z750⟩,⟨(R u29 Z1565 29),(R Z5317 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6434,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3100 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4612,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z5608,Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6662,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3764,Z267,Z267⟩,⟨Z1327,(R (R Z4965 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨(R (R u118 Z2786 118) u126 126),(R (R Z7008 u64 64) u128 128),(R (R u118 Z2786 118) u126 126),(R (R u118 Z2786 118) u126 126)⟩⟩,⟨⟨Z495,(R (R Z4080 u12 12) u76 76),Z495,Z495⟩,⟨(R Z1462 u76 76),(R (R Z5051 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2247,Z6222,Z2247,Z2247⟩,⟨Z3005,Z7309,Z3005,Z3005⟩⟩,⟨⟨Z830,Z4314,Z830,Z830⟩,⟨Z1606,(R Z5341 u20 20),Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6512,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7717 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4909 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1865,Z5714,Z1865,Z1865⟩,⟨Z2640,(R (R Z6709 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨(R u72 Z289 72),Z3843,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1355,(R (R Z4984 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6090,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z7089,Z2831,Z2831⟩⟩,⟨⟨Z530,(R (R Z4104 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1492 93),(R Z5096 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z6272,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3046 u107 107),Z7363,(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨Z923,Z4383,Z923,Z923⟩,⟨Z1734,(R Z5377 u20 20),Z1734,Z1734⟩,⟨(R Z2482 u128 128),Z6548,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3331,(R (R Z7767 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R (R Z4927 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u118 Z1960 118),Z5956,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2666,Z6809,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z332 72),Z3877,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1394,(R (R Z5003 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2166,Z6134,Z2166,Z2166⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7144 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5194 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3072,Z7524,Z3072,Z3072⟩⟩,⟨⟨Z968,Z4436,Z968,Z968⟩,⟨(R u39 Z1770 39),(R Z5414 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,(R (R Z7802 u64 64) u128 128),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R (R Z7817 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z980,Z4460,Z980,Z980⟩,⟨(R Z1815 u107 107),Z5459,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2518 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u24 Z1203 24),(R (R Z4933 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨Z2671,Z6841,Z2671,Z2671⟩⟩,⟨⟨(R u72 Z380 72),Z3882,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1402,(R (R Z5009 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2177,Z6144,Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4206,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5204 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6408,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z7535,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z4556,Z1031,Z1031⟩,⟨Z1832,Z5547,Z1832,Z1832⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6638,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1292 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2001 39),Z6016,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u118 Z2764 118),(R (R Z6873 u64 64) u128 128),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4065 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,(R (R Z5037 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2205,Z6192,Z2205,Z2205⟩,⟨Z2986,Z7249,Z2986,Z2986⟩⟩,⟨⟨Z776,(R Z4265 u20 20),Z776,Z776⟩,⟨(R u93 Z1580 93),(R Z5327 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z6444,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7617 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R Z4682 u107 107),Z1091,Z1091⟩,⟨Z1854,Z5644,Z1854,Z1854⟩,⟨(R u113 Z2603 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3793,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1337,(R (R Z4970 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2070,Z6062,Z2070,Z2070⟩,⟨(R u39 Z2797 39),Z7054,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4088 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5073 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2259,Z6238,Z2259,Z2259⟩,⟨Z3017,(R (R Z7319 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4334,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R Z5349 u20 20),Z1659,Z1659⟩,⟨(R Z2456 u64 64),Z6526,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3259 u128 128),Z7733,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1155 24),(R (R (R Z4915 u12 12) u76 76) u107 107),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,Z5844,Z1870,Z1870⟩,⟨(R Z2651 u20 20),Z6755,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z298,Z3855,Z298,Z298⟩,⟨Z1360,(R (R Z4990 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2146,(R (R Z6100 u64 64) u128 128),Z2146,Z2146⟩,⟨(R Z2839 u103 103),Z7096,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,(R (R Z4112 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1497 93),Z5122,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6288,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3051 u107 107),(R (R Z7376 u64 64) u128 128),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z932,Z4388,Z932,Z932⟩,⟨Z1750,(R Z5385 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2497 49),Z6562,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,Z7776,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R Z7832 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z984,(R Z4490 u107 107),Z984,Z984⟩,⟨Z1820,Z5470,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3707,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u39 Z1980 39),Z5988,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2675,Z6849,Z2675,Z2675⟩⟩,⟨⟨(R u72 Z386 72),Z3886,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,(R (R (R Z5015 u12 12) u76 76) u107 107),Z1408,Z1408⟩,⟨Z2183,Z6156,Z2183,Z2183⟩,⟨Z2942,(R (R Z7172 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z709 80),Z4234,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1552 u126 126),Z5242,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2334 45),Z6416,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3087,(R (R Z7545 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨(R Z1038 u88 88),Z4580,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,Z5558,Z1836,Z1836⟩,⟨Z2575,Z6646,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z4956 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z2032 39),(R (R Z6025 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u118 Z2776 118),(R (R Z6900 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z466,(R (R Z4072 u12 12) u76 76),Z466,Z466⟩,⟨Z1446,(R (R (R Z5042 u12 12) u76 76) u107 107),Z1446,Z1446⟩,⟨Z2211,Z6200,Z2211,Z2211⟩,⟨(R Z2993 u126 126),Z7262,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4288 u20 20),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1590 93),(R Z5331 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z7691,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),Z4709,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1858,Z5669,Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨Z1346,(R (R Z4975 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u72 Z2074 72),Z6072,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u39 Z2807 39),Z7066,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z510,(R (R (R Z4097 u12 12) u76 76) u107 107),Z510,Z510⟩,⟨(R u93 Z1485 93),(R Z5079 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2282,Z6254,Z2282,Z2282⟩,⟨Z3026,Z7344,Z3026,Z3026⟩⟩,⟨⟨Z883,Z4354,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5360 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6534,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,Z7741,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z4920 u12 12) u76 76),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5867,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2659,Z6766,Z2659,Z2659⟩⟩,⟨⟨Z317,Z3863,Z317,Z317⟩,⟨Z1374,(R (R Z4995 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u24 Z2850 24),Z7126,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4124,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u29 Z1501 29),Z5143,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,(R (R Z7396 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z953,Z4408,Z953,Z953⟩,⟨Z1755,(R (R Z5404 u20 20) u107 107),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6570,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R (R Z7786 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,Z4512,Z1017,Z1017⟩,⟨Z1824,(R Z5526 u107 107),Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6618,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3719,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R (R Z4942 u12 12) u20 20) u76 76),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u39 Z1984 39),Z5996,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2679,Z6856,Z2679,Z2679⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4052 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1412,(R (R Z5020 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2187,(R (R Z6166 u64 64) u128 128),Z2187,Z2187⟩,⟨(R u62 Z2958 62),Z7186,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5302 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z6424,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3094,Z7553,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z4602,Z1042,Z1042⟩,⟨Z1846,Z5595,Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3761,Z256,Z256⟩,⟨Z1321,(R (R Z4961 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z2038 39),Z6034,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u118 Z2783 118),Z6951,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4077 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1454,(R (R Z5047 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2243,Z6212,Z2243,Z2243⟩,⟨(R Z2997 u126 126),(R (R Z7277 u64 64) u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4304 u20 20),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1594 93),(R Z5336 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6504,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7704 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 Z1139 118),(R (R Z4906 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1862,Z5699,Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6704,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3829,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1350,(R (R Z4980 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2820,Z7085,Z2820,Z2820⟩⟩,⟨⟨Z525,(R (R Z4101 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1489 93),(R Z5087 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6262,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3034,(R (R Z7352 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z908,Z4380,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5373 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z6542,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3323,(R (R Z7753 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,(R (R Z4924 u12 12) u76 76),Z1192,Z1192⟩,⟨(R Z1948 u54 54),Z5942,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2663,(R (R Z6778 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u72 Z328 72),Z3874,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1382,(R (R Z4999 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2157,Z6128,Z2157,Z2157⟩,⟨(R u118 Z2869 118),Z7138,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4136,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5182 u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6374,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3066,(R (R Z7500 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z960 u20 20),Z4428,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,(R Z5409 u20 20),Z1762,Z1762⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,Z7797,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,Z4538,Z1024,Z1024⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3729,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1278,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1278,Z1278⟩,⟨(R u39 Z1995 39),Z6004,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6863,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R (R Z5025 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨Z2970,Z7224,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z755 80),(R Z4260 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R Z5318 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),Z6436,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3101 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4652 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z5611 u107 107),Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3765,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1329,(R (R Z4966 u12 12) u76 76),Z1329,Z1329⟩,⟨(R Z2056 u8 8),Z6050,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2787,Z7009,Z2787,Z2787⟩⟩,⟨⟨Z502,(R (R Z4082 u12 12) u76 76),Z502,Z502⟩,⟨(R Z1464 u76 76),(R (R Z5053 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨Z3006,Z7311,Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4315,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5342 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2412 109),Z6518,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3237 u61 61),(R (R Z7722 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1149 24),(R (R Z4910 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,(R Z5768 u107 107),Z1866,Z1866⟩,⟨Z2642,(R (R Z6710 u64 64) u128 128),Z2642,Z2642⟩⟩,⟨⟨Z290,Z3847,Z290,Z290⟩,⟨Z1356,(R (R (R Z4985 u12 12) u76 76) u107 107),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2834 u103 103),Z7091,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z531,(R (R Z4106 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1493 93),Z5099,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6278,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3047,Z7364,Z3047,Z3047⟩⟩,⟨⟨Z924,Z4384,Z924,Z924⟩,⟨Z1735,(R Z5378 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R (R Z4928 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u118 Z1962 118),Z5960,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2667,(R (R Z6817 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u72 Z334 72),Z3878,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1395,(R (R Z5005 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2171,Z6136,Z2171,Z2171⟩,⟨Z2893,Z7145,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4176,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5196 u20 20),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3073 u64 64),Z7525,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z969,Z4444,Z969,Z969⟩,⟨Z1789,(R Z5416 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6590,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3413,Z7805,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R (R Z7822 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z981,Z4468,Z981,Z981⟩,⟨(R (R Z1817 u103 103) u107 107),Z5464,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2519 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3684,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1205 24),(R (R Z4934 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u118 Z1969 118),Z5976,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2672,Z6842,Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3883,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1404,(R (R Z5011 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2178,Z6146,Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4212,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5205 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6410,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3081,Z7536,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4564,Z1035,Z1035⟩,⟨Z1833,Z5548,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6640,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2003 39),Z6018,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u118 Z2770 118),(R (R Z6880 u64 64) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z455,(R (R Z4066 u12 12) u76 76),Z455,Z455⟩,⟨Z1441,(R (R Z5038 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2206,Z6194,Z2206,Z2206⟩,⟨Z2987,Z7251,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4266 u20 20),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1581 93),(R Z5328 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z4684 u107 107),Z1095,Z1095⟩,⟨Z1855,Z5658,Z1855,Z1855⟩,⟨(R u113 Z2604 113),Z6690,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3794,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1341,(R (R Z4972 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u72 Z2071 72),Z6066,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u39 Z2801 39),Z7055,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4094 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5074 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2266 u12 12),Z6242,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3018,Z7321,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5353 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6528,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3260 u128 128),Z7734,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),(R (R Z4916 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5851,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2652 u20 20),Z6756,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z300,Z3857,Z300,Z300⟩,⟨Z1368,(R (R Z4991 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2147,Z6102,Z2147,Z2147⟩,⟨Z2840,Z7099,Z2840,Z2840⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4117 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),Z5127,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R (R Z7382 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z933,(R Z4400 u107 107),Z933,Z933⟩,⟨Z1751,(R Z5387 u20 20),Z1751,Z1751⟩,⟨(R u49 Z2498 49),Z6564,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3352,Z7778,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7839 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z985,Z4502,Z985,Z985⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3710,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u39 Z1981 39),Z5990,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2676,Z6850,Z2676,Z2676⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z3899 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1409,(R (R Z5016 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2184,Z6158,Z2184,Z2184⟩,⟨Z2946,Z7174,Z2946,Z2946⟩⟩,⟨⟨Z722,Z4238,Z722,Z722⟩,⟨Z1553,Z5257,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6418,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3088,Z7546,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,Z4586,Z1039,Z1039⟩,⟨Z1837,Z5568,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6648,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨Z1310,(R (R Z4957 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u39 Z2033 39),(R (R Z6026 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u118 Z2779 118),Z6921,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z469,(R (R Z4073 u12 12) u76 76),Z469,Z469⟩,⟨Z1448,(R (R (R Z5043 u12 12) u76 76) u107 107),Z1448,Z1448⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨(R Z2994 u126 126),(R (R Z7264 u64 64) u128 128),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4294 u20 20),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1591 93),(R Z5333 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6498,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7696 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z4726,Z1127,Z1127⟩,⟨Z1859,Z5671,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨Z1347,(R (R Z4976 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u72 Z2075 72),Z6074,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2815,(R (R Z7067 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4098 u12 12) u76 76) u107 107),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5083 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2285,Z6256,Z2285,Z2285⟩,⟨Z3029,Z7345,Z3029,Z3029⟩⟩,⟨⟨(R Z904 u20 20),Z4372,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5363 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6536,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3318,Z7742,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R (R (R Z4921 u12 12) u20 20) u76 76),Z1187,Z1187⟩,⟨Z1924,Z5870,Z1924,Z1924⟩,⟨Z2660,Z6770,Z2660,Z2660⟩⟩,⟨⟨(R u39 Z318 39),Z3866,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1376,(R (R (R Z4996 u12 12) u76 76) u107 107),Z1376,Z1376⟩,⟨Z2152,Z6118,Z2152,Z2152⟩,⟨(R u24 Z2859 24),(R (R Z7127 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z4128 u20 20),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u29 Z1502 29),Z5148,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3060,(R (R Z7397 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R Z957 u20 20),Z4412,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,(R (R Z5405 u20 20) u107 107),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6572,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,(R (R Z7793 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z4516,Z1018,Z1018⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z6620,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3722,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1254,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1254,Z1254⟩,⟨(R u39 Z1987 39),Z5998,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2680,Z6857,Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4054 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1413,(R (R Z5022 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2188,(R (R Z6168 u64 64) u128 128),Z2188,Z2188⟩,⟨(R u62 Z2959 62),(R (R Z7187 u64 64) u128 128),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4254 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5304,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6426,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3098,Z7562,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4604,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R Z5602 u107 107),Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z6658,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z264,Z3762,Z264,Z264⟩,⟨Z1322,(R (R Z4962 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2041,Z6036,Z2041,Z2041⟩,⟨(R (R u118 Z2784 118) u126 126),(R (R Z6991 u64 64) u128 128),(R (R u118 Z2784 118) u126 126),(R (R u118 Z2784 118) u126 126)⟩⟩,⟨⟨Z491,(R (R Z4078 u12 12) u76 76),Z491,Z491⟩,⟨Z1457,(R (R Z5048 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2244,Z6218,Z2244,Z2244⟩,⟨(R Z2998 u126 126),(R (R Z7291 u64 64) u128 128),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4310 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1595 93),(R Z5339 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6508,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7706,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3585,Z87,Z87⟩,⟨(R u118 Z1140 118),(R (R Z4907 u12 12) u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨Z2626,(R (R Z6706 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z287 72),Z3830,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1353,(R (R Z4981 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z7086,Z2822,Z2822⟩⟩,⟨⟨Z528,(R (R Z4102 u12 12) u76 76),Z528,Z528⟩,⟨(R u93 Z1490 93),Z5091,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6268,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3038,(R (R Z7361 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z920,Z4381,Z920,Z920⟩,⟨Z1712,(R Z5375 u20 20),Z1712,Z1712⟩,⟨(R u80 Z2476 80),Z6544,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3327,(R (R Z7758 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z4925 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u118 Z1956 118),(R (R Z5950 u64 64) u128 128),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2664,Z6800,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z329 72),Z3875,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1383,(R (R Z5001 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2159,Z6130,Z2159,Z2159⟩,⟨Z2872,Z7139,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4148,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5186,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6378,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R (R Z7521 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z962,Z4430,Z962,Z962⟩,⟨Z1763,(R Z5411 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,Z7800,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z4540,Z1025,Z1025⟩,⟨Z1829,Z5541,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3732,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1281 93),(R (R (R Z4948 u12 12) u20 20) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1996 39),Z6006,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z6868 u64 64) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R Z5026 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2199,Z6182,Z2199,Z2199⟩,⟨Z2975,Z7225,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z756 80),(R Z4261 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R Z5320 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6438,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3102,(R (R Z7604 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4656,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z5613,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6666,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3767,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1330,(R (R Z4967 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2067,Z6052,Z2067,Z2067⟩,⟨Z2789,(R (R Z7015 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z503,(R (R Z4083 u12 12) u76 76),Z503,Z503⟩,⟨(R Z1465 u76 76),(R (R Z5055 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2250,Z6226,Z2250,Z2250⟩,⟨Z3009,Z7313,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5343 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),Z6520,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3254,(R (R Z7729 u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1151 24),(R (R Z4911 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,(R Z5776 u107 107),Z1867,Z1867⟩,⟨Z2645,(R (R Z6712 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z291,Z3849,Z291,Z291⟩,⟨Z1357,(R (R Z4986 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z6094,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),Z7092,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4108 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1494 93),Z5105,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6280,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u107 107),(R (R Z7369 u64 64) u128 128),(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨Z926,Z4385,Z926,Z926⟩,⟨Z1736,(R Z5379 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6556,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,Z7770,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨Z2668,(R (R Z6838 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z340,Z3879,Z340,Z340⟩,⟨Z1396,(R (R (R Z5006 u12 12) u76 76) u107 107),Z1396,Z1396⟩,⟨Z2173,Z6138,Z2173,Z2173⟩,⟨(R u49 Z2895 49),Z7148,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4178,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5197 u20 20),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2326 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3074 u64 64),(R (R Z7530 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z970,(R Z4446 u107 107),Z970,Z970⟩,⟨(R (R Z1812 u103 103) u107 107),Z5418,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2515 113),Z6592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3417,(R (R Z7807 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,(R (R Z7829 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z982,Z4474,Z982,Z982⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6602,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3691,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1210 24),(R (R Z4936 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨Z2673,(R (R Z6847 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z383 72),Z3884,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1406,(R (R Z5012 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2180,Z6148,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4216,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),Z5225,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6412,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3082,Z7537,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R Z4568 u107 107),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z5550,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6642,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R u118 Z2772 118),(R (R Z6882 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z459,(R (R Z4068 u12 12) u76 76),Z459,Z459⟩,⟨Z1443,(R (R Z5039 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2209,Z6196,Z2209,Z2209⟩,⟨Z2988,Z7257,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z806 80),(R Z4276 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1582 93),(R Z5329 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6448 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7688,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1096 24),(R Z4690 u107 107),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1856,(R Z5666 u107 107),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6692,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3795,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1344,(R (R (R Z4973 u12 12) u76 76) u107 107),Z1344,Z1344⟩,⟨(R u72 Z2072 72),Z6068,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u39 Z2803 39),Z7057,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4095 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5075 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2279,Z6244,Z2279,Z2279⟩,⟨Z3023,Z7323,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5357 u20 20) u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6530 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),Z7735,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1161,(R (R Z4917 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 Z1905 109),(R Z5854 u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2653 u20 20),Z6758,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z314,Z3860,Z314,Z314⟩,⟨Z1369,(R (R Z4992 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2149,Z6106,Z2149,Z2149⟩,⟨Z2846,Z7105,Z2846,Z2846⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z4118 u12 12) u76 76),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1499 93),Z5141,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R (R Z7387 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z934,Z4404,Z934,Z934⟩,⟨Z1752,(R Z5399 u20 20),Z1752,Z1752⟩,⟨(R u49 Z2499 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3353,(R (R Z7781 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7842 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z986,Z4504,Z986,Z986⟩,⟨Z1822,Z5512,Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6614,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3715,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u39 Z1982 39),Z5992,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2677,Z6853,Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4050 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1410,(R (R Z5017 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2185,Z6162,Z2185,Z2185⟩,⟨(R u62 Z2947 62),Z7175,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5262 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6420,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3092,Z7548,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z4588,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R (R Z6649 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1311,(R (R Z4959 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z2035 39),(R (R Z6028 u64 64) u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R u118 Z2781 118) u126 126),(R (R Z6931 u64 64) u128 128),(R (R u118 Z2781 118) u126 126),(R (R u118 Z2781 118) u126 126)⟩⟩,⟨⟨Z476,(R (R Z4074 u12 12) u76 76),Z476,Z476⟩,⟨Z1450,(R (R (R Z5044 u12 12) u76 76) u107 107),Z1450,Z1450⟩,⟨Z2214,Z6208,Z2214,Z2214⟩,⟨(R Z2995 u126 126),Z7266,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4300 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5334 u20 20) u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6500,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z7697,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u118 Z1128 118),(R (R Z4904 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1860,(R Z5693 u107 107),Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3806,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1348,(R (R Z4978 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u72 Z2076 72),Z6076,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2817,Z7082,Z2817,Z2817⟩⟩,⟨⟨Z512,(R (R (R Z4099 u12 12) u76 76) u107 107),Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5084 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6258,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3030,Z7350,Z3030,Z3030⟩⟩,⟨⟨(R Z906 u20 20),Z4376,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5367 u20 20) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2468 80),Z6538,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3319,(R (R Z7747 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z4922 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1937,Z5874,Z1937,Z1937⟩,⟨Z2661,Z6771,Z2661,Z2661⟩⟩,⟨⟨(R u39 Z320 39),Z3868,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1380,(R (R Z4997 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2154,Z6120,Z2154,Z2154⟩,⟨(R (R Z2861 u54 54) u64 64),Z7133,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R Z564 u107 107),Z4130,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1503 29),Z5174,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,Z7492,Z3061,Z3061⟩⟩,⟨⟨(R Z958 u20 20),Z4420,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1759,(R (R Z5407 u20 20) u107 107),Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z6574,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,(R (R Z7795 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z4520,Z1019,Z1019⟩,⟨Z1826,Z5528,Z1826,Z1826⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6622,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u72 Z180 72),Z3724,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1990 39),Z6000,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2705 u54 54) u61 61),Z6860,(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4055 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1414,(R (R (R Z5023 u12 12) u76 76) u107 107),Z1414,Z1414⟩,⟨Z2192,Z6170,Z2192,Z2192⟩,⟨Z2962,Z7202,Z2962,Z2962⟩⟩,⟨⟨(R Z748 u16 16),(R Z4256 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5313 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6428,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3099 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,Z4608,Z1065,Z1065⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z6660,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z3763,Z265,Z265⟩,⟨Z1323,(R (R Z4963 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2044,Z6038,Z2044,Z2044⟩,⟨(R (R u118 Z2785 118) u126 126),Z7003,(R (R u118 Z2785 118) u126 126),(R (R u118 Z2785 118) u126 126)⟩⟩,⟨⟨Z492,(R (R Z4079 u12 12) u76 76),Z492,Z492⟩,⟨(R Z1460 u76 76),(R (R Z5050 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,⟨Z2999,Z7307,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4313,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1604,(R Z5340 u20 20),Z1604,Z1604⟩,⟨(R u45 Z2398 45),Z6510,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7711 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R Z1142 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1864,Z5708,Z1864,Z1864⟩,⟨Z2628,(R (R Z6708 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z288 72),Z3842,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1354,(R (R Z4982 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2107,Z6088,Z2107,Z2107⟩,⟨Z2828,Z7088,Z2828,Z2828⟩⟩,⟨⟨Z529,(R (R Z4103 u12 12) u76 76),Z529,Z529⟩,⟨(R u93 Z1491 93),Z5092,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2294 u76 76),Z6270,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3043,Z7362,Z3043,Z3043⟩⟩,⟨⟨Z921,Z4382,Z921,Z921⟩,⟨Z1723,(R (R Z5376 u20 20) u107 107),Z1723,Z1723⟩,⟨(R u80 Z2479 80),Z6546,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3328,(R (R Z7765 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z4926 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨Z2665,(R (R Z6805 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u72 Z331 72),Z3876,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1386,(R (R Z5002 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2164,Z6132,Z2164,Z2164⟩,⟨(R u118 Z2878 118),Z7141,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4152,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5193 u20 20),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3068,Z7522,Z3068,Z3068⟩⟩,⟨⟨Z967,Z4432,Z967,Z967⟩,⟨Z1765,(R Z5412 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z4552,Z1029,Z1029⟩,⟨Z1830,Z5542,Z1830,Z1830⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6630,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4949 u12 12) u20 20) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1998 39),Z6008,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2719 113),Z6871,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4062 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5028 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2203,Z6184,Z2203,Z2203⟩,⟨Z2976,(R (R Z7247 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z757 80),(R Z4262 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R Z5322 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z6440,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3103 u128 128),Z7608,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z4664,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z5614,Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3773,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1335,(R (R Z4968 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2068,Z6058,Z2068,Z2068⟩,⟨(R u39 Z2795 39),(R (R Z7021 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z504,(R (R Z4084 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1468 29),Z5062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,Z6228,Z2253,Z2253⟩,⟨Z3011,Z7317,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4326,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5345 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2433 u103 103) u107 107),Z6522,(R (R Z2433 u103 103) u107 107),(R (R Z2433 u103 103) u107 107)⟩,⟨Z3255,(R (R Z7731 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1153 24),(R (R Z4912 u12 12) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1868,(R Z5778 u107 107),Z1868,Z1868⟩,⟨Z2649,(R (R Z6730 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z292,Z3850,Z292,Z292⟩,⟨Z1358,(R (R Z4987 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨(R Z2837 u103 103),Z7093,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4109 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5109 u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6284,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u107 107),Z7370,(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨Z927,Z4386,Z927,Z927⟩,⟨Z1737,(R Z5381 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2494 49),Z6558,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,Z7773,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z4931 u12 12) u76 76) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u118 Z1966 118),Z5964,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2669,Z6839,Z2669,Z2669⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1400,(R (R Z5007 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2175,Z6140,Z2175,Z2175⟩,⟨(R u49 Z2907 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z671,Z4200,Z671,Z671⟩,⟨(R u93 Z1527 93),(R Z5198 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3077 u64 64),Z7532,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z972,(R Z4448 u107 107),Z972,Z972⟩,⟨(R (R Z1813 u103 103) u107 107),Z5421,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2516 113),Z6594,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3422,(R (R Z7814 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42290 ok42290)
