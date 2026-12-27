import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 8707746009480191049784) (lf 57349)) (node (lf 8486322024707295297670) (lf 1134986279256702992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 8265096208204882935862) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 891790796242812942) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188959098322862084) (lf 11544059948) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530437) (lf 16845537300) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 891795194289324054) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140957193) (lf 918828892922937388) (lf 1140957193) (lf 1140957193)) (node (lf 3825655849) (lf 7084369466302363254814) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 1098987168514752544) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416360585) (lf 100065222246416) (lf 12416360585) (lf 12416360585)) (node (lf 12819292319) (lf 7896026213243641315372) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 17180983304) (lf 1990819) (lf 1990819)) (node (lf 3440941) (lf 101166210285606) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3457393) (lf 8781713129760258621496) (lf 1597579)) (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 1008918473160114252) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 135249460641806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 639011) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447589) (lf 14227767374) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 135250333057056) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 118757322850326) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013723795) (lf 98966985883700) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 1134993975838097438) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 18144022421519) (lf 7822131135164449013776) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441922744) (lf 864786791201767470) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 9395503116) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 8560262118987189125158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 9003056051943247773766) (lf 13221568645)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231057) (lf 9298239993616737894484) (lf 5302231057) (lf 5302231057)) (node (lf 132507192058031) (lf 9003083042754686468110) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918813498284261508) (lf 16107724912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508519) (lf 783713199668396062) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 1130534359494672422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 1098968476816801824) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283269) (lf 107215269249088) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 954862082686615592) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 6051171642093026263048) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 135250937036836) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 8264916043329066860560) (lf 303139) (lf 303139)) (node (lf 14295867589) (lf 8855401021365870575662) (lf 14295867589) (lf 14295867589)) (node (lf 7449927719) (lf 101164465455116) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 118760409858116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 810737552788455440) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 131953073193006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 10403020812) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 101165002326036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911371) (lf 1135014319085289502) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 6715398556030482104350) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 15973179502) (lf 15101272277) (lf 15101272277)) (node (lf 1693417238545760312) (lf 2097184) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14429708439) (lf 131948912164899) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681516) (lf 131948912164904) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 140752589652184) (lf 9002749773083725561864) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522847) (lf 8781541981979301953572) (lf 3522847) (lf 3522847))) (node (node (lf 1026919682631049378) (lf 819734302253563920) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637995717) (lf 963869282075787316) (lf 15637995717) (lf 15637995717)) (node (lf 7584161833) (lf 8560262104693537964044) (lf 7584161833) (lf 7584161833)) (node (lf 3359063) (lf 130857453863016) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 7969885253729721565240) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 10603528222) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 918839882334961728) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 90169483231246) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1188972292932182020) (lf 12080930868) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64324987412517) (lf 12885540928) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 16845553686) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329300533) (lf 1107967979624333334) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 79724190736521) (lf 1135001675037114412) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543145) (lf 9297978755151535980574) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 1130531064315183192) (lf 2056403) (lf 2056403)) (node (lf 210014103650366) (lf 1071975465952673824) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101165137297544) (lf 116557896908816) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806208975238779568160) (lf 9298077842039919706156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 129753513033766) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3408249) (lf 1153056756886061112) (lf 872488965)) (node (lf 15772016811) (lf 12214255656) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 8855392030659290234956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167116) (lf 8781478919489890746382) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42334217674763) (lf 14228414548) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702591025301) (lf 16912449614) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 11007123492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974951) (lf 8560172038198548529174) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 1080962877555081268) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 9298122870339612098590) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1108016358136594459) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 8707610890496253411364) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 783705503087001616) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1098955282677235724) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 1153049059096592422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 9003056061838852423768) (lf 11074183301)) (node (lf 1062952877763674276) (lf 117659287601196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7584096333) (lf 16845438984) (lf 7584096333) (lf 7584096333)) (node (lf 131957436268718) (lf 6051207677487115059220) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1171471) (lf 89620801191966) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 86866653413406) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 16845832248) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913337) (lf 828753594659684384) (lf 7986913337) (lf 7986913337))) (node (node (lf 47830836371463) (lf 1008913531800387648) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575925) (lf 963870381587218472) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 9076437670186895654920) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 819754093462863924) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 130851279847436) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 134153572876356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 112162266251316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1130537656284774412) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 135249863294996) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 783705509597364358) (lf 100066497314856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 16510050422) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 1044936275599491104) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488019) (lf 963886874261880899) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 1008923970718318632) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (node (lf 3293473) (lf 8781623046772594769956) (lf 3293473) (lf 3293473))) (node (node (lf 1368103) (lf 864770298527350800) (lf 1368103) (lf 1368103)) (node (lf 15637995657) (lf 8855446060660679245876) (lf 15637995657) (lf 15637995657)) (node (lf 131957033582820) (lf 1153040261258608652) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178841) (lf 130857722298476) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 8707836081472738623544) (lf 1335429)) (node (lf 57728185999397) (lf 100066161770526) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1008911876090347584) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 91268994875406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731907717) (lf 12214362166) (lf 9731907717) (lf 9731907717)) (node (lf 64324987297813) (lf 131954281152576) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1269792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 7231862349700968775702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731948684) (lf 864786796906020910) (lf 9731948684) (lf 9731948684)) (node (lf 12953526453) (lf 8855301933377975222302) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1130538760896692312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224555201) (lf 1099005860212703264) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118759605059720) (lf 138548129792016) (lf 118759605059720) (lf 118759605059720)) (node (lf 1441187619047669792) (lf 8855446056262632734764) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852630117) (lf 1153056753664835592) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 17181229094) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 8707836088069808390212) (lf 2483134469)) (node (lf 24741897609229) (lf 14227767336) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 963886874261880910) (lf 5302214727) (lf 5302214727)) (node (lf 9298226494919463764140) (lf 8560172033800502018062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743115) (lf 14362001475) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 138552693194836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1130512369127571492) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896951) (lf 9076843001849941131286) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645083369476) (lf 878307492667850806) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 1008900880973791272) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 140754334695542) (lf 6510338127) (lf 6510338127)) (node (lf 3547567) (lf 101166076067876) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 1008885487810969616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 8560027917512914272268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 107764488110136) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 10939924496) (lf 9076897081329353392216) (lf 1105927)) (node (lf 1062952877763625100) (lf 98967723868206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890732108) (lf 1130522262853320712) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 62129856946281) (lf 972858889278324756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863553039) (lf 918841536971112478) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 1134993975837786142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054346977364) (lf 16845946950) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7852597337) (lf 13153894432) (lf 7852597337) (lf 7852597337))) (node (node (lf 10256777044239291965458) (lf 112161125417036) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389107765) (lf 112155421147176) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517664) (lf 828737101985218568) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 9076626836764408348708) (lf 3162391) (lf 3162391))) (node (node (lf 29140078338053) (lf 7822203192758487072784) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504854511682) (lf 7822284277342989189172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577847527) (lf 7969822179145682452492) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 17181491270) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 123157382692916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 738675560569667598) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 9076626827968315326484) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 13086867496) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 6715425577628246376478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 1130511270958104632) (lf 680011) (lf 680011)) (node (lf 1711436585126035516) (lf 972885277557686304) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118209782210711) (lf 1080981565829988419) (lf 118209782210711) (lf 118209782210711)) (node (lf 516151) (lf 7895990184446622285868) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 918813494055895056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143113) (lf 7896071254737473241142) (lf 15638143113) (lf 15638143113)) (node (lf 15906726091) (lf 1153049057351761932) (lf 15906726091) (lf 15906726091)) (node (lf 3359067) (lf 135255903092846) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 8781695115361749106744) (lf 1335431)) (node (lf 10920940896786378440740) (lf 116558836432926) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928551661581) (lf 8855392024062220468288) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 127552879132686) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 117661435084876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 127553751547936) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 8781388851895389683734) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 1135002774548742190) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 954849988058923038) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 1130537662458789992) (lf 8389402717) (lf 8389402717)) (node (lf 141304157438144) (lf 140753461166112) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 106115624304824) (lf 7084369475098456277038) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 9076464693983683182604) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 1153022670817132582) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 9076843027138708570180) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 16912449576) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028197523471) (lf 1080987063388209230) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210991) (lf 9002983963562884136974) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787525) (lf 15033172035) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 16845684774) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 828752495148040224) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283283) (lf 1135007172595253302) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 963865983540641832) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 8559919828922833928200) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293663) (lf 7084324422609508073488) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953868503918561476612) (lf 1080959575597367342) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 91268860657676) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 130854232637496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 89619861667856) (lf 9076897090125446414440) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 11677581358) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271053890715664) (lf 1107960283042897928) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 1657386792662171752) (lf 8781388850795878055956) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 96216999387275) (lf 1008895937332641822) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091751) (lf 774706002561171486) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 16846225512) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825560) (lf 15838576672) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12282159251) (lf 116553870327875) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 1080976068271767592) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 90169080578056) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 8560172045895129923620) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044026257412) (lf 810727102998806544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 7896125296833490157620) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 9002839847275296391180) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 134154915053656) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1044920335231418382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 9076843000750429503508) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082831881) (lf 783720904101576748) (lf 18143082831881) (lf 18143082831881)) (node (lf 31339772813353) (lf 7822230222052832739358) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 140754334187576) (lf 1810635) (lf 1810635)) (node (lf 141304224653501) (lf 140750642249760) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563860629) (lf 9664004112) (lf 14563860629) (lf 14563860629)) (node (lf 12953575607) (lf 7896017206044386557996) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1153051257985663012) (lf 3309863) (lf 3309863))) (node (node (lf 819750800901554310) (lf 9298077826646756917264) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874094915720) (lf 7822338321638029361206) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9224444023324234301610) (lf 81373390077966) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539291) (lf 17181884534) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 8781532985775163473976) (lf 155653)) (node (lf 31338833174565) (lf 9298113855443775946768) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 8265105215404137693238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930605) (lf 972855590743441422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9740061023700435124228) (lf 13087637548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 131953610063926) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 1130533258775068692) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 972859988789952534) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 918841537910636588) (lf 2214731789) (lf 2214731789)) (node (lf 35737953542185) (lf 7822239229252087496734) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (node (lf 210014640652382) (lf 1107994367903711264) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 105562780467216) (lf 14563844233) (lf 14563844233)) (node (lf 12819226783) (lf 8264961094718503436332) (lf 12819226783) (lf 12819226783)) (node (lf 1597603) (lf 8560117987306438590472) (lf 1597603) (lf 1597603)) (node (lf 3457325) (lf 107763280150566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3482023) (lf 9003074058645175894072) (lf 1335443)) (node (lf 11611234443) (lf 11543085096) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 1080976068271784012) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 7231952417295469838350) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 1335374) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447573) (lf 14362001486) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 138005219033120) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 130851950936086) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 7896161313535881281566) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 140754334613612) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798358) (lf 8855148803294062952464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750441906360) (lf 7822284274044454305838) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 882782497342226444) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 8707908129171172032550) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 9076843028238220197958) (lf 10000375941)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096335) (lf 9298240000213807661152) (lf 7584096335) (lf 7584096335)) (node (lf 131957436268774) (lf 1153052356020912142) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 918828891648401546) (lf 16912769148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508503) (lf 810734797835272222) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 1130537658029604902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805122822326) (lf 1107975676205760544) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 954862087049461892) (lf 954868685058244672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056347) (lf 1008905279020367912) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 78074452492296) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 17181212708) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 8855211853688846254096) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 8855446057362144362542) (lf 13758931077) (lf 13758931077)) (node (lf 7986798663) (lf 108861046964236) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 127556503011396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 810727102260609040) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943849737030778894) (lf 138550143057966) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 16845471756) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 108861583835156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911367) (lf 94568939094056) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418983) (lf 7084333437505344225310) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777877) (lf 16846274670) (lf 1777877) (lf 1777877)) (node (lf 2072827) (lf 882806686598234144) (lf 2072827) (lf 2072827))) (node (node (lf 12282159239) (lf 131954482479182) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 138546787237928) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1153011673687425032) (lf 843877) (lf 843877)) (node (lf 3178785) (lf 9002902910864219226148) (lf 3178785) (lf 3178785))) (node (node (lf 1026915284114751620) (lf 7822239221555506102288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13356277897) (lf 1008905279020580916) (lf 13356277897) (lf 13356277897)) (node (lf 13282160193960349040680) (lf 8707836057283482812428) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408215) (lf 134155988795496) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 8560181064089500958776) (lf 1106053)) (node (lf 57728185999399) (lf 94568603549726) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053954476615417994) (lf 8265060184905422045248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091627) (lf 6789140487533087719438) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731907719) (lf 12080144436) (lf 9731907719) (lf 9731907719)) (node (lf 31339638464533) (lf 116561118134336) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1044920335768289302) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 6125057705276382412822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724123619464) (lf 810743601377476654) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719541) (lf 864777995108745246) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130533263338471512) (lf 1728667) (lf 1728667)) (node (lf 1720439936224313406) (lf 1098997064119549984) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118757323341960) (lf 117657408552976) (lf 118757323341960) (lf 118757323341960)) (node (lf 1441187619047702584) (lf 1135001672419491884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 130853024677926) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 8560181070686570725444) (lf 1409359877)) (node (lf 15771984011) (lf 12885426216) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097464460) (lf 8265105227498765598796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167084) (lf 9002839848374808018958) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217707533) (lf 14227767363) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460757) (lf 117661971955796) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881991) (lf 16845668388) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 8560181045397803286550) (lf 974935) (lf 974935))) (node (node (lf 46732801122323) (lf 1135006073083625524) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548459) (lf 8855446048566051340318) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1108016360619688046) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 9002758795676143108132) (lf 3416479) (lf 3416479))) (node (node (lf 855771350710796430) (lf 864770297587630096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 918829986730311726) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 140746883858444) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 9076870032243798425638) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 9076843038133824847960) (lf 13221666949)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510190609) (lf 1130504670667014152) (lf 6510190609) (lf 6510190609)) (node (lf 131957436235950) (lf 738671705165398036) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 17043571204107) (lf 819744752982736926) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855654) (lf 954849988058611742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 13154607172) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 1044926379994693664) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832447049751) (lf 1080969471201927232) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1008906378532012072) (lf 4362575917) (lf 4362575917)) (node (lf 6510321753) (lf 738665108095631368) (lf 6510321753) (lf 6510321753)) (node (lf 3178773) (lf 8707691955289546227748) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 8264961099116549947444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 17181474884) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 878307490117713936) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 12080234548) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1130538755796418572) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663525096) (lf 17181081620) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 783713206245908618) (lf 112155286634531) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 16846340214) (lf 761931) (lf 761931)) (node (lf 1711436585663037532) (lf 1098979471933243424) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118208171532435) (lf 963886881576763476) (lf 118208171532435) (lf 118208171532435)) (node (lf 532543) (lf 1080987063388209192) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 9002983975657512042532) (lf 3178789) (lf 3178789))) (node (node (lf 30239724216359) (lf 7822284257551779889168) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143173) (lf 9298167918430513791028) (lf 15638143173) (lf 15638143173)) (node (lf 7449976939) (lf 8707908114877520871436) (lf 7449976939) (lf 7449976939)) (node (lf 3211609) (lf 134156257230956) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 9002983986652628320312) (lf 1597573)) (node (lf 57727112224777) (lf 105563719991326) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315497029) (lf 1080969471202017344) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639725) (lf 8781397854696597929998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (node (lf 93089501971846011145191444) (lf 138551351017536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 2056224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 7969732112650693017622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731948680) (lf 918829992434565166) (lf 9731948680) (lf 9731948680)) (node (lf 105565532897460) (lf 918821190637289502) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 140751984590875) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 140753058463776) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118759605043336) (lf 711647908646338576) (lf 118759605043336) (lf 118759605043336)) (node (lf 1441187618913452064) (lf 9298167914032467279916) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315693637) (lf 639588115048153100) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 9002983993249698086980) (lf 4630618117)) (node (lf 59926403964965) (lf 14362001448) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 1135023662652096590) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007367613317292) (lf 7969885230639977381902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112709673787531) (lf 14362894422) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 123159664394326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 972867689868099620) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798679) (lf 9076897045045469675542) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039680132456452) (lf 963877534855512118) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1564843) (lf 1080958476085461032) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 630578716770140168) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140077751713934) (lf 1080943082922639376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 954858784151945262) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 9002749775282748817420) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 9664225296) (lf 1153055659521900632) (lf 1006706695)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 1513262256589733904) (lf 1130531058946473992) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 7584211053) (lf 1098959680723746836) (lf 7584211053) (lf 7584211053))) (node (node (lf 43433863667727) (lf 86866653634590) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 6715389548831227346974) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 14496784472) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852597305) (lf 13288128544) (lf 7852597305) (lf 7852597305))) (node (node (lf 10256777044238822162438) (lf 112163272900684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 954875276826345512) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 1044909887320227848) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211543) (lf 1153022670682914852) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414894044227608610) (lf 8855220860888101011472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027664488512300269574) (lf 8265006135112823734324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 8560117989505461846028) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 127557845188696) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 963849490866397200) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 131953475846196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 747682759824424974) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 123151745089571) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 7084360459103108497438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955020955674) (lf 1130533261190987832) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224719085) (lf 1044942872669356064) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026205551422750854) (lf 1135024766928781398) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 7822338300747308433424) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845958852) (lf 8265006136212335362102) (lf 127557845958852) (lf 127557845958852)) (node (lf 15906726059) (lf 9003074034455920082956) (lf 15906726059) (lf 15906726059)) (node (lf 3391835) (lf 17181818990) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 9003056044246666379320) (lf 1597575)) (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9298113881832055013440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091597) (lf 129751902421006) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 13691543628) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 138004279394336) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 9002749780780306956310) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 1135002771931029550) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 963857187447881758) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1130538761970434152) (lf 6241820749) (lf 6241820749)) (node (lf 1157563658807279808) (lf 140753863868448) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269907) (lf 7084261372214724771856) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 7896026214343152943150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 82472767504396) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 7305793449980110340134) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 8560262136579375169606) (lf 9463472261)) (node (lf 11068532865973856059428) (lf 95669054717996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644899552838074382) (lf 8855401042256591503444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 9076770939857856561166) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552868493) (lf 15033983072) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 891803996086911014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 891802890870751264) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12147925125) (lf 1135007169977540662) (lf 12147925125) (lf 12147925125)) (node (lf 1466523) (lf 1008901980485435432) (lf 1466523) (lf 1466523)) (node (lf 778319) (lf 9002641686692668473352) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 129753378816036) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293649) (lf 7527046280379342618640) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940561512599404548) (lf 1135002771931119662) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 134152767569976) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 1153056760107286632) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 116559910174766) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839167571) (lf 1130538755527983112) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 9002749779680795328532) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365063) (lf 1008913529518686238) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802505339063) (lf 7822194193255813709854) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272279) (lf 15838961772) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825528) (lf 15972810784) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429642899) (lf 116561319460942) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 1135019264605519912) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 6789140484234552836104) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 1153029267752779812) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 7822230214356251344912) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 8265060178308352278580) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 9076626823570268815372) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 135254426697816) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 12214452278) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1130534357884059662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 738672804677025814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 810742501865848876) (lf 1140973577) (lf 1140973577)) (node (lf 3825655861) (lf 7896017198347805163550) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 972886377069330464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376969) (lf 94567664025616) (lf 12416376969) (lf 12416376969)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 9076870031144286797860) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531652258) (lf 954842291477528592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127557845958792) (lf 8265060179407863906358) (lf 127557845958792) (lf 127557845958792)) (node (lf 1941613) (lf 7969660050658608447502) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 7305793459875714990136) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 9002893914660080746552) (lf 90119)) (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 8855401025763917086774) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 1044913185855111182) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188972292462395396) (lf 11678277678) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8929043885775664726162) (lf 138550679928886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 747682760361295894) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 1044917583901622294) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214731785) (lf 107213927071788) (lf 2214731785) (lf 2214731785)) (node (lf 4362543157) (lf 7896026205547059920926) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 1130537660177088582) (lf 1826971) (lf 1826971)) (node (lf 210014640652350) (lf 1044953867785797664) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14564139157) (lf 112159850332176) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 864785691690139692) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707691939896383438856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 118758396592166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 9076870042139403075640) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 11677319208) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 1135019264605536332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 7969822180245194080270) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 639043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 15033172046) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 17181138976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 954870335466537012) (lf 14161436819) (lf 14161436819)) (node (lf 11584834534455200006170) (lf 9298113863140357341214) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980386013) (lf 1099009161364930670) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550798350) (lf 9297870661063897497616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1044912086343483404) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 8781695105466144456742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 9076897071433748742214) (lf 11074117765)) (node (lf 130304812884109) (lf 11543363628) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510206993) (lf 85221278220296) (lf 6510206993) (lf 6510206993)) (node (lf 1080995317913796782) (lf 9076897040647423164430) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891447050372) (lf 16912449603) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 819741997224230942) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913385) (lf 140748494503968) (lf 7986913385) (lf 7986913385))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 1135006070465789992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 6789041405042750504968) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 7305739405685070168100) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 9297933711458680799248) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 7084369478396991160372) (lf 15369674949) (lf 15369674949)) (node (lf 7986798631) (lf 118756651761676) (lf 7986798631) (lf 7986798631)) (node (lf 3227975) (lf 129755526299716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 819734301515366416) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 100067638165556) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990184) (lf 118757188632596) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6420178585566483398790) (lf 95668450738216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322663) (lf 7527055295275178770462) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843417) (lf 16375832692) (lf 1843417) (lf 1843417)) (node (lf 2056435) (lf 891813885987192864) (lf 2056435) (lf 2056435))) (node (node (lf 14429642887) (lf 138546787237955) (lf 14429642887) (lf 14429642887)) (node (lf 4362592311) (lf 1080980466318344232) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211553) (lf 9076689887159191650340) (lf 3211553) (lf 3211553))) (node (node (lf 1026919682161262724) (lf 9297978747454954586128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143175) (lf 1135006070466002996) (lf 15638143175) (lf 15638143175)) (node (lf 16175145191) (lf 9002983962463372509196) (lf 16175145191) (lf 16175145191)) (node (lf 3424599) (lf 135255500439656) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 9002902921859335503928) (lf 1138821)) (node (lf 57727112241161) (lf 95668115193886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 8560027918612425900046) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864357) (lf 117660629778496) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 90170355646496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 90170020102166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724123619464) (lf 819750800632234030) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 7822284265248361283614) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1130537661385048152) (lf 2056395) (lf 2056395)) (node (lf 141304224686305) (lf 140751984590880) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 118759605059732) (lf 123154966773776) (lf 118759605059732) (lf 118759605059732)) (node (lf 11806208975238779568160) (lf 9298113870836938735660) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 1153049057083326472) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 134151559610406) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 9002902928456405270596) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 13690830888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 9076626824669780443150) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797105876965343236) (lf 14228676692) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322458773) (lf 123159530176596) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 882795697320525860) (lf 135804250415303) (lf 135804250415303)) (node (lf 974903) (lf 8560262110191096102934) (lf 974903) (lf 974903))) (node (node (lf 46732801122309) (lf 1135014320561684532) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548443) (lf 864785690750451752) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1130538762373087342) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 9076545771971115532324) (lf 3449251) (lf 3449251))) (node (node (lf 999886538786652302) (lf 79170072018960) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 7822338317239982850094) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 90169349013516) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 9076897053841562697766) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 9003074076237361938520) (lf 13221798021)) (node (lf 1062952877763674252) (lf 131952938975276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583932433) (lf 1130512367248523272) (lf 7583932433) (lf 7583932433)) (node (lf 131407344877742) (lf 9932374036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603766799) (lf 878301993499017246) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 1008893184392364062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 16845930564) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 140748628738080) (lf 7986815033) (lf 7986815033))) (node (node (lf 10256632915856606773254) (lf 1135012670153392192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 918839882200645672) (lf 8389140541) (lf 8389140541)) (node (lf 6510321697) (lf 747672307484590088) (lf 6510321697) (lf 6510321697)) (node (lf 3195157) (lf 8781478931584518651940) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 7527055287578597376016) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 135249326424076) (lf 15638257863) (lf 15638257863)) (node (lf 3293515) (lf 118760544075846) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 918841536031588368) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 116560312827956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 140746883817484) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 8560117993903508357140) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908614) (lf 112163272884264) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651925142) (lf 8855220868584682405918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 2097307) (lf 761883) (lf 761883)) (node (lf 1711436585663037500) (lf 1107986671322202144) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782145171) (lf 1135023665269669972) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1135039055815114792) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 9076770951952484466724) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 8265006115321614434320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564237449) (lf 9298239976024551850036) (lf 14564237449) (lf 14564237449)) (node (lf 7449960523) (lf 9003056020057410568204) (lf 7449960523) (lf 7449960523)) (node (lf 3277145) (lf 135255768875116) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 9076770962947600744504) (lf 1138823)) (node (lf 57728185999369) (lf 112160789856286) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167947789) (lf 1135012667535769664) (lf 5167947789) (lf 5167947789)) (node (lf 130307900154029) (lf 101164599672846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1122437) (lf 12886237248) (lf 1122437) (lf 1122437)) (node (lf 93091568025198314593337380) (lf 13690847308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 138001057775648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 8560027923010472411158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731932296) (lf 1008901984982138926) (lf 9731932296) (lf 9731932296)) (node (lf 516157) (lf 7822338308443889827870) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 141304157569248) (lf 1099008059235991584) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269787) (lf 6346391609265000529936) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 7084360467899201519662) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 78074720927756) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 8707691956389057855526) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 33538124849165) (lf 15033172008) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 1008923970718318670) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 8560262105793049591822) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 15033172003) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 131955757547606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 1098968479434702884) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 747687700647411744) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1008906383028650038) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 1135001672419213352) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 76974940848136) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749201) (lf 1134986279256391696) (lf 35736342749201) (lf 35736342749201)) (node (lf 1613893) (lf 963865983540903982) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 9076536751577721241612) (lf 7449944167) (lf 7449944167)) (node (lf 3178821) (lf 127555697705016) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1153056759033544792) (lf 1543577607)) (node (lf 61026049810471) (lf 105564793733166) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271052682756112) (lf 1130534357481406472) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7584211049) (lf 90169885884436) (lf 7584211049) (lf 7584211049))) (node (node (lf 81605370723245044590043142) (lf 107212987547678) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101717107957911) (lf 7084324430306089467934) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 16846094424) (lf 14564384981) (lf 14564384981)) (node (lf 7852466233) (lf 14496235552) (lf 7852466233) (lf 7852466233))) (node (node (lf 10256777044239291965446) (lf 954875284275494988) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 963882476215304232) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 140746615422984) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 7305793448880598712356) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 9297942718657935556624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 9298023803242437673012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 129756868477016) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 1135014318145765392) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 10403037198) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9002902902068126203924) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082831885) (lf 131948912074792) (lf 18143082831885) (lf 18143082831885)) (node (lf 1515577) (lf 7527082316872943042590) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130534360702631992) (lf 1827037) (lf 1827037)) (node (lf 141304224719037) (lf 1062957271447273504) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659209) (lf 1135030262339436640) (lf 10134659209) (lf 10134659209)) (node (lf 516143) (lf 7084360466799689891884) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 118756383326216) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 9003056033251550101540) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 8265060158517142978576) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760544960648) (lf 8855301946572114755638) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943819) (lf 9076897039547911536652) (lf 16040943819) (lf 16040943819)) (node (lf 3440987) (lf 135256305746036) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 9076843020541638803512) (lf 1204363)) (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871693) (lf 8855401031261475225664) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 130851414065166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 13690830915) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 131955086458956) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 134150821412896) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 9076536757075279380502) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 1008893184392675358) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 140754334580840) (lf 8389369941) (lf 8389369941)) (node (lf 141303352131776) (lf 91270471270436) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269899) (lf 7526983229984559317008) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 8264961095818015064110) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 9002686724887965515788) (lf 15906709733) (lf 15906709733)) (node (lf 3440955) (lf 8560172046994641551398) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 8781623065464292442182) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 98967589650476) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510207053) (lf 8855446078252865290324) (lf 6510207053) (lf 6510207053)) (node (lf 110620845065368920025317422) (lf 8707908115977032499214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835717) (lf 16107462768) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 138554572243056) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259766) (lf 972867685371379744) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14295408773) (lf 918839888039215168) (lf 14295408773) (lf 14295408773)) (node (lf 2056371) (lf 918833285130780712) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 9076428662987640897544) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 130852890460196) (lf 3293449) (lf 3293449))) (node (node (lf 1297071879269629968) (lf 774698305979777040) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 11953940565910645915652) (lf 8265096203806836424750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 9002758782482003574796) (lf 7986864231) (lf 7986864231)) (node (lf 3293509) (lf 135252279214136) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 774698305241579536) (lf 9076897093423981297774) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 117659421818926) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430150867) (lf 1130484879725854732) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 9076536755975767752724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96216999387271) (lf 1080950779504255006) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777879) (lf 16846258284) (lf 1777879) (lf 1777879)) (node (lf 1693418338862694456) (lf 16375513120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671546503) (lf 117653516173379) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 117653516173352) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668572) (lf 8560027915313891016712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473695) (lf 7969885242734605287460) (lf 3473695) (lf 3473695))) (node (node (lf 125906229502117) (lf 9297969740255699828752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 8855355988668131672116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 7969876222341210996748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391829) (lf 17181638744) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 1335336) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 116560447045686) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 738675560972320788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 10066591766) (lf 2007157) (lf 2007157))) (node (node (lf 2214731791) (lf 819749701120606252) (lf 2214731791) (lf 2214731791)) (node (lf 35737953558569) (lf 8264952079822667284510) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 1130531062973005892) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 1044943972181000224) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563860617) (lf 95667175669776) (lf 14563860617) (lf 14563860617)) (node (lf 12953575583) (lf 8855247897879028072492) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (node (lf 3457321) (lf 9076897052742051069988) (lf 3457321) (lf 3457321))) (node (node (lf 1035923583015338118) (lf 963849490866487312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557845942408) (lf 963870381587415094) (lf 127557845942408) (lf 127557845942408)) (node (lf 68727060930667) (lf 82472901722126) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375457) (lf 7969876246530466807864) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 9076680890955053170744) (lf 155655)) (node (lf 57727112241189) (lf 9298239956233342550032) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 8855446061760190873654) (lf 13758980235) (lf 13758980235)) (node (lf 59930162339885) (lf 1071934784021987342) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1188972292932182022) (lf 11677491246) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 10403102742) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 1098960780235374614) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035172900632860393480) (lf 1008900885470511148) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825639465) (lf 8264961087021922041886) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 140750776483867) (lf 1728715) (lf 1728715)) (node (lf 210014640521278) (lf 1062968266563715104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14564139145) (lf 9664315408) (lf 14564139145) (lf 14564139145)) (node (lf 35738356228129) (lf 8265060173910305767468) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876069) (lf 1153022668803866632) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 127554489745446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3375481) (lf 9076897063737167347768) (lf 1089541)) (node (lf 11745452171) (lf 12080021544) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 8265096220299510841420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127393965) (lf 8560117990604973473806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 1597518) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 16107044942) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 17181925408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974963) (lf 17181098006) (lf 974963) (lf 974963))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130537662861443182) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572064459407374) (lf 774698303698042896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1062926485121400844) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 9003056034351061729318) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 8707908156658962727000) (lf 13221601413)) (node (lf 846771849111306380) (lf 116559775957036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583948817) (lf 10402988040) (lf 7583948817) (lf 7583948817)) (node (lf 1080995317913796782) (lf 1153056754067488782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891648401540) (lf 16913031292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633258023) (lf 864777994169024542) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 12349300792) (lf 1777753) (lf 1777753)) (node (lf 7986913369) (lf 11140382752) (lf 7986913369) (lf 7986913369))) (node (node (lf 30238650327059) (lf 963877535526600768) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 918834384642424872) (lf 1548349) (lf 1548349)) (node (lf 123160269340830) (lf 8559928836122088685576) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260687) (lf 7969822192339821985828) (lf 3260687) (lf 3260687))) (node (node (lf 1368227) (lf 6641611572038928285712) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 7527091336166825705524) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 127552744914956) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 130855037943876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 878301992559493136) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1130531059214909452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541484) (lf 134150351650836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 711647915559436422) (lf 98966985670696) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968320663) (lf 7822203200455068467230) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 16846323828) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 972878680487821344) (lf 2056427) (lf 2056427))) (node (node (lf 14429905047) (lf 138551552344142) (lf 14429905047) (lf 14429905047)) (node (lf 4362592303) (lf 1135023662652096552) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581)) (node (lf 3244321) (lf 8560262117887677497380) (lf 3244321) (lf 3244321))) (node (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253833) (lf 8265096207105371308084) (lf 14564253833) (lf 14564253833)) (node (lf 16175145189) (lf 9076770938758344933388) (lf 16175145189) (lf 16175145189)) (node (lf 3490135) (lf 17181769832) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 8560262128882793775160) (lf 1204357)) (node (lf 31338833158153) (lf 98966650126366) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996997) (lf 954868679756595264) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873069) (lf 9002749776382260445198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1122439) (lf 12215148598) (lf 1122439) (lf 1122439)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 91269867290656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 6789140491931134230550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724123619464) (lf 819750794189783086) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 1108004263508508699) (lf 1663131) (lf 1663131)) (node (lf 141304224686273) (lf 1062977062656868384) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 972878684649324680) (lf 131951059927056) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1441187619047702560) (lf 8855401020266358947884) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7047258149) (lf 9076870015751124008968) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 135251071254566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 8560262135479863541828) (lf 4630585349)) (node (lf 1417261) (lf 639016) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 9298167931624653324364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 7969876223440722624526) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000834017446539126980612) (lf 14362632278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 131955623329876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 891802896575283236) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 8707908120375079010326) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039680132456466) (lf 864791194952532022) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 2056381) (lf 918828887084204072) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130538762775740532) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 1153012775078117412) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 954842291477217296) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7969732107153134878732) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 1153056755678101542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 9076870059731589120088) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096273) (lf 972862740790706184) (lf 7584096273) (lf 7584096273)) (node (lf 1974385) (lf 882786895388737556) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 864780749256523806) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104703966975552176150) (lf 1080950779504033822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 13288824902) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 12348489760) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256777031044682629126) (lf 1135014321366990912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 1008911876090232872) (lf 4094074925) (lf 4094074925)) (node (lf 6510288929) (lf 9127067656) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 9002839860469435924516) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 783705505234534416) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834057990151) (lf 864790089736650804) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 7231952416195958210572) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 135253218738246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 107212048023568) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 140754333827084) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 10939383848) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 9297942726354516951070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 2097403) (lf 778267) (lf 778267)) (node (lf 1711436585662906428) (lf 140749836845088) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615985488007) (lf 1135023667417153620) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 783720898397323308) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1153012773199069192) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 1153040262869221412) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 9298023783451228373008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637979273) (lf 7527136373262611120182) (lf 15637979273) (lf 15637979273)) (node (lf 16040960235) (lf 9076842996352382992396) (lf 16040960235) (lf 16040960235)) (node (lf 3342681) (lf 134156391448686) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 8707908139066776682552) (lf 1204359)) (node (lf 10920724715757726105608) (lf 10603839518) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7315496973) (lf 7896161332227578953792) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823949) (lf 107761669537806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187977) (lf 12885450816) (lf 1187977) (lf 1187977)) (node (lf 93091568025198314593337364) (lf 116561923440716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 118757658394656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664330421) (lf 8707601875600417259542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 1080959575597277230) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 9298077834343338311710) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1130534363923857512) (lf 6510321741) (lf 6510321741)) (node (lf 141304157569216) (lf 1108016358136594464) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 253979) (lf 6641539514444890226704) (lf 253979) (lf 253979)) (node (lf 141300197728441) (lf 8264952088618760306734) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 7969660049559096819724) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 9076626837863919976486) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 59926403915789) (lf 16107044904) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 1080981565829988430) (lf 7449731087) (lf 7449731087)) (node (lf 7584211023) (lf 8781623034677966864398) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 15033720928) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 138552827412566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 11141341222) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 11006148640) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295408787) (lf 1080963977066709046) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 95662746484776) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 7969624018563054534664) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 118758262374436) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793617) (lf 6420241635954756255760) (lf 53328528793617) (lf 53328528793617)) (node (lf 11953940565911115702338) (lf 1008901980485697582) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986815079) (lf 1153011673955860492) (lf 7986815079) (lf 7986815079)) (node (lf 3195205) (lf 129754720993336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 711647910458277904) (lf 9076870068527682142312) (lf 2617319431)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890732048) (lf 1130537656016338952) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7584194665) (lf 8560027921910960783380) (lf 7584194665) (lf 7584194665))) (node (node (lf 87420906365067) (lf 963877533244899358) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384981) (lf 15570526312) (lf 14564384981) (lf 14564384981)) (node (lf 7047159865) (lf 15570108448) (lf 7047159865) (lf 7047159865))) (node (node (lf 10671546515) (lf 1080976073842098252) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 1008918473160097832) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 6125057697579801018376) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 7969876235535350530084) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 7084360451406527102992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 7822338320538517733428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 8781478918390379118604) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 130856380121176) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 16845488142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 8707908119275567382548) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973581) (lf 138549404860456) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558581) (lf 810734799580200990) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1130537659237564472) (lf 1810643) (lf 1810643)) (node (lf 141304224653533) (lf 1098986069003108384) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416376981) (lf 86871082516496) (lf 12416376981) (lf 12416376981)) (node (lf 516127) (lf 7527082324569524437036) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 9076843009546522525732) (lf 3260711) (lf 3260711))) (node (node (lf 127005875298439) (lf 8855355968876922372112) (lf 127005875298439) (lf 127005875298439)) (node (lf 127556637982856) (lf 918834384776822838) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 1153056753933271052) (lf 15772246187) (lf 15772246187)) (node (lf 3490139) (lf 17181868148) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1153049060304551992) (lf 1335435)) (node (lf 3020251147) (lf 131951999451166) (lf 3020251147) (lf 3020251147)) (node (lf 130306960629957) (lf 954875276826361932) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 134149948997646) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 13691805772) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 138552156323916) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 138005084799008) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 108861718052886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 864790095440904244) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 1080950779504345118) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1130534364192292972) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 6789149506826970382372) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1302559) (lf 711647911196475408) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 7527136368864564609070) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 9076473701182937939980) (lf 16443580645) (lf 16443580645)) (node (lf 3473723) (lf 8560181054193896308774) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 9002983994349209714758) (lf 11074084997)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583948877) (lf 9298167936022699835476) (lf 7583948877) (lf 7583948877)) (node (lf 132507192090799) (lf 9003056021156922195982) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774698310208405636) (lf 16107044931) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 774706000279437342) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1130533259983028262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928128694) (lf 1044925280483049504) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14295670933) (lf 918841539252813888) (lf 14295670933) (lf 14295670933)) (node (lf 1400987) (lf 98961281417256) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 639585916024897544) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 134151425392676) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455674384) (lf 7822194185559232315408) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 97926681115943859833552900) (lf 8265105211006091182126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9076545758776975998988) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 17181376568) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 783705504496336912) (lf 1153056760509939822) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 123156980039726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 8560036929110215540756) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96217938927759) (lf 1134996726899245086) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 15972810779) (lf 15101272277) (lf 15101272277)) (node (lf 1693418338057388088) (lf 16509747232) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12282224791) (lf 117660831105102) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 123151745400872) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668568) (lf 8707601867903835865096) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 8560181053094384680996) (lf 3490079) (lf 3490079))) (node (node (lf 810742502000967812) (lf 7084369458605781860368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564253893) (lf 9298077846437966217268) (lf 14564253893) (lf 14564253893)) (node (lf 1908841) (lf 8560172032700990390284) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 129757942218856) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740061023700435124228) (lf 1597480) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 10403086356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329415221) (lf 828744798566613014) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18143082815497) (lf 864785697394393132) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362543159) (lf 9297969747952281223198) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 1071965570347876384) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14564139159) (lf 98965710602256) (lf 14564139159) (lf 14564139159)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 1153055656032239652) (lf 3391789) (lf 3391789))) (node (node (lf 1035927981061849222) (lf 1080943082922950672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1008906378532208694) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 9529720846) (lf 59930564993069) (lf 59930564993069)) (node (lf 3408225) (lf 8560172056890246201400) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47160e2804503bd1a8e1b4853522911a7629084df0ab118ce351856b0d3918be31985690c5d470e29291c18e1a15723c1c8230f0546fe3418687183546f638b855e83cf16bc0f34483890614428ddc099017d46e6337869aa36f19bc2d5869aa36b193433251b38a4a1c5a8d6c37f05d138fe2c080249c6b38d471f4dd3a35e37448d68dd28c8b15a43224e3f9c4a389c3688e2a9c6b38d436b86d31c7138d671a86d51c7d46c62d384210c65205e3d28816a1ab169c86a51afa35e37943698de0a35f1b5c36a8deca35b1b446ec41d5838200c411b81d4a35719bc86251a9813203a28d3c09901c9469637187188d8719bc34f46bf8d7e15cc36151a38c4e1c528d0c37b221115861d685210a460f2a2afc56109ea157a3d1c84f064a1ecc3d1519f859a21243cac82d0f2946761bd8644a337150c2ac5199813203028cbc19d0181465604c80e6a27b03f40818d94a27744ec89e51938392088c012517580b245d28c8c2c103e1463e1bd8398a31b00642c2518b8b8e0f561d383d4a313462436986d12029462681386d720a1461e1d3806507ad461613c8344a3071b24363900ea303071c2ea8584a2ff1dd439a49dba2fe277434089daa2ff1a0c3438a02a2fb20cc39b517b8eea203a8bcc1031b9545de8af87d4a2eb0e9c1ea917381061f063e088310e69210e42188450fb545c600b801d01cd45be67386c519d545b61108268a2d7110c22789aca2d311dc41d87df905a1f7a33ac5850dca19d428851678b9217a20ecc1c121ce076241bc36707151cae41b872b0ffe15428b2c83b10571b74396c72d1055458e1a686eca2c3146437543bb874a0eea1e8c3a707a1457e41887c0a2bb3adc76b82071d8d456e27e850f084d45660e081d4a2ab0d443764ca1994219742d286f30e2a432c8aa46718dca19c28aac4df0d31328632e85a50de618ac31487170e2a0d5c29191550ab2090428185050c92432c84090bf0d360a741a24c979942325c3658c98a2af0e942c683baa2ab1c5c1ab86492196420485f82210d360a9c12346718ce2144201ac28b0b1e00d40eb51538d2e1bf2063c1610a8a06ca061c0c3001a031a84bc381212d45268a48550a2a3149c1e08426a29f065c1b980d30349448e1b391228d1b1a4c3468584a29b1aac381514b86a618243785149871e451e40188050f5d06be0cc81aea28b129c8a1c7e50eb51bfe29586fe8e4b1b8c37e86ff0cde16942c243a3838a00fc2d682a703c90e861d1832707411c8e00487250e450f7603b83dca2831c2489fd06f0ff90f761d784b90bae0f72897c4b9225d44f67e98fb50d9e3f9289dd13b1f661b347ed513b8dae1b2c7de5139838e0b740ff51378fda1cea89ac58f03a944ce17684bf04f211740a151318b9e07fa897c2e7223544b62cf85e8a257175c894c66f05c21b02893c2810689449613c82eaa2470d341c75121875a07140268024a23f1174288441f8b4e107c1e5511d8442091a3a6c8330e991ef63fd87bc8edb20cc3b6511b8cde1b02874c11d06891dce25686c08e531ca43b940a5833a02923f6c81b0fd91d5e8748756a233174c2ed826aa22f436c63a46a1853e16b433986a0a22b00740b9510fa21e1d5a847c63504dd1f4e84787d2a22717bc32151118bb207fa100c1c70401443e42287fca21b04dc09e8024a21715e434d5109844209ba883c527091d44162eb9103875e0f72880c3af0bb60f7287fc1c70bb6080287ec61f08511d064128740a1f70d641cf474f8f76206c3a750f98a4a2a7a87bc66f0d3143d62918426a1e71b8c37f50f190661eda877c5db03fd1f8642287e08e5f1cbc3e9477f90721dfa876d0790ffd43ae3f090e9908a20d23f3c8050fcd1f9639687e4a1cf1ef43fd8770a1cb14ac21650e386ae42da870c7b710661faa86fc161032143763db88331021436e0cc819d01cd436634183510ddd435e2f081cf1e7143562f7862aa1a71744321478d908621143c650d1844209aa867c5670d79433686686d10da63b9a866cee90daa3c12775ceeb1e161b5c78850cb8ae615e432150c98ace15a432150c78a76420a862c5d10d791cce39988430e1120863978820a18741bc41a50c18a7618dc38150bf86ae0e62835c31120d542f6182838aa1770bcc19c8272a17307240e58344a16b42d41c650b78442093285ac3930e11419e31b9066a1671b8c1af86270e0142c636386c51e0942be84f838ca15b427c1c541b181c606c23c7c8390f1d42ae1d883b30a2142a622d84a6a14f02f40ed824ea14b09e4851c22106b60d12850c3050d060e2c376909fa0f21ea284ec1eb1d8d426e13b82cca13304fc0c950978332057c0d750958ed61dd641887748c971c1c1c983908c9319242b8864a81db033c83940eb81d600540765093909e1ec61c587318e621ec23c5c7310f15424631c86ad0e09202629d87088e431c844048564a11f208c425508d8e12422e12f908990961e1e4118786a10f18e4842c53f0e11420e31b8708a1030dec38b4785908a1e1283fc11b004941f60cc81b0a0f711742485079907220da83bc7a720eb21143ab50738a7a065c31b83770e120694838c84d0ebf20143af506f908a210a836c32905d541ae1aa8398a0d30d6c124506786d614ec3849065871e0e4e42188450f4d0e461c983150721418e0cb853506d2068a830c4050849) (ReplayFast.packedGroup 6 0x148c212527b8d9a3db42dd81f10da61dd47b5880f0cde460c92486551ed13dce21b91030ba63dca93cc139024d4536019914ca4ef19bc92452758b2e0ef23e4c7c91e6149ce2f08456a4e33cdc24f8f40a4df03f475b526d8b76171c7af526b86fa06aa748c5a10b3e3a4474d8037098549a6749849b1d391f2615f87c8a4bb497475d52678b9647da932c27f024d21164228f30a4c714042ac52618fb21ee292fc5430359497675e849d1cf53d1636b8f44a4b73d1c7b3820b1e493d8621b84351ec13dde7bb8f510d963d2292cc435130d495e20380a4996332bc6588510a1770dfc85d52559d2a068475f4e8f9d1e068475c51ef882a0eea8f6c3bb0ac60f528f2d0dd2305474632791d0a3af460c2c68037102243c41de5153a2a6462a8e9c5b907a947463ec8456a30716342f15153a2ee115a3e4d18b0f9247ca8a6c41522ad3dde3678f769943328479b4f778dae3dda89ad0cb2491433638983a09dd7150c83e4ca189363d02422cf3904163c7241cc5d503f920b607e8e08904b01948f74671a15619c20a7c063029d1dde2dd87769047015c8e8480d83721a8a402c5bf23d9200e2f78ca08ff7433477547f9875a475a3fbc06523c91fd61d391d28fe71b148c141c1838244d23d9c6e322a50efe29b914c834b065c0d241d38382074a0ebc1c103ad0ede1d283b687730e941dc41ed874a0efa0d3c197034d068e0cb81a28387070c0f643d7874e0f5a0f7c1c303dd06c61c181b087a70e9c1e947978f661e5a3b0c7b30ec11e8640287a08f4b2014401473f8f4a1cfa201c7fb080500263fd80088ed31fec3b447d190461f423bec8230ef91d2641187488f2320b43c8479f90721e7a393c8390e4d1f3e41c87ce8f9b21143e64793908a1e4a3ecc8250fb11d9e41287668acb20342b244f38ff213ca3f8c7f509e51f363f884f28f431fdc279479f8fe613ca201c7cd08050c963d083248f3b1e74192479b8f3e0c92393c79b064900263938008a3bb1bcc2d291dca4a715e431552518b8e019421a83d4a453017c91451cd89a647328f9c06523e5079e0e281e683ab16540ea518b80ca462a063c199018d1bfe37186fea29f14f48a74035842200d285fc37b217d107e1d6841ea1f3148c87c41278336049a33dc6e50cf508b60e4822c83fb071c0fe41fb838e07ea205c3b10815418e0dc906283cb07140f241e1838a07820f1c1c503c507e60e381f887970eb41e545f98dce17e237ec6e30df91bee37186fa850b072c14244678766119a0efc1c503bd06b60cc81ac836706640d941ab833206aa380c6e30e01444603a9110a27301d489c50ff80f243fa859c52b216544ae19c833305d5206e13386488eab055c0124251897244aa125c24b065609423a3c75510361d1a927c06d2205475601b91d4a14b0dfc852524d80d647fa3bdc7a50ef548461059210a497101c21542d385a60d128f0c5d123c24312924c5d10d7545ee8bd85e2a223071c1739110a3bf477c2f152478ea2203a922c1c705be17640fd51ff838e47fa3eec8390fb947561d2858d23a948ee1d3923aa487176416f911a8ce319c4288812308cd122603c91008907122424143bd874a0ef20f8c1c303e148460e185bb242149061ae8344a47f0b8435f51ed838648a412b91ec81e703cc04151fb8b4a47ea91cc1c7247148f60158084a47712741eb50ef838e0b7c877523985ba43ba91bc073220548d633791918b564642919c2bb0d7d47fe2ec91fea46319bc904c5d90d7520ce2f88510902f1cfc40b85e28f6f1edc0424819896e4822405c5eb0c7a159440c8833101548be293849090630de4176474390621d0a916c01d01dd1e664228799064948ae2f7865b0c590a3e1478475026148a62df843907a9489e15d92258cde1af2898c1c721dd125e0e391308927124c27b849681130194044522386ae091a910c59f0cbe459a90fc7450f8948762cf921b8b9617a290cc5e90b0a08a431f826ea42f0cac134521586f20ba41948398a42700dc2378119077a054c3da875190621d42908c2bf03e102268f587c903860222907c5a107e9483608c8152a41715d42bb802485ab0b541a251e5874e0b248e991f30f9347943e4520989661442903c05923d5481617182e50689480e419880b0ac907fe0e381fea4031edc040519189160aa434f40898b8a4642043c087000202228ffc2df03fd47f632d9112a3f719bc3798698a2fb08a41a247b7a2fa1eda8fcc02f098547de33786baa3eb193c2f451f38386171c0f851398b9e44e28f8c5c90c9947be1d381c30b8e07c41eb82bb09321b028f6c7c923ca07ba8f5c3a70b86126c1eb51e989321afa8f3d0f10f851dde0e182bf041605343bb81f0a3cb1fec3bc51e38a0210928f0c5790c99477e8af880ea3bb18ac8edc5790d31130e1d2859708da0ef2260c4c109fe130a8ecc4d708ba12fa8ebc66f0b5616128eac46f0779053e1d383d7029e0ae43e351d38b86128c1eb473d810a0bc63fd873c85df0bbc19882f0806b070401a51cf8386473a3a2c8250e8947460e1820903de45fc04251cf8b7601840f847778eee0ae640d8754856b0ae419482b4a39b14848e5c5410ab143be03c90eea39305842a284be96eb47245ea835316e947261a6834906962dfa8e3d1c723923afc1078ee8a393084c10a8eb8a38f354c6a882111a95)) (q (ReplayFast.packedGroup 6 0x1b7495fc72d10914af63d0884ca5771f7c23b52b98f461c2a95bc37b073d4ad61bd826ea5671ad438352b18a764abe1b892ad8d5a1c1a955c4ff09194a9e2a092a6a553037c77552a789a6156a952c0df04dd4a8e3048abc8fcf1f9c42652a18d4a1c1a94fc5ad03c14a762058510a537091c1128628a53315e431452978092077a94ac377034e1c1c949c1450d4a0bb2948cdd51bc61b546f9528f8b4607823aec379061e0e723a4c7490eb94a1602b85c7010a4a0e3e083d6a50300fc0f1507f80de41fa920c69f0d3209e4920527b823a0a12100c071040149d604c8114a45b01bc91681729d33163c01687370e6a1db43ba81c103ae3a641a7821d0f351ede08080868f3716ec02b8e9903e209dc1b6825f0f0e1e6a261c7b7098549ce40a85e2a4df11d493a483980e220e2761c02b1d85479e8f3918aa477012491d526d80160792934c043028549760fe90a503fd496e02485ad055a079292ac5af009a0f2a928c37920d548f62bc85690d3d03ce014805301e547462da86550866474291dc5a324530a940f2428d851a48a2919c59b077548a62cc81d6a3df166c8f7521f8b7e00a4080843322e9486620285f8a42309e417645c18b82015c07d825722ff020c8bf81eea3db176c0fe51e58b7e0164014843302020f548efc7c1010147468ef83d4a20300dc14581d69eef16b40f24f7384f20dfc1764f6d891a3da627a84be9ecb174c3324f618ace078a7abc35b216d3d3605d84289e8f04fc83d4f4582b6049a796c15923253c962d181e29e471db440885e29e4313fc2ac4ec388de0ef2760c5af03c93af61ab83991d770ccc1264e9d8b5e078a74dc03f03bd3a662dd820d03dd10be02b820d247910a621484f9085d3a5e30f86648403099c2ea82009073099c41c4e93a3ca4532748c4650cee049a747c5b91022203c878915f22ae11041ea4e8b8232053273dc0632475016e02d8e089cbb0c3c1cc40d5848217cc06a4e5b806610543e447d58aa21e7c3ff47c988aa1f5c3ea90f122be47b23a3c6551e791d1613c82ae8e8717640fe405d8452161202dceb700ba016c9268743086a01ac07e87450b9e44e40fe82531cb51d1602d81871e6e01743e48f3880b71d0c21a83cd00ba01ac0e3805b1d721d141f885cf1d7a07f40ff86d50d9e0dfc7608ec30b3e19bc888921924ba257a3a2ceb91d7e1b343698ec324623b0202dc74300ba01ac72e83f10b9e07f40ff825305763a2c35291110e8a18d479b80fd086a3cc402f86d51d36068424e805b0e8e05523a2c2531e6e03f421a854f0e8a39ec2ce87c523a217a2745ce5d07e23cdc79886cf1e811d1607e84350a9e39ec3e287450fb2016c22b8e990ca63a5a73dc05f24520f4c24e8e989cbb3ce402e806b0e86397421a805f0b720f543e2874501fa176488881fd04a6016c7464e5d9e621b347a04e5b80be3d04746805b243e1fd2725c6f50c65392624583ca994315c431440d5813608b202dc05b01a91d0e02e806b0e851f2636b86cb1e6249347a0477b881e1f323a1d1011e69017602e8e088573148434e84ff091d0226864916680bb025c937805d01120fc41f48f251e4610d44fe849d09363a2c796817b1e3e1b549338f2a8113017493780971e4e022421a805f0b720f543e287d924e639743bd408980ba3c8c74783e707c63d14790817b0e850176937809700ba061c0bd818101120fa479a8f3724a21f143ec87c321e210d4724414f8b9247f2044c05d030205ec04b8089029e0ae2044c05d030e3cdc02e817b0e863aec799405da4de025c02e83f107d20fbc79a843524a23ccc3e287d901123adc2a78f3681134a444fe84570826193c650928f1e750176422805d079a10d43e48e8d0112397202ec84500ba49bc04b8e4b1cf6397472d83e71e69396e7a38e929c9726b47258e5a81ab068406a4e499eca115c32789fd093a49a472485cb1d2217a274dce9b1d39392e0368e4a9e8b3c9c7b08f249cb73d147af4e598826455a3bdc435012e396c15cc09700be10d492887c70f960ae43bd8e590306061c7a68e9524aa395c7a48119057e05327a6c98701fa484272cce591d793d1e7b3925b1e8e0afc93d4e8f9e460f9c7924e7b9cf60f9c9424e7b9eba0f8c7ab4e5d82fa05ec7b38f2524b63d1c36985bb00ba1b347b58f6d24ee3da440282570caa3d740f783e30eea4a047ab4743898e0ed41f9806d1c96025c3a18e5b9cb23ad2725c4371ee6440c36585d71c951d0e04b84c7076a0fcc3a18ebf1cb303f44c347439cb203f43a14e598da21b2c76192831d811d0e36886cb0dae01742a789ad0bc2115c3eb87d521e21d0c8ea8e5903023ddc7a78e8f24ee035412b8f4c9cb301747248e5b1cba068493b80d504ae3962725c5d31ef5053e92887c705721f143ec83cd24da017c21a84c7029e1b2c93980fd1cf649747258ec324664832939cf6524e626b20a7ce9524aa395c24e8119029d3d9626689fc9ec31b5c78f4ebb87c63d7c75d86cb0da203f47b28f6324ee3d8404b8986a523462c8bb8452a51f172c946c59d0bd1161e2c391669d373a6493b8e9aa517169c1e5528986f60e7293fc5d32205484675c92111cf5022679a8f3101121b5493f8f40a50f1484247528587da3d52941c5d723ed4a06407918290073d0c79d88031e7d49fe02e8f351e7e201493b8f3ca4fb) (q (ReplayFast.packedGroup 6 0x318428784fd075a332c2138415113d019663080050a1e066c27e819d015e019401283ad1996109c20a891319a60fc46238101022a21b2489c3ad199615ec2ce84fd0a16131c67686610c521bcc672848d08da2552032c06519a60cb419f81c5048e15f40e380050b3a3184287833509fa0fac6658427082a18b432d8ce104d6244c31d895080cb456c623806507d2333a032d15b188e31840e28ca9006201943da83ef23de332a032c1c7196e01942e381c51952066c0cc877522be39ec8f583d7190e33a424c817305c20aec663820323e5456e0e28ca9038e32dc102887c9203066c0ce920a8f73095c65b40af800a02bc056c59d015a17a2057c9010f7202bc72dc5cd07e924063dc8c47015e332c6308005067e0cd48ad8101082a0f9466780591cb617242e7890119c232dc1358c750866095c5d54e5b8b3a396c8fac14f19c1396e21991f51cb5240619f8335033a06642e485cf04d603ba3dcc0af0f720fc466947b9999600f463f8c6109fa142c263846f091e456c20a8a96815f0014630833f065a013412380ae8e83066c19a833b033205cc0bf82ea815f0104623859d07860f8466791e524563382056c66119d9001619f832d049a240466d8c61015a332c02680411952311c3dc800504260fac66b40059202336c63080ad1996013465482370082311c01381d50ede1dc43a082f1082e0404057800501051ee60208c4719a6013465482370a0a142c3dc8213041e081466b8cc7196e47fc89c8ce9097e321c24f8a488f734f440ea40ad98c2336c480859308324f5c11b8ca9007e311c01383bb0f721efc3a0873f015a4f6607f8c90815b020400280aca7af13f428783b5085a318466d8419065a0cfc1268a42a7ab105451653d38f7a47ba9e8c77105e21eda9e7c19d0332099c07753cd8a6a4e6a906c05524194f2e2e781fca79306740cc80ee92030cb419f824d0a1e13f466d8c61279210ac6548237082e24029e4cc6119b6143c0cd84fd033a07148908025085a332c20c889ea78f066c0ce93c6a2ff06740cc80ef21b6094c078917ea78f078c0e2856d0049240e1b4838c9203066c0ce8901120600923d9c52906ba1eca9cbc1bb272d183630686170b094f161d983af09794f0e2d385a5091917d637385f50a214f061e183fca77f186c295845d09aa0f049d0848d20c21a329dec45d09aa123a9ddc22704dd4ee61d683b108494ede34786950b094ed629993b3a66e44fc2a853a5843a03449d253b1870215140b881aea75f15cc2b3869ea75b0ff41fa85cd22054eae1c0815f03554ea62a2816103594e9e2a28161035d4e961ba863b21194e8e1c0816f03554e862f2939f87b20fca9cec5070a0212fa9cdc1a5221f443c2a8539993064e5e0db8a12a6c70ddc9b1440f9abe3dc41068f2884e313c4207847884db09c4199826ca72b186c21253318a724cc29c9c63720bd44ae895826aa72305940c852ed8e0e4afc18292eca71f1aac9a7538d8d56116c200851b257a1c1a9afc68306a6180c376883b107a1e443c1935ea7170e4c38353898a82136c2ac51cb8a46472a9c3cfbb253e3cc2988c27726214dae292936aa11718ec845870aa70b17640fd53838a324362100c20102254e062318126a6ff0d64879537d86b21c441cf53658a7e0ddc35a9364a6f70d54188839ca6f301c40fc5377843a07ac12d4e3d9d5e068471e5375a69620ea842c37721094dce183935ea10f0dcc8435371869e073c1838298a6df16a40f1536d86f641aa9b5c71121e54da628f86f08f471ab413b87a30e0d4d9e36e92bf0e0d4d960a5870b26c741c40d3508f8192423a9b0c5a903c14a9e29092a6a6bf073c11d935d86460a529adc27705f60a529acc70f07414d5e0f085ad0b521c029aac311074108f610e823ca6a741bc863514b8a3e452a9a8c4cb0d021b729a7c45b0996129a9a6c5410ab94d2e3ef847aa69307cc8d6534786d60e2a9a2c6190c1e16129a1c09102294d061b592fb8a6e4bea99fc6ab267b0dac383533b860620da72ec3791cb94ce683793378a664aba99ac6ad0db9210e22d84cb0d5611ec4218706a66714e4837933186ee4bea96ec35f25b94cbe2918558a65302dc99450838a7a0ddc841532d86060e2a995c6390e114ca60588024a64f02ec31392e4a64b14042155323881e11da990d0ad0ddd4c7e13b868b052d4c7641a906f263714fc957531987164c5e84f86f0a62b02ec08a531383d20b2a14bc351052d4c461b7853902961abc0d382cd0f2a1d6a96ec52525b94c3e2ea81faa61b1ab4383930ba57e1b6a984c6830a3e1bba983c45f024d4c161028f86a60707cc06e8268a6031b841c592ff8e6220ba96ec70d25b94bf6386855ea5f71aac38352f9906a436297bc53d01a6069a97ac24725e716a40f24297852e1e44978c83b0ddd4bbe1ab92b6a5db1a1c36e52eb83d60b2a974c2770d5a07ac165879510924aba973c6ad098e1b72972d26308554b8e09f82b2a5c3178436d52df80e2009296ec61d21e54b6e35692c1255d45869578681108e41e48b052d98c3e02ec12652d78a3a436296ac2a90c654b4e2a19096a5731ad413b92b8a5a30d6495b52a987064aa2967c3770e0e41c40d252cd8c761c22965c847259341e486c52c5a58a2a9a051c0a30bee102a963c51d0d021bba962c63b14c14b0e86186eea583) (ReplayFast.packedGroup 6 0x115404b919504dd143e28783e9011e143c1d789fd0d85143e047850f21b60424002450f811e143c04b8095120216740ce89cd0009143e047817b030e025c282850b097a066c0ce83f32242016c2878c85040e322a63cc2431d3131ce005803b000931c619684fd0c5e18b42d286fc8a1f143c0cc8c8f18e232646578cba98e331e41038c728a1f141428784fd0a1606646588c71191a326621a81a101fa267a647cc8f040e32624e6c5e9232e187c05f46c399ae1b0c65b406d8a1e13f4213800500ce01b407f8c7518c2332c6678435139932be6818207195d425684a9158a7a70cfc196819d0182030c0228248a507010c05f525981e245d2676c433114d27f60cd819d19d9273620a808d13e111569418111000a27f4941850f09fa10ac22a806d01fe496463a4455800a002c196833f049a03fc3278199188e318463a8cdb00524f4c20b89cd1376267411b80d31952115474e8ccaa7a731d419f833504d201e492cd259199d4a0e4fe833f065a0014126806700e24a0a9e8c53f03494f2600580eea50700140398c61000a002c9418cdb046e32a47928e9d07ed4a0e28784fd0856311c002800b19b632dc20b9283165e32a479291eaa78f08dc65444558b2611549e2d26107754a0e11b8205165d473e10691cea417162410685e2a3df01c407749ed8332482c0cc89ec93fb27f48f79282a73310cc6675285a0ee0e32941c33f066a0014038826b00ce48e60cc922b822a03aa8f6c07923d9454e3c187ac93fb47bc19f8335000a03fc137915300d601d403c9245021e141428584c518ea33846438ccf19d210dc25189fca2a70cfc8f7833504de03fc8a9810f18ea338465b843704ae273a8a9c00500da03fc3278111245615248a951efa3de044491c515398ea32dc667843522a548e632e80ff0a0a13f42ae922b8332260c648920b92ee06e44c651ef8cb600140388067188e47ac07f811512f147ae65b820d19ad477e07f8978a2e7127494240ff9922001463080ff01ea311c0338c7493db4e644f6515b8b36456487383baa21710d44784e99807e4f1a71fc6610bd134ae44f88bb087a229a692c87d00491ede19f83350f6d33b60e2803f0049244e43f802490b3196c69292671a551ede13593c8851b173c2f44141a21618aa057c5bf22e901fe02c9173240d019639b807e806b138c31940318bde4602002c06519ae00d400286d7198d001601a806519ae31840cd819d015e0504674828d190e0014018924d196e1edc01283af1166127466747b7838a21f4361c207195100c60328cd7006a02bc6488c61028233a41468c87098e066c0ce8c4700aa1b0c01880248d870eb41d783f8800b31840328cd7006a02bc0a08ce9051a321c263819b0a0a142c0ce93c5097a00940e38cb700c232440328cd7038e32dc2dd81c51952081c196833f048e15f42b7800500620f8c489403180ca335c0e38cb70b760714654820718c200c462380ff22fe042c42c428d833606640bd82e1188e32440b9802901fe126425c8ccf0b720164941808082831b2c66b40af806a019466b8005015e32dc8ff828c815f1b0c2dd879b098e318419f832d09fa142c3658ce9015e178c32786d119ca33b42d2866f0de647ec34d8141054e123c12383c90c5d02be408881521e20bc405787b7188d1b0e103820d195200fc623428d8d9633a211ac2df0d7902be020803d1996475463f403580ca335c6308cd3015e00d411a8ccf051a311c01f8ca90422061c663428d804e08541068059198e32dc8ff8ce902fe324464380ff23be1fd211ac035015e009c0328cd718c20a3411a8c46851b0f9c66942358336067410982151952331c8908951199645340809200806b02bc630850f09fa00d40208ccb084e4f5201ac06519ae02bc3cd8235004e334c6308005188e0a3471f80350d86331a71fd3d901051e6e2c6858f1996013465446c38e6e1db487880270f3633a44aa86c3199638fc0248c7f24de339433782a70d3d38fe0c2804e8d87009c026804b195231fc0eb828705221b0c67249558eda43c40138469077a332c0268ca91d32075a3cdc2f1102a1cdc87880270b6e178c32786c519ca33b43cd8469090a0ef4665479b8de60cfc19691dd0c66076c12340358e6e1db48788027006a332c2c683bd08d21e6c3668ce88f371b4c67291fb19d900d6026804b195200d463f428d8336066402c805700aa333c65b8c87095e05cc17382dd19d21b346634235815e009c669806519ae318400285a70b5216946658ce5046a1e6c146804e92a3016402b8055199e32dc91c8c86851b32a49e98771051a0614663479b99ca32a4665832d09fa0cec285803d18fe125415b8475052229b211acca919ca08441098207198e311c65b924d12a902be0578cd2832b1bcc67640f3833606742bf8e3e815f019466b8c61000a0cfc0cd8195065a06740578025038a071c2b7857d048e32a465b80310b1e16ec103891312a2178c408880f102a1db43ba82f122b2075c11a823107da0f7c6238ccf243e03cc3cd4e99890e121463f829119c925563628ce892a300140328cd7033a066c05780250ade15f4196833f038a091c0e38cb70b7632a4103891319ae19540e28ca9038e32dc1038c61006206541f68c470202015c42c8083021e032474c491398c2143c27e8ccb084e3a4c327862c815f)))) (q (q (ReplayFast.packedGroup 6 0x1c3c87d46478a861c4c2ae45c18aa244fc3834599899242a22b1c15f07020ba222ac26b04de026496f4325869a4b1a168c6270dfd0af61b2821d07120c9415e8258859f0b4418e82ce8873012c72441ef9c1238441028d42832b066c0ce8194838343c48ab407fa2f607ba03cc06f02e501b603780ee80a301b4028807f189e141427e8c450ab2153c03c8a3480ff01fc03c808d18e6066c0ce887d122501fe6398cdb011e00148cb842119b6158c03f406d83820f9c0e083ed18e601e422a843900d9158e0ce85628873023421c800480db336c0ce806d0ac7090c05f445580da01e421c807f9952332c01c807e8873066c0ce8109011a333c63a843511de23c401241c180a2311a079c61f018102b600d918c80ff01e466d819d018202fc206822f0486456c65440518b821edc667805100f201fc1f58ccb005e02b42e58455120102b6028807f07d6332c01787b7199e01e419f8335033202b40798c7500e232dc2e387bd19c209ac9cc925901d503ce0178cdb0f6e333c028807901f610d48ba85bf23fa3382056c05100fe070405683eb199600bc2e087b7199e016403c819b033a03cc21c80830e6a1dd48af8825196e071c0128563221631d22b1c0790f6e333c21c93cf19c216fc3dc41c180a201fc1f58ccb005e1edc667807919d2170c22a856319c24e640e091748ac701e43db8ccf19b601fc02883eb199600bc22a856319d2170c05685ef0cb616648ba84350c8e099c63a4599833203c407d8c7504ce469a2b1cce9196e1fdc64384dd0e811156674845501f631d4038806f196e1fdc643445599d2170c02c808322ea1cd421a915f18ea01bc22a407f99b61edc667805100fa01e466983f500fe318490f91f480ff336c2e087b7199e0164028859d00f206743fa8421018a465c117824301e232a4041807f0e6e1cd4674876d22be172c8ac85630b3245d41eb9399093221642f447b780a201e41f28cd30a0a13f464885590a9e28d22e0c05119b627343db8ccf001600140238ccb008a32a42cd804318fe009c028807919b632dc02b880519c2170463a90db01e2020c39b90f107ca3b0c66948058b9a47f23dbc00b19b6014403c8059139a053c65b8ce10f6e201463a40af886602ba3ded1fd19b51e6e2cd910089171efc39f808680a3014466b4195838a0114012405180f201443cd80ad008a32a40238ccb0916002c21c804318fe01f466d83fd010e1cdc878876d12aa49bc0eb8ce5050e06543194439833203c407d919518e9070607880fb222d0146056848b038231c421c83af00f21ef40284c7199b6067407880bf1916439c646405180a2020a3deccdb0e6e43c464640518336067402841c188720ebc24580ad00f2066c0ce80c5232e08bc07887bd03821dc4178808300a3014469247bd99b6067406282431951122e21c80ad19b60674013802f005a00ac3de85a708420f2c06283df048632cc2458c7c8f7b1b0c6564439815a336c21c85ef00f2336c0ce8ccf00b216e43de87f501061cdc17890f10eda20546458c8d018a011c021879b199631fc2f183bd24de193c2348ce523ba31c2646c40d0842455c6654c8b80f2336c1178243038232a23fac19d19151ef602c8cdb033a03c43de8027005e03042108cca8f7b03c403c8cdb033a1ef406080bf081a108411782431996455c65487bf0e5207023dec0f10b7201e402380450f36332c65487f5018608bc0e0876b0ee2457c3de83d508820eea3fac04719961e6c2dc8079081a0eec3da8e8f22be460c22383d4887302b403e8cdb087203c46678ce100b232340ce87f50181323603c879b23a1254600590da88732544056807919b606746678ce10b721ee421c8c8b804e322a3dccccf038e01c43dc819b033a009c0178025075a332a4a8c0ad00f2336c0ce8cb700ae16ec6678ce1100a31d44a8939922ea322e017802d199632a421082430189254602b800b004e45fa3fac42107ed1ee69cc917488ab321c3fa8ce8815b0014056845501ba03fc03c897888ab02b403e9238815b01f40564439999e31d466b8ce10b6a10e48ba40ad80f2043c8ef407999b602b422a91eb12a21b0c0028079015a11548f589510d8600140388ccf18ea10d43dc495199ae084c654445588aa311a3dcc0ad0f72333c66b8951042616e465483d50d861f2c07f8c610e7e00a404047b999ae085466340ad815a115464586c3000a01dc037814f19c231d4667800500de0cd403a833f04d203fc21c87b90216273a056cc8b0d86001422a833f066a066405685cd0b9e172403d826b24551b0e02286c2991711544e688da98f3167471f49cd8b9e02b246dccb719520814623448b89161b4465a450f82ce063222ac455198e143c045845506760cd446d806b05d2019c648832d0732321c63a8199034203f44cd82fd13311b0e2d4824303c5143e002803b18f2324419a8455065a0e640cd819d139a00940e386c307e2143a4e6cc91066a11541968399139a321604b885493db22640dc88ba939b066464248db80d2001401d8c91066a1154196839902fa143e0cd850509fa06740cc80970ab227b44e688b7004a27f446d4455811e143c22a81c723fe061c0cd819d0332025c04a8901004a07fc1878c9710aa321643d89fd836a22624e6c199272e27b222ac33f066a06642ce85cf03fe07f418785e9029e) (ReplayFast.packedGroup 6 0x42fc4a4536b84f20ba24a4d3fd06222522079c0f3048d436e7638dff04ae3b6a6cac37527c91d5e3ab86ea9a87350c0808d949bfb3124664821519b10b0e0f481fb270a07e49bc85cf00ea42745a593f71bfa4dac1618e20a13b436c84e543b9a8603dc69a53dd8d320ac284ecd4326d6085470c4f2d959a3a763568c8c9a8f0c047c04949a82a25226a2c7191e1925266a2835b07322e9c4a48b4f19263b3c6488d4704f20d1474e82ed0bb207f403893a31bfe03345874e9d9d9e351c03a81fd0b9e3b5c1088eb703b63cb26a3c1e903f63a742e782151dad35161ad8399174e0d6c1cc8949169e42746498ecf19223b1c5f9820904f20ba46a7806902b24f726a0cd411a8a08446a354398bb201c40fe541ba8362baaa1bc067235150d6a1a8b9ca7df14e41bb885902964fbaa1acc07284a2c1aa19d433041e082475a54339a9a080c6a55431a862082c1048d52a8633b2c10a8d4ca8332cec5b58b4b159a0db4a0c542f86ea4beaa16c71507393c267838f090ca23c12a15c56b0bd150a631d8c38a83707aca0d4f2f9f3235bc1078f2ea7cb18ec29d93e521121c2aa13c2111d6950961b99418a7bb0d6c1a293dd0276464aa0bc22104d243440648635282e4f42a11c37d073150860358742a83f09bc13485d5283b01ac0ff541b86023b22a0cc6392216505e8389084a82b0e149fe541384ea0adaa08c537195932de30c8cb6a7cb18ec9f250ffa70a43fc0fc807509814f960688260a7b309ec08d82aea61b0d3437752a1a34a329a279c22106ba187438082a7049110466008bfb160e146c23584110a7e13ca402c7a7072102b605692a105ea0c341b5941110094a8605693d927d60dac1c787a720ea41bc9f2827925424c329ecc0ad27b14fae1a58a4aa7b3297c8cbca4b192e2a920eec6491db502b6056830d282502b6056871d1dc102b69ec813b27fa0d7437180f10c3a02b41108ecf04923d5c15690b325be465c85240ada7fa4faca03836b07221e9c83a906f04f20d743718a5f22164bec0ee868f0d2a02b450e41dd84f20d7437182b103ba28745598563070202b406380710ae607f2a09d2df06d60e44a08c7a720de4f9654086ad0e0e14ec55253d9a7d64f949fe835d27d609e415986950d1e1b8c05680f121b64f6212ac2550e09503e0b0818ca7fb4ff455d540d861a143aa05c61f0495502618c8258a80f0c2451a540586123b3a392d0ab0e49340e34b8d02a80705140c4540183d2032412c40ad8332057c2b18381068a0bb42ec8225015a07f2402c80514951bfe30d86fea7ff187c12452cd8a764b329fec6e927f71c6477053f9808e123a9fbcb3b019a2b329fac06700de062a9f9c17f035d4fc61b48e1082673384427412f82ca0f6c26040038266000c09753efa0e2068a949c9012526068a847d085211e4f429f6c0c904dd4f9664993e4a5430dfc0af8aa505da14ec95053eb95020bfc76753e9994a329c85253e789ea4c929f2cc9121494f8e37382250689442e29f910a858f0b1c12d53e18c6a19923aac15d0ea94f7e0668a5ea7bb0d6c1a282af03b6464a9edc157260d4f660758dfea7af19f42fd86eca6bf1e4c3c281eb05fa4d7a12ac32304aa0b2a9eac37303494f3e0cd827b21454e9626e8190a417038c905539983b604ec15a536b9c2a4de47c05369819e30429afd2eb26bb0c8c12c532b83b64662993d07d013242a2986ca1d1c222a9296fc30905fe2d2a71fc5271c7d4b3e83b838ea5670f04214526f856a31c42495259a0ee0692927c5ef049148e60f582fd1f0148ce19c832b067e0172915c33906560ac2905c0e1004919ee09a802484fb09f433d51ff85620acc8fec04903c547d63018b86a3bf147c54d4cc78a4e0f04663848ca3bb028404c8426a34f04fc681518d84d645841374273844e09ca8c4c04707f9017685c805d068945fe0228f24a2eb01c48ff516180e207fa8adcda101ee37fa8a2c1011b4144fe13e8344a22f0eb41d783f2a21703340d2424f849e0ada880c345217208942c24ce986b633a286dd0db176e033c57550e783ba092a86dc0cd01a22c72854c1af20fa01bc07450a1808e0f2a761c6991e353a766a78e8f1d8d3a661fe924f07e53a3e03581f89c930c8c12d4e3f87821092116c09f04593846067853d034934960ed824a9a070f04271849299d3092414dc29b06893396112921899c31cc41c64cdb87020d1266bc1450319334e11285f8999f052c665c5390345331e2838424997718049b4424f8672093a65bc35b03ba32d611082488c7f18fc320858499670dc498644eb8b76482a138c4eb04e132c62999160995f1494993477780c21dda656c375265516662978598993301641ea4c978a764e92647c30726bd323629f92ce88070ea420149018a7e240242cc37110b1322e01c9232990f00dc9374c7f8b46079263ec37d1dd531d61a690a098e7462436286cd0d96404a0d8c199036110e62d5843898e3013474e4c4f86b24daa0f3c04d03cd27361bb907520de2732622c37d274d273629f890103461a940a284be92ab4d7411c49138a8613842ad490186ee1c1a477c35d027e1a5c15948598a6e4aca412c5230aad20161a583888fef14cc2a847f58a6a13340a584a720c613a488747bda28a068a163d06f0e121c1427782c70f311ee6199832704911ede17e83908e83)) (q (ReplayFast.packedGroup 6 0x14e40a581a6aa4b0dac84992faa8ab51544255523843a096a974c2f925d1548663893612a3f4714214551d839e3d0a322d1670b921912a8dd0c30de153de13b91f49c1b073c7a74c3f8b5a1a6a5f5ce0d187e2faa706c68329ed01e67068078a8770034a1d551982f606baa8bc00d0016039a713c1e5002e15ac1424e0d803a005c0724d419a8208547064e0b9c16389c1098d40aa2b0a141a255139b7234d41068dc6aa2319dc1424e4983d60c0472492eaaa1f07e47478075031154360cb8a1caa17525c423550981924eaa97cc6bf1ff113be27792f88f63213c96f87b0aa0f2a3c0da8a1caa0b424c42c5503869a0bdc96b909f106d540695f86dea9ff1a0c659425da1120972a35c53f28d552ce10e94b2a9fb0c3c1d054fb829652b2a7cc2f906ea4ba2885c375221509861bf8260a9ef1a045f354f5a53e4d8437d54f3839e3ada5c9c603172553c61a686f089df0d440a8d06f02a213bc95754efa44a19bca4954d188c2144233ac5d70ce951962b394d0a3eb08741a78726985f147c86c4b938d061bb2144c77f0e4e0a2411d4b91972230bc5c9860518852e465c8860123e92e46a328b9085a30d7c16854ed86be0d12a75c5a90c5153a635784cb0db9539e00e801701d153961e4804ea9bb17eca6e4c3f8d0e30fa339c6730d3519e633c84630509538e1af94e18c4e523c85954df8c3a5376a4786faa9b70e4c98d54b9a9b652e45e954db860a0bec5f954d984ee0a5285ac36b21690a0e37282830689535e00e800f0181423e83a906f211d535629b853b1869095638a92ee82ab0d24a62415184ee0952003c155000e0542a69c351197553462b4864ca85350a45e194cf8c6e2edaa14c63928514f862ef93e0a99b00ec06054cb84fe0bb2a64c37d298f0d5c1cf42558d5a0952a62c36b2969530e3d394c1a0de4bea989c6ad262552fe1959474a6270dc417d8277032e14fc4808c8d0f462124064821b0f2a4c4c13454bd8b9a1612a5dc32905d952e617f8bca82e30e040b854b786fa1d02a5ac305071952ce1b686390a6e4ae2a58c32b073152be0af9214a95b0dc435a919f10b105062d281409acf4eac0af8d670ac5527e12385a9293d52ae0f98268a95309fc1a254a7844242dca52c2492947011463f54a182b24c1aa4fc03f03c9098683a906f25260ce4847425d84c20c7c12e549da1864beaa4dc59f0bd215cc34d54998b46092a706c20f1c19525e3c78294a92b0d941c6508f86ee423a667c36f199d524e2b3869a9d83013476054918b3e1a6aa47c24d049252360228f76a917465c38e4e1b9c363ba2a44c04500860abaa43cab9088e2a92a0bc6ad282d521607d8d4ea9070dec3a0548186d6431aa3fc34b047551f6837933ca8f74ac4a3cc6ad2581192e1b286ad0a76192aa3bd19500e6019c1fb542386ba508c380547584de09ac0389194a8e71afc81454718042004c05f546f86ba1a5c2948700a7a30ddc9e8546da8a600fc157546b8d0232caa34c69928cf15cc2f442c386aa463a056c0ad20d60b0c1bd80ac9adf082c6b754658c1230b2a31c3d907f5518611986eca8bf0dac29d838d07264abaa2ec635019209b2a2dc5790ae21b029a4c4d508ba441e1e0910682df05bc9a447978f2e20baa2cc0cf1919515e0e481c704d551564108658a8a70abca1581e2a8a3019c8ca544f8b5218aa8bec6e722f9513613291aca897117426a94498a4e0f0424654478ae218aaa22cd5300ea09a2a21c36f1c2144fe372913ea23f010c02282b49aa709bc13485d503fd3536293911e9a97354c6a682071a9550ee00580e89a8750ec07d8d42a88319bc8678698a87f1f9c252543d86960e3aa1ac6a50db14a4e29f8377252550c641a92c6a52741d48379292a8570abc2d682b299b709e466d5423856216a48ff508b8a76422aa0dc353258d1d260668c8c820f1d2408351978a56186c38042c786ea1e1416342c394be0b0c8cb479386d60e3a12ac36d20de1e4c12a8798a833087411c5415a13e0e3a9fec41319154fde1ba825f8c72097a0d9c527084905c62a2817103654da6357845b0996052c253530f86fa41aa6b4c2111f0d359ea1c82ec9aaf359c6ab82111ad14c1628484fb091d4276a188d511d920834774482b8d5a20ac3d547bd8a721ef2848c71d21e51d863b08f39260a35da3b0c761041a084c78e4e9d8bca199270dc2071d91385e033806b04d10b0e16180ad815a2a3a6c0c16326910a7e19c829f0491351e1b6909085870c441614b0f9b023e441028f428ec335641038d6488230f2c92a8047048d0b0e85f82c2873715d42bd864285870d6ca1182c307362bac9ac8b2b0c7210445668aeb057607ac6a381fb261e3a3c2e78d7b1f7208547f0439b961e0e6c208d25128690e6e0cb82c306b603c4387861d0f661bfc1cd86fb06660d8c1bc8249049a2e740ed82ad24aa033488591991bf21d8470d84111c2d2c3e16182bb06de2c3c59d910b0a7e1d7c42694190e1e1874356870b0c6a199a587c2bb1d3a07a40fd93791d1e173c84e49498b9650ac35e42c3a82a2524161837b07062c3c1bf8bf30d5a4da46464f2d8d563232161d3fd062225241bc8f2d06fa3a3c1614f2d92920de4540894906fa3a7674e93f706023b3a74ecf2d1d3a506a4a4d415151e0c444a454178d56300a9a9c37126a54f961bb94169293) (q (ReplayFast.packedGroup 6 0xeb40e285af09f61b9c28683430cea3314a5e86c5198557262eb84ad0d75513e37386e31fda31ac121944e9a0b57042d783ad0dce14341a1850309f60714ae4858b1a0a343433a86cb1a5d5726ae485e2a97b1b9437194bcabab570402b86e50dc63344aea94bd19cd57562c586c519d617448e88ce28cdb33ac3368ce69d731cd48af91e91d7152f61538c3ea6c714fc9b14d018dce1b941d794bc99f71b9c28683430a0613ec6808cfb075e19d262ec02900563172ae9c6ab173524ce3558932aba30cbc19b86e307321c5aae7d5372a0e2632ae6c5ad0d31572e32a8ce2ab93195466895c78ba6338aae2c5670d75570e2e8864cab831b9c37281c5075a16bc2c255bf8b2211b420983b6a78b104c2c993c508b141ee1ac907a940f56fc503860913ed56fe302860313f101fe2dd807e9d6b352c109820d1d6956d61b585192b6956f626785150fed56ee30f8666a92b0bfca4a548d8a860df40d741d98b36076219dc2a729190cd619d833505d13cbe15d91f29ac73cbc10482031ac556e62388b40ab6f080c7c84ec985761dd48f94eb98b8e461a6a8ceb91d9208146a84f5b9eb63dfc2368f6ea7170dac29b938b2ad53616861933c9abf56dc6af8d85040635aaadbd5b7041e082479455b79e9608147ca53c3841e3cea0ecc1d903d901ae03581fc966b181459a507b8e221bf2269c52109a641ea419d3c30c521b9c41955b5869a1fdc2e087ff100e41e4398930d0d920e32ad9c279061a4b8aad8d165261956be1ab8e5caaef0d34301931728791bfe1ac870f0dfd55ce17b838aa507152438e46638a2a262442888552aee55cc2898663130e110c4c7861b0782554c21490610a0e101c346849521664a0a331d5772ae6198c30d95ad931e558622189868cc7198c2a685151312214442a95772ae6139ca37897f130e110c4c793bf078217944c5955307ee10a4203803b017e0b4438789830d560d24ab094c48cc7198c4c35219860a5492331c5151312214442a95772ae6144c221898f0c364efc1e0842920c2198c2e9868d220642ccac446638c36554c2838429013a418490c835f2b1202fc88180430b9a125437a8662a433186c4288855232e1a342e686648c23184490c46938c421a4c38054b5869252d2ad5c5492b531c7416855a78a5e13342a85375a5ae1a2c9ba53cb80e24f2a705c377034d35066a08e0aa4db0dd42e041fb83f607e42b3926cab4b077c0f0800b0ace07faa57c30f295d4da629c93689a0704fc681515ba27a456aa93c36f2a4d535629994d4a7b704dc9ed51df8a32477a966c3752599244e2908912ab47167c1464789867e01442fd832d04990af63c482bca52b14fc94a4455a8ae11524aac34f12a9210e29b8842a5730dc495c47a386e21e8a9b9c34f26e5484e1d292128feb1abc3fa52ed86d64bb25ccc37117310a0e0cd8282a28314cc8a08550ab430d4c377559f8a9227b2aced14b1481566e42c8a10ab332164580510fa21e2252acbc01500160312acac6bb05dd564e2678a18ab234afca744f45826a3d124f6c9ed10f5563e4568681118d56362d583caab17041407e8d48aa5f0334a9753d5819a4f52ac4c015001602faac3c5db0b09364e2108d92ab0b444425d422b845617e2ac1c35d0e015606299933caaff0cc419382b0aadf0714ab7532b86b60924995824caafb138c1fd557b8ec20a6c66c8c49041a32e2abcc1f50d7555de28c8990aaeb003c13d813928a549e622f9278aae7145c4c24cdb8332336a9ccc61d28dd0a7e1ad81db27320a7c1575571876615fc2ba86bd098955be0e48248aadb145c28a8bac9aeb3ecc6ba820f1e6d55ae1a68792aad316a431855678bf601427a2c4631e89556eaad8978aacb059c9b551db8b4a476c31855638b3e168c1584c1b8a32145460d556187264cf2aafc5170a2a2a5a127c04d049d55763568a7e964713342678b22853f0d6c14f555b836e2822aacd3b51301555e1ae93b70e01170629985c09f0f3e1caaac105020634d27c2cf371f0a08146ba55538a561092aa8d2bf0dc1553ea4480c4aa9b02e4012527984f649e27a2c27b1e89552eaa581b9099a2a32aa5c4cd143555261b4838eaa8f146428b8a9eaa8b146428b89f89c37386c75c5543945606ec4bc510186b64402348c6910921496651581b91411443e0dc8876a143146428a8ab08cf7010c33d4f93950e06e450a4d938b4e4282563cac706120bfc5624d3f8276013a699c34b069a293a07bcd3f01ee03ec6994d3f9b26040469f4f49a90a37fa78fc535221e068a6c1c9771abb02ac50a42a186d2496214dc2a10535356e0ba81ae9aaf35746c18d5b040e084c6ab4d839aba08541058d569ab7356c1068f1e9abb35746c18203041e355a6c1cf93040a360a6aecf491e4e08246ae424f86b6011c025824eaa8316d42f1514586720cac15b4f87a28a353a6bbcd771f023e1c10a8d649aef55046bb820b1ae1550610682091f69305e26684cf182d54fe83a8804aa7b09ec09a8126aa77058426e84bcaa7301bc038936aaa6f4e5c4c181b912ed54d628c8517162d54ce2b985670d314f760e281cb27b954c62f383caa82b0d34a0a930ca7bb16042b793dca15f0c941a690aeaa5f0dcc9e64ac7958e0c0458052eb86da4baaa96c4cf16294e6e29a8369273554ae29784a4aa53005c0058142aa4f) (ReplayFast.packedGroup 6 0x17c2ea83df07d6140c27d855d0bd657420c1c0332b82017c2ea83eb0c9e17f42a484df24aa103466c818310261f64649810508b119b664a8ca30d9a326a2fec03307d617ec76083370dc623ac33545eb99b232e4019820d2ba913ae1a0832f04990ede32b86531a2d08d60198c7113662d8405d925516b2137c21e8b6a80bf00cc1f585fb0cca31c41a0832f049a0f7c03e95c10b663b041a1833719a2338c66c83a700b210cc2f586530b1247441ea89611bfa55ec3e1833b0bb219b49014033876e340466c81c5076e00ccac385ad1a02017c03e8ce70d8a0ff4ae48cea80673334019805f076e340466c86572bae43c4408818389d632e2019ccdd046a1b0c47681c5076e16a46808033030633f211acccd076e340466c805f005e01f41db8d0107fa576c2c691570f6a43c43ba881116aa08d42fe87210c9e550211acb55076e017c11a8cbf0b76015c0f882bb0d5a1dcc7f64235876e0714ac385ad04692d561db8d0100be071466c8cdd041a16a4ac38cb880bf00cc02f8d0119a1017e02f83b78066334202fc3b719b2017c6244721875e1b9c37281c50b52571c2c2405f87ce0ebcaed86e5038a577439086d10d96348469785fd00be175c9a24721875e1b9c28683430a0613ec0e28d0b1a1a16a436286751a210ede1d795db0dce1b9427d8509038a0edc3908b5519fa345c20985d30b0a16b468c83e71a1212342368d090a0613ec64d85590a9e309a5aac3af0dce1b940e28ce30ba616142d68ce70da20f9c66a4721876e0ebc37386e5038a314c62a85d30b0a16b462b86b18d8a1b4462d95c918a10ede62495db0d6216b432986350bf613ec2848ccd0cca339c20983e7076e3352358c03f0ca618d42fd95db066e0714ac381e3199a19948688413176218ec61143b7891a11b4614407f841a015c03f42359a421b14ae48fec830733c467d405f8dce1b8cab440338dce00cc02f85c90c86197c677405f8066333402f8413082a060c11a86c30cba31ba11acccd00be104c66e4183abb617f468a81830dce0d0419b86430c921754134405f99b200cc66695db0dc616340c18c77086a017c61287c321e2455c1db80370d02577a0c1c8391972060c1e6820d0416312411a8cc88067338caed8ccd086600cc35895db19ba17f637386e329d500ceaed8ccd0bfa193c3908669199a1b0c01988ed882a318a019cccd0b5233642c683cd07ee00cc01f83bb03ca43c447640338d8600cc63148ed88660cdc37187d708a21524475d06b0e311c86aed8ccd0cca17f621986e70dca07142d187210b0a254c209841511d617f466e48eb8dce1b8c3148cdc8e43168c21986e70dc617943148cdd0d63104c3298c228bfb1b0c91d43b99846254c2f28584846b061c1f941838306333202fc05f086a474a0c1d5db074e1b9c37286e3038a060c01b82350b260ee42d1841316b623b447583bb0b0a1ed42d985c90b9617945ac86530bfa34b43538720877308d40c180370252576c27d8509077216b424a86b11cb24374af246b19a32104c23a8b52877308d42c98183006e576c1d386e70dca1b8c0e283b916aa104c5ad88ed11d60eec5ac85fd0b0a1ed432985b30eea345c39091810ba232f468d86b123e52d561dc82352bb6104c32b8b58877308d42c98183006e193c66c85b90bc620448788e58846b08d4aee8235079a0ee42ef83f28773060c0948235260a576c5ae42358306576c1dc8b55046a2d76693841516a611d46908cf7029e346211ad5db07722d540c18235082a2d4c23a8ce6846b060caed83b916aa16e4094832f0dc60cf46348c8708ea1b143da8b6716a6475c8af86830c9e10fc5a0944f23160acc11a8cb896ab1b9437195cc8773060c09495db09f6142424a85ad297a0ee426a8c8116aa1aac26f8b69087a2d725aac6ab16a93206675926719b10ee623486e70dc616e48eb864f0caa18a46918cf31a3e1c5436691cd24ee3fb20c1d5db09f61424640925b030611a42468cc30066105447683b909aa137c3da90f116aa2d5c3ba88110d5634c47978d1d0b723a4c2218b509e5f1b9c37286e3038a168c2c285cb0bca18a47f64d31abca34c468ecd1b24121afc7978cbc9987320492d850909f6060c24684692bb61b9437195e12bc6330c2fd8413076e135426f90f116aa204435595e51a3a346c38a92490cc957962dc86572305330e66192290b523372661d25b18d25784af286c31985579667986d31a2931a669086c318d1578e2c685971a3157866938d318b461b9c37286e3038a104c47684d509be16145aa85cb0bca1aac38a8d308307060c20984151a4d48ee3308c6e9a4f318c3618cdc9987319463486d318cd060e64095db16a648ec0c295db0dc62d6c3408c812476576c92d83cd1986060c1fb4cf79a4e10cc5a84cc399ee23b437386e5066e0cf40e285a30b0a173c2e582eb198634bc1608b46a477576c3718b5b0a3a23b41e686e70dca140c19b833d0a1207141f985a3247616142e785cb05d612ec5a3868116aa0dc442142358dca176411a55dd8b5a5772914c0492451577e640925b19cd577637286e324b64c1434c55db8a1a13ec21386c3084933fe6808cd899e31b343628cf1297a33faaecc6c518ad34060e285a31a011dce37285d70ee5575e0178e58ab0f1b9c37283af2b0d48263729208ab931b94ae44cc58a06))))) (q (q (q (ReplayFast.packedGroup 6 0x320e298853511a9229e42a8445114d3206185839c913f145c44f4c7b875e15140b093b12ae11bee1af861d0df531de0e78f308bfb14ac2fe4c5d827e317214bc3050d060d3486c829710820c746704c6f83063942635c5290e1e18749bf4c698c3a32d2633c70f0f65319684f890298af0dac62b4c63882635e262fc35d056531761d683b30d2e14a424a4c5b8d02312a62bc3492986531262ac30103d63e5a629c3071c1931461988082989b0cc41cc4c4b869a4c82614c351215a4b5a613c5452a752d6604b819293fb14a424749258d0224924b9c27906160de4174494f86ea4502492c6831249251e15b8185056123060a286a5098119b633688c0928b50cc6a849418ffe24c683c92d691c30de4a6345fd87620eb49ca455596b2157c38685fd0aaa231a2fec3af075a2d641fa855f0e2617f4470852109ea445c38685df076621fca9d92d3126222cc1b583090d564bec424872d2b1e1b6a498c941129e25144a389310a761a04265830125b5238643d89fd190921ae1a6880f861254922fed11716b2157c32f870d233615642a085fd11c2198440787130c5a23b4435493f89964142435c941127e1104435462d875e0eb431648e18aaa259c47089730d563c5c21b8c8c984b21ec4599365112523ae29286e307620ecc4754bb1886610d47094b5d8d56257a5acd11716ab15b42ba85e891d70664475496fa1860c924b5c2351d05258e13b94fa85b30b647e649618a8212f24abc37d018d24b61bd916c91db21540da887a8aaf14942a0855691d7150c288481387064e9a0ecc03903b11dce4b7868712591c861c1907c8cdb110c45345558ee61554291889f118210fc45345558dd21c84409856d0afe19b42aa84df0d32563c64f466d8ee615642a0866c9027157c2b6857f09be563c76147738ee62046272855e8ee71ba43908c930ee5203e29193b88ee715541d783ad0ee60fcc32f8eda8ee70ebc6768ed28e4314142b6857f0d3a563c34c8c9c8d630c34ab24675a0de4b32336c5750ada0eb42f48e988c5b025c1fa45fd8aea15fc35d45558aaa154c85545eb888a254a2eec6ab0db1169620b8ef48b1714c4297895e8a1b13344b544eb89d6254c224896289d710f4221895680cf10cc03341ed88ea07b2262c03b23110b667ed84a31d410b4e16c82d2876f159c2b8862c86871a5cad9433d86a6180c28c86f0866f169437991b8846b08d4740849f1e0508d624e849b1d11060e0c18e4f08da394a0c1c47108de3bda080c5210ab102be92c8a3481070e841cc83590e29019e8f393fc80bf00e41de40338a4a41ea014c03300520fb4033805f19921b5c66a406780ce00a401985af09f614241d1818280cf00cc01483ed19aa00cc2d7805f0dca1b8c34c86d119cd017e014803307de3362014c029015e00a466881c5006616bcac38067198a00ccae08ec1066e07142d795870bbe17f40808503075a13ec373850d068619d403382a70052017c2d98057046a020c178881507be341219bc0331d82019c1538029189a315c68086b118a5019e0148067015f33fc66840678052334401985af075a1b9c28683430a0613ec0e2867519921b346754029879a00ccae080290b9e0fec62480332b8200a42ec86e7075a1b942d791810b9e0cdc6fe833d00ce34b43668cf480cf0cf4ae58101006610cc03380af16c2496c2428c5d1b26199219ec05f1a2a345c361921f18cd0cde01985af1d820a9c62486e7075a1b9401491812b8217642e7916f00be345468b86c323ca319a033c05900be487c8e8858b18d100a602f80332b8200a46248cdd19b21b0c2e48c6323ca338a014c0671892177c1e680332b82177402f8ec100b217f419b833d0202020c0148d268203017c0808d26867b1cd47648eb8866f017c65f8cc10d86487c62f406780ce32e40198ec10bbe17f4ae085d1079a33ac36695d5199108d62ef80330b5e00ac11a86c31fda320c366922919e508d601985af0052317491485ea80cf00ccae085d11d82316c3668c4b054e576202fc05f18921dcc668803318e217ec1a0832f049a019c11a843518ed08d601995c1046a17442ea8c710bf60d04197824d0ee613ac0338097066e0d04134832f0a0613ec28483b7264e0fb425d8559067a05ec1cc95ce876f0edc0bd866c876f140c28484c507da0cf619b833d05e6335465c8ceb1912126c1648bfc846b00cc63885fb06820cbc12684eb076e19943908067046a2a9a033c0331d8201341d6833d0a120714033477387c600ca390c03307c63342033c067021202648ca91210eaa19ec09344eb8066017c1f78c48846b10d42198c7a80bf17ec02f84eb046917ae6338c6b0d9a3192275c0332b8213ac6808f6489d700ccae085e500fa0fea11ac05f00fa00ccae0823519fe13ac1fd85030a1217242e584bb19c633546688ceb0866126c61b44eb8ca633642e48ce2846b017c28184fb0ab2195c2ef805f00fa00cc76085af18e207141fd9587046a17f45b58b61087a11145ac80bb136508d601985fb09d631c20c1d2290921017e0c180332b82017c2ea83df07d616cc76085eb0e42195c2c485fd0bc62dac407915f046a1114668918b197108d639086570066570476083eb00be17542fe818318e217ec1a0832f046a0932390c03307d633622fec07d06820d0c19b957b1bf917ae01981832b82) (ReplayFast.packedGroup 6 0x10c621884330f3e211c3814c25869a4c5c1c7472b8a66145439592d68b5308842d44bed844244242d4c269216e16a41234871836a21c25efc36b0b812f76016820500ae42540f84bc1812a023c0124bb588a245dc8e9448b8b26122c1dd40138132010c009405f8b3611bc02f45ef8bde174c2c24b7f869a55225bec5150aa12dde0ac81630bd52d760238d93079616ac3804013802641fa5aac013220127b600995568cf7004c33d475580261d524b3c01324150176009805c92bf004c919445580261152018c0130061256e00993448c7f004c31f4953802644324a3c013277d1836009860c9267004c9db490580264ca2478c013232523b600991808d1b004c346458580261612012c013004923ae4758e37086a40f2475c433086e38ca46bc45b11a314749ba47438e860bb40fc48cd8cea20d2463d0c31201230631991b7091d22ee45d88c116ee18045be48c18c12180c5ee48bb97be2dfc3028bec91671674315406780ce3342315c6610c5522b60148caa80cf32e466e8ce300ce3332453c029197232ac1028c489133226431d8637178122665da8639186d22362098b4690e3448c83b910a90ab004c1bf822104f242949e7819d0f1252240129539295518b61d78a4a8bd7004c059954c8b53004c2d48030832b004c0ca800487670ecc20b84131bb90ece6f1841520610ebe50581b914810eb618b838c83c74b34838914e80430c347b9401b85ea0982009c87106d6330c45d8013075a006c3168cbf09c632542e0888d273603242f58b5c8037078c66188bb190621c400d895f11320e4c99f401b8042006c0f180e7002617aa1d6ccc3117621c40f18c8300260ebc00d83ad0042137442a83f501ce0ecc99e884f0e6217ac44cc871002623c4449c30907210ece0f18cc31176320c0098871075e0eb41d986a5098212ec0b3817509ea224c24785eb10da256c3fe95bc9127078c35688cc911b078c35588d690ff128c77d455586924cb20f1c1e310fe22ec270855491071fdc3fe906f267d21fe43f81e30332004c43895b5118e1b8c29490ab0a8a22cc62b8c5d111921fe1d783b3099a309c459458b8702057c186921083c7330c45d8c95002631ec0f187f70ffa41bc2c58871267e22ca43dc6ab25d9215626e862c802721c4009887b117606ec42a487b90e2004c476855509b6138496988eb098e22cc449958f0a6e2342009c87100260ebc1d683b3012e330c4f68c2711660dac65f83f710fe1aac97d85df0612540243ac0df275521c6009889890df1a0428e884290db41d4837906311824cf2433c63b228121161c192a48ee70d3440646318a8a1c82009c0130c6115b61bc856c8cdb0c2c892457f8a6632b22bdc37b21a115d671082579f1e095c7f843b1899e4ed2009c0131986229c45d40139986004c69583b1075a02ec87e456d86164842286cfb7278635e21dcc845184a080c6b441e3899e14320d9c0e704d9004e2b683af002615fc1d683b90366025c1fa83f7098e137427185df0af61bfc34c81e30aea0d5443d89468aeb330c45d8c950aea39741a388c710fe1dcc377883b0e5a1b84183888c8aeb15d42bf86bb126615b42bf86990ee63fd22bdc3ad075e06cc04b8b5507ed06ce1dc8c9f198622ec0d983ad077251c429984290bf60ec4213851309ea454437f8575004215ec64e837d212e42a40d7866d231a5554195817b073119b643a88711962219a318ccc30cda22ea2bdc8ad099e15ec2a845eb8366338421984351c0d160ea5d8e5c8af71ffc83c88c70de20d4c44144eb84ca0b4a1dcccc311760ee4436886f0896254a1dcccc3117613ac1dc857b07e217ac08a457b836615ec2b686690cca1c3c31843b9998622ec1d78013075a00841f9858306b213ac1dc870f018a044400d8021256e0e7c1be80ee8b0715ec2b68631075a0ebc1f98cc3117606cc1dc8cbf1faa24147eb84331f990ee6275864f0b0615ec2b6857f10da0ee4225886e90db10f4222886c920b259c4a98609120932d61a08cb499c306cc1d78e01086e3bfa66ac0cf1e59332605d8426998b430c8a541b3836622ec661c4e50aa930967c082071f69235620a8dea91a30bfc96d489f861e42fa2f5c013004203120d9c57b0aea17ac0d9864d0737037c64341b38c6a06cc2f5839b075e0eb404b862d09ba0fdc32f81130192567ca7e8c24836717ac0d98635197e23441bb889f2281234646a843d11a132fe263862c8bd706cc2f5886d087a21ba2f5c1b3089617aa498c1b7221521ee198906a8bfb073c6d641b3873618d42bd857507620eb42fe8cbf084a06cc27a88a7115a231c661864d0e4221ecacf908526da211c498888c9987144c27a8533118e18d42bd85750c9a331444c837b099e45041bb8cc310f533161b58709072655aa390c0df0e41330e06f907c997f32fc1cd861f0bf617f431a88c7110621ec28c83531983546c8424cbf8736196c32e861f0bf617f431a857b0aea0ebc1d688a7118e220c32685330a320d4c06f83830de220d41fb906f0e120dac44c81ab02f60e8265ec4150826369a492c36928791dce492877292671ab44994cb580520922651c02906820cbc1244c9f8af615b41d883ad28e2109c214852b0c55327642a81b710f5326e13c9452992b14544564c93860a1a0c35295b09913451c1c64c87812e044a642d2c90ffd)) (q (ReplayFast.packedGroup 6 0x22bc0b388fb10ee0da44858889060a348448388b71896243628993889217071c0e581c5061a4dac1938909855e04fc9ee49078a3206e41a6830518ca436247dc89b276222ba44dc8c3038e072c44d88770ac64b4c0af8381061a22dc17988890a321334649489b91860d342b7858106d223ec186869b1112348448388b711365274377489b9186147428f88a9113613841e088e6920f06e428c88e311fb43b4ad348fb86d212644618cff028a23ec45b81b90a32133478f48fb89320da446185770ade00642c088fb0d3622241828d2111fa22a427090132206403424d86bb204d23f61828c2891f71264461856f0b02071447d88a90d32147422d83250d02132c15a883b02524d2a47dc577038e16040e581c5027e0abc19386bb05d523e644788af1152230c2bb856f0b021a6436082ff0d5e23a6340902691cf040429092aa91cb33f46d38cfb1b41238e28c930c91bf4f44a2e9084919315dc2c086bd098122162678b7c90c341e49c1485b8a321542385c1c703920e0c6a5462b8a661c22163c21d0c720b1a12bc5192829019e12b83110b02019c1bc85770d7a18ac43e86ad06023ef2315c06706f2223a2bac1c7038a3d0cadb8fbe84bf196c79e425780ce0de42b78581038a095c12f86e90d3615d447e891d1a6223a22bac56f0b02097c374869b00ce0de42bb86bd04ae0dec1be81c50aea23e448588e5039e1ab47be45758ade1604374869b0aea232447188e7032e14fc1a9862a8aeb071c0f586ad1f590a2628c95a084bf019c1be887700ce0de4447858100ce0de42bb86bd032e14fc12f828906f6006400f837d01ca0d8c0e3888510c2216c356827723ea211c38586350ae922162c0806706f215dc35e825f05120dec00c801f06fa039406686ad1c410a26033837b11f2242c1bc837b121a15dc2c081c50d7a1ab47a081cf11c9097e033825f06f6221212fc25f0511236631d80d326c9097e444853f032e019c1bc836311b2097c0e288fd2a3a23a246cc06706f20d8c1ca825f11d2232e1838d0484bf09dc8fa825e851314fc033837906c6211c144891d0d5a1c2c31d89208513019c1bc828900ce0de446588470a7e019c1b192ac919715bc2c0893900661c4434f88a789c2157a144c8470a7e065c1449337111d0a2648389091269095e33e806706f60de41b188df0066095c47d88fd11f2241c299825fa5d2238a12bc67d11be019c193825704be1c0212bc8df0b02019c1bc85770d7a17ec33e832704ae1bf412fc52911121a1c454425786fa0de41bd867d0066229c1b1857d0aee1c3c1ca919d0a66095c49b891d11962434656834f032e0874144884684af1ab499b884b0f0e23640e3890b1252087412b825e91b31ab417d8fbc914f236449a8915114e249a484c21d11ef0d3c3d148df80ce24241be837906f6237c341888891bf24ac46f89391232229e1a781970a7e18ae10e87a280cf25d443e88f70aee15bc2f486e30afa071c0e28cab114e33bc1f783e90cbe18ac033497591ee21f44b6c1c7038a33646558207197123de0e481cb11ee0d641a28d1f012e25b247bc56f0b0234ac47b8975110235d41aa83970d36060468483ef07e2372c69788889a1317ec3358d091179372e1f783f1092535d647b81c903960d1404b8d1e92eb25d44404d718ca61c224bac39906aa071c2c081c510fa0ee4a4889749ad30c1c79849759112073c0e283071a423d3a491c5770ade17a211bcdcb046e3cfa47bc92311ee25d269acdb91a6a08146d648f786aa23dc2b785810d363fda47bc1c7038a2c3c47b4975873e248e0e481cb12460d144b6c1c5038e236c43e4923872e0d540e38581038a21f41dc9491038a071c6a88945077215dc2b785e9219a25d42a78d6909c6248c4b64d69838a35d2491c683124534ae0288d2b2171357e2be856f038e07141dc862b1abd354679f8f8d040a35f26a5c0df04d134ae2c0856f06aa1a6c440887d1a5634840e28d31839e3cfa697c1c510fa22a40e78f5a9a5b07147a14d2b86aa2222693cf311ae208147c04d2381ce456a690c6831185347e0088019003e02fc0024d1d8392072c1ab956f2ace0d124bac9270d0625d268dc62706be55ba68cd10f116d03ce1ab80110392071400f80f32add345e9668393106d34560e78f789a23148c9724d0d9d6a352c76582051d7d342e0a294ac9a13230c30188809a0b071c0e28f311f02081404b8d70904b1494412861b2649340644a81b510a133fe2bb81c70b02565261bcc370721242647d8683121123de473868311ed0a86150839099fb3b6467dc2371d6d25b6495868712d933de19382e892471a044914cf582be1aec1794cf3838e3b1c0e28eb7038e45741028d4f02f60fc41f483ef1cfa3b540c08ed31da2018424e8e4d0b36484a503c6971e8d27162e692369387270c80886c72045270e36486cf209926ee50389bb138618044e24cf1a78e0142676c44f088a2c7a4cec99f087a2672675d57d079509be137945712cd32d60148341196a091c32e845499cf005400580c099c70df49be4ce182960bec357836f2135337694281a299a304fc2694ccd84f20c341594cc39dda3b9c3658ee8997f0da496793d499630e0c77546118452184264fc38301be06aa64ec51703720da464ac6091849320e1a4921898f7167c87b4c5d8a5e2df261bd1470aa1) (q (ReplayFast.packedGroup 6 0x13a427388698d56129242ac5250e0116962d28cbc90a30d2c1c547f98a324b2c99b475586d60d34ada8519071a1b3c36a92c32b011c960af93ab0312035c06d81c48e17187c87146c19b1e40941048faa8d1b012463f467b8f4e41bc1b585331ae23092001c00317d918fe0018cee8c1b000c67240138006004a2f7c003178117ae0018b768b0b000c2f74581800621522bec0030bd515de00189ec8aeb000c33d456f80061d52197c00312cd072e00187248393000c4ad41c7800618fa0e2c00312a506a6001894681e7000c3064067800624ca02fc0031209009600187f8803f000c346401980061612008c025000721f40088309003221f40018d0480332144008c1c710fa071400183b900be15f42b78011003e00640338d6b2ade02ec45186610c51006600c801f038e21f40e280030772017c2bb856f0b02072c15782b1027e1a642f4870f1129007e00881c710fa071400183b900be15f42b781c90b020c9c196832f116e007c1ad835d11fe22cc04b8d2d1abe0c0449e892f19e649044a18d50803f0c9c19788b70033247c008887d0006232a008c1c710fa071400183b90aee15bc4888011003221a2008c0031222071c43e81c5077215dc2b78011003303cc2f440118006244400c801106b61b02008c019129a000c0e3887d038a0ee42c0891f292237f418388c31e9d000e001888910a22252001c1c7038a21f42bb8003161e025c46d81c900be31e483489231112004400f8113022a031447c86e30e1a0d748cb90b905521c2c0c581a91a3215d2385c889112a15dc0018b0f098e007c0e281c900be31e48348011012e248c08a80c505ea222447c835d232e19f4078870b0bbe22049804cf3827e138c45e4943929a1a044a14b0f90fa071c0e28b0f0ec2025c4284b0f9112000c186892f10fa15dc0e385810d7a1ab45878fe5040e3e3a587c1c51e81000e001888980be21f42bb806706ae2224587400380062252587c05f072a22da45ece3f0a0e441a2bac87d038e071475b8ec7040a353a001c003070a017c43e8313057622f43868cf51a3233ca02fc57500be21f40e381c503022c3a2bac57510f9230e43e81c71f1a080c7dd405f9cd621f40e381c5161e15d44618f911e860fbc1f883e91f963f747e8805f0b8e1ed48af8e7b02f63a9a700c375211937f6341891e9ab71abc76f491180ce2252467d57f1ab60ad2385c36b10d20ddc1ba88cf0e1624426c4c543238535ae0e481c52446019a207c40f1ad63e8c1028d889ad7084c1038d6a99eb15dc0e3858103960e049d38cf4927b2534304893c9b4708749fb4cbd997a368a2d2ccbd0b49358e6b18f991ea608146c34deb825212426f1c30918b5372e3558ede9b4f0c9441a8da1a0de4d026bad2c3266134be1828c4a984b14646124d2d838e07146934d2b98e201242494d23a2625612690c52b0e01347e1b59093218d34762e68d1b80ee440a684c0452331340628c868322ca436267fc30f0d7d33f60828086898700bc2614cfb94424b5c50c4cef816224144a994a099cb066c482878899a3092c65ccec108512fb61bf822104d207cc371835f17da24140cd94a897db0d7c371837f04421e248938bec9957025c0c84c9386da4d7a412c70d1049281e26b8a06991314cc99f41ed806e07b2634c357251119b61bc866c86870d741a146938a561a4a632c59f23712e4e29f8e0a86830ccc1a049758c2a3392392c6e30e490af63d782bc92db0db4724495f869e52ca49cc53725710a7e09d829e926f06e49cd4935869e2e4a325c2ff0c951fd60dc87f492570dd4845429b80520a6a494d3972a0d0d061a0895e924f11145174921a6661ff248ec445089e2d8248ccc890aa1245613f81592359228e45e835f1145242605d940a91f3000c44a48e98dc653b246fc4e12379214642880028047008c481488186962202464c4e5233522f645e887c9187071c6968f91040e3f9a45ec923038e07143b0809710a122de68e806690a3006442848a38c3a55ba00cc019116e111445148af86be31a2454cff11f723fbc36381851fad030626d940e803322a438680c10a4a03c400c801f0aba150c69148a9917a111c45140c181e2004400f80bf1a36030244dc5252335223ea2a9084911355bc63c896c8e9b4ce43d346c18396071448440238f4e41d483788de8007226c44780230d5a000a011c89b0aee160435e40038046232444d888f05fe230c1b281c511120a1c360846909ae04fc80a82b51ce219f4001874d0fd622a428c8c4a915311a424c84d08d83230c2b7858111521a6447440239136223c17f88c90aee160436088af0d5e40a447c83850e32008c77648898ade160434d88891a42409a464c8c31136223c17f88c9115e242e1a6952490ef147434084cb2b61008e44d888f115e1abc2bb85810d820e142b7801900461384486817310ee052c485813f0d3622246908eb2921b1384290919a92170064011819f1a0205cc47dc09703152326461834d1136223c1b282ff119205140b0887711f622dc8e688a9120f4c7419248fb870a443c29a8cdc9193230c44d8907116e23ec447890b0cfa1a04454813f09ae232424983e30315242e28c82ff06ca312a483c90d0a82226c44782ff11860d942bb856f0b0223ec48386990d7a4762483ccd118b622a247dc89b070a0c4a44dc8c31136) (ReplayFast.packedGroup 6 0x44fc65180bd038e4f3c13748ff87e6175c74c48c5876a11da45fc531154522e655988b19316111455148ab92661bba452c5fb1c7d228e3418d2e913b09e46b34897a6f207e403a926a875318ec1d44891870632c40d78157065d222e0e488a2910f4b1c861933690fb0dac8328cac8c8f148c323487986d60d2c83292cc90b74b1c8768884901741d41c6c7a70ffa20d41c6885b0daa238a344c67d245d19fe0ef929f1a5519ee1a692af072652522dec22106fe42949f2913f194607d40e44257864214fc1bb8349071e1e9c83787090e0e16f483a93d104ae309433d867f0d1210dc405486986664a4a429c3c327591f4e27188688be3179c335427d88c209f2257c5f121e5007e00f944a89571b1c377432191fe229419084c7088a10f4429889d012e12ac45884cf115611741e0910707ea04f409b83db002215f420391508957133419043ab8132062c9fa803b00210ea610e8e00874f32142a843a589ae3512190c3a511720e9c28c88c50a2a22ac28b889d064222c44528443035222fa1d3c3a5117214cc19088b107560ea43e988970956231443e83a710f2065c1bb87a1109a20fc38484af110e4db444544af8c7622921d3c853112e0e9445c8533074e0ea42a2837d114a41f431880c9095e221a43ec8a5074a111445c47d3874a22e43e98853088a22923e9c3a5117214cc43e8879064222c41d288b90a660e9c1d48631110e4ea406488a5095f18ec96687d3087512ae1d288b90a660eac1d484ab06fa0de443c8891032e1e844269336895712ac38788bf074a24bc45c44ab864222c41d3893d032e341c6898879095612bc0d7493d86b20e9445c8533064222c41d583a90f42213449e875d0d5a224249ec3a5117214cc383890106e221e49d8889092770d34a4a488ba1b2222a497c4431149248e06d80d70021246e1c1832f0355243e06d93a290fb0eac1d4819703721f52190c8ff1296225c1d3832110fa1f94424890e91fb146447e90d8922f19f4859490f8a2e146444e88c50dfe22fc35590c1114923fe1d288b88fc707ac16743218fc60c8449e47e387560e9c1d485370fc523e6842843727a123d629287110ab523760e280110792123a469c6972165215e292885691371a2c8b4485f8d0e3c2a42bc70d0ab51f6e15d8946874b0e9432787db070a1fc445883a50c9e1f6c1c288570e2e157c263894a90af217c29288c88fe3136423ed3892366157a1d2c7f111ba234c46e88570fb60e941d5854311361a744b289590a3a23fc1928681098e132c41d847d12b9237649788dd10bd11f63ef809702c223e423e48dd90ae150c39087db074e0ea41b5853b11ba246c966863b1092212c42787950e5e1cc421d80c91dd6497c1c0814512761ab417f82cd062e0e2a46ec8570a861a7439087db11ea4ec446e8847259a4ac448748dda0f20c94455489b8a4a215c2a1872123364e246c48917098e25c41ba893c90af1fc44918943118a226c42b88d3088e4bf446e489b9246250c44d88c4929b0f1c9de494b86d624f24a3c6bf1ab5250e3ed836b09b2131c458893d87560e9c4a149238fb60eac1d38923098e136426f836b127a25a44a1c6ab25f614dca1f493d8fb6131c47f4923924614848cd885e92471f6c1a687f111ea21e44558325274e4b4c420838311221cc444382ff106d23d63ed88b11156132c47f487385fe42ba431c79f12451f6e44b87f10fb621e467188c48fb71fc443c889710c60e941d58c7d10a6037c452888711ea1474439868108ee19d43ed49338cfa1bc42fd8cc690c7218c44b48f58a861a74455486390c62292439c4cb188a22c2432c713298d218e223885f117e191c22085231139217e3f8887890bb418400f47f18fe220443888897114a1fc429f8525074e0ea449986372106212442587e50e5e10ec42e81a1271222c41d583a70d5612a242ec3a9126618dc1d3853f2106212c397843b01a6213c39888f50fe2149437184e5124a4e242ac8505127a217c42e887302aa4fbc43190a510c924f6499863721060ea41d3853f10961cbc21d80c9190d24ce3f8892f90221c3445f48f58fe22044386871106ee2294223894b036a384483a87a7112623d2491c84725f5247e83a875f0f4e213448186cf26791fc627287f1123e157c3898896923f247c45f8853088e229248fc8c5123e1394997852d0a0213fc2919389032e0eac1d489230f3e211c497933112e124be84188a49247103428e892f1156441c71f9151027e02ec0a0491f8a7e065c1d583a9113a22fc452851f123d1fc629f87f08f9b1f34a1847f1918a1fc427289230a26147c28e93890ab213fc499893d0bf6458c41a906f266222c249ec501115638fc44e49338cfa24be44e94491155248e0cb83ab07521f343cf8835108e4c343638900923f0ddc95e90c68fe31fc44624911812e0432434c097031d1fc643487f0920b101c0e247f18fe2473445847f19156065c29f87f091ff0e941d586810a3a45a419248f98252062a3f1c79f0fc51fc628e87f090d314e41d583a70d5612943f2884926611fc61d283ab07521a0495d87f08fc71f8c43448cb86aa4612461c8c301a2033458f48c39772033c57642c985922f7245bc23f053522ce80f8d8d04123ea2451c221065209fc12490b7008a004244accfb141d222613c8c5e91030db40f5825890fb)))) (q (q (ReplayFast.packedGroup 6 0x3b9c78cc30912f1266633193b513312f7e9cc829f1e8e2f7c352812e93a3152414f8ef903b20a5c38e8f0d0c923c6426789d11d4f04fc9a449d193a218ec4fd4e7b9d4e39ea797d3990e313be60ec8ec497bf198c5ef4b5587022d52097c1611d264e7430f812f08563be47a2835b018e394419990a69df302d40744ec59a32261a611c5d70b960fea0eccf6503b20a7c14b854927324fea26ac4451e5d07667b282971846234c206845d08d20a5c143829f045e152438f944b07823be40ec84d5220e0ab47624f8d9e8a34ba7b2c4451ec93e062678ab09ecb3d944038731053e3df64498a2e9ee7296c1d88a529ed3145455045778a5615da7b2c29f2b7a2a82797c44b15293c5e2678aa0852f3c5c4c18f2f1ed23d9478b829f052e2644221843d131e06a44c242978cc60a5c09493491a313da678b89869ecb3c5c14f89870a623cbc1a486631e8e3d6e1828f4f86d624627a3c4cf13113cbe4bf8f179dfe0a7c222844f089629ac5538a9502aa1ea478b907915424e0c0d48aa89e2f133c28a87f6895f133c48c41cb895e072a781d48f0e013bfe2228a889df752d45354ef78a322a4a77ac51515153bb60668ba099a302f46684eeb8d0e25fa769c0410096062a728ce51016a00424fbced3088610f44fb4ed393fe11244f84ec9a0f23a02763c3fb07ea16841e5499993c2277c4e4899901a624da5d9c0cd019e2eca761c0a108152f562678b1897a346fc5ea868117a13ae6227844b18193ad6142857303fd3a9e26789fb03c62742750c4cf13c527e64fc843d14013a664d092d7132d27ce4f9843d13f53a4e27b8f689d13133c4f54e838bf20062740c9a113360c944d24e7b899e2682312c27905e5185631286150031394672880109ce3146428a8a0287f331fc76083f89cd71a944954b0f961e22ca5aac2790d722d5272cc68108f5308e22784450896308a5ccc36b06ea2e62729cec11eee1232728c8f124ad393e0b380209adf05946b74e49899e303a719c61d216d388613f88e8983f133c60f432fa48e460a0b5c545070641f40d7816b065d382e222844b1811363e2678b0c962b145428b8b1499271374097429f853e152464995cf1b1e08849b6889f12fe26043fc89912906538c4c78985087e261a6c7c29f19261524ae78e0b1322363c4bf831126b256b26c7cd8f053e25f42a48c932b9e556c29a835729f2383672e89809c170a7c4be8c931c1638344bf4e138d5a25b2706c5492b9e0c4433183571cba41ac4c08331266e1ab4423884920f21e5470683172ab6384618092ea9c1b1bbc963867d25c62622705c29f19261524ae783571cba37f63fc89809b1f324c14f8976933f110c4cf429f99261524ae781b7053e33b26c6c1670ad90a7e0db8357053e28846c4c7410c3a1c3c37d833304920e84153948e853f06dc1ab8e5d14224cdc42390790a32436450783111e8a362450a861f1d7a0a7c05a8d2e9b1306dc6b8c441142d35be0ad80109ad70f6c1fa4d5f8ff227226adc6871a8b4cdc35682fb2581233646692d69a5f137400885ef272134b621e89e89a5707ac12e4c939026324a68cc43d1309344e356919f266d097631d825d2599324e62293a90192550c9d88c93037629dc52a86ad266e0c04424884b0f2a1e1c97583231101324e9d88c4527520324aa18d1312fa260418486ad266e324c42487a70f2a20dc18b92ea9a274ea406493a706c64ec44ef89cb0d5a4cdc18081eb1092212c3ca878725d60c8c131863b13d1238631c825d0afd1d2668289330aba0d64634861d0df623843a490b725120cec45747499a26262c50d8a5d2aba1d22689c55d1a0a5322634cc691315341e1ac8e5c9a0b24cc2ae871113162acc3878c69889e2ad245cc53f29f1041e49880cd020d202694987fc8abb262c2ae880918d22a32404c933117214942a191c1101133d635f955d1bed202645c854317822ad4551843f1531192e0e3866688ab18d422a455d926622e44048cf50c96149496e861b0e1a262c2af855d0a024f9c212958907da46547a44cf59172262c499880925ba256c061870d1b55202655a8a8d1316192c1b58aa30c6e2022325ca8d11722a8c3258cf499f70f0426f83f499eb4b4c53f4905a56638fc45e9589120933be85988af06be186c85b8045125e3dda3fbd1470fed3396061895b1b55338e55a8cbd88862a8a658c51715312fc63568bf0990b432c1424c058d5a3012634c1b51435317e9f681a4984b06dc50d4b498d5a2d2242fc4cf10bd24ce4998ab697db15ac9294bdd80d205ca5e0c4e5265d2e6e0f58d94926722e45cd898b12662ad438990cd061e33fcaae8ff897372a3445c898b17820dac5518a1b0a76033c0da8b9b03492f061a692d306d629fc55182ff1773424c9584b9ba0ee55aa5bbc3c308512c7e86192d696371fe45cd4b0f842a35ba576ca5d14fe07ac51949ed86a6216a4b8c6ad2ba525a61a9853310b5256e54c80ab149120264ad907110122a8a4b3d06f29022a8a4b2c6e5224d2576a408b1a92b7286c7088aa292b3049c0084565a59a2a8a190c3210ac9254e190920280130c84004472386421c8a4a5c6ad17f9250e064814524bd0b561bd835704420b5485f493d8bf601442ce835718d208848d0857b0c1e173c8b080190dca0b4a499c447154524be1c181990c3e0d6c1108cb71eae) (ReplayFast.packedGroup 6 0x26f61b3943c933b5204530470b85fe4cdc1c985a9869620da285c05f022113ce02f824c881327fc31c89ce853f18e4609422b93e218244de412f9a5a279a083c409045500c669984f316e90056097801525de04bc00a837b0442041c1ab829f006231142d4870b0c3e02d4651824928ea197c285830f0dee24b48ca8e171aee4f944c946f784423eb2285cc450e1608841bd9475017a02d46b783570c3e0924651936d0dee45c40f28ec10ad62c4c28546f78cbe19041ab82210c3e09249b6892d283a3b0489883f68b5304bc00a936d188a00c4387837b0442041c1ab829f111616a4187816712ca34240e48ca30dee09241a2892d187e0b8c760899d08ba135c7b6499daa8a14cc4ce8f470aa116a60978031002a222c622936d06f608841ab85a922e2545c65a8345050a15ac2b989c984423e648c645a9825e0054018888b26da0dec11083572342190432e8eed21c609240228e271aa500c60978015113e005409785491f5204bc00a936d188a3cbc1bd8357234224b486490cb006216a49e9837b04420d5c8718ca329ae5452445c05111161e224cec7fd0ffe423c83c8e98802b041c09789c9002a311414f8ea7133a271e4be81e3130d005609783571cba0a7c083812f002a27246358c4509ae40544e3861f28960f0471f8cd116264e842038d6f244a47624e3c533133a27e44e38d5f03c653e44f049c7938e078c4ec4e7b9df219324e4c12f13924d544e48015025e531c199835729be2724083863313b63fda4e4c12f06ae005472e8107188a1c3c738829f1f7e41ac1b18e7b22824ed44f0863b13913efe0838015025e1c3c14f863313b63b7274cce99134927de6399048802b04bc622810701d63f3426b89f7002a0c3c87f8fbe9f9b0a7c083812f188a39ec7e65015935226b40f189929fcf14d442d4fd5a3da491416e84c09fa301041e54fcd8a66198c2a885c50ffa41d4837857f13fe274c8a789a29f7f041c14f8fbe9f9718e44a74fbf8c92436c2e2c9d30886273a164c5c505913e3689885cf07ed0a5e1e183f6820f041c14b48678d6e1ae44334f65916e17a277cc225249d18561bc8964820f04bc083822106f6311477c8fbf0e1651d477c812f020e3efc38583570442187c1248549053e18549b68c450cbe3d92285c221218a0a147c6850b06893efe2a4812f020e3ea477c4f8d89ba12fa30ac37b04420d5c8d0892d0baa18547d4870b0c3e02d41248f8d1f5b07cc140819506893ea69b6822129c61c527cbcd6f031d3be60838ef9113e04ba77cc12f020e3a3c9b68c4506f608841ab829f0a923e5ca8b9171177651d477c82850ad6432c7ccc1e50cba09227cbd1a1125a3e362ea941d1e913d9676094769e5f545c8cc8bba9a1307d46844ca1801e3ad237bc22106ae3282309c6f70c264a7277cc37b044223a477686410e293bb61bd822106ae45f41a286430cba328a765c61f23453a3e02880ff111717ec9e94281850207d44454c918d0e2c9200ad349027a04dc69780151ca12eae0688ac885370a6c123486785ae219a4fec45d13f9041e0978107188a03aa4bac59d293122de1ec85cb0981041e0978357053e255c4938445089e112c8ad8f49014e00ec03e8ecb020e187c05a88b707320cc4199824909ba17bc6b78f452702523c34687fa916f187c1ab803b1d1e0e540bd88b70cbe0fc42f383ef0bca25d400c846116260fa425e4b1389ea478a45bd15d19223a5c45b946503c9041e5d5810716253b2e4618dfe9d1f39747474ebf8672049c4784ea187f60fd42d091669c3715ac8674e038622528a6c3c24d0cca0894ae14d098d720bba65bc5d72449329e020803d091d329619c822505da1adc00c407b87b601ea650d0e31a1209224e8c0cd13a13216a52824c8a130d142849511097d18563728615194531be70d8c6f0416509a637cebf04063b2a587c0412b1922ce4598b0f1b0e08347cc4bbb84420d5c97a90e296ab11142278aa6940f159c6504a038a1614224f4cc6f1e1611d477849d1819e2eea4e5c19b21d123b694d824a8cf30dec1ab91a1125a19e486590c922fa23b233cc37b0442354c8d080171909142628486790689219e9f1801889e70d44549412f825e0a5e14f8ee083b3133c545412f852e15240978f2f250504be09781d9052e0a7c2a488670cc627ac94184cf139624bc4cd85330e3222149da852b0ffa277c27982609397076443389eb099e15248d2812f2506198c14b835b053e1c649da8e330c3a277c9e990a490cf04bc14b8549250632dc501871921661a3c0e389750032179474b412f852e15249418f2f03b20a7c0978663139627ac4f48375099e219a097d2830a921c6430e91a503b20a5c14f8a030a5642cc347869509ba04bc4e884451c9104be26e8f45033204bc5aa92250bae308c61385ef0a0e02d42154a0383b2382a4e8c0eb05a2380a4ccd3cd01a627a233dc529140d0b461688eed16150b4606780d115c507664e88ef905a20a5c4cc829f194e329485281d909ba3c3429984cf1d4e3a8433d8a0297bf179433449d19332076414b835b053e152494192a10e3222bc71981db13a214ac05a84f31f1927461ad8e330c3a4e64331829f27a642947a395589333137414b8ef913a2187c679829f13323c340ec8f469333274414b8ef903b20a7c2a4871927322f7c73d8999061a)) (q (ReplayFast.packedGroup 6 0x393a3a9c62127d613cc3a9836b287a1e9c3c2895306d650f43d388b506d645824a9d3a923ae03246d148b5977e0b1c601487da8222e5a3a9d3eb212e14b443e91d68d5310a421583c9080e0042310d3eb06d218843549213109e1cc41c587530ed30da405492de8ea70da43918a708d534fac55994072a491a1630890bb03ea007a310d22314bd15de31085768a3708744de915328fd13ce77c8b1c847b0d2c11e431ba9022eda10bd093259906fe8e98053042e0d7c30e864f01e229c452f9399155a146c50e86a7154a06fc9d493a71e8a036c19984f2837f4b34424872d0fca14ec2008a810d5a4b7c1b386bf15663b7c265918508b653a40df86df0636129434287690b72203c93946a7861a0e0444e4607a6d2450ca93451b8a362a043568901154a18ec7098a348a3714fc0cb9399155a146c1b3830d154a10044318ab30bff059c191c09727490c8635592c1285d085e52f83050692491441b4053949639ac10b834b00a64b7c50e88132a4a2aca029ca8106ca0d2c356805284771ab41b583492126240210bce6b001321d4a8693eb06d6287429f800914e20d0c556851b01522acc4318401154902a672786a500a728d49238900801321d450e88b514964fac1b5837f050e0c146418ab302ce28d40e791930f4e1ea43d6907520de1dfc3c7877d12021a9435486a700122ab4294845d09ae40c42608f370d8e1b2c9b88f3902520f844fe4009839e0aec343937112aa0a54096812b01520c8c13a823b05e6181c2ff81e912a60c8410b8753001248340298b929cd739ac52f52478726464a4a6c011038a2532735ce6b248d493e2d487a720de4b345ff524794964b7c2d492458f4e41bc9668aa4927318ec49c523b838a062a919d1b7031148a61c08d669cd748cc525821d245229c450e8279061a057c9d5838105da03247358aa4a45328749d89228a467488c525522999062aca911d18b154947d610e8349060a16a43d4877f0472073c8fa4eeda12e4eac2968eeca3a7474c54d50e38442438a90fc0b100be35bc0458190a433073c79e4317a9f60c5c8f35213a9022a92908ca3514be2a04905c6392407384c6a351f5aa4a2da28f3c36b2a09479661a8bff0d6a4cf28e9d1d31571478e83794811639475e77c8bb6a3a710fc5524869867221a28e8d3af2259438e43a838321c547060458010a37f1cc4391c30510a101963918064a36f04d409d8010a247178489151a385f613ba875c5370d564d3c87592c6a3431a0c1a88d74a33f467c08a44a1894210ea660c51f1981467eacb809901dd396622d8e588f9b116c3e6519d83b600428ccccc525f5464e184838aa31708748c1c53f2305462635f8ff092870bfc6a3884f0e62212c3c388490f2a1ab441b8319062e4fdc4a182cca2df04a409347a1832e14e4265845b0f4108f68b7823ca30b146c43151838c76034c70051818bbe0fda8b7d1530b510b161628b929c230c040f587e31c2206849ae4e1390961e1c42487951c2545b62908490a2d3017c12545bd86b616f21d6c53f06d21ab417f8c8d267a0324424884f04da1e5439881e9075a0b2a8b0d4c32879451e83a87a72879218e22d886282a305443d34c958a3e325215ed14f01a61d7c15e5127a9b60552099c1332679448e20b8658a22f017c08750b19dbe42c478586cb1e213c0e1af8f02a21f0d7c311859f0e013c0ea378f02a21b0884a474e2184420dfc710510b9c9a11bc76a4e5b9cb60ff2880cfb1082a370278ac6331e2932561b38c949a031abc68050ff8a3253c23dec36f0d5e1ef2640c355190143f611380108f434c8c3d050f3ab3a2a4a84ac227212943b617a86ab1a0143a635a85c0a1cf112455a4ae190b22b82871c0df288a327a86ec859285e294a867c6bf1b950b5664f87210a06037c1c18199125a442416a80750c8207fa861c43d15452b86a178ae0a17350bc52a47558d5649b2255c34d06d614ccada8755071a1ea4837907909565602856c74d292942ae2218a94a0ef089c83b50a9a9ea3d0a853c353110d429602f8748a13f0daca1e509ba106261a84ac37f23092f7e3208bdea11f036406e80108def00a437b508d869a2882845c34b141541fe2218a44a0f710f455450778222044c01d80c4a0e30db49bb50518892287a37dc43d130d0cee38783590df61874126833b04914126a3c93369f5b3eb441a503d8c0a4a8a818cc71252e123a6dcc1eb1b71409e1ba94f6a03f0ccc3a05015930a111454a4ff78a6227b27eac43d14b13f360558a0a9f7f18648734fada0de4b3450b4f999f3236aa7d4c7fd20de28348418a589f3325f40558a3a929b14a44a64f6d86f21524041412f9c1604ba650c00b1941344e1b88d12927b198449e428f806e0a3a797cfd521fd31762648c5c91970de44654ef98696419a3edc4990fb538ce0da93f08e930d7c7194597802a1d220f6c59703d93a3e0788e8e853742fc110837b0f120d5c14d44318a7610c215ec34b057933761b48cdc90db14cc4364ce9994633a2137c38304dd32fe0da8cbe8b030d6c2c04eed8192380274cd39914d1389e1af861d0e01357e21e8a169a5b0d3454f4cd1889210de21e8aa684b3096c21b8258996b2a1c61fc43d151130365488c0988862a225bacb75181a10f46094b758886112460449f18a2e295a4f3c4431741273e531914b1475) (q (ReplayFast.packedGroup 6 0x904028876921c60dec474867901ba042402f812513960484309818b09ba151a3b4c76911e720843c48b0711732c745668afd15d614eca7c47898c420c2c2f0888e8e4f14a4781428580120d7c19d8e5d0f120a1439345758c4215d2393c00906be0cec72e87270ed33114a6a882b1786301c3b48be890573114a0b892a8e4f00241af8e5d0e4e20865958bc3180e2fa429f8769a9f22daa393ca5f0c421924004835f1cba15d62ba8621210e212c410830b12a6448c6e446a9812e04522bacb0724062b3219dc0092b52474a162c70f05270e8480f833a850b08841bd8bbb11d2003c6508285219615ea054d3a91e8a248a032c56f09ee13d40d781ad0662036c4918575024d002652580650d521bfc54780a9001201941ae86a9232e1a3c34a867d06960dac32c8727058a05847a293a901ae036c49191b70122062c96f84c7052620ac1c5472781be0e0c64f81c702264eec048856e858b00241ae80a90cb20dac3548065232e19f430d946f155a2a0496f8ab32b224bea054c6a900ca1bfc0548a8e84c70ddc10e863b01a61c9c162826281530194354800906ba0dac1a591970d1e1a5433e861b143a22e45598aa52316297c05481c70ed22a0433286ad0bbe4c2c48048b980120d7435480650c3651bc556836b232e19f445c48c59e8a4ea44918091017302e408a43ff8a6e132c22d92fb10c6211c1ff87dd118a554a45cc6ab09964bec424872d280e1b72354c00900ca1aa444ec70f26a9196613c93ab02be243c18680d7236e02ba10cc84b0f0e21243ca836f1c2102bea36818880a742248384023869e087449c4009949629c40328009296e1c3c1ac92b71cba0862004ca8f015e0024a5c802300ca014c30d8313113a06a432c8c9f18ee05145a58b5f295a2da232cc6bf282e3d440e78b4b02a22cea029c65900a609dc0a88a5f1026327c6858c2a815f2a3c00480ae858f14a4163489d83ce547a40fd597018a07149fc47ad81b24eea3bec32919ed10a613f8137260d002600488752756425c52f8aa5019214b41d4400980462a3c0328a1d2446297c0048c83153606a4559402380ca008ca5b870f06b24adc72e821914e108ee7c893851ff108665408a1d14be22e451a402394e22a3c10c8023047652e452f80df062628d410d8c768477008ca5c8151249d08665478023015f52e4540823b1439008e538881f004621d452f4023903e0194354861b151e0c141b5834f143a2ab452f8687004602bc0e791930f4e1ea4837877f0f1e42144aa8635014e199421483ef0229008e29f8305069e055485a80230f5a18d40f4877d146a19940e785df0431207e032881f212e4ec444e861b27ce029c8fa8a8e913b2a3c0298c831855207e9118a1c8d532a3c0298a9a8cb32fcc0298bfa82a30d3c0a885a8858f186c0b44293973a345c5ff41698afa1aa20a3c381121e05a40d540659572292c03282c705260d6472e92d126da051c31b8be317fe073c3568659103e4a3c4a48f40903f2f8c2f090d71fbe4a7c3028d21184119660e7936121ae3d04166c5cb18f1051e03282c705260d6472e936d028e0b349478089012e486479e8fe91af618141028bdb1f16568c69042cd8bc23f8486490cb03c2431486b8fe50d5a2f2a0a3c5e10bf6051c32c8bcb17c64d4c40f421ba38a3a6c0854147a6c248640a790d680cb0b1c1498359231e0bd472e837b26da2d2c356814710921e54032414790b224045b48c45159901965a583710d5a2d7c4798b4305960b340f4814500c2327c56688f7028e086c134826b2192432c86281e100ca3d02149c2c7052649449084293858e255c1878a03058e255c18782f506b222745cb8b3b173a0d3c0e785e10d5a24ac5758293072a42a2495cc450c9218848c44293973a1ab41498b96913b0b1c4ab830f043a24ac44e920b179522761638957061e087449583590c92188490c929f26c2348444e492b91ee19244954957858e0d6472e839906fa280c4ab8b97167627f45984957843a18e447b895716e623da391c5e1060e1c8a47bcacd16862d2c0cb853f11ed2dce1838b31839e17843914a0396e62cc49058b82852709dc0cb853f19662404a7d87a30cfa1a1c4238bbf04362ef43c78a0309ae14a46f5829296bf2d0c13b8b4a96af025c271819293fb2e5c17d8b9c925718845988b3b169624ac5af4953975e480c5fd430b96ae10fc5af421f9fda194c7f841d1861609e4ab185e9051a172c336416982d215f40884065843e03c40e8823100ca37340848d7e925708743568ff11256254c35f4957a4062f2a4a9c0c912ad227666f8a811a8e211c813887d97b610fc5f147b18d7e505c76f478589c6331a391cfb5251e3cc2310c639299d0b1e1638a8e89e70bf48f342c795720b1c52543878452434a163d3eb058e188431887210a5a21d41b587b1070d10b61ae9090870f52048f2431b83ce4d8421642c7870e4fac96f93470f4e41bc18d906f058e52045ff438789e64fac3108381070e0c3444e4387a12e14b49d580c927621e141c3872310fa32b45df47239096213c3c387310e46368c5cb487d860a21f23c2d3470f4e1e14a928da3177d1886279862127d6478c3d3836b070a464c057475389c60f049d644f38c424fac3a984f307064e9c06f93ab06d61c84296943d0f4e41bc8338707186a1ad45ff48b58d4a) (ReplayFast.packedGroup 6 0x4fc21e8b9717de025c2718b5903162d3417a81450fc52e5e76f854f0a9225b438c84e320a91d9e3558bf08e7310f454385331dea4b3442687a5182e15440cf8b97259a212c3c388490fca18ec0788a77151a2a2c52081bd0d5a116c83880970ece345c39c808718b1349630d91970cfa0ffa685c2431a15345e21884a49a174c3c63b4c35a59a30d267bca8719c311045444cdf992e2a2265cc8ab151532ce3408a30994b2bb4a914c779dfe260a61cd2af14f530d62bf8aa6910750bc2cb4243848629444418243185729ac2218a72922f0bfc48b48838486220c5358c2b14d621f451e863b043a1c2c7768a648eab13343aa4c2b887a29a2121c243185630b67ea8a5698571a9c5298a59070a15246158a6306ba25b452d84cf17fe110c33e919714c130ae99b884720f20d3444388e321fe296c610c67d0bf61e124acc3850a922564442896d14b525c635f89711dbd301e93c8139024648ba121c2431105301666890aa98072abc2218aa0979741ec54f4243870a1524121871d0d4e1ddc32cc6bf0c92196459dc6490d7e557444c905e8cb31aac82f863b0c722a9a121c6a70cb21ddc59d8b6f06b62f2c30e93990486049405880651c4e19f45f488c517ff0bfc8244be9899a133c5554bcb8d7e0e142a48719118a1ab47fc4b6f948610f45224b3b8e16231653c843d14f51dde26e8b6e8cb314cc5cb8367033e2cec1ae861b232e1964a37867d118a2f2ca1784cd0d560c84424884b05fe1f943968787147e29f453d938f0db2087428a884302321ddc12c4b3b972e0d9c1c285490e3234cc4628bcb285e1aac407884b109e1e1c3988be9043a16a497c82f516752fa65cb8a2297972924551821d0e1618ec7768a7e97872aa443c8a4e977f1aac602466b8c3e56ec96c866b044a47c25dec44315512dde2be8b76976f23a43d74b9da1ba15925cbc0bb06b6187c1214b838aca331454c4b3b84f22cec9d54b6f815204ec05481610122062a441c88312fa220c2228a5892b324e45314883910625fc441892b888a29aa48bc6af10ed220e48b892b12b2220c1c280150aba13344c3843d130a550c85983090cfa0c825b5cb6b2b4d25664c3895912f526fe1b389bf0a662d7a4dfc385099a133c2ae867b13f621e44df4883870a00542ae852f0cc62da44414b6b8ffa41bc6444b69870a280a5afc66322920d2c4bd4a03899a157248bc1bb1406165c49584d5122e13342228321061228ba313c52b0c4e10b2501ca0309a92ceea008562940724ac6818a0303760d9c595853322920d2c598c44514892cae2228f16959b00ec8dd4a038a2a27f62228aa092db0d7434b948b0f65255ead394c10ff924ae495899112ae25b44bd801512660e141a6880f2a8525b64c38959843a14c431d870b1c0254244c049579322198c25549538e3251ca49cc519095524ae1c285490e3206ec77048f78d6a2164479c7e70b3123a63d28c5c91bb11145b748b99a6642848a4487d8176187c65c890890570dcc97b478984ee0d3c3d487890f1e53623cbcce10f2e53a2410c52711b91f362f584290af91e263d387a90f3241e4a304769812206044ac4679a38a0c6a310c159299515d61bf9292861714743e64207840e35847ba820d1e550ba61fb957d25150906007800b02e5081e1208207042635b2120cfa7040a362a105c241041608441018fa284173dc41058f288483405c7a582071f29003600693c88127024c8e041bf86be02ec31390b725b2088c046c115022202340774125816e3492087c74305d10026004835f024a18740df80bb2166242496c90b7066608941208067054e179474b8d870c6a17542e991250486025c08783fb1aee032426e8b4b159a4d945b44241824a00240df89090c3a3d340268f77216506fe004812506be36245478009037e438c50e8009024a09040df88af273249541858f45214a0cee04584dd1ad50c2e0048125048206fc871950d273214fc1b58a9b155a2acc9c68aa48563025c0c441f786660c340b38f450d6232940fb88f0850b0644154818a8487092c12681db0666088c2b781af035613fc06d91b71d7d09060048125037e22bc0e680032972438c1208529151e04940048e270cfa0a145838b1d15fa14ec1214285950229c429f81250012389c33e824386921ab4a6c878d2679090600481bf21c6049400194b9115e07345478a1d14e20d2429f8a81155a1ab413b86872a164cf2001c00301ba42943068e2082c7058c12041bf951e06fc54d424182b2017a092c33b024a002431380bb049642cc75e83a302290496004833b06be397409294c925de0e7c1d0833306225374479412580120d7c19d8e5d024a4db4188906b06620ccc1b1837d11de1924121906924aa09041428c39178630b45b5863b060240842099002850b1ab431087050616212439686ad0602178414292e120061b7c2368bbc84870d7c2fd86230de6104415882430c9209042ba8c39178630b45b5863b0602375c20a90028aeb15d43c48aea84830904603428590961e1c424879512d909065fd8b07173a2d2c31c85e1111e104c7e186451f8d0496004835f0676397414280b7024a0904110837b049207942a3c56721924632120c00906be3974120882b15710906410824111720c2c52f853f29f221f2120cbfb087e2ffa092c00901620d7c72e86e30bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49405483af024a02a43b981bf08fe0af4a9a84aa88ff288415ec2bd075f357c7c942bd8cf60af4a96843d17a90af633d8b150a6615443fe880720de1cc49668893159106fe0548a12824b049423f86890ee602a415e81bf03720dcc29a8ab7069a202c8a78aa283ef034c55141bf8a9215744b681bf03722f840fb81e315c50af60928a8c84c7065c9668847109621343c3875f04c504963b9847f015204940dc8a892a6e2f248c583ae824b049423f86890ee615244cc87190cd60af445c8c15827e135ca0648b9982a22e25c6c0d3019a2802335c35b0cd6165a15ec2bd182e3a9c5c6914f1e2d2e3669983730a6a41d43d389bd071a133c5c642bd832e14645548a85057a293a60bcd33101922e61b98535117126662a4896d17c2266460ac1e31e2d2f8628a81e315412666a978937019226640fb80bb122126fe0698a44933300544df41f78a6a24dc2a880d3100e1cc44de8a44824b11fc344877317c23a9c2a487191e8a266460a835b0c3e4b6405d812511e256ec7df81f723c2324a60ac53503c62e124cccc151836133c4cc4be186e615244b68c150a2a133c5f04c1583c6303a5f7cef706e62f869e680d315112e1660a8c0f13da2e124ccc3732a5e266223fc6890ee602a423f4bc981761aa223fca1b08fe284c5108b191792117409f84d7245e19f47d6930c979328647d68324963314645104b0d899e2b6a23fc35d0c36465ca37867d161a2c64a9b8a190a2a133c5ff8a1714224b3418688470fba025c26e847e96332c3430d946f164a0d748cb861b28de2f242998b1925b2242411182ad03b60a9c04b84dd1f2d2c665f084cf15b621e458c4be186ce2e7a5e4c367002a14ccac98b9fa1164522592c51514312c361ae91970cfa186ca378b0d0a66363c28a8375164a1c244a78847109254dc3ee872d012e137423f82f5061a4cd4580447f9e8a064c0c88129027605946b7847f0afa101c1da90e4964b18ec5854437886e2a72574c0910021268e28c851516491a260548689181a06e450f8c0d0372268a344c689156a1a2465e4ae3899e30c2344c77315c62ba4606868912722af2344cb9f08860dcc2638aa91e2e1464a0a845d027e1a246024b9f8886090e1218aa895d32b8c3b98c0d15d22e7c5dbc4cf0cf62aba5d1c515155d2e7e5538b9f01a62a7428b8936973f2a9c8a780d320ea24dc3d38515137a2abc4698a4c95d31dcc2218b570cf6110c5748aa096af19ec78b4ae98a2a3f2a572c67b1c912b8e05489b7943e268e2218a16933f146428a8c3291bb33b44cf89a28ee7068c528433b84f202ba0d1c0a906761dcc0d1831106aa25645068e5d14a64c6c424872d144a0c041578a5b0eaf04fc5ab42af899e1a0499a41a38ee60c441aa833b0a3202a4506853511ba26dc09f8ae31cba41ac1988363055e0acc4b881db0cfa3d1426b921f031a3af40a285fb0eae068a571c311027e0d54928906b12e20cc426b946d213126de1aa85191cba3dca46ec0a90676283428c88dd0b2e248649095a691bb02a419d87731476283446e8a0d0a321ba44be844b14ae26dcad38ea7126526de1aa85190ffa1ffc83a90792b4219f4ad98a532886296246ecae311ba26da571c53506a6216c52d49f1899a24ca4f3c4dd16b11dce054877313cd01ee93c813f0fa6025c797807b222d279e19d85190956295219dc33b14c6227459e4959941a06dc4be486998a223ba19dc0a906761dce50681b914a90cee19d8a6313ce2eda19dc0a906761dcc531854910d227c44b68b3e90d321a41b4895714b921a62a48ba526661ff4ad38c5d0a2e2e8c4b68b9e8ee72b8c5778ae906d6255c2a485170a2a2b944b68ae686771dcc0548a0d14c619ec29a8a55167e15443fe8959276a2f2430e867b06ba3d14529830d10d24b64126906900be495419d4bc986d219ec59f85350aa2201c3988a3b0696464c5124959967e00544ac4b3f8a2a296a4acc535167e15423b9c9590ee62ede2668a5c8ee702a44ac8a0d14c6295429a877313e215443fe906f191229723b9c7730a92189a3b9ca5d179229741a18773176e296a5e4c7730f4e41d46678a52972f052c3de495981522834531867b172e25624f3c67b172d256653089590cf655b405485351f5215424acc5490c4e29844f38535167e25625cbc4cf14b52026404855096eb0d2c4064b3f900e1cc43b9c9251475090e28c8772815302a41218a51261e295259eca61088629624a2c573292502a60548c2b128a02a41218b9710fa299c62283571cba225c35f853306ea2f843558707167e18ec21e8b3d1c262f1a59fcb3f16ea2f225f0cbe1087a2f625cbc0a9172e2fbca5b8375188a29bc53a8a69233228f25f7cb97296e02a45f74bf18116036c0894bef94d628f453a92cd0a320d4c42390790de21bbc96385fb0cfa1e145364b978152090c5334b7583d63e3a4a2c945002a02a41218a6706fa0d5ca648d050732397467f8897144e1aac7c781eb14c925164a280a912fd25160548a3d192e29aa417d43724d51f8e1dc8e9b1aed1e2e5498a8914823fdc54547779e4a2512054c2431a164c3c0544739994a292212cc21d06da07ac18094e904b21e2c41740a98a921ce438e86a70c9202a435f829f8ece417c05cc63b053d02a639c80a9012202e45ba47398d4e1ddc3b386bf15124b3442487950e72) (ReplayFast.packedGroup 6 0x3c640d94165851e264c18487f707210496092844504850496147812482633f346ae8ad6816702cc188813102ca19ec3ad86951d1202cc188813102ca1d6c34a844515c91a5605983110262059433d875b1dea1a541868535276629da3adc6950262059433d80b3061a0bd43a58f4701660bd4186813102ca1a543a5844516ad1d2e1b4853516be14d41b4867b088a3da42a88919100e0d2c3988a230f6e28fa34ac13102ca19ec059831105ea0a3cac9848682cb059426380b306220bd432585350d2a04fc0c5814518ee34cc66e46958c96059429a8b2b0d11192e14783a5824a25da0b2c13101660c442a483a50c9602cc18882f502c9192e09880b30622192c2a483a48c9702cc188828f05ea121e2998496826302cc188828f0aba1334188855d061a0bd415e81310c96121c53b464b8a5e16cc4c09485054116ce667875b0fca1fd2098c13f08d20c442ae830d050e3b547268d4f02fe00ac73e811900aa04c43a58751128e053215ec52f092e0af477a85510ffa41d46678a76857b0af41c887af11d229f224bcb250aa2201c39883911425121e1b7814b172e13a478f42bdaa7e333a0b2c1650a6a06cc5c28445057906ce29a8c3682cb39c4222899e81670a3c2a481b30322064c09a813b0166125c49386e306ba1c7c2d98165090e07fc2b385cf23fa471a24bc0b30366064c09d81911e1a35547778695183e085424b40b38366064c1478c810dc60d7438f80b32906192a059c8230322051484c88890165325689881ff0b9e0fea059c0b31dcd32060d990990a92249c4448f0c983f0dfc0b38c811405249e16187189113133c5184823924e198a3bbc70f25111c7e13c8d81197a46da2d9c173192a01d43bb41b38b6606cc1ae8c1f06f60e7426e8494836715240d9871f06aa0deca16471f83661c7a2d9c1b306fe09e46c08ca50dc60d7465e91b711121a3c83582791b0232f48db9453004e50ac3a2837f04a615240ca805d0b6607d438e8d551dde208c7664ca586fe06cc2a4871f06aa50b238fc5490e3e3b82059c0b3158d06ce16181b3183f137460f4497892e3c4a0d9c54905864a8414782791b0232941ae8cbd236e22243a2942b0d1e071c1bf819500ba07d40d94cbd833a4252652c54927f532568e3909d00ea05cc0ff800f1ec10af615e89ee9837137491b83f6851f0a3c60d8c93993e05740ab887501be0e0c04889a098370a3c06f81128e9f28a417f8a2a851f0e0c60d827902be162c1868d81235a07d49d39097275613fc07091b70312049c48d803f23ee0ad20f6c1ed0e9e0a3a618c4dd012a063a60dcc1b07064e9c60fd0cf0ab9306e1c1906a937326e42cb4c178dfe25b2603d3ef14f92f863d787a52b4d101e72d83fd0bd2167c2ce8cc681670ddc78f40a5844e036420380b301492f560498113022a03742be4bcb956e333c5424bbda26250742ec84c08aef159c2b4857697134184321449593723412243c7772139117e293845f0272301c24a8c71090e0ad258ad119246d2bb61fd83fd226231c47c24ae3835606bc8dd93e695c34f9c0238b1293cf0e0ca2281aa936709b413485c90681125e03a8496923b558c8ff464ba2d624744d945f197be03cc2f8864a9373126486749a1a1fa354a4cac445155122ce4b687188d2b22cc7928d628ba712242e9826c8c234e3c53e406786ba186c8cb86950d1e071c308826d0cca173c03345d384d2432c86485d306811ef63de88e196aa263a3dec443089e261a2a5cccf029641d43fe95a709d2152c3de480b8ffa41bc57042af8a2a1d52131c5e1286907de5de8abc80f71dcc054807b06aa0abc0fb8263113a41ac499833325b20e368618a9884c722749288a1b14922adc53f835304c62a8a167cce5131507de157807b0ee602a450d9251156a2bb40fb88e0855f01ec3b9838d062233444ca8535113a494421e8c39155229ec42486ad0f2a1cb4517830103d60abc167880b154126560548d5e84334cdc35682189017135c09f8cd6876328fc1d88a468cd7282c5108a19214e28421c6c07b0ee60e34405866b1329266683f8a4c932b06dc00a897b043a460c4c3493b83d6288a405c07b0cd6202a45cca97076229e2088c1130222022c2be480b8ee60e3403d8535138e4f543af884d259a240461c86a51b191a264c8898913da25ea1c6c07b0ee602a4335838c80a70dd4029862a871b28544db86ff14420054753838d142d19ae18884dd13ce025c35481130027004c0c8438da59a211c2229079132a506c4d04125888a285a03dc07b218601ec0928a98837f078c54a407b837e11fc0dc8773024a19ac40588b90b2e06e428b843d06e601ec0b3830d0d120e3409f87d2871b133c2558c3280f7145c49d84c71e2e06e429a8a7b15520bfc1a6838d19ba41d40a281a5019201ea49dc1b90a6a15444038731037229ec49d8aa8917306e428b843d117212ac5c548b9992a2f2a405c517087a2d5c344c1b90a6a154440387311ef919ae0df847f03721dcc09286890cd6202c2cb8373037234b44cc9075117126663d3838e9173135c0dc83730a6a069483180c9028a01ea405cd2d03721dcc1b98535101641d48a78a9490171e9c4de838d171119ae33587728d1319ec335d55f037219ac0f18c1e8cd706e41b993cd01a62a5223fc12519690ebe21e8a86857b26e44f689ea837f)) (q (ReplayFast.packedGroup 6 0x49444c041d186220a1c161807a824b0d740108535036e0a1c188897b231e22740d1807b149a50bc35588490fca112452180970aee340c523934f26d205140d08a3f03ee15b44b991fd03a2288ca1c8d4080430a1c01080a9051e098c58c8124851f0abc28b828f04c60a1c01080a91a062852157c287004201ec2668287004202a4131828f068601ec297880b0aa1098e143802100f61334158851904c60abc143802103463bdc1c789bd0f4e41d48a78aa885630a1c010807b0a5e1544403873103460dcc9e680d304c60abc52289bd17dd098e143802100f6133414382af004201ec24c82b10a32494413142b1850e0c441aa828f0042068c1b9813f1e3e051462680ae855f0a1c14782af28de17ec1a1869706ba00840d18373032e04fc03d8499057a0ac410e89bd0696146c3d38799039a504a158c54b147d0abe147854918ce0c44434428f850e0084054807b0a5e0abc15889a309322c8c1478550873b286450589ed14410ac61578287004201ec85084cd05620a1c01081a3055e01ec29785510ffe201c83c8731073a26f43c5439d949e291c1928a4085630a1c010807b099a0ac414382af214200840d1837300f614bc2a88f1f0ffe05140a587dd03ee04a49288a851cb229f2158c287055e4284010807b056212644f842b1850e00840d182af00f614bca978688855f0a1c010807b01520ac40d182af14310ac6143802103460ac41ce85151dea291c4de87a720ea453c550439d850e008403d849917d20ac40d183730a5e4f342a880d3100e1cc41ce89bd15110e76143802100f612645f481a306e626fc9e642b7819a3cb2158c2870042068c1b9807b09320c445f4889d056209e41bc82b70a2614545d19423146219f435592930bc2209c36c42b7850e01ec0d1837305620de413c849917d20c442978808856312645f4895709d214545cb8a7c8543052c4c0428f8ffa41bca1781a283ef0c441584125850e008403d8755034502ce1b98956804302cc010828f024a282c1a581f7163212ac51041f7868642b4508412581660a3c9b68a1281670084059812512720c341a194051471049605981f7024a24e41a590ad1509098e542854b156d049605981f706960494010936d0a6a04fc2a4835d0d2e1ecca37867b12da197415084c704c6145c658854b14f10a861b4926f09260bd46388903228a0adc3d3833120ea317a131c34b0d4507de0598125004207dc1c784ab149d07de3d9946f068619741d68a3e81670084059936d03ee09e41a1830d1b02305477b8a4115262a341a995a70ffe41e48a586ef0de22a1c33e85fb0a4e117c0b441f780424db409f82bd269232d2092c021016604fc0fb812506d2098c1a1830d054250f43d3907520c605143e942a1871e29245118be11125098e092836903ee098c1ce943d0f4e1ea483a907917960a8428c9577199e2ad21cec12503ee0e72131c02126da098a1ceca3f0b662922092c1f700424db41ce83431dee0494ad38a8c824b04941cec1f726da0af653b854b151907de010813f09ae19ec15e8369073a07dc28c9577193a4d2454e439d949e293422e844908862dfc3d4907911c619f49178a94857b4db460642a1950a0cf45414263a5061eca121cb0910b22ca2092c2bd0ff90086010839d051e0494131824315aa0dac5928b0d276a255c56982a115b9098e1478021073a2b7c299828f00420e7456d8b25024a0d743718b0d110a4ed43fe880115a641bc396830d0e3e333433e826315ba32249b68ad484c7393c1318abe873b00841ce8021148e14541bb85c112ae0ec43528e4f14910a861ae830d0dc61c7c666868f04f250ac3a28d8106fe059c684819500b900861478021164a4db45099593051e0a82033c61b00ce029406e8b770021090e1ae83110eed00860108369048650f43d3906f19124cdc4808aab116a29f2010c02126da2a2a010c51526da07641bb85c1276a3c7c3528a77028a008215ec279061a15d2121c515099e2dd2092c1252142090c9b684ab1481090e5278125851e090c09242a18a660dac5cf424384864284150936d06a614d415e885b15150af61a9880c85434db45ba8a92848742847c0936d095607620d9c445154d04965108969143102ce05981250dc60d740d982430cf612543d9424384863d1c12180b3024a198c371835d03665562121c12506ba090c15083110eee2fa45ab8447176d0a8612184cf0542111460742a181660494371835d0366090c15e84cf14fa280c29a82ff0542033c5ab439d899e291a15ec243051e564a121c2bd0a6a090c188812506ba1ddc3a787fd20de02cc37181b3266e192a121c2bd048602cc09286e306ba06cc24b874b1dfd0af605981250dc60d740d9828f057a0c443bb8cec857b2b1c243424381660494371835d03660a3c1218535057a0c443bb874f0eee0dec34a839c8e9f15442278ba28d2b1ff483a8ccf0c972a0c2238a7a857b157415e84978e9e0c241808a76873b34141ce41b384f20c340d94243851e4db42ae852f092e28241848a12824b0494121812526da3bfa1c7c519149d090e9b6898283671c7ca3641658d022a2a092c12502ca192c5b481b31d4e0da4699838f0f5241e44c8897b229626120d9c5350d1105960928d330c960da41c787a720ea38cc26689331e2e04fc225934915290496092866302ca) (q (ReplayFast.packedGroup 6 0x4ec4487815f070213fc28080c90042186c9f395530afa079c13f812717d2359c10b8a2b030a29040e78f36842f4ec45f4853301520dac1a483811ace0bd40c2838b1e6e1e9c11e873280433034010884b109e1e1c398836b06920e2c1818a25146e368c511405380ce085c5208a8914ee295431d80531455085e033836b042d096e99b8a52842f02a41a4825b14a628a453d8303042d096e054834905ee1d341c5423d821a18ec52281a3839e28ba086ca3b039e2892071cc0d01520dac010884f0e620d2485e4021986a267452c400f8042153400740679926327c06f815d02ae019a057cc05086d019e2be810c801f0a1c00780a90736038a007c02100ce02bc0718287001e01ec12d823d04f20c343ab8a19050e003c0d1807b285e21243f288470fba1aac071809706ea008403380af04b614bc22d8599094a05141e68189025221bc23c847b14420ed433e835d123a0fda12dc4992a9508f6143800f00f602bc0338021047a14bcacd88490fca284435a84990a921afc82a8d0f142e10f468b8f9308b622cc50c423d850e003c03d852f0042019c057959b047a21243f288470fba284435a80e3012e12640d185490c5a03c427186bf1432116c2528d5f0cd63e4c1ae861b232e3fb433e8a1708ee11ec31d8431006e014c2458c58847b008403380af050e003c03d959b10961e1c42487e5108e41e450886b503460dd42a4862d043a038c50f86391b460cf4224825b019228847c989111a0614ac0538a19085a16642fd82bf047a284a007c0e3055e0294007827b04f20c346c091b7031a05640e8427b801e0abc01080e3015e074400b8f452a96496404b86a9192a2bb48bf8f84801f0abc010806701c61524057862d001e0bd4186817f04f60744a9e850708ca17c438c85770c36071caa983eb0cc909ee92c84c7143e178413d84dd143509ee13d834b2a4909ee58086ab2a022162007c0e3055e0294007827906fe360409ad1b703a23d143108159122a3a44abc400f855e019c0718549015e0744007827b026a3d1450d86bf158e514c1ae87190d5640a2157c02100ce038c05785490c5a0abc17a830d24b20d0c1d6c0970226045406e80d9192a0314022854f1f090d0e7c984dd14360d0c1a591e714210d0e21e8b0a855f038c1d8834304f2360404b8193055e044a1a1c34301c60ec47a2809705120eb469743b1804202bc7c9806701c615241d8827924b2112450f809709c6045408980d92a9e03141ae911f008a1c648ed8d6304ce199a1d8c4dd0687038c04b8113022a037406c834324650eb606c811286870904acb911501890ac61a085f8855f03648db4289827602540c940e380420a1c057953701520e0c9d380e3212e09e49d5858b061a36040af84ff01c2158c8db81f504ca099c15740e3815e0084a9b828701520e0c9d3855d0d561afc2a480e30e323fe2071c287015e0084a9b80a906ba0a24186815f01c50a26057828906860084aa182872a6e02a41c193a70aba1aac158434380420a1ca9b80a907064e9c50142b186ba008405782872a6e02a41c1854903560dc442c884f0e620d0c30d838f12da0514158438f835e2b845714343825e13544bd82bd8696464a158c85910921f941588599232e27f433e8bff13d506ae53b81bb1301038e1c181ab01c2038c8db82bc856304bc26a82b0857b0624a36827b0bdd0ac64f988f319110a260578021050e0a240549536851302bc010953707064e9c144909704f24eac2c5830d1b02057c27f80e1226a158c8db81f504ca0abe093826f831247dc137803f05690a2601080af2a6e0e0c9d380af0d7e15742a4871d0d563fe2057c355050e0c44157936d05121ba4188835500ce41ac72e8331015e19aa157d18f01510a269878288851f238422786ab22d61784221828f13c10a260338289113a2882144c28924a2019c50f828726da068c0338a110c72014c504428fa66e0c04a804289a61e019c50542718d0235d2131ccc5255d07460528bd480cf074401081b906ee15240cf862d00ce2a4c1a9828704c601ec8cc8d751f2619f434091a71515098e2a4819f004218b40dc806715260d4c131884720f243cc96382891f262a2c33e91a684c74c6c998890114ee22d454641d186aa019c0cf82870a920c440e881a300f641ac72e833104c602bc1388a7c815f0a1c03d8499027e02bc120945284e323645504263850e01ec22d84c90a6a065c86e86ab024a212453d87e51a2d07de53e8219146107461888927074104960a588f680cf049401081b9033e1524033896d03ed019e092802103720ddc0cf835d0a6a065c0ec8a8b03a2019c4319331108e21243ee87e526d24e3c53b814504f20c340578d25025209c47c940678372067ca9b828708fe2a347a28067033e06e40fbcc3f1f25074601081b9024a2a440dc8c08824b1524188889d10d22274601828704c64db40d1889d03a212641888021024a0d7429a81f70aee50bc424884b0fca1e1c147938f26d20514541827912e615b491891fe851f08741b985350c7238040d0825b0b3207a435286b50cda18420fbc4cd050e4db40d183730a6a065c1478a9d10c64cc442388490fba1f949c7814504e204a40fb428f843a14d4a178639109238043f281a1271d098e0e88311004206dc2a4933110921f94131898911de319c6284263a6d2) (ReplayFast.packedGroup 6 0x211c83c86f118421bba0bcc527212e4eac487815f0a02035c3e684290cf200440e2809129c9008e010802302f22adc0d4c54502c2135c22e84bd239232dca2541798042003c0ab802314c602a4297815d950a53e451c4023804205e40ae94b70352008c5468a7f03c31c2c5244023804205740d486bf296e003c0ab80a903c21d9c53b8a891482133401184e31a1d0786010800f02ae072e64180a882bb003c01081570a9219240e581e106ea057462288990c56212c3c3873882bb1c740ae827a83c3072c007802102ae1924054854909321afc13d83590d26225c0f0829f15061aac51f8a290c72073c7bd429f8a5e0a7ca7c8a36853f1ad431c8d291f56257c49d427b8d7e1c7414f41cb801e00840ab8549070a1c740e58b3b02bb1b8c293819902b9072e2a483850e3a126432c4179801e00840ab8179296e2954007802102ae06a45298a5d099a2ffc5f8867d058e465c19493da82f3003c0108157015215243248179039609ec622835911322dc43498b3903c2486213dc6e30a4e06645d2871d02b9072e010800f02ae05e432480a90a92126435f81cb06b21a4c0f0810d94b22984355810d0c6e3dea0e5c4990d7e192438e8ba117521aac9c941798dc602a429381990a920e1438e8c8314ba05762a293a702c2135c22e84bd2392353419385d70395055e2938721193e324c052827b0a0205740ab856f02f215f41e4831b009d0bde1a482f684f71c8464f80a509fe05740ab8820847b4b340ecc861108d038e0dd8c568107102431d863713a5014e34383b08043014c01080e280a708f40ec80a90a2a0084029853304f6020c6228be9071a15443ff907925ae341c2168a4e871b014c0ec85330a2a2fa42a887fd20de0a3e5ce90dd14b909ee28a8987130625f431d8c4517d2253a11ec1d906d611920f3c97b130e21e44be41d98042204c458881300a6008400790cf03b206ac63b8515102614cc1c18be90aa21ffc83c92d702be116c400872d0ffa1f8483781e70d4a1c0ca958433145e2aa4a418aa70d0e0c1c97041e7861e160a0ecc02100a6003c62b81aa80cf315c05440218042076452d8a4700a62a8421e8879152e019c54541d98042014c409887514fa1f6c5554021873602a40108c4503b20e3421b81e683b30084622839b0152014c0338a5d09921cac13d8a62804300841cd805303b24ec411e8c5d100e2dbc3988c2d137a0abc54441d9851e00861cd851500a6008411e847914aa2a2431d81d9129d11e69d38363073611960548053069214cc28a842b860a12ba11eca8d14ba292443c8aa280430e6c054851500a61264264845b18ba1ff43ff906f0fba41e496b90dd212e4eac487815f01920084215861b15262f0c11e442b8a0213d427f8b1308560ed42be847904fe45ba041ca4119be2952029c08300a6117e80a843d09aa261a216c99114c6325c554412b899a04aa041c08300a62a5c21e8aa085ef0bdc8f34083885a0e6c041843782be0c3c487837d1cba52bc19487428107003c0298083085a0e6c622838d03cf311426480af185a52dc0f3442d80a60e6c21693b1071a003c0418b6f185a0abc6418a88885b014c147c39b001e020c4628b6f0e9a0a3a1e7d0dd109e1cc41478b6e868710f4521428f869e0d0c21e8a8914b20a3c53d4343869e295c5438a79051f0bdc41b408394d210f453540538a9a014c04180e393fa2622041c053001e038c6228be901061bfc147909727560c3c0af84f50a020d0ca1d94e72376050c0c6818907da109a1a1d09709fe057c18793ab188a24cc22d8be901c2463c19481ab029a23440948189024e17ba147c6ff001e06ac12d844514f61fe4554425b9bfa26420d5c92b12fd020e0718c4500a631a407181ab06fa152404141ab80a60a3a071c05304b6157407184cf274e0c9c9d8800f085a06ac1a187f9079d0d0e8cb867d1a89038e029825b0aba204c071425b801e014c21684c908b61ef412d90972756057c27a850106860f3c96b868b11a220ec09487df08ee0ed42138099017e00ec87681888687014c1a1442d92fe06ec53343cf952606ec4c8434384b60e040af861b071d096e0d588590d6a211c42490790fca1cb42cc8145068602a496b83cf14c6096c54943cf8c360e3c19391970cfa0ec617d94e88687003c1c1838f0bf6186c01886f1029b26544c8412b85f63402041c30f0105014e029838501e2067c0de87630ea204ac033c067015231140a68be90686079c53e87f915610d0e033837d061e39741948d6683cf2e74423907925ae2adc542868705f60c820a6cc4500ce1bfc4cc8d071806079c0548b9d10961e1c0a6825994f653e4517414d86ea18ec2218739146e2a0c34382588257019c0548a3b069e296c6228a5d08b6132452c81e70152067c13d8a6325ae234441a812b0ff243ac35587e1029a0f3c252427b8dfe2cf210bc4c911ad014e02980670152085c5458a931512233452a421780a6019c0548217276208f413d8aa1148e0abe31d821d1dd909ee9d8827b043a320c776863b154509ee52788cd148908f65318a5b1b4e297210bc05300ce02a410b823d259a2a84554950314f508f6427825b0e62291c11e8a7c84b7211c42790790e624b5c5278a85047b0bdc2d442178152298c52d92d7106a41bc12d41e78a5e22fa029c0670152003c02990972756)))) (q (q (ReplayFast.packedGroup 6 0x10146a28a7e880b1a1c28a853508b64cc4355884710921f743f2872d012e11dc25286d9076a0f348c044039a8a2c121ffc30706410ec60078c2a822303243528621022104be13b834f25ae1a2c41a883b0f321e4410e812f14490ebe5368a6f024a29921d4c307039e2552118c4f1032e452c41e87d110761e4441a860906a60dbc17d8277263e4d6c3cc846b0462106a174c2e90cc90c7634382fb0f2d04be1a781cf025d0be614a831d05790b4e44d914a855f14cc7a7429f86ca55ca147c5ed0c7a100c40e422ba6661e9a0e5c94118b904be17c94d881c70c9ca5f404fa4360bca01ac0e318ee038c54480e3075e00d401080e31426072c064804f001e299c520834f27a241d43fe875920f20ddc29a812f1dee2a4c9e692d7098e32e2097c3b1110a2a2a027c0e3039600845098035152203248398a88806b038c520803514aa08740108a1323062a2201ac22b001e038c5338a41069e072c01085490a9a153c92c9521039e013c54987190d063dfc01a8fdc809f025c509837703a2066c0cb86e30c360ec454583070d0e0ffc097804f14ee059c26e8f8503223dbc7b582650dea0b4a115c0e3181906a60ac842881c7038c0e581a9037214d40648369034a41d43d3800f045610f477d422b801e52d453441a980420abc071c1cb0192008400780e32a6e06a429a8369034a41d43d38925051d06a620280e3839608ac071853501920da40d290750f4e003c0d4828fa96a28f213fca8525ae29f20d4c53506d2451c0d240e384560084505829f0042003c507828f0352038a115c533004206e450b836b045606e400780210062152431681cb01920ea4506854d0a9e09fc4518a2084ff07440dc861b07622864976887b0d4a1ab40278a1102b613749ce837f04fe0bcc260955304ce0f843324257812e1d4a0e5cc8708be321c63b8c870396079e598897a839714cc0e58021190e54dc007834b080a079c4928cbf0f5e1d7c3d28e3314d6228412b8aa90c36098c5508f1716f9079e64380212a6e10141a58533001e198c0f3897f081226240ec855d224e12ac182815509ae11744c08991216a1e9c4e681670c6a21b425b86848813003c4bf866306d20d2c215440580420e921e7c0ed1511072e64380212a6e2d540e543c981da29121e3d07520de23e21d8c09709c60f0472d85270c3621743c2438d8d5654020dfc1bf14ad0c6e3b981e314d50b1eaa384ab153d0abe6af8a14847b08f43b9429f941a21e450b428f8042003c50780a518ae286c26b827b812e0f049a483f507b6071211ecc5714b908ae0dc8021143e003c01885490c5a285c1b590c7237e213a0d4c0212b2505c601080d682bb00844db412fa66e1e34a6c40e380422c941a485331eb5035e0078a0e818f29ac8638a72806300c4533404f943606e454640318372283a011c3c709264a7c02740218046035c0638021188a030c4c589331a0a256c1ac875d19e9008606384d5018e008406b80230aba038caa3800f006215140b091d90d4a27e40979581108e41e43788d190455038e01080d70046157407180c7818e008c1be80d7188a341487d8932818f008401180d70aba4ea406384d708ba15140b084bd0a4e01cc07483c123b9031e26b845d0a8a058425e8383018e01cc070815c803f135c22e854502c212f48ec85d703321b8c6a68405003d038e2a2816123b2135c22e84bd03321b8c294881901c605c4214807301422532071c54502c247640cc84d708ba12f429486e31032175c35e8579081602849d440d781ae13540118ec501af06a407186ff01ae00842938023001e11140d5814d0256057c84b830f09fe140413d412b825629ea071c0d7001e1114535844501c62a2206bc0230042149c0d4800f047a1bfc331897f1322096c86c815f212e0c3c41a84ff130e41bc96684e301ae25f213dc4e322a2064406b882e847b008c007827b047a0a3c011823d0cc62daa147c9d711fa27ba11ec27b001e008401181a90a92153c11e89d713de1c64355868309c6098c82a90530c2e46e213dc1a90042008c30d826389c6241211ec023001e0786641897e81af064465380d683b325fc62b89828397263c4bd89871df2260a0d4c0230f7905760e29106821b178451340d7923604dc0c6402381ae06a408680230042055c53f88750395035e08681e1015206a4011802102ba076485c80d721b9078643a81a9004623120d4c10d03521fe405441cb94922e0c52e41a983520434011802102ae003c3908c9f0a5a05140e5817916f1072e0bc826317b106a6086839b025602a2086c02102ae06a40868a7f10ea292455182af14b906a60d4810d004600841cd81cb01ae2a2452082af14a9072e5428a7914ee1124a5b8a8283530434011815d839621d446240d7a756243c0af830f01ae10a45748724821b008c0108157021a003c0ae8a99156e06a42248a8d296e2ad20abd3a901b6035c0e281568353078452e415d8c62327c537814502f1055e0b084d711f5043642c884720f20aec2978023073602a40d4810d02ba273a086c0210046055c05482bb09321afc007852906b252dc324889726ae0a7c08641a994ae53e4516415782ae02a20bcc2fb04ee344a0abc2bb079d008e010800f02ae02a40bc8023035209ec58d87f9047a2ff213dc021001e05e4011815701520d4424c8519051e) (ReplayFast.packedGroup 6 0x18bc0638a73153a28dc81e8d14818f180c19e8f79106a41bc1bb90830346031a0b8c3c1080d057608884e3001e15240ae871514ea19fca8e8a3882bb0574470815d0222138c011800f02e255840768a6b0cfe53cc5174171836e56b20aec035022202bc1ac81f681af43644bf4023801e0444271867f004605c401a802114421fe45048a11060e073c1878f308047008c01a81110042057437f8d8301861c3c06b852906b2003c9ab81df1b6d008e01a81110042003c1b6809709c6321c08a823b061e0874007811109c6025c01a8c87022a08ec011830f025a00847c28271141d087610e8ac286db00d40ae80210dfe520c11841df839e2822011c1df238a4a5c011431d93863fb2169d1c51d360452130c1cf1ad1087656887f9158907de04b84e30d260f04097ce5b0bd20ff2088c111148e07dc0978111006a003c51e8a4f25ae20d4837837725f64c6c4808a49147e1a9418783791cba059ca5d41f783ee00d41ac821d0e1e1d74a41812f0a6a044451d8a3f29f2288a0fbc11103ed08760888a4d022241fa0fbc00f147904be0108a0b022304bc4fe8111025e26220d9c63713f504be0fb81b302220874169834f063a04bc29a8260825f1a2c26e800f0c6600d401095930cd60c3c0979012863b04440d981f705a61374007863300420a5442f42d38042003c10c82d306a63f9c50742d3801e29d210ec1f709ba06cc0078633022200d40108991043a1a2c96b883520de25dc267825b12020c3c0b386a5032227dc1f484c0843b265c29a821c83ef06cc0888933001e00d401082d303ee0c7434592d7039620ec41e81b702061e443c183a914110c76297800f04320c720fbc9330992145414a8a7514423174a9781f70ff90b4e29785150042003c10e8991234225da130c1b710b5087610c89ed13b906ce0d98111043a098426781b7006a1bfc061870f0a2a54bca418f9914ad098608881b3099e0b4a10ec11103660e3401a86ff01861c3c01082611aba31b42678de909ba36ac1a7870f06b23094a41875d141a284410e827700a60db4396879c871b00d428a8021001e086406b897f099e54bca41877283670e340d9844f071b04444c7811104c20e340078eeb12f2133c18385e10dc2209c414906f0efe1e3c9b9865321090e36007897e84c30444010897683ef298c0fb830f04c10c7600789ed14e90b4e007803512fe1c3c1ac8eeb1a8a2604187897929ea073c1838f52852b28840db899084eb287c0db898e8433283c0db897e822304440078219012e04548e28a6d04e228c2009c013032509c60e7854f1d6d08ee04b801316b108c604b919f190d08662678110829318dc535412d80e23252088c03502220524096415b94da231c963412f860e2822096c12d043207dc09787f9118904be09680210cd608640fb8197001e18cc088952102b61a0c10b83731a6204ba0adc1d102b61a0c9c1883b0f2208c43fc8a2884630d3c0e7830726e20a54094827527010866096800f14ea0d4c536888714c907de5588d5b150906f683a8b92825f28c451c812f145104b601a8021001e0d6409686ff29061c3c72e94f52abe06f41a781f7032e14d410b821d2a3a1e8c514421794a6356c52d41f78a660e343438d452a3a2b120dec773037a29945138219276906f65788ac30d5a07ac11d412d876204b40888035155e1a1c6a28149150504b62248111076200d409681bd029229f20dec2fb266e1ab4424872d0dbe1784518412d806a04b40a4c30f0bfd04b63438d45006a003c53c852b06b24d5c51481cf09ba3cda088c00f004200d40a48111042e09c429a8517081a0b4c3418097190e04540648099018a010c096914b10761f7c41a9075107e065c0de81f7046229fc5c9830f28050b4e28b8ab715621a1c9988847109a1f743d04217822200846af41f78d021e820ded14b106a1dec1694149822200d401083590292520c38787411cba0e841b182f50a2e003c0de821703ee2aac6ad8a7e83ef255c18e81f714b50c76343831d0642294a10bc533071a1a1c10b8402871b2b2c57394f91605085e3438321141906f635f83af15e22bec3578ff8829300d4088800f029206f4873835908922abc343831d15060c3c8c78a3707fe29820dec44914e50526088802120a104460078021071a09c4850811114322ac4096d1a1155504460078021006a0e34138812d14362a6455b9383106a41d483787f914fe0c3c1bc8e5d065224040889294825b003c010838d080a09c432790a101e206f40cb845b0a5e1a1c1bb93310d56210c4238849025a1f743f28477271e12940a484310f9106f622d852f0d0e42840788035070a0084007889514420e7441d8217037a1f7c396812d0eca11dc87891570bb909c68508a75141e29b4537835304e110166018ce3004200d41c6800f1856101418e8409061e3db2204ca851506110c0954405943e28846478a08871b00d4010800f06b20e3437f8e5d080a285453c8a97063a2a62202cbc715ea2f5c0928bd8871b05741d8803506b21014187918f08122abc5558a31060e17841c69330881303c43438409156a28cc52e83070bc255442bf440986ee1a1c28a8535032e116c99886ab1086255c4238849109604b43ee87e50e5a1e1c23b938f094a1b740d0814908621f241838da3144910162028a7d15560bec4b144058d0e)) (q (ReplayFast.packedGroup 6 0xdca065c035001e019c9b6854925420f1a011c035001e000c00a807b00ce4db40e580231442284c0a6939906d62c940f14023806a003c033864f00f6000c12993ef0046103430f8ca3078e2a144c088d30196301a011c03500f60ddc00782870046255a0e5c0350006003c033936d0a92072c51089770c4e08f20e5c035001e019c9b6854900f64fbc0e586270e364fa454241cb80f64fbc0e58a7908922a0a0e5c035001e019c0a68abd08922a7a0a6c6e303be0ba201ac003035600d4266807a806b000c01a85190a660e9a01ac14d006a26e401040b38d7e372c03d403580ce008444f802106be00d42948067039602ccad541cb839601ec62b8e0a8397076403d4035806a428429985510ffe41e40e593b504fd072e01a90a100f6072c0108067055e227c54542af8042019c395889f152500d603d8c5700ce0abc163828f004210341298a8b006a193c67780cb14250b1e1ac802104425382157c2c72abe0e34499839d03970d2415783031462072c51c439d871a0b1c49983ff073a0e921ffc2c712662a2c0e58a92871b01ec62b955f0a6615443fe906f00f62164033838d07fe520c53b43ffaabe14cc2a8807b071a1ff4837802100ce0dfc11081df0e9222bc0228455077d0e361c683a5858e433a1c6c38d073b019c44f8020871b3ae44c14373924201ea167c22106fe259486881f50dee072412440b38c3a4434713406780ce01ee01080030b2d019e033802106ae02ca033c49900ce01ea15bcba90c6e2e820eed2cd130d019e0ee806700420d5c0788597016702cc6228e5d219d019e0ee8eff01e200842cb8067016507761ba802100060772147c003130502ce00180b3074908f62258a1483c72c8c8748a1083bb0a3c2cb40b3816600842cb81dd0ee6298c28c91a083bb078c010859701660e3411e877281670e740ee80b3056e165c16742b7856e31ac01042b7893201ea059c1dd01660adc167c3730e1e1bfc16382ce86e70b1c2ae42b786e60adc14740b38b2e0adc0598596873b271c01083770b2e0adc59f895683bb077446e428f8cc6255a0eec39d03ba2982065c3770a6a065c28a84c908b611142e093cd22821f5435980cb051d07760ee80ed14b20e760ee81e392621d7c4268883004107762e281e313fe18e40ee40b38cc602ca1c6c66306e60b1c4ab898a85d30d6c1868cbd068609e43a28d81233909664d2825915dd06964e881a4858f0054010425981a20334590423d91fa275210bd4c9004106fe4c380d312f906e6355955c834b2e344ea411186920c0c1c440db949e29d40e78a38815f48b4643407b847a2952018c6ab1691008e28b95471d32557a001c031004202bc04b81150176008c0018a8726da0442001c021015e025c08a80bb21c6000c50a4023806200840578097022a02ec54a853114ae4b344239079004628540df8f932b5e28b41ce94f914f1008e04b8115016202dc05d8c870046036c2b7938307622a7c54b94b7099e1a1c5438bff06da29e49d88a98806300c403d81a526da30fa0d2c031004202bc61f8111990e03743068097022a02dc847822101760d5cad792b706f60444320865f0cba328c124834513963b040908c1b031504461bd82210af6463489885e505d101ee01882170a66008464380c91abe30fcad7843d14f6044499b8a6b109a01ec3af95268223096452c4031842e145c01080af012e045405b8c87019200c406e908f0c1a044421e8a1714d60dac0dc85bd1e8a255caae8c8c8223085c2998517190e03241a4843d142e0dac0dc893702220692018c3850a66145c1b58d5f037224dc0d284cd20ea01ec3d394b50061085e04b8021022a02c464380db016e15bc1d890e3004614cc1638c3f2b5e31141c68217087a09621d8c4e324750b1e010802306920e141438097022a02c405b856f058e10f4517880f15450e36263923b17d10b1e9d883130645000e11081b9058e000c1d8838c878f0c342c043b18c3a1c9a1d7c34926750eb62b491b48637187c484821d01763d5a018c0210062008c18d8a0e8753527c126439d8ee629a454a8a7911b201ea057c021179202ba1c6d55f11710db6265887a86870c3438f41698a4e05a219ec37f225505461828150853f147472c428183e60a0213dc349053d09c629b938e843b21f4a9041db83b632820fbc65b1279079e43a86a683bf066c710407b850e01ea0d1c6e30c25044629f891e818f0b6c4334035ab560082018c0310047438c0544021804229140108343004204440f38c870d5202640b840218346117c08880c703be0d4c2718519115620fc3d2883520de068c01a82630c2e1ba40118021001e07dcad38933289619cc8378535078e240461c81670d4a0c3c41841f7836e086412d890126620c3c1bc86a51266512c0b3867305d9077e0d181df029a031c01a81a30046003c0fb821d2906112c0df421d8e1e0d644bf89c7069e0dec989875d130107de0db8ec483bf068c06380350dfe05320d1c0c70222138c01180350042003c04b8c87022a032404c823b061e19fc0b88231018a520c09e80472a8e124c0c581a30cfa0514ad081bd1069068e53a8a39075a09c476a4171812e138c1e0827b07ea27141fe415d812e138c0b840c78046057406388e1067a20d4837844f2135031e0ae86e90a921c5408884e30046003c04b867f02e2) (q (ReplayFast.packedGroup 6 0x1ec226bc0031769135600193c489a3000ca5c44cf80062faa266c003172102b600180ac8993000c57544538006114a25bc003140912be0018c428957000c4fa44a18006134222cc00308b1115e0018456892f000c5fd449580063002249c0031565122e0018a1c890f000c583447f80062bf223dc003181511e60018b7a88d7000c5ed446580062f9a22fc00317a5115600189c088a3000c5c3444f80062d0a225c003169511260018a4a888b000c54d444380062ab221ec003131910de0018a348863000c4d8442d80061142215c003154910a60018bae8817000c61e440980062c72203c00317c5101609f86970921100e7d38f750406406a1ffc4e503210ebe66c821318910e9e2238a94874b026408494cc873b13648e54393861a06421c6c6e50dce00621bac1eb14f10dce1938eba86db000c540432180062aea185c00315710c0e0018a5e85f3000c52f8a811576468c538423d819607460018a8e82a34b341c983ae820310fc52240d38a3e14e40cb8401259a211c425884d0f3e1cbc3af80d28197000c15b8ab3056e032c96992a9020229bc53f815114b9032e15b810114de032c182836b09ca4bf4551823d1569032e08082b714de0c141b58ab714361a0c17c8a5d03a2032c53f41d1860a07446148aaa83a306a40e88a990c1231d217cd18b15450ba6641828e858f06a40e842b78202320c15b42bd80e649fa15bc36b25f6213c39882bd144d08d611a887f1dbd0a565578917150509fe2918cc88203040413f829519062adc64182b712ce20d215bc0031566193c96b88df15550a560018a71020209fc537864f14ea369c46f8a6c84ff040413f828f00062acc1b592fb108e41e40018a4b00062aec55c8293a1b221f48ef428f800629c213fc10104fe29cc537836b0d5614dc97d88471096213483c872f0ebe0a3c53a8a3d141e0d3443e819702b629a427085210d3a147c27f86ef14d619f420084910f3e04f409b80d314a2423c285808b0225034e29b882b0c76034c250428f8a861a7453a8da714d909fe080827f14920d241b5853725f60db44239079051e291c5058a4f0d3a468434185010a3e1bb44528a42851f150c140c69d148d09fe13f887d06920a3c149829514362adc54c86830a3e1bbc41a906f120242142b2955d0c6a29740d4822106fe442413587ad01ba423c140863f26850a56182836b155630a455b429386d64bec423907910fa0d244078a39261228b2147c30525a6438c14782932336144c52e8a7f09de2ada149c305098e13845558aa314fe2adc340947a851f0dac29b92fb06da211c83c88c90a26148486c8ab084ff2ad429b836d11be2aba080c293020209fc5398003001229ac21f8a6909ca32ba13fc349060a320c55a8d1f1545017e02f8114820328f4149828f00060024080827f25a64aa464182948203000c004852509c204042af84ff0a020abe1e08e3f0de61232147c00300121494464828e852b0dac5c78b8112862dc2147c27f0006002427085250ab213fc04b8113022a026440f427f851e2b7429b827e851f14fc14742938006002496e91c325fa14b42708a3d051f291c1b68a4884ff2b741b68ada84f72f444ed81b504eb09d457c868115fd09d63418c9081f335f470f80f91db9096e12d89f718e6406c367905884b719f43f98c7320961b5480e423da18e213c3988850843308645b386831681086634086871689085e07e8e1e83c7198464241df9d9e3b5c3698edc83bb385407e8ece83972c7c48041bb80062e9c5f98c1117362d3a0dbccd3003106ae0d58fb50daa3f4a0d5c6d30da23eca0bcc5431121053626586e08257014c97f827a824b14e40cb830a81af1aac1bb936681970d441c58c4b09da1e2205cc305039e0be2059c003290d02a600193de8047000ca0b40218d560056ac58ede801f3044001c00f004606ec0018021070a1524ae780a9002a25fc4c395ad125e3462054c0b30152005600780230376000c01080151906262a059c00f0046000c1c2953680cf02540c8402380461ba401080030166019c9b6889f017206ac00186e9004200544998445025502e612d897e80cf02cc010802300ce0df41ab80030dd20054499800f017239741cc86bf0d56153c0828fdb030e35fa05cc0230166019c0548287000614644be80b9108e41e406b40b980060772033c00300421ba4007806726da227c10c825b036e1fe4508406780420d5c001800f0172032c0db8a15024a2864033861f1cba28443fc8cf30431019e00780cb0006019a092c003001e256406581b706ea00841ab86e9002a24cc2648e5d0d0250bc5088321109623dc44382bf0f0e03f4a0440cb8006003c4ac802106ae1ba400a89330a3225dc06589891cba468435589810d7e0864188813f2a1e31544bc40cb800625dc01083570dd2005449981251c1902e622580030df502ce0018c768047003c299802301e202cc549829500420d5c1be8217188a0e646828a391cba41ac2668cff150a29d46a2817929f21a1c0a28a63156249ac1108b1509c60b62059c0b300420b1477f802281672d540114067889e09d201ac0b9056d008e01180031321008e011828f0e1e0a4c0104023800656b2007c035001e019c0018221002a008c1c180b300f70d6c66d815f061a162c904936a8047008c065807b0fb62842011c0230a32) (ReplayFast.packedGroup 6 0x4aa418e8a9d16da3304567431da5522824842884720f228e465d8a2c82fb05f421b42119f6e3cec1088fde82fb49441bf918f06520bac133835704360d6418f84cd01721434176817d24420fc418e417d843613340be850c863f463c1bf832905d6099c176865f022605f60be913a84730dfc98140b98cba18ba055c28f017203c4206822f018602ac343831f088502e60e88437069e08e43c0877f0f221ea405c4239886e073c1a780ab283208e4181431f886e073c1178562847303c42a881d1086e073c1a7840d045e030c0558239063e156c08887a90f1e255434384430ac7138c33f8dac8ab703c44948813190615722a8c0f104c9153e21e80ab0889153620a914d24c21162285cf0b0206379224bc0ab003511ee237850a881f105c207442988f610a491c84968a97193c059454980120c8229ac5352042195c80c45358ca6195480b453389224a2c42a453189ee3c8228dc49b093a3ac227cc4f9082e104c6e744f9a00210546ea44af87c201dc9d644a58a3a378a205d1ed27960fea138c27118750f260658bd0872713e4931432f9d264e2214aca91052a2ad215bcaaf0d022af20abc15701950a561388499070a0a54185852509c20adc20284ff0d3909c61c98a1f0792150c1c284e50459018e1b592fb10921f9413884cb0a6e116c35584a500c61cb442387dd10864d9c23b86d905fe0c2474585b9065d0f26004840b1b4e12ba1c9c39306d212641c28aaf056e4bec42487e526d209c45418145061a32aa1c9c4e506150a5655e830b070a12640658295061a1d5c6d38aae852b0e1446f829482670dac099433b8a82136c47a42818e2a4dea116c55f236615620fec6ab129505769d68101808e0452029c6ab04e21f9c860401b80a60574224801b1416150c9698a3f0202204c51d81fd149e4cbc521851f234507f600d8a0b020231145208813147611249698a3f06e2014c2a1885712862932080ca4902ba006c505844925a628fc13b8101295a0514a468c831481014e0ae801b141611240fe8a4725a6136c51f8a4900a64afc42c41fd89be11220aec1fd149e11240ae8a49239a08b20aec15d148207f452784490036282c2a18da7050107f652283930892006c505870d149a07f4954844712f508b6523851d067507f651d839302ba29041b58a3d0892006c50585430dc60d743868a4d128628fc1c093b119b607f4116907c872705745208a3d0892006c5058543148a14ec9698913147e291c17f86ad267a211c42490790e5a0c94527852506ba1bf42ad867d25cd0cee0ae8a4106d6006c5058da70d02292462582ff276228fa0aec01b14164c3c51e41018036282c22482fb25a628fa00dc53308920574523801b149a04045208711149e1a0428e833b147e4c6c423884920f21f9437593690a360e74524433b82ba291c2998449020229043888a4f0a3a0de4187833b147a4b5c8d08835149241bc2a084db02ce240428781910d4a00f43109132867704049288a40820304044bd801b0792293200dc15d148e0ddc080897b0a661124297870d1482293c0da8907064a21c48578a3f106a006c51d415d889214840ae9389149105761bb92fb109a1d7c080897b02ba29042978a4d088e29120aec1010a6a25ea080c53308920404526852f0e1a290452783691a660574523852109c24734065813f0d3a292427f92fb0922211c33e90791aea458c28f85fb07f2290a0aec4490a660404526870d149e14bc5208907064a369c51f88351492059c83784db271224043528e92820311242998101062a0d1c29f815d14821c445278351147a4db41888a3b195a21243f28393149214c4523886f04e24da40948145067628fa298c15d1482040429984490e22293c1a88a3d06221d5a1c9c4490a82136c298415d82020d2451e84491a6614941c283150c9e139404b87f10ab2292427f92fb080a212452387e504e24da40a28393147d0406080864f0892148c9c484e5012e15240ae8a468a9314cc1bb8a4925f621243f2884720f211249b492c704e228fc52781450e220644520830d01950f260da83c88a6b38cc522453390221122298d32f02030404521452f8892149e38988108a37293c3008a42896f0c2c647828e8957112422ac1cf051d112e1a18744877f51541df43f99c7e140434e439f8ace511a19fd11317110cb64dd8c4f0956115430284b6832b236c28d800b032903fe38992b6800b0cb41bd8399033606742f7830f01fe423c06e8005032a011c19f88db1f1a07fa19fc19b033a17bc19f93ad09ca10da19fc4fd271210da07fc31100a217ec0cd819d0bde0cfc19680c912a2004403880730a360e7c12491bb01fe269c6788c60873f0c3c18882f5033606742f7832d03320dec1fc84dd09ca122c1cf844b1a09146e46d8c7f23d6311a28cc0230d7e113e26786331fe910c61ab93fe84df1c6431984cf1e3509960e8826505fe0db2132c1d104ca0c14147426583a20994184843084cb0bd4056892902df09e4914858b02be425c9d593b10ac605bc27f80e104ce1764132953d236e09ba225c44f2622112a28bc17b0ed114561a693188a230c2421b450ba3aa13be87084a088cf3c1424e8efc83fb1b8c1ae8cdb0702150c0cc85250af215c42f985f70d76560ca3785110ce2119c312801703f9000e00194288013000c00444ed8006))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5418182cb06f64c4c0f4834f27ca006a0fdc383035e246c27f953c83f31c342ab40db81b629ca0fbc4db031504e6719842a825707441b6842b069a2ee2055c36d03d60c0a00fc32102720c2c00f80ab058a04aa0fac28f06920742095c437061604e4190801f0256134407880ab0c3a07dc125874903ea3b040fd83131f6e3ec420c842883ef134430e835f19ce535c0fb88af049207e411194cd0626349a0fbc4d10c3a3b04022823f1eee0794393856b0ace050c35e83131cc23ef47d88fbb08ea08420fac3131b8102ae09580f1086e07dc05580c303ea006c2fe8e9b251e5694a8941f7825607d407880c30e1e0d64a7a8437095636b2055c46b015611e2095c89d015a03c41b68929086e04ac30e86ad03ee088499589e683ef0c0c0f58d95085504ae056836d01e2030c0fa812b0aba1ad40ddc6bf1b9904ae21b892906da204c9d4830326f236e200fc30b02720c8400786ff125202b426883131d9d003e07886ff001e10dc147836d03ee10ac00f84430256157440981510605007e07886ff003e0bdc2ae400f8c3614ac37f80f1182e560c1b6843704ca19f435683710886089c00781bb0a76204c9b384cb0ab9089e1b886ad01e210ac29d870726ce212c42784cb0f0e1cc42ae838b2752204c18c80c911020c0a10dc6ad06d90846356849483ef1bfc0e840d18d4a008c0b0854527e61302054c0a90992034420441f581e207d20e6c22106f60d5c0e68249223a10c40fb94d719ce222c6a983a5075e0d1475a8760827304e419041f5892e153c228413d815a10f209cc0090879047e1c280ca81170ce4a26405d86f6017411088110e26151c1ab808b26da13943548097179202dc0898411211e079409683f5050609242c2826a81b3507c04881091775022e045822110221c4c1bd805d09c2151c8e680d9012e55f4750810b851a15ea06ccb150ba5022e8e6837b01b20cac1cc82270672148427085310216022c28b410b844e044c08a80dd04ae207a06cc0d90a422044389837b26fa01749b684e10a62124424789450b561a6c865918c81b31484408871306f64df402e80d9014a042c01e8e17002204e408f83f9028204f426f848c827b0e7c86a918c8217137c06c811301ba04542be811f02720dec29088110e264df41fc91b10282123206cc37b01b204f406e8e17021504f61bd805d0279072e1f7825a827b04dc09e908f1aa503661bd805d0086565c06280d91aa505a6472801a81ff1a0c06fc6871561031e2b595c481271d1c79c405d86f6037c18790cd217e017407f937d0126494416980c702da05a43418abc82db25148fb41698036314c51b40c785a643348e68633018d05265678b6503962db206dc6830d0e3102063c01b146e0adc629405da4a20dec06f937d01fe017418790bf1472036c391405d81fe1a0c32780df06f64df40499251018e148c0a482df05ae07d4002805d02d208442e5894502d90846327821082d30dec06f809301fe1a0c063814905be193c29182d703ea001402e857b05ea1a949288541239a4cbc263801b22ca05a202ec37b0ba244d486490cb269a0e341cb805c83eb09a41c3826c82930dec1cc832b0c9e024c0a4913504d607d4108d1f70d7615ac2f4816d9fc619547f74149873a037a063c64f01260dec0b68357044242fc11c82df0c1a09ac0a490c9018d05b607f868301be4aa404986a502da0c1c2669155106a41bc108416d81be024c35292a901fe05b4108c901218208420b6c68306a2211c42490790e5a32ec49a92e1165d05261bd826b0c2a492207fd25106f6037c9be8a7524a2289c92880df2552283c07f8a730bc20c3c85f801b0c06052444740ff81be0dec9be92a901261a9492880ff068e29d4507815b02da037a0bec4e50d52025c11d811281bf494414780df091649440be825510fa15241a8821b01261a94480884710921e3c83c872d25ae14bc21b8443039e1a0c14c86ed0dba04a42fd84c711790956222854904aa30ba06fc17d01260dec06f94b104cd095604986a506f609841958267106a41bc12a4267993e44446a54261906a41bc0be80930d4a0dec1cc80df04ab2404245417d84aa05f42a442558a92494421b84b70035086e17a90bf0a92024c352925110ea086c23f84791202211c83c941b22961194163846a84370c1c21b41f39fbe194c7f041bd94e62b3c0e78ade82db1c4c45341478a4a002206fc0df02da0b540a3907682fb1ba412a416d86fe037c93582dd1a95024e187809282d324d4a0d8a6c812749441bf8093067a07cc1d0918f217e0ca41a3832b06b20bb442292b5028a032400d817d037a0a3c2458b930d061d643af9079109a436496b86ed2662477c22185fb092605b40b441bd8e26086c0de8a0f017229aa0dec935191e20d40de8a08843729cc50f8b930eb21d7c83c884d25ae4cc455791cd156905f61908a750e2605f455e42119592323c56c417d82fa18dc05c8ad1060e3ee20becb8b16e62d8a05cd3632105024e1d0837f231e0ca417582ed04ce02e405285eb0c42024c08540b9a4a20dfc8c7832905d6099c1ab821b06b20d1c31a80b902fa1c4c18e826101120842130c635231e0ca41a3835906ae0dfc175826702fa1c4c18e9251043622ec130801a863b0c7418fc31f099a2cd45ad44cd8c061804597431f953a2ccc3048b6c863b) (ReplayFast.packedGroup 6 0x446407042b789b60cba14fc5fb06590a66186844a80f70e0403d4297805e1352141c529080909c60848acc84df4bf4004426981e6560a133c5371a2d002e005885284b3137c2989106834b069412c42018e3a1c64327820084c30b6424e849b1d49095e28d8ead0946412a11ac23512d5095674f82d9093e3f3a11fceab2076127c821423b84762eac560423b819a033c59b422790de0a7c340851d062a1f7c9784223888a1104215421b8cca07a44c741f3822610f20f4c1e903e508462b0938883d3195432b8fe88383436c4b841a3830e157a019c0970065051e45b939e8163442c76840338162051c01983fd221e002496e81a30b9a17a20d1c03307ea02c6272800880a3486c1774035803a005c0774033806601442428034806700cc0894035822a051c1af80bb16b900ce0198013022900ce08a8147038242cc1af8b5d016e014400481130a6214cc0198137211d00ce08981c106be014485980b7028e002429885330e02188c9c48b5d0162466c01992dd01de01cc1fd813f019600d432482f5243622a2028c14706be1c042fd80510dfa42cc0048553022a02c45ae8481034507060a3835f0382121498a8b5d022907060a3835f022a02ec5ae84390d2e07040c581630625070600481b18e22157a0ccc2711831048676c86571dad017e004805e81e7051c292805e81c3122491b826881bb38f47874001885a135c3eb8001038102f63d390751c66101a03fc097190e139435480dd00fe4eb46c980472a62199203fc65f24fe0fea011c6ab1315003e1cd864f003e1ba4499843d001e0e0c03f821120d63e1c89e86bf00460254070856f035e13d4280842722a20f8c1f684cf0c66142c822849d1d6501fe007864f003e1ba41cd843d0d7e1c640118df7020613b2007c39b001e186c30f807f01e624cc05e8543087a1c6401186bf024202b40454121820a03f46c88acd1c8d02f600784230242466c09080f300fe003c210864f070606c49d6951901790486079807f0c9e0e0c27293f3017903ce007841d084606642a280f30bca0f6411f40f38c2e089c079407f801e1074211861f0c2e0e6c1c181990c8e10f403f854503d21984059816b035e086c01d93c1096204820f4cbdf044e17c203fc39b2b120e0c03f803b159a02fc00e89a080ff1afc011839b044610f2007c813001e193c12984890d7e08ec2a18b13003e008c1f183e10dd23fb40f482550e3236447d7905b0b1201fa0f4c64f003e1ba40f4423b801e06c40fdd27f1d3a440a0bfc6ab044502f600f86e902fd003e05e823b073605e421e86bf004613b400781e904aa0c4c49781fb020a03f48dd817b1a9109561cd843d070600a4111817b071d07a601186bf073605fc161802904c6113a0bfc39b03d102f611d839b0706002c1e1803b017a4eb4589838f02fe138c5e0843d001e14641cd82c303d309940f4423b87360e0c2a2823b02d606bc1e183f509b212c421e821b044508fe11d829702d508ee01d816a844f0e34a68422382423b7a100c6e9003d07fe4d789b51b4e26aa0f4c02312a5057e03b927e81170a3c62b81d080bf0d74371805f03d20c341c08cdb2756057c04f9539011603a20f4c6e90152007a02fc43d015a573c02f831103d2325c21540d78a72035a0f4c2c30605078e22e883282231e9c08841db8d5615720abc38502ad04c60988976839b1274780410b85ba01d408581fe832b14c425d410b82f6042c89c946283131994185410b891244e40bd83fa81b3469467c405f80be1122014c0292b5e017c05940d186ae529c0a7859d0215017e21b83571cba0364014805f01a2023c04a818906fa0d5c1cc951902f6060427f926b23523afc1d44189812a0df4014805f03d20d5c11090bf13ce03845dd9519299a3b2c1248ec11625034606c8c4506fa00a421e8189044242fc4f38b1519fe0344090418986da036444b8c4506fa0c0c1ab81eb073233fc0118f8e824304146bf40d981b2122c014805f051e0c1c0f4835706161c3c72e832106da086c480853f0d060d4442394f90f1e0c0c0e694d881b300a4054c54b0879017e21b802926da10f4ad7930f06060db40548d2b085500a604b800903d21c54014805f062203646bb843681b356bc014936d26f2321a02fc02920d60ccc1ab95af0c9e007c987936d062207a433083730492044c058806d031204fc156836d00be0c0421b405f9f761a042214029ab5e00241ab8029231e017c327887d003e477c17c405f80121c540f44029801207a438a81e9072a56bc1ab887d044608840f1805f0052091c12480b70c32272488c8ceb07ed017e11095af01b100a6014822303d20e54ad7805f040200a41108357256a46340028567068a076c0f2405f8446088487195af0c9e007c43e91df03d20e5417a8357125a15ec0ca80dd0c6a0d1402f81211396062c26382270a7e0ddc384884720f243641474227881211fc243853b0d064b6a111d5af0c9e007c43e91df00120be20cac195086d07a61ab92b706060d5c3ae836d07420c44a64828f091614fca7c843681670db421e80ad0446099405981f50c9e007c0f4868308be517c20341e9844610f4059864f003e1ba405681e90e3213b41378f1b0a8a0584a7791d8844707a4108cc4509d907a621e80ad09160db4147821b06ee449c13b82fb120232340e88849019a)) (q (ReplayFast.packedGroup 6 0x1a741f9916d0a060f143399307068a17bc04f809b2279043604b85270622061c08687111021043649980db0c663f642658aae817b02ac04881830bc204cc086817b291a0c3c17a81a3067602f43438091030e05ec055813306220cec319853112c20fa47f141a3812e0c440bd948d061e061c17a8cff0372157c3888d050c6602f4343893e83070434055809102f6523418782f5141228a41b7853f12c61ab43838a33108e0cec1ce90791472534c516410d81560244293831114e6043404880ab03061c44188817b291a0c3c17a813314da283c53a946b14c9060e0d180aa8267025c04880ab02f6061c0c081f519fe0494058823f07de0ae2092c3e3057102f653e8a19156214fca7f40b19a0a157a048c091024a02c405e80ab02f6061c0c088110e1a14c4099928703b20c3450c818328823b7c15b81b883b318cc0c18a188267061c05581250a6220443868097012a024405880bd02f606041f181af0aba08d406386bf0ac20c34460916d026507361b58c4a8307060c4f441258156061c23e8097017a04940ed8ede824b02ac09292d30d7d04960c381d9024a1afa0cdc19d033617ba092c27305b60c349268097039a02f4055817b030e0604760853101ae17bc89a812501d6027c1354273830e07341f9412584e604946ff41cd817a02ac0bd8187012e0fa429889610aba08d4063921a826709d478581cd1d0d049686d915d047626a2058c0bd01560bd404b80b10aba0494408870d05a604cc3ed8a8518ae0c3453a4133869a04ca169c55d1306052e355814a824b025c058855d017a049416b83cf030e02f404b80b106d2157429c82f507221e9c83a906f19960b4c99e42d785ea2a441c88da10f4d0b4e24f8ed483b30f8c1f488fe824b157417a8983062e260418681d8816302f4055817b030e02c42a082f5271213dc74986a5024a052ea2c8a88824b273440240b1812e061c0bd80ab030207d40d780bd0162262205ec0ab02f6061c0c08091017a025c133812503ea05940a58291130a261c16982d5930615049c491c31d262644352896f1201052e2a0897702960b2e50f8447142d052e50991c314420dac25241258122025c05e80ab02f61574165812502960b5c50b844705aa287a16bc2f51442242c509414b8aba06d454382d71526147c0da93310d5646844268a670ebe0c3453b86bf0296549c07a8d9e85af06d4544844715220b563868810824b025c2ae8091017a02ac0c38181130a261c200855f024a264438682d3887e263a092c531130625dc1a6851f024a0b4a165c0970aba024405e80ab030e060406182cb130a261c4c18977087e263c96e853113220d3428f8da705a735d40b2867d22d90b2e05e80910596097450a42cb817a0a460da8cf684cf049c504425d9ae206d467041f58a4206bc9de41bd8a424ef20d7c54107c614c425e4165951628640da8988824f25e40da8a2a81e703cc0da8165152503ce4c48681132102f604b80bc81af54f49328312817b02ac291938901ae02f40c380ab02f60bd40798127036a2a442238a88824f0bd40c3817b015602f406b80f3130e263c68885fb0c6e223c2f0897881e7157499788250a0243d41f180f302062644485898281af02f40c380ab02f6035c5e0839d0a02157487a83e3020603ce6e28d9b093a370a06bc09112ed02f604880bd12ee02ac29180d72712157206bc187015602f4048818105ea261c29e8197011e09648ca898908b6132c06b86ab266221243f284a7034237ec2398266817b02ac0c082f5017a06d454480cf01e6157412c8a8b0c0e132c06b8a770d0e0c3453340f3873a02aa05ec1870156148c0bd8181017a0c340798531271254f42ae86bf07561aac088c0fd1c7503ce04880ab0a4606049c4855d0996096450c40bd8156060412c8187030205ec18980ab0a6249941d580bd0abe1c342919389072600ec04880f307461bcc9d7923d00b6554c1f78643011e39440f481bc81e742cca90805b037a085c07e84471bf20a4457b40bd8626061c055809102f6060499784ff24ca0eac12c82750c66085a048c187015605ec92f80c90a8606bc1b18383017a0bd404881f517824b4c07988570222049c553920b14f503ce2a18bc125a61a7407941f58a862f0452c844114ad03ce464851303e902460c0818702f602ac0488543035e0e0c4be817b015606040c3809125a6150c0d7836324be032418980f30d3a0972079c54301e6156212ec97904ba12944f18d2b13f509764f28d2b140107d608881f5024e296c62d8a6283eb2a8462d8aa8824f09742208374822328b42208a2e817b06040c3817b015602442a18bc119ee260a048c543035e0cc492f8091124614c409340ab85ea02ac186830f012e07d405e93b10aba54940e840bd85ea02ac186830f012e07d421e89290222117c23f8369017a0e22088c0ab061e04440e842c588ce3a12088c0ab061e025c21e8929086e122c09c836920ea0442099c5370d5604ca055c0ab012e10f2055c2c501e202ac0e842c5862200a474d80f1058a3adc165803b237620b2165c0291d36040c6d642c5862210dc22a82578052006a055c36d04ae0d9421b8385058a0bdc2ae93a91026032418180ab04ba10aa162c38505ea0a3c02f812b064104e609c848a84af0e1421e8929015a0c4a11fc257047d089e265822681c3) (q (ReplayFast.packedGroup 6 0xf8489891ed02a60b9417183410e1a45f492080e118ca0aac0de41898126060c6ac417b812635640bd8183804a3cd20bdc1191e7201f40498d5900023cdc1f08f3302f63cfc8fc846d09dd05ee08c8f3907c248740a9817b18f60434933417ba43a148493393bd021a0aa4632415382323ce42e5866f0b3e00640498d5907c23ccc017807d00023cdc055846909421fac3f790f10e7e0ef4040859301e2041479d813d0c16319208cc09300023cdc2ef86d70d963cc47a0817b0306000479b86d11e7e1b2c7a086d71e6205ec1288e8d0bae19bc2ef807d012635641fe91911caa00ac08c80850e6a1d44913815282f700042ef809307f504ce1ee8f408127024c1f78f39000204cc79b409380023cdc04983e902663ce2049cf3300fa000479b8f3507e606240bd8f3d08660f443e190f101263cfc36395bf1e823d0c1668f3a81273cd400083f3031201f40bd8f3d08660f443e387ed0126167c03e80011e6e1b3c2508f411e8611a4337921d0d321c34055417b9e6a00041f981891e6601f479b814f1e7605ec79f86d50d8e56fc7988f410f6a49348af91871e3905ee000817b07e506260008f370b8616fc2e38f411e7a3c749268f310daa3cfc0bdd2211e8503ee23784a081d302648ca816b01d101f603e80fa81270244798407d80023cdc24c807d03120fa402d8f35093a3a3404b817b087a3cc475b810304ca36b4014827080fb000479b8499032a01f4746849d1e6a0fa40498d5880fb172c0008f3700fa35640bd817507de3cc4298855f0daa4a1c79f8c7b0e1a44b20cac0011e6e12647a0927109363a3468e8f34831303ec6ac80010932009479a85cd031249c468d8e8c831303ec6ac8499012503ee0008f371e721b2c07d8f40830743bc3b040fb80023cdc07d8e8d093a3cd42eb8f3909321b447a186d71e7e49dc798911b24863cf415d830d1e3a16d4048833700c21d8479d81f10b1219448bd40fb9e72000479b80fb0bae3cd40128d59026702440cd40fb89323ce40008f370da21b5c79f91291e61024e0128f351d6e024c1f08f32812701f4746805500023cdc01792671e7e041490091f880fb00941ee8f34804b000479b8133004a01f424c849d1d1a444478e8209247e3cc203ec0250266016403e91111e3a08242e38f3107ae024c3e58e551d6e1cfc0158105010101f603e80010322062c049c13301f63ccc02c80011e6e012c0bb92351d1a3cfc24e81830da23ce42d0921b0422157c389870d1a0a1afc0c4830d079100960008f37004a3a3424e81831d6e01641e6807d00020fec2af8105032a1f04043402580023cdc04981771d6e3cc40828087004a1b5479f4093826601640008f371caa00ac04287350e761dd43f681a30126009479f847123d212820d1c0591caa00ac042873522be04cc03e80011e6e3a340c7849d22e60f4c78e843522ea3822012c133000201f461180fb1e6600941e683fb0e6a457c3ba80590126516c24c8183032a157a049c2bb05ce024a0cdc6d71e61060e09980fb1e66016403e81831e623d0c1e680011e6e0fec2d081950f8e1fb425086d508d202ac79f419587ae0f4c2df85c7086a3cf478e8e090cbe206a0c1cf43026603ec799805903063cfc0c481870012133c1868311040106260008f3708d20f1425087e922be0f5c2dc85bf0b8e3ce479e8f1d0cbe0a320c1c0011e6e16ac055846909421fa48af83d70b7216fc79c92211e7902ae33780ab21ed04ce02c80011e6e3d0424d92070f8e1f2c36786c70fda1cfc7988f3f094211a40998183030f066c21e418381e20024040863300560aa472a413381f63ccc7a080011e6e1b2c79c849b240e1f1c3f684a108d21b1c79f859f0f8a1f647a183cd0266341407886a9008e0f2c910840d1e7a10cc22941338a82065207dc3cd00fa00041da83f48157017c34f4093a3e63c72000c4e50156000479a83e71ab2024c40a82f119fa3ada049c0fb0156000479a81331e72060c799858d01263d0425682bd0e8e550479e409382663ce40c18f330b1a02ac2db85e30d8a024c32b880281f7000479a83e701f63562055c0011e6a0f9c6ac81331e7222b46548761042a3cc405580fb9c1203ec0f940aba26247b441c84eb0e8e0c2c3348665072e1be438c400183063ccc09983cd07ee137402d8437000236b401d8109030e3cc41328029237500060998f39082a02ac41c87471e7a10cc00040ab826602ac1dc418387da35641ef8f3500b204cc79c85b909ba138c0c181851d6e3954082802b087a020408a81130e6a0bc46c9915f102a3cec1ea85890cae10cc2f18f3d10721d820c1cf391e621b343698f431e823cfc93b91fb0e8e0622099c13307e23562099c4e502660f9479a83eb1e6600bc02c807d06163adc082843d0226060c04087370e6a43c48af83d5087e10cc1dd85871e7904ce1f28f3507d63ccc099819b820a3ada0c1c5bf0b8e3cf441c8f1c8267193c14b81331e7616fc12f41338c9e0a5c79d865b1e7a10cc22b91771931049650a81b51309043626c81f8817b0d4c00d40b187161e9c33a842a812302ac0488527062206040bd830f030e02f40588499067607d40d780db0c660adc70d8f651fb2399c7e4847b1fc502c60c3817b015602440c08311012e066c29380bd131e33fc0868125026602c42ef82350362157c1ca83970a62) (ReplayFast.packedGroup 6 0xcfa0f5c0090a42394a0f3c9db1e2904e6011813883b73994734849b1cc507667738e7f093a3b920e8c43f1359073e67d800883930de48368e5c836f00040db8d26837b281c94641b78406083c6b241b19d821a341fe41a3812e35bc0cdd275190d063e7d882031f0505fe7c182051ae504060208100828f1afc0bf40678b4e3f42024c54109ba059c2f388b70cc2197c02484c1273a0bbc25f91ed08c20d0474140498cbe19840b384dd116e179c38686b718f60064083804912c2141c23185f919a617bc19c8333065608a40c7891d2a52043a024c4dd07d20642007c16709ba1c3402480670a4e0bbc35c86b725a60e74191800f03921992093c52702ca0e7426e829105a9003e007866523f64dbc3fd83b9024d01260b382ef0d720cd4001852725a613740be814700921ac41b186350d4a19342b490f70ff603ac71a80fd0e0a06fc7648846828f150422e85210bea1932024c0030a4e01241dc817d25a6137431982670ff501260018167028e012461841479d82059c26e814725e631fc1d681e480af1b4402b40038006066c0d1871702ce0ffc15b94212429068e187871683371c54001c4dd0abe19240014197991a09d20cacd43043506267f18fd90dae3eea07dc0fb131d05ee13a8bd113b605ec0adc34d0d06056a0bdd45917ca1a1c619416f89b600220abd3890011055680583ef1ff505464ed82750d022eca09ec53706d6419499e4139853e18bc7f641358d022692098c26104a904ae291924a81bf235481a40d99c761b2471c40b3a456232a001c0031fe502c627289c507e901ee03d8a92815b1afc0fe8ede8153257459340a58c6e0efa045c0df14e901ee3048b2c80c715048988d2312c1017e5d68bf903d62d4a014ca2b147228c45198cb30a3a018a00fc34b0035003e06181311b82371c36b8dc4801301ec00f800f03a210ac02f800906420d34014801b086e022c18192cd109e1cc4184883681170c341e3851101b101ee00781d1051e0c1403d830b001e017c004842b03a20c841a68d1e80f70a3c02f807b060610ac00483210052006c966808b108d01ee00f842b00f6122c29e800f03a20da402f8009064200a400d822106fe0c6c11c91df0c1a1c6486c883520de1c2431a87ad059e025c33382450229022e83c8292803f007c1b6407b8856017c1cd8303259a211c83c800f03a20024190834d258e110c0ab805f03ce10ac02f839b06064b34427873106da10dc181800f03a2017c0048321069a0bf441b405f80be02cc00781d1087a017c056828f0116055424987a720ea4ec409c405f801e573c02f828f00f60c0c21b842b001e05440e8405f801e0744ae7807b06060d9c02f8321086e1a9c1a6836d05fa02c203dc00f03a2204c215849300f60db4052805f064210dc1a682fd001e074468f817a814b01ec1b6800f03a20a3c40982f7092501ee40984930052006c110800f03a201ec1744029801e00a41b680a9051e029409e95cf061a05ba052c02906da02a4147830d04f204ac1bf8d810312029409a4189801e0744054828f06d6017c190844523be18242888514825702a4147802906da079c0c4848a815304ac24580a903130c0c8c5842a8153003c0e8836b069602a44208731265a10da054c0a900120c84014836d25ae452c22182c7088904ae00780a9050e00a41b693b1047902a600781d106d600a41b6834b04ca320c1c584930f4e4ec483a843d001e04e40e840298576007e00f800f03a20bfc00781d106ca0aec095400f801e0c0c215863b0a7600a40c4836d255e212c3c3800f0606006c8388436801f02a40ca800f106a41bc0c4836d256210aa0cac0a9005202f2054c189003f007c19080090151003e12b86e906f6003c185893505020a3a007c19509160e6c21e822303123114007419586f606241b6819720d60a3c13b82fb0d0643648aa84e726361e8c4238233292d0626683832100520de4835828f0d06006c1bc906b051e10dc0e7830f00024a3c74d929f270e35f410a8fe2830f0c9c90b4183839e00020bdc01f06da0d342794153839206da0a4c14914e5033e5b080cf159d04ce09986cf0d8e38aa099ce450daa38b2092cedf19861b3c3668f04823345c40a1410d8d56341207dca91036a287a070d51701ed02ae0788093824a2a1a040c0f102c901f650b81b51511016626d90de80af46bc6e840519bb2379436b8dec805f030c7c340258122062a000c025012635640008f3700aa015c02c8e8d1e3a3cd40178f3122723ce43658132805f024c6ac80571e3a016479a85db00aa3a340008f370daa1b3c79f912f1e81009605580931ab2061c08c8f39012635640128f3507c23ccc01780ab00023cdc0288f410d8e3cfc3678f3100fa03c400480810e761fb425080fb08d24b5472a40ab82323ce40288f4300fa024c0558f350b9a0f8479980e1056e341491b811281c3024c6ac802f00023cdc0288f410d9e3cc403e81771caa3adc2378105094244dc04040ab812600946ac4051812635640c180e102323ce42e5807d012635640008f37115a32a41f08f33005e130c0428f3f0e76167c33787ed00321284234846f18f602ac34f8e550a4a0d741549267244a12e4086881900a217dc90240e182323ce42e580931ab2000479b88ad195205ec79886d504123cfc7a18f1d0b3e19bc90e80190312)))) (q (q (ReplayFast.packedGroup 6 0x640b783f3012a0b5c17282d90122025c24c8063006e12e40bf813b01ba11b425087eb21e20ef4adf80391ee1037616b82e505b2018c8078f671f42080c06e417f82de08fc622822c827705fc06e813b04163c9c74a8413057e261454e844717ed05fe80b901b082646ac29a8a9c82770374101820b0806104c8d58a9d0ca63e9206ec12b0826037c75780e901ba2b1415f8fa28257261454e844716a100de0b782d900c6019c01e823f0402024424c8e9302ea04ec095846f006d04ae736812b1cad04ee8078f671f42412c82382030582223201bc037077a1eec3df87ed0e5212848078f671f42080c3cd403d8b36164c7b8401982de0824048826b07e60f6404a823f040207f427d82d700ce0b9416c8265027605d415b803d0d6e0554a1080190b62039c14c8632803300640e382b082ab1df40078299122a050a01ec17502de0244135823f040207f41329441007a097209dc09102de025c28780c100c604ec022c4131e1e39dc0229046827726140b58c6f009104ae73c8e5f0582080c51440e78556392a020c2650082039c2d7821081cf08fc0b783e307de039c7af8f5d05522c3c3688f6281cf08fc0b783e3076a0244073900902aa0aa458786d12019039e09d812b07de08fc0b783e301220aa40d782d9161e05d40b38d23056a410473980e71f3d04ee36b812b847e05bc1f183ef20760aa458786d3207d02d66389255016a04aa073c28b040656e2043c0bf01860274172404994562d6c5a381e316a5009e0b7823f004e08b2022c46f02c9009e0b7820902ae07f4289823f055204ec1f483e107b63d14143826500ce197c00491b7002250340c58193004e44c40b082f504fa0114073916901e2193c024800102fe021c2098f89040a35e2043c45924c2322a024c1c10002021c7e28049039a28e2043c59b03ae1dbc3b887d905e211640438c6281cf039c152816b1e910a961368979020e07ba13ec1151a7e3e1c07382a7130a09b42d281351c3e041e0df8976801305bc104865f0bce08fc154813b07d20f842e680670336041c00c8009061a0614898818b097209f415382fb1f0e261417e8978801304ec2e685e700ce05bc104865f020e00641f4819b047e0aa413281930322002425c913104fa0ab417d81b705f105a61258168849f2c2c2238b1082770a94132806702de08fc16c8157097a12ec0fe81f502c231ec09d83ef24aa0bdc0808047049e348c7c389790036354409a88e4827708fc0b782d909760a9470d8265047e05bc16c84bb02ae07f463d85cb02760a9435e867707ea024415a82b306b64a0209dc16f047e04ec16c84bd02ea0fd417bc5a104210a960b7816705b20bb20f5c5f5020d04ce00f879281b304cc06c8e24830308fc0c041e386ca21ca0efc45d047e07ac6918d5712f106b645b9462830308e40f1406782de08240ab81fd03ea0bdc0ab826500ce0a940fa816f041208fc1fe8097030205d415b91fb05fe09740d683a503be0c0c4c2430b8daa1b4c817430580a2105481b90330dae4012181d101035646bc20a8fc883bf077c0d5917885ff05bc16c823f00ce05d425e82b70bae06040ab81f503fa09ac31790bf0006386c94c86bc84bb05bc1fe809702ae07d412e816b0ff509760b787fb02de0ff404b812782ae07d44c282b70d4a07f41328987087e263c0938e81133620d429d947c82d70974049403d82ea060411f8097007a05ac0d688cf29ce050a033c15703ea07f40b7820905ee019c0b7820904ca0bfc0488302817302e44c34303a3f644ea033c2ff012205bc0c6815703ea099403381fd04120bdc1f984b904b50bfe0b7815703ea09940c5819302160bfc92a8d93083e04041818f870ec225e2181c2ff0b4e05bc10482d9047e0f84330921b09750bfe0b7820902ae07d40fe83fd05ef19845038c78854b012c20f4185861a061416c806302ee08fc25e83db236e0a9409d82a303020adc61182a90d7a386c10883fd18f2066c17b82fb1f0e261417ec0011a6a10540bf413581e604d40b242fb8186026c83442f782ae13f417b87b901860be67c3897885ef44fc4bc809f0136350a0e0ccb3147101ee136823f0381012603d8b4c80130124004400f801e0022093c127001104ae095800880c7018c00441f783ee0022058c0b1001106be0d7800885ab0b5400442ef8a4e0022176c96100110bae943800880b30164004425984b2002203fc07f00110ba61ce800885cb49f400442e3a2da002202ec05d001107e60fc800882fb05f400442b7856e002216ec33b00110b6e1fc80088423084400442d98a62002216bc393001108b6116800885a72044004417982f2002213fc27f00110b3e5e08008859b219400442c790ae002215cc7f100110aa69978008853f243400442979a220022149c8c90011030606080088523239c004428f89a60022140cc7d001109e6953800884ef46f40044273a5a60022135d0cd001109968e6800884c31584004425fa336002212bc69d0011095687a800884a343e4004423f8a82002211ec4df001108e629080088467139400442298e1a0022111c543001108563898008841f1c4400442098abe0022100c559001107f6292800883eb148c0044025804a06320f9c3b70066281a09ec6ab027907a6004811502260fec99783fd00e61504210927f03d107c600485230b92) (q (ReplayFast.packedGroup 6 0xb608a802d01ee545c08c40858186010c0cd80c4805b276c4c281e7082e36a2015c2e904ca0244119816700aa0ff492a83fb0972042c0b081f905de00ac262958d034642c4133820702d604d2015c091022a0ba4132823302ce01541fe925507f612e4085816100ce0bbc015802d21623434ac680e112f100b6049840f04cd00ae11982e904ca0adc0b3810b00aa00b41fe9255005634e46d28dbb020a36c4102897880ab0bbc01ec027062500ae119864f00aa00f404285b70d9637a469b82290c664b5414382a71b2e36bc015858f04263c8c0eb40858466015401e85df07f6193c6fb82290c664b54153830d2262021a02ac6cd0dae379a016c2ef0466374c04883fb07fa02346f28d3b1bda1b2c6fa80990d7e019c25c84b307b637cc6ce805522620c4c6de953d041a00b405a9120805b16246d9802d010a1cdc3b6823722b102660488d3b05760b8416f830d1b3a36f47608055239e08346d98779005a1cf2046c08d0466374c04883fb1bc21b1c6f88def0452024469c8da5022a04144ed830d0d7e12e40c281f6811b08cc3688dc4810f36fc69e8def1b3236d42dd842f0426163c40b406d841e0822030c061130a0e9c54e406180c22a9c226898680c310fc220898e807f526c8968311007d017e00a80578106276c82e40458002321a002c0ff14da1a0453a400180ae00140758045001a026403691ef021203bc039800100c20c441354057800a03ac022800d013201b48f7810901de01cc00080bb0ace172402b805f0466062c097813f0795017e10a866680af02ec2f281f2800302ec1ab8c7f00be000464282ef03e5000602f85cb0ace15cc1ab8057006608bc19c833301aa0bcc166869b046606b404380011fe204c444c400180622efc6a886530b223a8c6bd8f8b05920002043cfed00fb00c47c286c71aa1017e05d805f06660b34030c5e90466483a02fc05f00660d5c642859d05de18a202fc357044a3214307928c80af172473d4005808a0d5c02e837b000a0884a3a8057029e529a02bc22106f60b0c0a78ce8808b0d5c022805d0442545c123829b18fd01161ab80eb011a25d408a80a1013e093402b805f07e2011202fc1f30bd1015e1f7827e80a306645fa8c1d0c0e2c42024c2330315011610a8208808306d452a403fa13254ca01ecdd10d96376a01cc2ef0032025400183cd02de08fc16c84bd02ce00de11f820105b20fcc1308e1b0975006600183cd02de08fc16c84bd0976059c4a4400f80fa261a003c8c3131d000e020808f0006001c007816f0bbe0fcc1ec823f040207f416b806705ca0b641328091012e006401b826b007226142a68413007a04d401f8167024d00fe24c8063007e404482686cd244a3fb201fc5df08f61b5c4bc8e6f2046496c105403d812a08fc0b78097212e47249d4944101d24a4201cc0950bbe08fc0b78097020605ac84b91c927525104074805700a100de04b898f153a110455340198c9e1784095844d03a1003e0488ecf02de177c1f983d9012a08fc10081fd09f60b5c03382e50412099436b8f070826195c54e809102de04943fd84b921ee18cc912818d0b5a0aac01c8154800f000c0478041012205bc0038ee30dae3bc2003c00f0bbe05bc1f983d9012a024404b801901fa040c01b800701d21b5c71740379b9e03a471140198bbe05bc11f820103fa13f427d82d700ce0b9410482650122025c4c2801909f23ff480080870cae263c13581350d96401480390f70c66489425c85ad24ba0554287401982de1b5c7e0400f82de025416b806705ca024404b93a901d2003c081898507661b5c27c400f9b9e001e36b8ddc80070104001800f2056019c81a80191eb2165477980911ffe05bc11f820103fa13ec1048265012e126404a803709720634754830b206e18cc073828700723e7410182bf000e1dac0e981d5045e021c6ef400780c21dd43a881c3000e094c0cf81a101d638c201cc16f012206345de8343284100de0b7902f012200dc7ff401982de40bc0488fff003212e401bc6cf207100660b780911ffe063492d830b206d003e0b782d9047e006401f83e9001e12ea00cc3e902de08fc10081fd05b201041328091097612f47fd8f55222231ec0ba8f9b205a0ad41018218800705bc11f808f040207f402082d904ca024404b809500060fa425d8c27097a1a9463d817502ce003c15a894904d600640bd8f008033059413d8e7508de40fa007cc7f0b46009c177921a800702540b782d700ce0b9410482650122025c1f983d900060064135803700d6003c01e80c12752496c0748039008a104c06f4045930a040c6dd8de11bda11b402f403d82de08fc10081fd05ae019c17282650122025c075803d130a02ac7748e0500920c24168403d82de025c1328067008a024401e4037812a05e40b7809104d60fcc01b803d82ea496c12e40399dd23c1436a8f10806f05bc048818d097244ea00cc00302de0fcc04a823f040207f427e84fb00ce08241328091012e0064060818d097200dc12d85ad1eee1a849409081214500de07580370c92086a01bce19118603f40904019800605bc048925b1fa63ed436a8fe2800705bc04a823f040207f427e84fb00ce09940488097003200dc139850f000608b444f8087007202cc155834280730b5c17281430c6645c48ad89db060a261201bc067007a) (ReplayFast.packedGroup 6 0x12c70d83ca80ab0b0c01540498006018201bc4fb02ad00ae001802d062205f498780eb000619240158edb01fa3872015c31102fa00ac001831102fa4c3c07583a1041e49443248027006e51040838e291c821b5471b4037a0d60cc418883a1041e000c3248355004e413c81286d70daa415c82e956328d100d635f8fd71f721b3c7f8402da58a18dc31c8a5880570c441d0810d0053000c0ab81f500c1009e11e802706220a2484c8355027e009411c825f02ae00a464d957517b900a60138311047a04fc11c81570412009485f95af0d7e0032013c23d0006082438b82d90505008624c80ac802739fc0ec849f07d20f8c47f8ede801b0854119817d0026003200ac20f042a04e2006c02102fa34141198281001a064c08d817300ee01d410a823307ea064c140817d041e00fc00a83c100c10056324812901b2069400386ab044e00540d986c1135d0086119913a802701e411182a900c100360be8d0504660b5c0348bdd003a03940ba950f0246045c120820f042a0fbc1f4864505d6018420682a904aa0b9403d80bf048a1b0c94693d900b654cc004821703b6077410c81ed031d002601180568007000c17780131426009c00182ef001a002401080f102d500860098020804f004c00182ef004e284c119820904520b5c177800d001203c400186ab03ea004c4808a93108e1f7483c80290c3e0b6c212808101e60ed422d851d099611da014c23305b207d4177800d001203c400d80bd28362a2c1e0826327ae1232013c01300060bbc509802185de00340a580088027009c0068009002606d49a086ab109e4e2c39888931471004e00182ef001a002484680f12a4a04f418482668007003400182730d7e372c006800902060034004800305de1aac327823304460b1c15482570026008413981ba804309cc35f819f074a433c35581110052132c558886b1515004e015800304e61afc0068009046600b40098020805b00347c380088057000c139800d001202440a3400d85de000c2ae817d001a09cc149802d0625003600182ef0aba05f4006830d023e2a32006c00305de1574119826f143600345558ab714fe241c546400d80060bbc2ae823305b2025c6438a1b02fa0c4c35480c9033608e412b8171103e04fc28185050a5a00942488145245a0a748518363034e1d7c42681b90e0d002611982ef00060024137817d05ea00ac006830d006a0a4c02a8827106a00dc50c8049064a2882024ca930ece4d4201bc00305de08cc137817d005600341868c87019200dc426875f0d7e025c0cd8b93028a01248db8073026101568378037a66228641218da72b3100d61198009012e321c0be802b001a082416c86a903360bbc00181f500fe00b411880b71d8e01cc00891b701ae0024015800d046607d40be830d0412000c03f80af005b1aa4119809703362fc40ae8064801b1aa4119826f190e082404b82ef000618cc00681f5023e0f2403f8a2b08163544a51925507f90036177817d062609cc119826f0c66321c1048097000608042818505001a01fc43e821d023e0f241b08a2b09d63542006c233012e066c00680ef006a050c9fa402b8466082416b82d90d52025c0cd817d04de321c177800304720a7c0b8881f016e00ac2f385e50162197c0a9802d1d820c4c065816303522a4c02483b1211e10e40388a2b1aa21a0c5798bcd179e034c5ca402d847204fc348402b847208cc04b819b190e05c435482d900060a7c40f82570a5a029c064826f07fa55f41da83cd091201cc15e83b1038a03bc0fd8145092243442fd867d06c61aac97d8847109221343e790790fca1d7c2548b9309e213a4375841b162d00260138991005a2614119851f00560d3400482d91b4e35d48d089890cfa25fc09f82e2801300ac01382ef000600240ff829f13250026004827312ed00261b58537069a008c0049093267900b61778983006e00b44bc86ab061221dc4c4813f04b100de0138990805b0784015c2ef1305009e11482d280130c2418089de800708cc13282e90056000c0c98191001212e401383fd0096563412d40278466000c01581930322059c08d82d900aa0ba413281f900ce08fc17780270362348c0db817d0c6649a4133802c80130fec1fa804b05ed000e11982d90056015410482e904ca07e4033823f05de02540018097079a0bb425d8167222235bc35294411c3600dc0048fd103ca177c32f805902d2099c04984f906020c1c1848bc480b30e94061809b04da09245cc834700b205ec76e40598116099c00781650a762ec43838847109241e439692c70db606941018e0e80ab016461383cd000500ae17482650466024401582b7010e09cc02a8e1b07fa3b4c1e54087846607e41328091005607dc96a8209030a0adc35282e900ce0bbc043808d001e024c2208098811b0bbc11981f904ca082401582b70d4a02440fb81850116023408a408b97a209d40ad808a81330adc352823304ca07e4177800f02ca14ec16a899b1b0a3a02046c2330412024401581f7030a0b6411f84bd079a0adc35281570a260ba413281f900ce0bbc93494d7022603240468a1306d62884986883520de1c1c29d8a16811b1a9417a85130a7e24044238849109641e4396872f011a4c345548251080210ec9f086da811b2a4c5438c2f14cd021e016926929ae044c06481971db9))) (q (ReplayFast.packedGroup 6 0x213c39883770aba0024013801192fe15541334009800a00040018012800b08cc000800304ee08cc3548005098a025c0cd8001000607f40198157018a07a414a40058466025c0cd82d902261aa40008003000a08e40b882770066207a002c233012e066c089817d0d5200040018005004a010c0048285236e0a8c03983f51d8e364c690827680131aa40048011012e044c00c8233000a009404b86a90086050c08e952902fa0004089819b05ae005c04282e501de1684189800306fe0a340274017802208cc04b8005004a1aa402181130176271476340118002000c15c400582fa00040028167007900161198097022605142ef8209019205f417a8003002219f400286f3243a48848e881fd00660c3414982010a5a005c1b5801f07160dac3d387ab20ea41bc39681a7143205340544017812e044c0648001000601443b3821e8023025c08986a90022005c13480199b2602c200bc2330002000c13b4011812e044c037817d03360004189815900220404058401381f60594029800e801b0a844bb400b8002000c1698009012e08cc0478091001a0ba42ae82770016099c0098017003204941f482348033441489a80c724361fec16286f30dae3c2200bc98f159e033c796400b801a000c000809705d21574004800b1306005c07d8c1319aa2c4200bc09700020034167800b130600241198091031a000c174855d04ee140c00b8013060e111c1278021179e50941ae83431741005e0008015888e003a005c2d30012025c1198091001a000400182e90aba0b3c0fa84ff0a0209dc1578309002603ec0b285e10996002c807401380263b9a005c2d707d20fbc000800303e20954007945111d500261118001000608cc116400184660002002c0030012526c2cf80270d3100060028001012e024400183a1041e3414005898f002e39749288357002a006a00bc001000a1afc04b800b0046000c00b80830c923fc200bc001012e002c04890bf00360b0c00283a11a0a083c0018097131e005674d8979030627644ee86030bc20292005c01503ea08040008091000a000c00b864900160d5c72e802d0069002e0008091012e088c00b80eb22b60014ac4800b0d7e0de472e8329021e000404883a1000a005c015820f001605b435f8097044603ac17380190b961f8c11d8e348033000404883a1000a002c00b802b041e05b400186bb001206ac0c4400b800202441d080970446005c075915b0076001405f801d0056083c00c8bdd039201ac2e7800a8033000404883a1012e088c00b80eb22b600ec00280bf003a56240158d05041e0634098814307c6440c4a28290802f00141bd8015000202441cc90bf05860e8411181f5012e083c001801704e2038c0c391350baa4324865833f0d36072a00bc005002a000404890bf05860e84280820f0006095414b814117da0e7c35d81ca802b0004006c0970091000600a82a90002006400680171d82000c3b0805680330014000848907f5005e1888054802b00041fd8029005e00341888ec1000a1afc001820900da0e5c018818b1da6006400b80730226050c1e083c5002a339c4764019801a00c4769818b005e08241cb839500da00a489883110a0a140c00080050006440c93f85730ace251493d834500320044478819b013e026c1cf8194803301b4006802f06223b0401480050d7e088c0008003026e0062018c06d005200bc898800d06223b0400286bf044613d427f8001000605dc120807702be05cc8818567128a124400cc3cb00621aa40f48421003100c635f917104da017c01b8030805f088c0148001000a064c0c8811b02e601dc1fd402980020014187819107f60f7424481c880332efc00c400d80020ff2005c94504b500262b59466800300140018029005e00041bc830f0c4205f40c9925100c2073c0058142800300a40178209041e0014001803f0072459c146800d20d6011416781cf044604bc76080010d52108403e8018800341ac001812f1d82001400582cf044617a42b9828d22ce0824107803f00020e7c14b8019237600c44d980368003001400180d100020024016803704763872022c039000600a40178209041e00140de804504723b1c0978101008e01341258014808b000c01c8201044604bc02580490d52011408080c48097000c0cd8060801b00141bd8395001a064201cc029241d00be2e580050006031c2f440298b9a00140148d1b032100a600284af07c2000c036803f052217341888005004a54a48814019843e036c6a88148802b00bc00a400584ca0014001801905d20b740b78c45005205f4354811300ce0c441878e03025a02244a491d1008a00e46a88f8501b61b1c10f403984320c7c7f5403783de35440a881a4800b00e4002804b06220164760830f05ba05bc11f825705b218cc031803713b6016a01bc16f07f601641748c4503361aa4089810107b6031402e80ee800b0164174804b06220b7411f80f1000a095c7c3863319ce011c07480f8800b19f41748e8f00960c3c188805905ba01941cb8395000a00dc0b7823f051e04dc241817701461422032c2790009016e103897880b305bc1fe4057945e28b421f8a36809705bc1fe82e902de06440b3819302fa00dc16e823f000610e4025825b0ff635bc25a8057033a08e409f8181090607ac761809d1c6a374c07a81de80af) (q (ReplayFast.packedGroup 3 0x1c1118014801700240208007001203b452c4007800a002411f80030aba088c07d800727a21d7c426800b26822ea2005c005047e000c11180fb0012001c9e8875f109a50bc2ae4009800a08fc2ae850306ee0024005898327de00343d3909f003626041e3897f0aaa25e2006c005047e4ccc2ae400b800a002c006800901da08fc2ae93ef14f608ac281954902660d241e38a6a801b00241e7800b80062a9c0028009047e33542ae4009800a000c11180fb001e111c002823f0446003c00180fb06ee08cc2ae89832902213c398800901720514006800b03220c340084009800a068411f8223001e000c07d89832902) (ReplayFast.packedGroup 2 0x8233000608b400080050006088c00382cb12ed001e00280030012192411180eb047e08cc2ae850109ea13fc003898f0106002c00781bf087e390c71b89850e2e132c15789888017001400489c7000f001400180090c92088c07580070016033431c8e07000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35819 : (runProg 6 (evenMask 217) (s35819,get4 s35819 0) p35819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7692,(R u1 Z3 1)⟩,⟨Z988,(R Z4881 u103 103),Z988,Z988⟩,⟨(R u45 Z1873 45),Z5688,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,(R Z7073 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4130 u14 14) u78 78),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1293 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2164,(R (R Z6188 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u60 Z2958 60),(R Z7298 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u40 Z366 40),Z4334,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u60 Z1422 60),Z5247,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z7458 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4756 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1591 93),Z5448,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3530,(R (R Z7567 u24 24) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7723,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R Z5791 u103 103),Z1969,Z1969⟩,⟨Z2777,(R (R Z7116 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4157 u14 14) u78 78) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1344,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1344,Z1344⟩,⟨Z2204,(R Z6342 u80 80),Z2204,Z2204⟩,⟨Z2997,(R (R Z7336 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),(R Z4438 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R Z5290 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z7491,Z3318,Z3318⟩⟩,⟨⟨Z729,Z4777,Z729,Z729⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5534 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,Z7612,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7784,(R u65 Z65 65)⟩,⟨Z1131,(R (R Z5091 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u40 Z2034 40),Z5848,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2820,Z7167,Z2820,Z2820⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4176 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1369,(R Z5194 u84 84),Z1369,Z1369⟩,⟨Z2239,Z6436,Z2239,Z2239⟩,⟨(R Z3049 u124 124),(R Z7408 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z505,(R Z4524 u103 103),Z505,Z505⟩,⟨(R u93 Z1497 93),(R Z5345 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6734,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,(R (R Z7510 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4808,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1749 100),Z5573,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2588 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3642,(R (R Z7645 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),(R (R Z5111 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,(R (R Z7227 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z340,Z4248,Z340,Z340⟩,⟨Z1396,Z5223,Z1396,Z1396⟩,⟨(R u76 Z2281 76),(R (R Z6478 u24 24) u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4633 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1552 u78 78),(R (R Z5393 u84 84) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6803,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3467,Z7535,Z3467,Z3467⟩⟩,⟨⟨(R Z931 u84 84),(R Z4841 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1847 100),(R Z5626 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u60 Z2646 60),Z7016,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3716,(R (R Z7674 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7698,(R u1 Z18 1)⟩,⟨Z997,(R (R (R Z5057 u14 14) u78 78) u84 84),Z997,Z997⟩,⟨(R u109 Z1917 109),(R Z5717 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R (R Z7083 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4138 u14 14) u78 78),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1316,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1316,Z1316⟩,⟨Z2180,(R (R Z6248 u24 24) u88 88),Z2180,Z2180⟩,⟨Z2964,(R Z7305 u80 80),Z2964,Z2964⟩⟩,⟨⟨Z380,Z4362,Z380,Z380⟩,⟨(R u60 Z1431 60),Z5256,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2323 109),Z6632,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7470 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4761 u14 14) u78 78),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1627 u24 24),Z5479,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3542,(R (R Z7573 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7732 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u104 104),Z5798,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2781,Z7124,Z2781,Z2781⟩⟩,⟨⟨Z257,(R (R Z4162 u14 14) u78 78),Z257,Z257⟩,⟨Z1349,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1349,Z1349⟩,⟨Z2215,(R (R Z6354 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7356,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z459,Z4454,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5301,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6693,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,Z7496,Z3328,Z3328⟩⟩,⟨⟨Z767,(R Z4785 u84 84),Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5538,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6943 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,(R Z7622 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7820,(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R Z5096 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2044 40),(R (R Z5984 u24 24) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7174,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z300,(R Z4190 u84 84),Z300,Z300⟩,⟨Z1380,(R (R Z5200 u84 84) u103 103),Z1380,Z1380⟩,⟨Z2243,(R (R Z6452 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u60 Z3056 60),(R Z7412 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z530,Z4536,Z530,Z530⟩,⟨(R u29 Z1501 29),(R Z5357 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6746,Z2435,Z2435⟩,⟨Z3395,Z7516,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4814,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5590 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,(R (R Z7649 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7236 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4266 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,(R Z7438 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z550,Z4651,Z550,Z550⟩,⟨(R u29 Z1556 29),(R Z5403 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3473,Z7548,Z3473,Z3473⟩⟩,⟨⟨Z936,(R Z4851 u103 103),Z936,Z936⟩,⟨(R u100 Z1854 100),Z5643,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7021 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3725,(R (R Z7678 u24 24) u88 88),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7713,(R u65 Z22 65)⟩,⟨Z1004,(R (R Z5061 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1930,(R Z5727 u103 103),Z1930,Z1930⟩,⟨Z2768,(R (R Z7095 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4143 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1327,(R (R Z5144 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2185,(R (R (R Z6302 u24 24) u80 80) u88 88),Z2185,Z2185⟩,⟨Z2982,Z7310,Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4378,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u76 Z1451 76),Z5264,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2328 109),Z6648,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3306,(R Z7476 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4766 u14 14) u78 78),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5499,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6883 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7749,(R u1 Z41 1)⟩,⟨Z1101,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1101,Z1101⟩,⟨(R u40 Z1978 40),(R Z5817 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2785,Z7131,Z2785,Z2785⟩⟩,⟨⟨Z276,(R (R Z4167 u14 14) u78 78),Z276,Z276⟩,⟨Z1355,(R (R Z5176 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2225,Z6368,Z2225,Z2225⟩,⟨(R u63 Z3012 63),Z7386,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4472,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),(R Z5322 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),(R Z6712 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3339,(R (R Z7501 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z774 u80 80),(R Z4794 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5555,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6953,Z2574,Z2574⟩,⟨Z3619,(R (R Z7633 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3978 u14 14) u78 78),Z7830,Z88⟩,⟨(R Z1147 u88 88),(R (R Z5102 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6004,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2841,(R Z7195 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z310,Z4220,Z310,Z310⟩,⟨Z1385,(R Z5206 u84 84),Z1385,Z1385⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z6460 u24 24) u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u60 Z3066 60),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4590 u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2458 u64 64),(R Z6782 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨Z900,Z4819,Z900,Z900⟩,⟨(R Z1786 u36 36),Z5601,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2612 113),Z6985,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z6114,Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z7246,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,(R (R Z4284 u84 84) u103 103),Z353,Z353⟩,⟨Z1411,Z5235,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7446 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4679,Z557,Z557⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5425,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩,⟨⟨Z960,(R Z4868 u103 103),Z960,Z960⟩,⟨(R u100 Z1864 100),Z5657,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2713 113),(R Z7026 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3733,(R (R Z7683 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,Z7719,(R u65 Z26 65)⟩,⟨(R Z1011 u24 24),(R (R Z5066 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1943,Z5734,Z1943,Z1943⟩,⟨Z2773,(R (R Z7112 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4148 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,(R (R Z5159 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2189,(R Z6326 u80 80),Z2189,Z2189⟩,⟨(R Z2993 u124 124),Z7316,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4414,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z5285 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z6664,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4772,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5521,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6915,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3589,(R Z7587 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7757,(R u1 Z45 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1996,(R Z5828 u103 103),Z1996,Z1996⟩,⟨(R u63 Z2796 63),Z7155,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z286,(R (R Z4171 u14 14) u78 78),Z286,Z286⟩,⟨Z1359,(R (R Z5183 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2235,(R (R Z6404 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3045,(R Z7400 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z495,Z4506,Z495,Z495⟩,⟨(R u93 Z1493 93),(R Z5334 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6725,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,(R (R Z7506 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z787,Z4802,Z787,Z787⟩,⟨(R Z1734 u36 36),(R Z5562 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3635,(R (R Z7639 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u84 84),Z7840,(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6021,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7211,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z329,Z4234,Z329,Z329⟩,⟨Z1391,(R Z5214 u103 103),Z1391,Z1391⟩,⟨(R u100 Z2273 100),(R (R Z6472 u24 24) u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7429 u24 24) u80 80) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4623 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1530 93),(R Z5386 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6794 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3462,Z7525,Z3462,Z3462⟩⟩,⟨⟨Z908,(R Z4830 u103 103),Z908,Z908⟩,⟨(R u100 Z1799 100),Z5619,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2616 113),Z6989,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,(R (R Z7670 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4123 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z6146,Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z7281,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z358,Z4314,Z358,Z358⟩,⟨Z1415,Z5240,Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R Z6532 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3199,(R (R Z7452 u64 64) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z7560 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z983 u84 84),Z4874,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1868 100),Z5673,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2731,(R (R Z7041 u24 24) u88 88),Z2731,Z2731⟩,⟨Z3741,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7693,(R u1 Z5 1)⟩,⟨Z991,Z4887,Z991,Z991⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨Z2749,(R Z7075 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4132 u14 14) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1299 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z6216,Z2171,Z2171⟩,⟨(R u60 Z2959 60),(R Z7300 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u40 Z368 40),Z4336,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1424,Z5251,Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7459 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4757 u14 14) u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1593 93),Z5449,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2520 113),Z6833,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3531,(R (R Z7568 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7724,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1970,(R Z5792 u103 103),Z1970,Z1970⟩,⟨Z2778,Z7118,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1345,Z1345⟩,⟨Z2209,(R Z6344 u80 80),Z2209,Z2209⟩,⟨(R Z2998 u124 124),(R (R Z7339 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5292,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6688 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨Z747,Z4780,Z747,Z747⟩,⟨(R (R Z1658 u80 80) u88 88),Z5535,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6936 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,Z7618,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7785,(R u65 Z66 65)⟩,⟨Z1140,(R (R Z5093 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u40 Z2038 40),Z5864,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7169 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4182 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R Z5195 u84 84),Z1370,Z1370⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7409 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4526,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),(R Z5347 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4809,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1751 100),Z5577,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2589 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,(R (R Z7646 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1174,(R (R Z5113 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u109 Z2122 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u104 104),(R (R Z7229 u24 24) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z343,(R Z4254 u84 84),Z343,Z343⟩,⟨Z1401,Z5224,Z1401,Z1401⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z6480 u24 24) u88 88),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7434 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4636 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1553,(R (R Z5395 u84 84) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6805 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3469,Z7536,Z3469,Z3469⟩⟩,⟨⟨(R Z932 u84 84),Z4842,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5627 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2651 u36 36),Z7017,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3718,(R (R Z7675 u24 24) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7699,(R u65 Z19 65)⟩,⟨Z998,(R (R Z5058 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1920 u103 103),Z5720,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2762,Z7084,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4139 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1321,(R (R Z5141 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2182,Z6270,Z2182,Z2182⟩,⟨Z2965,Z7307,Z2965,Z2965⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4370,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1440,(R Z5260 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6636,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7471 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4762 u14 14) u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5486 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z6871,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3543,(R (R Z7574 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7735,(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1974 u104 104),Z5802,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2782,Z7125,Z2782,Z2782⟩⟩,⟨⟨Z263,(R (R Z4163 u14 14) u78 78),Z263,Z263⟩,⟨Z1352,(R (R Z5172 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2220,(R (R Z6356 u24 24) u88 88),Z2220,Z2220⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7364,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z469,Z4462,Z469,Z469⟩,⟨(R u93 Z1486 93),Z5303,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z6694,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,Z7498,Z3331,Z3331⟩⟩,⟨⟨(R Z771 u80 80),(R Z4788 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,Z7628,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7821,(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R Z5097 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2045 40),Z5988,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7188 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z302,Z4206,Z302,Z302⟩,⟨Z1382,(R Z5201 u84 84),Z1382,Z1382⟩,⟨(R u60 Z2245 60),(R (R Z6454 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3060 60),(R Z7417 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z531,Z4539,Z531,Z531⟩,⟨(R u29 Z1502 29),(R Z5358 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u40 Z2446 40),(R Z6779 u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3412,Z7517,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4815,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5593,Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,Z6096,Z2145,Z2145⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4277 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7441 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4652,Z551,Z551⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5408 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7549,Z3488,Z3488⟩⟩,⟨⟨Z941,Z4852,Z941,Z941⟩,⟨(R u100 Z1858 100),Z5645,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2682 49),Z7022,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3726,(R (R Z7679 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,Z7715,(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5062 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u40 Z1936 40),(R Z5728 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2769,Z7103,Z2769,Z2769⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4144 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1328,(R (R Z5146 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2186,(R (R (R Z6304 u24 24) u80 80) u88 88),Z2186,Z2186⟩,⟨Z2989,Z7313,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4386,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5277 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,(R Z6649 u64 64),Z2329,Z2329⟩,⟨Z3310,(R (R Z7478 u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4768 u84 84),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5501,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6886 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3572,Z7582,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7751,(R u1 Z42 1)⟩,⟨Z1102,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1102,Z1102⟩,⟨(R u40 Z1983 40),(R Z5821 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2786,Z7138,Z2786,Z2786⟩⟩,⟨⟨Z277,(R (R Z4168 u14 14) u78 78),Z277,Z277⟩,⟨Z1356,(R (R Z5178 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2229,Z6374,Z2229,Z2229⟩,⟨(R u63 Z3016 63),Z7395,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4492,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1490 93),(R Z5323 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6716 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3341,(R (R Z7502 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z776,(R Z4795 u84 84),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5559 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6956,Z2575,Z2575⟩,⟨Z3620,(R (R Z7636 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3979 u14 14) u78 78),(R Z7831 u64 64),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z5103 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6008,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u40 Z2843 40),(R Z7199 u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z320,(R Z4223 u103 103),Z320,Z320⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨Z2269,(R (R Z6466 u24 24) u88 88),Z2269,Z2269⟩,⟨(R u60 Z3067 60),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4592 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5383 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R Z6787 u80 80),Z2467,Z2467⟩,⟨Z3424,(R Z7521 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z905,Z4822,Z905,Z905⟩,⟨(R Z1787 u36 36),Z5603,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2613 113),Z6986,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,(R (R Z7667 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R (R Z5123 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2155,Z6118,Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z7259,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,(R Z4293 u84 84),Z354,Z354⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u61 61),Z6516,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3195,(R Z7447 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z564,Z4688,Z564,Z564⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z7553,Z3496,Z3496⟩⟩,⟨⟨Z979,Z4869,Z979,Z979⟩,⟨(R (R u100 Z1865 100) u104 104),Z5658,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2714 113),Z7028,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3735,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7720,(R u65 Z27 65)⟩,⟨Z1042,(R (R Z5067 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1949,Z5736,Z1949,Z1949⟩,⟨Z2774,(R (R Z7113 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4154 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R (R Z5160 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2197,(R Z6328 u80 80),Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z7317,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),(R Z5286 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z6668,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3314 u127 127),(R (R Z7487 u64 64) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4773,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),Z5526,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z7776,(R u65 Z62 65)⟩,⟨(R Z1117 u24 24),(R (R Z5088 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2003,Z5839,Z2003,Z2003⟩,⟨(R u63 Z2807 63),Z7156,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z289,(R (R Z4172 u14 14) u78 78),Z289,Z289⟩,⟨Z1360,(R (R Z5185 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7402 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4507,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1494 93),(R Z5335 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6728,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3355,(R (R Z7507 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z797,Z4804,Z797,Z797⟩,⟨(R Z1735 u36 36),(R Z5564 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z6965,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,(R (R Z7640 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,(R Z7842 u64 64),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),(R (R Z5108 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2084 45),Z6024,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z7212,Z2867,Z2867⟩⟩,⟨⟨Z331,Z4236,Z331,Z331⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨(R u76 Z2275 76),(R (R Z6474 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7430 u24 24) u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4624 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1531 93),(R Z5388 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z6795,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3463,(R Z7530 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z926,Z4831,Z926,Z926⟩,⟨(R u100 Z1800 100),Z5620,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2617 113),Z6990,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3707,(R (R Z7671 u24 24) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4124 u14 14) u78 78),Z139,Z139⟩,⟨(R u93 Z1286 93),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6156,Z2159,Z2159⟩,⟨Z2942,(R Z7293 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u40 Z360 40),Z4318,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u60 Z1417 60),Z5241,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z6536,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,(R Z7454 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4753 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7562,Z3506,Z3506⟩⟩,⟨⟨(R Z984 u84 84),(R Z4876 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5675,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2734,Z7046,Z2734,Z2734⟩,⟨Z3756,Z7688,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7694,(R u1 Z8 1)⟩,⟨Z992,Z4894,Z992,Z992⟩,⟨(R u109 Z1905 109),Z5694,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z7076 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4134 u14 14) u78 78),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1304,(R (R Z5136 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2176,Z6242,Z2176,Z2176⟩,⟨(R u60 Z2960 60),(R Z7301 u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4340 u103 103),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u60 Z1426 60),Z5252,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2321 109),Z6592,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7468 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4759 u14 14) u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1606,(R Z5456 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,(R (R Z7571 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7728,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),(R Z5794 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2779,Z7121,Z2779,Z2779⟩⟩,⟨⟨Z244,(R (R (R Z4159 u14 14) u78 78) u103 103),Z244,Z244⟩,⟨Z1347,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1347,Z1347⟩,⟨Z2210,(R (R Z6346 u64 64) u80 80),Z2210,Z2210⟩,⟨Z2999,(R (R Z7341 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z452 65),Z4444,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5296,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2358 109),Z6690,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨Z748,Z4782,Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6940 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z7619,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7794,(R u65 Z67 65)⟩,⟨Z1141,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1141,Z1141⟩,⟨(R u40 Z2039 40),(R Z5970 u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2835 u127 127),Z7170,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4183 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1374,(R Z5196 u84 84),Z1374,Z1374⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u60 Z3054 60),(R (R Z7410 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z512,Z4528,Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z5350 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6737,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4811,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1752 100),Z5587,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2590 49),(R (R Z6975 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3645,(R (R Z7647 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z5115 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7231 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z347,(R Z4258 u84 84),Z347,Z347⟩,⟨Z1404,Z5226,Z1404,Z1404⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z6482 u24 24) u88 88),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7435 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4643 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),(R Z5399 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3470,Z7537,Z3470,Z3470⟩⟩,⟨⟨(R Z933 u84 84),Z4847,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1852 100),(R Z5630 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2660 100),Z7019,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3719,(R (R Z7676 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7702,(R u65 Z20 65)⟩,⟨Z999,(R (R Z5059 u14 14) u78 78),Z999,Z999⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2763,Z7089,Z2763,Z2763⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4140 u14 14) u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1322,(R (R Z5142 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2183,(R Z6294 u80 80),Z2183,Z2183⟩,⟨Z2978,(R (R Z7308 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4374,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u76 Z1442 76),Z5261,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2325 109),Z6644,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3304,(R (R Z7473 u64 64) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4763 u14 14) u78 78),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1629 u64 64),Z5492,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6873 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,(R (R Z7575 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7738,(R u1 Z38 1)⟩,⟨Z1091,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1091,Z1091⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,⟨Z2783,Z7126,Z2783,Z2783⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4164 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1353,(R (R Z5173 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7377,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z479,Z4464,Z479,Z479⟩,⟨(R u93 Z1487 93),(R Z5316 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6696,Z2382,Z2382⟩,⟨Z3333,Z7499,Z3333,Z3333⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4791 u84 84) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5552,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,Z7630,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z7824,(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R Z5098 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2046 40),Z5996,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7190 u24 24) u80 80) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z308,Z4208,Z308,Z308⟩,⟨Z1383,(R Z5203 u84 84),Z1383,Z1383⟩,⟨(R u60 Z2248 60),(R (R Z6456 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),(R (R Z7422 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4546,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),(R Z5364 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u40 Z2450 40),(R Z6780 u80 80),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3413,Z7518,Z3413,Z3413⟩⟩,⟨⟨Z883,Z4817,Z883,Z883⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3668,(R (R Z7653 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R (R Z5120 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R Z6097 u64 64),Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7242,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4280 u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1409,Z5231,Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7442 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z554,Z4666,Z554,Z554⟩,⟨(R u29 Z1564 29),(R Z5413 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,Z7550,Z3489,Z3489⟩⟩,⟨⟨Z957,Z4854,Z957,Z957⟩,⟨(R u100 Z1859 100),Z5648,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2693 49),Z7024,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3729,(R (R Z7680 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7716,(R u65 Z24 65)⟩,⟨Z1009,(R (R Z5064 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u40 Z1937 40),(R Z5730 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2770,(R (R Z7107 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4146 u14 14) u78 78),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1329,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1329,Z1329⟩,⟨Z2187,(R Z6308 u80 80),Z2187,Z2187⟩,⟨Z2990,Z7314,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4402,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z5278,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7480 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z618,Z4769,Z618,Z618⟩,⟨Z1639,Z5510,Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z7583,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,Z7754,(R u1 Z43 1)⟩,⟨Z1112,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1112,Z1112⟩,⟨(R u40 Z1984 40),(R Z5823 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2787,Z7152,Z2787,Z2787⟩⟩,⟨⟨Z283,(R (R Z4169 u14 14) u78 78),Z283,Z283⟩,⟨Z1357,(R (R Z5179 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2231,Z6390,Z2231,Z2231⟩,⟨(R u63 Z3018 63),(R Z7398 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4494,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),(R Z5325 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R (R Z7503 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z785,(R Z4797 u84 84),Z785,Z785⟩,⟨Z1712,(R Z5560 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6957,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3632,(R (R Z7637 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3980 u14 14) u78 78),(R Z7832 u64 64),(R u1 Z90 1)⟩,⟨Z1161,(R (R Z5104 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6016,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u40 Z2846 40),(R (R Z7203 u24 24) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z325,(R Z4224 u103 103),Z325,Z325⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R u100 Z2270 100),(R (R Z6468 u24 24) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3068 60),(R (R (R Z7427 u24 24) u80 80) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4596,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),(R Z5384 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R (R Z6792 u64 64) u80 80),Z2473,Z2473⟩,⟨Z3427,Z7522,Z3427,Z3427⟩⟩,⟨⟨Z906,Z4824,Z906,Z906⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2614 113),Z6987,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,(R (R Z7668 u24 24) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5125 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2156,(R (R Z6122 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7262,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z355,(R Z4299 u84 84),Z355,Z355⟩,⟨Z1413,Z5238,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6520,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3197,(R Z7448 u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z593 76),Z4702,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5432,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2513 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7554,Z3498,Z3498⟩⟩,⟨⟨Z980,Z4871,Z980,Z980⟩,⟨(R (R u100 Z1866 100) u104 104),Z5659,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2719 113),Z7034,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3737,(R (R Z7685 u24 24) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,Z7721,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z5068 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1960,Z5739,Z1960,Z1960⟩,⟨Z2775,(R (R Z7114 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4155 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z5161 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2198,(R Z6338 u80 80),Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z7318,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R Z5287 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R Z6672 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7489 u24 24) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4775,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),Z5527,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z6929,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3593,Z7591,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7778,(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R (R Z5089 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z2032 40),Z5843,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2810,Z7158,Z2810,Z2810⟩⟩,⟨⟨Z292,(R (R Z4174 u14 14) u78 78),Z292,Z292⟩,⟨Z1362,(R (R Z5188 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7404 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4518,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),(R Z5343 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z6729,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R (R Z7508 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R Z798 u12 12) u14 14),(R Z4805 u103 103),(R (R Z798 u12 12) u14 14),(R (R Z798 u12 12) u14 14)⟩,⟨(R Z1736 u36 36),Z5567,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2586 49),Z6968,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3639,(R (R Z7641 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,Z7849,(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),(R (R Z5109 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2110 109),Z6036,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,Z7213,Z2868,Z2868⟩⟩,⟨⟨Z332,Z4239,Z332,Z332⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6476 u24 24) u88 88),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7431 u24 24) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4627 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1533 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6800,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3464,Z7532,Z3464,Z3464⟩⟩,⟨⟨Z927,Z4836,Z927,Z927⟩,⟨(R Z1817 u103 103),Z5621,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6994,Z2626,Z2626⟩,⟨Z3708,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4126 u14 14) u78 78) u84 84),Z141,Z141⟩,⟨(R u93 Z1287 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z6178,Z2161,Z2161⟩,⟨Z2946,(R (R (R Z7295 u24 24) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u40 Z362 40),Z4322,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1418,Z5242,Z1418,Z1418⟩,⟨(R u109 Z2317 109),Z6548,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R Z7455 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4754 u14 14) u78 78),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1582 93),Z5439,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3512,Z7564,Z3512,Z3512⟩⟩,⟨⟨(R Z985 u84 84),(R Z4877 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5681 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2736,(R (R Z7056 u24 24) u88 88),Z2736,Z2736⟩,⟨Z3758,Z7690,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,Z7695,(R u1 Z9 1)⟩,⟨Z993,Z4899,Z993,Z993⟩,⟨(R u109 Z1906 109),Z5698,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2753,(R Z7078 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4135 u14 14) u78 78),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1307,(R (R Z5139 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2177,(R (R Z6246 u24 24) u88 88),Z2177,Z2177⟩,⟨(R u60 Z2962 60),(R Z7304 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z374 u24 24),Z4350,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u60 Z1428 60),Z5253,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2322 109),(R Z6597 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7469 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1612,Z5476,Z1612,Z1612⟩,⟨Z2522,(R Z6838 u64 64),Z2522,Z2522⟩,⟨Z3540,(R (R Z7572 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z7730,Z35⟩,⟨(R u93 Z1082 93),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u104 104),Z5797,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2780,Z7122,Z2780,Z2780⟩⟩,⟨⟨Z247,(R (R (R Z4160 u14 14) u78 78) u103 103),Z247,Z247⟩,⟨Z1348,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨Z2212,(R (R Z6348 u64 64) u80 80),Z2212,Z2212⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6692,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨Z750,(R Z4784 u84 84),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6941 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,Z7620,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7818,(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z5095 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2040 40),(R (R Z5982 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2836 u103 103),(R Z7172 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4184 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1375,(R Z5197 u84 84),Z1375,Z1375⟩,⟨Z2242,(R (R Z6450 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u60 Z3055 60),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z524,Z4532,Z524,Z524⟩,⟨Z1500,(R Z5354 u84 84),Z1500,Z1500⟩,⟨(R (R Z2433 u103 103) u127 127),Z6742,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3386,Z7515,Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1753 100),Z5589,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2591 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3647,(R (R Z7648 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z5116 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2133,Z6080,Z2133,Z2133⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7235 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4262 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1406,Z5228,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7437 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4644 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),(R Z5401 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6807,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3471,Z7546,Z3471,Z3471⟩⟩,⟨⟨Z934,Z4850,Z934,Z934⟩,⟨(R u100 Z1853 100),Z5633,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2666 100),Z7020,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3722,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7712,(R u65 Z21 65)⟩,⟨Z1003,(R (R Z5060 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u40 Z1925 40),(R Z5725 u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2764,Z7092,Z2764,Z2764⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4142 u14 14) u78 78),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1323,(R (R Z5143 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2184,(R Z6298 u80 80),Z2184,Z2184⟩,⟨Z2979,Z7309,Z2979,Z2979⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4375,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u76 Z1445 76),Z5263,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2326 109),Z6645,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3305,(R Z7474 u80 80),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4764 u14 14) u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5495,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6879,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,(R (R Z7576 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7748,(R u1 Z39 1)⟩,⟨Z1095,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z1095,Z1095⟩,⟨(R Z1976 u104 104),Z5809,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2784,Z7130,Z2784,Z2784⟩⟩,⟨⟨Z270,(R (R Z4166 u14 14) u78 78),Z270,Z270⟩,⟨Z1354,(R (R Z5174 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u60 Z3009 60),Z7383,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4470,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R Z5318 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6704,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,(R Z7500 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z773 u80 80),(R Z4792 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5554,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6952,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,(R Z7632 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z7828,Z87⟩,⟨Z1146,(R (R Z5100 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u40 Z2050 40),Z6002,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2840,(R Z7192 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z309,Z4210,Z309,Z309⟩,⟨Z1384,(R Z5204 u84 84),Z1384,Z1384⟩,⟨(R u60 Z2254 60),(R (R Z6458 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3062 60),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4548,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),(R Z5368 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u40 Z2453 40),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3417,Z7519,Z3417,Z3417⟩⟩,⟨⟨Z894,(R Z4818 u103 103),Z894,Z894⟩,⟨Z1783,(R Z5600 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2605 113),Z6982,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,(R (R Z7658 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4020 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R Z6100 u64 64),Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7243,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4282 u84 84) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1410,Z5233,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7443 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4668,Z555,Z555⟩,⟨(R u29 Z1565 29),(R Z5423 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6817 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R Z7551 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z959,Z4857,Z959,Z959⟩,⟨(R u100 Z1860 100),Z5654,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2708 113),Z7025,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3732,(R (R Z7682 u24 24) u88 88),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7718,(R u65 Z25 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u40 Z1940 40),Z5732,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2772,(R (R Z7108 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4147 u14 14) u78 78),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1330,(R (R Z5158 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2188,(R Z6322 u80 80),Z2188,Z2188⟩,⟨Z2991,Z7315,Z2991,Z2991⟩⟩,⟨⟨Z406,Z4407,Z406,Z406⟩,⟨(R u29 Z1469 29),Z5283,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7484 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4771,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1645,Z5516,Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z6910,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3579,Z7586,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7756,(R u1 Z44 1)⟩,⟨Z1114,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1114,Z1114⟩,⟨(R u40 Z1987 40),(R Z5824 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u63 Z2795 63),Z7154,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z285,(R (R Z4170 u14 14) u78 78),Z285,Z285⟩,⟨Z1358,(R (R Z5181 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2232,(R (R Z6402 u24 24) u88 88),Z2232,Z2232⟩,⟨Z3041,(R (R (R Z7399 u24 24) u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z489 76),Z4498,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6724,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3352,(R (R Z7505 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z786,Z4799,Z786,Z786⟩,⟨(R Z1733 u36 36),(R Z5561 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2577 49),(R Z6958 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3633,(R (R Z7638 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,Z7838,(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5106 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6020,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u40 Z2852 40),Z7209,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨(R u76 Z2272 76),(R (R Z6470 u24 24) u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u60 Z3072 60),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4608,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1528 93),(R Z5385 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),Z6793,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3460,Z7524,Z3460,Z3460⟩⟩,⟨⟨Z907,Z4827,Z907,Z907⟩,⟨(R Z1789 u36 36),Z5618,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2615 113),Z6988,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,(R (R Z7669 u24 24) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4122 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,(R (R Z6124 u24 24) u88 88),Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z7278,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4306 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1414,(R Z5239 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6524,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3198,(R Z7450 u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4751 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5434,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2514 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,Z7555,Z3503,Z3503⟩⟩,⟨⟨Z982,Z4872,Z982,Z982⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5672 u103 103),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2726 113),(R Z7036 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3739,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R Z7722 u64 64),(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),(R (R Z5069 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1967,(R Z5789 u103 103),Z1967,Z1967⟩,⟨Z2776,(R (R Z7115 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4156 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5163 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2199,(R Z6340 u80 80),Z2199,Z2199⟩,⟨(R Z2996 u124 124),(R (R Z7334 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),(R Z5288 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3316 u124 124),Z7490,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z724,(R Z4776 u103 103),Z724,Z724⟩,⟨(R (R Z1656 u80 80) u88 88),Z5533,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6930,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3594,Z7599,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7779,(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5090 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u40 Z2033 40),Z5845,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2817,Z7160,Z2817,Z2817⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4175 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1368,(R Z5193 u84 84),Z1368,Z1368⟩,⟨Z2238,Z6432,Z2238,Z2238⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7405 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4520,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6733 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3359,(R (R Z7509 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R (R Z799 u12 12) u14 14),Z4806,(R (R Z799 u12 12) u14 14),(R (R Z799 u12 12) u14 14)⟩,⟨Z1737,Z5572,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6969,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3641,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3995,(R Z7851 u64 64),(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),(R (R Z5110 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,Z7221,Z2871,Z2871⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨(R u100 Z2279 100),(R (R Z6477 u24 24) u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7432 u24 24) u80 80) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4628 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6801,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3465,Z7533,Z3465,Z3465⟩⟩,⟨⟨(R Z930 u84 84),Z4838,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1846 100),Z5623,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2628,Z6995,Z2628,Z2628⟩,⟨Z3710,(R (R Z7673 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2162,(R (R Z6186 u24 24) u88 88),Z2162,Z2162⟩,⟨Z2953,(R Z7296 u80 80),Z2953,Z2953⟩⟩,⟨⟨Z364,Z4326,Z364,Z364⟩,⟨(R u60 Z1420 60),Z5245,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,(R Z7457 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4755 u14 14) u78 78),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,(R Z7565 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R Z986 u84 84),(R Z4879 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1871,(R Z5682 u103 103),Z1871,Z1871⟩,⟨Z2744,(R (R (R Z7070 u24 24) u80 80) u88 88),Z2744,Z2744⟩,⟨Z3759,Z7691,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35819 ok35819)
