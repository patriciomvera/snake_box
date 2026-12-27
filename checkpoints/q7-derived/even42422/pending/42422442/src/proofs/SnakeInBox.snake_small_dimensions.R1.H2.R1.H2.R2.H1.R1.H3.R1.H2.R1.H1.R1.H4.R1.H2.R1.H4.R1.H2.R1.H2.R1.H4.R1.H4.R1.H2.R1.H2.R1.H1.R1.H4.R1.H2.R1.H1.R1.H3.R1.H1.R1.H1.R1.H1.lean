import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 6494001593950499291158) (lf 4362592303) (lf 4362592303)) (lf 13282128667113555558440)) (node (node (lf 79791760605864921497911300) (lf 6420241635954756255760) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 130857453863016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114783927)) (node (node (lf 95667109314694) (lf 9371756720948718764056) (lf 95667109314694) (lf 95667109314694)) (node (lf 3288670225) (lf 5534689829625983565832) (lf 3288670225) (lf 3288670225)) (node (lf 5704933397) (lf 107764488110136) (lf 5704933397) (lf 5704933397)) (lf 3473695)) (node (node (lf 1677910035) (lf 7822320292945868685340) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 96766418878476) (lf 100617327796375) (lf 100617327796375)) (lf 14832738461) (lf 3514795))) (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 9371909854331165917228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 91270471270436) (lf 1581121) (lf 1581121)) (lf 130307430383788)) (node (node (lf 900803498022609028) (lf 7822239221555506102288) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 9371900852629469298742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 8560172045895129923620) (lf 128106595131529) (lf 128106595131529)) (lf 16443580601)) (node (node (lf 79724123619464) (lf 9371864807339775852568) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 127552476479496) (lf 12282388627) (lf 12282388627)) (node (lf 5839052823) (lf 8707908146763358076998) (lf 5839052823) (lf 5839052823)) (lf 3506479)) (node (node (lf 963853893275631750) (lf 1008900880973791272) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558569) (lf 129751902421006) (lf 35737953558569) (lf 35737953558569)) (lf 1990887) (lf 3187075))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 9371810776238875213870) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 130853024677926) (lf 680003) (lf 680003)) (lf 7315726385)) (node (node (lf 112709673787531) (lf 123154966773776) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458762415) (lf 9371900858127027437632) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285601153092) (lf 101166210285606) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17047486656)) (node (node (lf 29139004497941) (lf 6420241642551826022428) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 7231916385199915925512) (lf 99517816152213) (lf 99517816152213)) (lf 5839167513) (lf 3178821)) (node (node (lf 101715094462613) (lf 900819985864507432) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 96766955749396) (lf 12416622745) (lf 12416622745)) (lf 7852564517) (lf 13087473688))) (node (node (node (lf 2617434119) (lf 6715317483540607893520) (lf 2617434119) (lf 2617434119)) (node (lf 89464347826477860678565896) (lf 8264961099116549947444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111747289221) (lf 135252279214136) (lf 117111747289221) (lf 117111747289221)) (lf 16443547861)) (node (node (lf 7527046280383705464964) (lf 8264916047727113371672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 9371900864724097204300) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449698319) (lf 9002839867066505691184) (lf 7449698319) (lf 7449698319)) (lf 3178765)) (node (node (lf 99516339658901) (lf 7822230220953321111580) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 127552476479496) (lf 31339772698647) (lf 31339772698647)) (lf 1827027) (lf 3457359)) (node (node (lf 121506572181645) (lf 1144030862041055272) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 96767089967126) (lf 1548349) (lf 1548349)) (lf 7449927719) (lf 1335336)))) (node (node (node (node (lf 155659) (lf 12080930868) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 7896071249239915102252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516151) (lf 8707610882799672016918) (lf 516151) (lf 516151)) (lf 1925227)) (node (node (lf 84122371432583) (lf 7822194185559232315408) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915728511141) (lf 7527136373262611120182) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 6494001601647080685604) (lf 57729259987013) (lf 57729259987013)) (lf 140204310421719)) (node (node (lf 26939175854089) (lf 8264961083723387158552) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783057) (lf 6789077433839769534472) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 8707755016679445807160) (lf 64327135043605) (lf 64327135043605)) (lf 3195173)) (node (node (lf 47832447000599) (lf 112160655638556) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 127552744914956) (lf 135802505322663) (lf 135802505322663)) (lf 1843297) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 13691543628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 8264952088618760306734) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 108862657576996) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 909359)) (node (node (lf 909820592747806859) (lf 7822284257551779889168) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026184060967) (lf 123157516910646) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 8707908128071660404772) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 210015244697710)) (node (node (lf 96766755176584) (lf 117657945423896) (lf 96766755176584) (lf 96766755176584)) (node (lf 1482805) (lf 6493992579054663139336) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 135255500439656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424567)) (node (node (lf 963870385950048390) (lf 918829986595848232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542169) (lf 96766553096206) (lf 35737953542169) (lf 35737953542169)) (lf 1925315) (lf 3383707))) (node (node (node (lf 10000375941) (lf 5756068777307456864272) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 7822338317239982850094) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 108863462883376) (lf 1728707) (lf 1728707)) (lf 202317522337840)) (node (node (lf 86321394720901) (lf 7895909108658213191704) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458746023) (lf 123158187999296) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601103884) (lf 127554489745446) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3219847)) (node (node (lf 46732801187861) (lf 7379472334386467536924) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 8707655911099364409352) (lf 101716973625493) (lf 101716973625493)) (lf 6510256201) (lf 3293509)) (node (node (lf 84122707067016) (lf 918839882200645672) (lf 84122707067016) (lf 84122707067016)) (node (lf 499763) (lf 1212436) (lf 499763) (lf 499763)) (lf 15638241477) (lf 783715955829489692))) (node (node (node (lf 11208302727) (lf 9371648630159615164432) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 8265006135112823734324) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 134153572876356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1103514964915290292)) (node (node (lf 139279) (lf 7527055291976643887128) (lf 139279) (lf 139279)) (node (lf 3288719401) (lf 117661971955796) (lf 3288719401) (lf 3288719401)) (node (lf 183625824419854) (lf 8560172052492199690288) (lf 183625824419854) (lf 183625824419854)) (lf 3457297)) (node (node (lf 117110136316053) (lf 9371756723147742019612) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 9076842994153359736840) (lf 65424633159703) (lf 65424633159703)) (lf 1810525) (lf 3277145)) (node (node (lf 120958896808076) (lf 15033172008) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094074925) (lf 1228822) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 810742494416699427)))) (node (node (node (node (lf 1204357) (lf 1144021519816441908) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 8265042159511796252716) (lf 125906229436549) (lf 125906229436549)) (node (lf 1040447) (lf 96767089967126) (lf 1040447) (lf 1040447)) (lf 1941613)) (node (node (lf 110510650499205) (lf 7822203192758487072784) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812916909) (lf 105565330604086) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 8707610890496253411364) (lf 57729259986953) (lf 57729259986953)) (lf 140204310192311)) (node (node (lf 1225005488064806924) (lf 8265006119719660945432) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 864788446912544912) (lf 8707538817509052563464) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 9003074058645175894072) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162407)) (node (node (lf 100615582834835) (lf 117658213859356) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 6789077437138304417806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942183) (lf 3457393))) (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 100067235512366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575601) (lf 134151425392676) (lf 12953575601) (lf 12953575601)) (lf 139654017663206)) (node (node (lf 42333143965709) (lf 8265042144118633463824) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 109964048269376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 630859) (lf 7305703377987562766374) (lf 630859) (lf 630859)) (lf 17114783983)) (node (node (lf 12013707411) (lf 774704900767809564) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 6494001586253917896712) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 8781713156148537688168) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522875)) (node (node (lf 1677910037) (lf 819754091852234792) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719541) (lf 101164599672846) (lf 106115288719541) (lf 106115288719541)) (lf 1876069) (lf 3506559))) (node (node (node (lf 13221666949) (lf 7084234350616960499728) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 116559910174766) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 130853695766576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16309182643)) (node (node (lf 112710479126669) (lf 864774695634141208) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 9076843010646034153510) (lf 121509793800333) (lf 121509793800333)) (lf 3350935)) (node (node (lf 83418980840616371656237060) (lf 94568469331996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 101164197019656) (lf 134702322458773) (lf 134702322458773)) (lf 1549285556453179416) (lf 3260743)) (node (node (lf 101165338624136) (lf 12885426216) (lf 101165338624136) (lf 101165338624136)) (node (lf 1414164371881738282) (lf 7305658332095684329492) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15906676901) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 819734300642836496) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 8265042163909842763828) (lf 15771984011) (lf 15771984011)) (node (lf 98531217821732469624815622) (lf 130855172161606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13798732086116386258998)) (node (node (lf 385039) (lf 6715425574329711493144) (lf 385039) (lf 385039)) (node (lf 35737416605737) (lf 123159664394326) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 9076689893756261417008) (lf 14430150867) (lf 14430150867)) (lf 3375389)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 7231790286609372577804) (lf 101717107957911) (lf 101717107957911)) (lf 6241820749) (lf 3391835)) (node (node (lf 19193643030) (lf 8264925065921484406828) (lf 19193643030) (lf 19193643030)) (node (lf 12953559213) (lf 134150485868566) (lf 12953559213) (lf 12953559213)) (lf 16040911047) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 8265096202707324796972) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 8560117995003019984918) (lf 12819292335) (lf 12819292335)) (lf 130307833233612)) (node (node (lf 7379382255801213173892) (lf 7822230214356251344912) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 9371846809433940754486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028745) (lf 8781442902787499622436) (lf 7047028745) (lf 7047028745)) (lf 2023609)) (node (node (lf 97316511015053) (lf 109961363914776) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 101164197019656) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 8707908145663846449220) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3391789)) (node (node (lf 118209782161559) (lf 810742494416699432) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 101164599672846) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3211639))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 7822284274044454305838) (lf 31338833174565) (lf 31338833174565)) (node (lf 869299194305118384) (lf 108862791794726) (lf 869299194305118384) (lf 869299194305118384)) (lf 139654017630382)) (node (node (lf 81000834017446539126980612) (lf 9371864802941729341456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 112163071557696) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053954476615417994) (lf 9002803832771928522790) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1148553160883421374)) (node (node (lf 14161436819) (lf 918820090991149084) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 91268592222216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108007568553853078) (lf 3473729)) (node (node (lf 1677893641) (lf 1008905279020367912) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 82473304375316) (lf 12953526455) (lf 12953526455)) (lf 7047258149) (lf 13087408144))) (node (node (node (lf 1006706695) (lf 9371630615761105649680) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 123156980039726) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713432342661) (lf 127555697705016) (lf 112713432342661) (lf 112713432342661)) (lf 1675403390463279156)) (node (node (lf 112711552835717) (lf 10200875032) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 123158724870216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 101166881374256) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178761)) (node (node (lf 99516339626131) (lf 95667980976156) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8707745983091911983112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 190221686292554) (lf 3490125)) (node (node (lf 1279072875734867988) (lf 1144024264971190312) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564851) (lf 130851816718356) (lf 1564851) (lf 1564851)) (lf 9003074085041038983332) (lf 98966985670696))) (node (node (node (lf 1122313) (lf 954842291477217296) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023044231) (lf 1949806) (lf 127008023044231) (lf 127008023044231)) (lf 16577880279)) (node (node (lf 79174434898054) (lf 7822230218754297856024) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362477613) (lf 76974940848136) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 134152230699056) (lf 14430134419) (lf 14430134419)) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 7896071240443822080028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 101164465455116) (lf 135802505339063) (lf 135802505339063)) (lf 15101305037) (lf 3375457)) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 7305649325995941199894) (lf 12684992669) (lf 12684992669)) (lf 15503777959) (lf 864786796906020910))))) (node (node (node (node (node (lf 155653) (lf 1144009973803499566) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 532543) (lf 6789149499130388987926) (lf 532543) (lf 532543)) (lf 15638257865)) (node (node (lf 79791760605869319544422404) (lf 6715389541134645952528) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 130857722298476) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781975)) (node (node (lf 1187857) (lf 7084369463003828371480) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 81372987424776) (lf 4362477585) (lf 4362477585)) (node (lf 7852433477) (lf 8707746009480191049784) (lf 7852433477) (lf 7852433477)) (lf 3490079)) (node (node (lf 1677910023) (lf 8265042150715703230492) (lf 1677910023) (lf 1677910023)) (node (lf 135801968418983) (lf 101164465455116) (lf 135801968418983) (lf 135801968418983)) (lf 15101321431) (lf 3539297))) (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 96768029491236) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1957999)) (node (node (lf 1006739467) (lf 100065222246416) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 8265105215404137693238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127556839325892) (lf 8560181053094384680996) (lf 127556839325892) (lf 127556839325892)) (lf 1908921)) (node (node (lf 792713258540826760) (lf 116558433779736) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308953267) (lf 129751499767816) (lf 16308953267) (lf 16308953267)) (node (lf 7986667543) (lf 129757942218856) (lf 7986667543) (lf 7986667543)) (lf 3522863)) (node (node (lf 963870386017198226) (lf 11543085096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558553) (lf 130851414065166) (lf 35737953558553) (lf 35737953558553)) (lf 1892547) (lf 3219847))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 8265042160611307880494) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 135251071254566) (lf 1614019) (lf 1614019)) (lf 202317522370664)) (node (node (lf 95118293049483) (lf 139647641436176) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221903) (lf 8265105220901695832128) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 8560118003799113007142) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3162371)) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 7305703361494888349704) (lf 134702322573461) (lf 134702322573461)) (lf 6510272585) (lf 3195205)) (node (node (lf 101715094462601) (lf 1008906378532012072) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 101165002326036) (lf 12953526425) (lf 12953526425)) (lf 6778560549) (lf 1144003925751349272))) (node (node (node (lf 4765048839) (lf 7084252365015470014480) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 7527136372163099492404) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 108864805060676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547829)) (node (node (lf 7527046286980775231620) (lf 94568200896536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 117661435084876) (lf 3288719405) (lf 3288719405)) (node (lf 7449665551) (lf 9076626843361478115376) (lf 7449665551) (lf 7449665551)) (lf 3244301)) (node (node (lf 117108525703317) (lf 7896017197248293535772) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 129751499767816) (lf 65424767508519) (lf 65424767508519)) (lf 1827019) (lf 3539279)) (node (node (lf 103364630315148) (lf 1008923970718318632) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362575925) (lf 101165136543766) (lf 4362575925) (lf 4362575925)) (lf 7986798663) (lf 1597480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080144436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 8265006130714777223212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 9002758787979561713686) (lf 8523341879) (lf 8523341879)) (lf 16040960235)) (node (node (lf 110510650499207) (lf 94567664025616) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 6789149506826970382372) (lf 40136939708425) (lf 40136939708425)) (lf 140204310421687)) (node (node (lf 26939175837705) (lf 100065759117336) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766673) (lf 7231799291609604079624) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470319301) (lf 127555697705016) (lf 134704470319301) (lf 134704470319301)) (lf 3260709)) (node (node (lf 5838659603) (lf 9371864809538799108124) (lf 5838659603) (lf 5838659603)) (node (lf 135801968320663) (lf 135249326424076) (lf 135801968320663) (lf 135801968320663)) (lf 23623114844) (lf 3309929))) (node (node (node (lf 1089541) (lf 13690830915) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047669808) (lf 1343524) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8523735087)) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 9371954895824997842998) (lf 61026184060943) (lf 61026184060943)) (node (lf 127556839325832) (lf 9076843009546522525732) (lf 127556839325832) (lf 127556839325832)) (lf 210015244697662)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 6789140484234552836104) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 130857722298476) (lf 118211661586583) (lf 118211661586583)) (lf 3178809)) (node (node (lf 1253401) (lf 1008901980485435432) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 8560081961807954444302) (lf 31339638497305) (lf 31339638497305)) (lf 1925283) (lf 3408255))) (node (node (node (lf 11074117765) (lf 684626310882066448) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 8265060175009817395246) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 1441840) (lf 1613893) (lf 1613893)) (lf 7986913395)) (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 9371954901322555981888) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 130853024677926) (lf 130305886871749) (lf 130305886871749)) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 7527046286976412385308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 9076590792574226530312) (lf 134702591025317) (lf 134702591025317)) (lf 6510256153) (lf 3342661)) (node (node (lf 101165338640532) (lf 954868679756480552) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 129752305074196) (lf 499755) (lf 499755)) (lf 15638241445) (lf 878297595318222876))) (node (node (node (lf 13355786375) (lf 774698303698042896) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 105565196386356) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 1622086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023543)) (node (node (lf 3154255887) (lf 7822203197156533583896) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622097) (lf 9371909876321398472788) (lf 35737416622097) (lf 35737416622097)) (node (lf 183625824387086) (lf 108863462883376) (lf 183625824387086) (lf 183625824387086)) (lf 3277077)) (node (node (lf 99516339626117) (lf 7084369465202851627036) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 8781713103371979554824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321749) (lf 3293529)) (node (node (lf 990895282651824268) (lf 1144037459110920232) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074909) (lf 127553416003606) (lf 4094074909) (lf 4094074909)) (lf 15638257863) (lf 810742501865848876)))) (node (node (node (node (lf 1335429) (lf 12214255651) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 109962706092076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 9076590800270807924758) (lf 12953575607) (lf 12953575607)) (lf 7315497005)) (node (node (lf 110511187370117) (lf 95667175669776) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577741) (lf 9371810780636921724982) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 6789194542823244169252) (lf 7047028805) (lf 7047028805)) (lf 9372058511608756486326)) (node (node (lf 1225005488064806920) (lf 105563317338136) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 105564995960976) (lf 90169080578056) (lf 105564995960976) (lf 105564995960976)) (node (lf 990909030104334484) (lf 127556503011396) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211559)) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 90169483231246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 106994141370981130044981282) (lf 3482023))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 9371765740242601426990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115557171377) (lf 96768163708966) (lf 106115557171377) (lf 106115557171377)) (lf 1144045712696983726)) (node (node (lf 42334217707533) (lf 109960827043856) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 9371846814931498893376) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 96768163708966) (lf 15772262603) (lf 15772262603)) (lf 17114783935)) (node (node (lf 14161191059) (lf 783712100156768284) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 6789149491433807593480) (lf 64324987297813) (lf 64324987297813)) (lf 999917328870719638) (lf 3350935)) (node (node (lf 1677910025) (lf 864790088797028392) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 108861181181966) (lf 101717107974297) (lf 101717107974297)) (lf 7315726437) (lf 3539327))) (node (node (node (lf 13221798021) (lf 7379382255796850196496) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 9371900848231422787630) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 107764488110136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1108019665060905138)) (node (node (lf 112711552868493) (lf 900803493189976088) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 116561655005256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 8781713119864653971494) (lf 130305886822541) (lf 130305886822541)) (lf 3482023)) (node (node (lf 86321931657363) (lf 9371720694350722990108) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8560117987306438590472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1549291054145536024) (lf 3375437)) (node (node (lf 1286173) (lf 1144019866924613672) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 6789194534027151147028) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 1144021518205829148))) (node (node (node (lf 11208417415) (lf 864770297587630096) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9371846808334429126708) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 135253218738246) (lf 127008023060679) (lf 127008023060679)) (lf 13798700558169410289718)) (node (node (lf 96216999387275) (lf 7084360455804573614104) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941055115281) (lf 139652339056726) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309199059) (lf 127555160834096) (lf 16309199059) (lf 16309199059)) (lf 3391773)) (node (node (lf 6641530511650192507012) (lf 9371765730346996776988) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 90169349013516) (lf 135802102669491) (lf 135802102669491)) (lf 6241820701) (lf 3473755)) (node (node (lf 19193643022) (lf 95669054717996) (lf 19193643022) (lf 19193643022)) (node (lf 12953559197) (lf 135249997512726) (lf 12953559197) (lf 12953559197)) (lf 16040911015) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 1144014371850010678) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 8707691947592964833302) (lf 17114325175) (lf 17114325175)) (lf 130307833233580)) (node (node (lf 900799099506311300) (lf 98965710602256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 112162400469046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7305739405685070168100) (lf 128106595147973) (lf 128106595147973)) (lf 16577798329)) (node (node (lf 97316511015049) (lf 7822338305145354944536) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282405043) (lf 107761266884616) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 127556637229126) (lf 1761367) (lf 1761367)) (lf 3457325)) (node (node (lf 118209782145171) (lf 864785690750451752) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 107761669537806) (lf 35737953558581) (lf 35737953558581)) (lf 1876163) (lf 3252619))) (node (node (node (lf 2483200005) (lf 15033172003) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7896071250339426730030) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1359910) (lf 565315) (lf 565315)) (lf 7449976937)) (node (node (lf 81000834017453136196747268) (lf 116557896908816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015240155303) (lf 9371864829330008408128) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 9076590809066900946982) (lf 1679437) (lf 1679437)) (lf 2089185)) (node (node (lf 945853788350218387) (lf 954848888546983964) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025198314593222676) (lf 8560036922513145774088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 9076798001593970114710) (lf 3506497)) (node (node (lf 3825410069) (lf 12080021544) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 6789077440436839301140) (lf 12416639129) (lf 12416639129)) (lf 7315693637) (lf 89620398538776))) (node (node (node (lf 2617319431) (lf 702640709391581200) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 9371954891426951331886) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 129754720993336) (lf 125908377215173) (lf 125908377215173)) (lf 13724904574675183108148)) (node (node (lf 112711552966797) (lf 1143997876691861528) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 9371954905720602493000) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464460) (lf 8560118009296671146032) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3211529)) (node (node (lf 117108525670547) (lf 9371729701549977747484) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 9076680864566774104072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 3539277)) (node (node (lf 1279072875734867980) (lf 13690830888) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564843) (lf 9003074038853966594068) (lf 1564843) (lf 1564843)) (lf 1892455) (lf 100059182333987))) (node (node (node (lf 40134925950981) (lf 1008885487810969616) (lf 40134925950981) (lf 40134925950981)) (node (lf 90673421184014633310388236) (lf 8265096207105371308084) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575462789314) (lf 1998964) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577880247)) (node (node (lf 783705509597364358) (lf 7896017195049270280216) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288702993) (lf 8707493781512778776584) (lf 3288702993) (lf 3288702993)) (node (lf 16309182611) (lf 135251742343216) (lf 16309182611) (lf 16309182611)) (lf 3359007)) (node (node (lf 7822230220957683957892) (lf 8265006121918684200988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1146892) (lf 101717107859607) (lf 101717107859607)) (lf 15101304989) (lf 3408225)) (node (node (lf 1351843) (lf 9371756731943835041836) (lf 1351843) (lf 1351843)) (node (lf 864795044384964764) (lf 8560027923010472411158) (lf 864795044384964764) (lf 864795044384964764)) (lf 9076870068535266164902) (lf 11677319203))))) (node (node (node (node (node (lf 155655) (lf 1144021519413788718) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 7527136367765052981292) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 7231871356900223533078) (lf 8523358271) (lf 8523358271)) (lf 15638241481)) (node (node (lf 79791760605869320014209030) (lf 7084324422609508073488) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577771) (lf 9371954894725486215220) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 135255768875116) (lf 1646665) (lf 1646665)) (lf 16577781943)) (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783085) (lf 82472499068936) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704818709) (lf 108863999754296) (lf 5704818709) (lf 5704818709)) (lf 3522847)) (node (node (lf 3691192343) (lf 109961632350236) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 8707691942095406694412) (lf 135801968418967) (lf 135801968418967)) (lf 17114603743) (lf 3162467))) (node (node (node (lf 1335443) (lf 1144019869408149568) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 9371954890327439704108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 101166076067876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1040495)) (node (node (lf 9597722763) (lf 9371765723749927010320) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 110514207752328) (lf 8707755005684329529380) (lf 110514207752328) (lf 110514207752328)) (lf 135256306679992)) (node (node (lf 96766755192972) (lf 9371900836136794882072) (lf 96766755192972) (lf 96766755192972)) (node (lf 16308920467) (lf 130851011411976) (lf 16308920467) (lf 16308920467)) (node (lf 47834326425623) (lf 130857453863016) (lf 47834326425623) (lf 47834326425623)) (lf 3391797)) (node (node (lf 7896026202252887867526) (lf 1144008871808172072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 135249460641806) (lf 31339772715033) (lf 31339772715033)) (lf 1892515) (lf 3416479))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 109962840309806) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 101166881374256) (lf 1630403) (lf 1630403)) (lf 1657385143260479536)) (node (node (lf 112710479093899) (lf 7379400274593406222360) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 117660629778496) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124496039062568972) (lf 8707691956389057855526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3187075)) (node (node (lf 46732801155093) (lf 6715389547731715719196) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 96766150443016) (lf 103916265447589) (lf 103916265447589)) (lf 6510272537) (lf 3227973)) (node (node (lf 101715094446217) (lf 12214255656) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 107762072190996) (lf 864792845495992472) (lf 864792845495992472)) (lf 15906709733) (lf 1144021517937393688))) (node (node (node (lf 9597689991) (lf 7822122127965194256400) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 7822284277342989189172) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 1605700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443416757)) (node (node (lf 1171471) (lf 9371720692151699734552) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 123158993305676) (lf 35737416622121) (lf 35737416622121)) (node (lf 183625824419910) (lf 7305793455477668479024) (lf 183625824419910) (lf 183625824419910)) (lf 3375377)) (node (node (lf 99516071190661) (lf 8264952078723155656732) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 135249057988616) (lf 65424767508503) (lf 65424767508503)) (lf 1728715) (lf 3490135)) (node (node (lf 120956816359564) (lf 14362001448) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575917) (lf 107762206408726) (lf 4362575917) (lf 4362575917)) (lf 7986798631) (lf 139648916504616)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 105564659515436) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 6789194535126662774806) (lf 516143) (lf 516143)) (lf 16040943819)) (node (node (lf 110511187370119) (lf 9371720687753653223440) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 7896071254737473241142) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 7305658340891777351716) (lf 7047028807) (lf 7047028807)) (lf 140204310323415)) (node (node (lf 1224988445433233416) (lf 9371765728147973521432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 864788446912544912) (lf 82472499068936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 130854232637496) (lf 117112149942421) (lf 117112149942421)) (lf 3309861)) (node (node (lf 5838921751) (lf 8265096193911231774748) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 8707908114877520871436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101313244) (lf 3285391))) (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 7084369475098456277038) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187618913452080) (lf 127554355527716) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 140203773485231)) (node (node (lf 15944059559947) (lf 9371810759746200797200) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026049777679) (lf 139650191573046) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839309448) (lf 6789194543922755797030) (lf 127556839309448) (lf 127556839309448)) (lf 210015244632126)) (node (node (lf 1543675923) (lf 9371954879332323426328) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 8560027915313891016712) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 134156257230956) (lf 122609976533143) (lf 122609976533143)) (lf 3359035)) (node (node (lf 13745439023113) (lf 11677319208) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 8707655914397899292686) (lf 35737953443865) (lf 35737953443865)) (lf 1990819) (lf 3441023))) (node (node (node (lf 13221601413) (lf 6420151563962208682000) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 112161863598126) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 127555160834096) (lf 46734412161093) (lf 46734412161093)) (lf 16443662515)) (node (node (lf 112709673787525) (lf 810731499300388888) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458745999) (lf 139650862661696) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 135251071254566) (lf 112713566560397) (lf 112713566560397)) (lf 3285391)) (node (node (lf 83418980840616371656237074) (lf 7822194192156302082076) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702591025301) (lf 7231952413996934955016) (lf 134702591025301) (lf 134702591025301)) (lf 5704851481) (lf 3162439)) (node (node (lf 828746454143238280) (lf 963875879145439272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 134150351650836) (lf 516139) (lf 516139)) (lf 16443613413) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 783705503087001616) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 9371810779537410097204) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 127556637229126) (lf 1630279) (lf 1630279)) (lf 69826975031351)) (node (node (lf 122891) (lf 95667712540696) (lf 122891) (lf 122891)) (node (lf 4362477615) (lf 123159530176596) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 8560181059691454447664) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 117108525670533) (lf 7527091322972686172188) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 9003074032256896827400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321741) (lf 3342681)) (node (node (lf 157234323701774) (lf 17046683688) (lf 157234323701774) (lf 157234323701774)) (node (lf 4094009373) (lf 129752439291926) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 864785697394393132)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 112161729380396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7305739397988488773654) (lf 12953575599) (lf 12953575599)) (lf 130307900154029)) (node (node (lf 110511187435657) (lf 9371729694952907980816) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 8265042165009354391606) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899512329) (lf 8560081973902582349860) (lf 4899512329) (lf 4899512329)) (lf 2023669)) (node (node (lf 1225005488064790536) (lf 7822320290746845429784) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105564995944592) (lf 91268592222216) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653364884) (lf 129755526299716) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326247)) (node (node (lf 100615582834823) (lf 139648446742556) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 91268994875406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892581) (lf 3195253))) (node (node (node (lf 1409392645) (lf 14362632278) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7379562416274619760686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559217) (lf 101166210285606) (lf 12953559217) (lf 12953559217)) (lf 131407344877742)) (node (node (lf 42334217805837) (lf 9371846788543219826704) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 7822338327135587500096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 8560081975002093977638) (lf 13758980235) (lf 13758980235)) (lf 17114718431)) (node (node (lf 12013723795) (lf 810733698323644444) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 7231871349203642138632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1108007568553951382) (lf 3375425)) (node (node (lf 3825410071) (lf 954862082686615592) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 127552879132686) (lf 12416639157) (lf 12416639157)) (lf 7852597349) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 7822104113566684741648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 117659421818926) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 108863999754296) (lf 117111747322053) (lf 117111747322053)) (lf 2007157)) (node (node (lf 95118293049477) (lf 954846689523728408) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 117661166649416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097464516) (lf 7231952435987167510576) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3514795)) (node (node (lf 99516071190675) (lf 6715398554930970476572) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8707691939896383438856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1549291054011318296) (lf 3391821)) (node (node (lf 1279055281468375052) (lf 918844280247222312) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548467) (lf 8707691946493453205524) (lf 1548467) (lf 1548467)) (lf 16443547813) (lf 94568939094056))) (node (node (node (lf 13355901063) (lf 900799095143464976) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 7822338320538517733428) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1900648) (lf 118210990497927) (lf 118210990497927)) (lf 13798732086115580952630)) (node (node (lf 96216999387271) (lf 7379508360984463310872) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288703017) (lf 139653010145376) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 129754184122416) (lf 14295916691) (lf 14295916691)) (lf 3473693)) (node (node (lf 7822122132367603810436) (lf 7527136358968959959068) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 91268860657676) (lf 105015777091751) (lf 105015777091751)) (lf 6241755165) (lf 3539291)) (node (node (lf 157234323701774) (lf 7084360466799689891884) (lf 157234323701774) (lf 157234323701774)) (node (lf 12685058221) (lf 6125057705276382412822) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 1144008874291871788)))) (node (node (node (node (lf 1597575) (lf 1144021519950659638) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8265105209906579554348) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 8781478923887937257494) (lf 17114325167) (lf 17114325167)) (lf 1067481769849749676)) (node (node (lf 900803497552822404) (lf 9371756716550672252944) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 9371864823832450269238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 8560118002699601379364) (lf 110514274869385) (lf 110514274869385)) (lf 2007273)) (node (node (lf 97316510998665) (lf 7896125281440327368728) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 108860778528776) (lf 12148170899) (lf 12148170899)) (node (lf 7986667603) (lf 129755660517446) (lf 7986667603) (lf 7986667603)) (lf 3359023)) (node (node (lf 118209782145159) (lf 900814488306286632) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 108861181181966) (lf 31339772813353) (lf 31339772813353)) (lf 1876131) (lf 3342711))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 8265006131814288850990) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 127554489745446) (lf 581699) (lf 581699)) (lf 7449976881)) (node (node (lf 86321394720907) (lf 9371900831738748370960) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524477583) (lf 7896161332227578953792) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710733) (lf 7231952430489609371686) (lf 59928551710733) (lf 59928551710733)) (lf 2089153)) (node (node (lf 1220629) (lf 1008892084880736284) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8707610875103090622472) (lf 101716973740197) (lf 101716973740197)) (lf 6510272597) (lf 3522881)) (node (node (lf 3825410057) (lf 1144013269854748712) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 8707538824106122330132) (lf 106115288703129) (lf 106115288703129)) (lf 7315693605) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 6346382602065745772560) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 139649654702126) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 130854232637496) (lf 117111478853765) (lf 117111478853765)) (lf 16443662549)) (node (node (lf 6346382602072256233604) (lf 6715389545532692463640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365801) (lf 139651399532616) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 8707691961886615994416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293449)) (node (node (lf 117110136283283) (lf 7379508363183486566428) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 108860778528776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810643) (lf 3359055)) (node (node (lf 10478164998020038557708) (lf 1144026463994478632) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1466539) (lf 90170020102166) (lf 1466539) (lf 1466539)) (lf 7986815079) (lf 105564055535656))) (node (node (node (lf 22541666230281) (lf 9664004112) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307651596) (lf 116560312827956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 963880284776317062) (lf 2015350) (lf 963880284776317062) (lf 963880284776317062)) (lf 17114783975)) (node (node (lf 95667176464522) (lf 8264952076524132401176) (lf 95667176464522) (lf 95667176464522)) (node (lf 35737416572945) (lf 78074452492296) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 8707908134668730171440) (lf 1744981) (lf 1744981)) (lf 3408159)) (node (node (lf 7822230220957885309060) (lf 105563585773596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 8707601870102859120652) (lf 135802102669479) (lf 135802102669479)) (lf 14832804045) (lf 3473761)) (node (node (lf 1368227) (lf 7084369473998944649260) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8707601875600417259542) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 11678277678))))) (node (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 7822284272944942678060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 8560036930209727168534) (lf 4228309039) (lf 4228309039)) (lf 128108541542600)) (node (node (lf 79791760605869320014209028) (lf 7379472327789397770256) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125925) (lf 139650057355316) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528773) (lf 135255903092846) (lf 4899528773) (lf 4899528773)) (lf 16577650871)) (node (node (lf 26939175854093) (lf 7527091320773662916632) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524526737) (lf 6493929528659879837704) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852433429) (lf 8560181064089500958776) (lf 7852433429) (lf 7852433429)) (lf 3178789)) (node (node (lf 5838675991) (lf 9371846795140289593372) (lf 5838675991) (lf 5838675991)) (node (lf 105015642742935) (lf 8707745985290935238668) (lf 105015642742935) (lf 105015642742935)) (lf 17114587351) (lf 3178857))) (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 139649520484396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 107763145932836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8523735087)) (node (node (lf 13624270987) (lf 7527136352371890192400) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 9371909859828724056118) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 9076689887159191650340) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2089087)) (node (node (lf 96766755192968) (lf 8265105198911463276568) (lf 96766755192968) (lf 96766755192968)) (node (lf 8929043885775664726162) (lf 6125057697579801018376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 134155988795496) (lf 65426781003799) (lf 65426781003799)) (lf 3359031)) (node (node (lf 963870386017198214) (lf 864786790262095912) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953542185) (lf 6789194530728616263694) (lf 35737953542185) (lf 35737953542185)) (lf 1990891) (lf 3359103))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 9371846805035894243374) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 107763951239216) (lf 1663171) (lf 1663171)) (lf 202317522370608)) (node (node (lf 112711552835723) (lf 7526974227183351070744) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971431) (lf 9371909865326282195008) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 8560181054193896308774) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3195139)) (node (node (lf 29139004465157) (lf 7084324429206577840156) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 8560081958509419560968) (lf 103916265447573) (lf 103916265447573)) (lf 5839069209) (lf 3260741)) (node (node (lf 828746454143238280) (lf 1144014369366392872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 108861583835156) (lf 516157) (lf 516157)) (lf 16443580645) (lf 89620666974236))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 7896071253637961613364) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 127556503011396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 134705544077493)) (node (node (lf 3154255887) (lf 7084333434206809341976) (lf 3154255887) (lf 3154255887)) (node (lf 26941189333009) (lf 139651667968076) (lf 26941189333009) (lf 26941189333009)) (node (lf 183623408467982) (lf 107763951239216) (lf 183623408467982) (lf 183623408467982)) (lf 3408145)) (node (node (lf 117108257235077) (lf 98966515908636) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258007) (lf 8707908112678497615880) (lf 65424633258007) (lf 65424633258007)) (lf 122060556353738) (lf 3211609)) (node (node (lf 120958896808084) (lf 1144031961552699432) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362575901) (lf 108861718052886) (lf 4362575901) (lf 4362575901)) (lf 16040927463) (lf 783720904101576748)))) (node (node (node (node (lf 1138821) (lf 1144013272338382900) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 9371810775139363586092) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 7305703369191469744150) (lf 8523341871) (lf 8523341871)) (lf 1071986469458493610)) (node (node (lf 84122371432581) (lf 7084333429808762830864) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511117) (lf 8265006136212335362102) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 8560036937906308562980) (lf 4899528713) (lf 4899528713)) (lf 140204310323383)) (node (node (lf 10035244958226898321416) (lf 7527136356769936703512) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105564995961004) (lf 8559964864919107715080) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470204565) (lf 8707908139066776682552) (lf 134704470204565) (lf 134704470204565)) (lf 3326245)) (node (node (lf 84023517546404981246148614) (lf 116558702215196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 9003074034455920082956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 843877) (lf 3375473))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 8264961095818015064110) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575609) (lf 129753378816036) (lf 12953575609) (lf 12953575609)) (lf 140203773452463)) (node (node (lf 24740957921293) (lf 7822320286348798918672) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 8265042170506912530496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 7231916401692590342182) (lf 1663051) (lf 1663051)) (lf 1720444884563640382)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 8707601867903835865096) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 134156391448686) (lf 135804116066455) (lf 135804116066455)) (lf 3473723)) (node (node (lf 31337759301653) (lf 1144009971319816232) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511025036863824265240) (lf 8781442890692871716878) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8929278100447367282850) (lf 3473791))) (node (node (node (lf 11074183301) (lf 6641512492847125954576) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 9371864819434403758126) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926090784102505085681668) (lf 129754184122416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577880243)) (node (node (lf 95118293082253) (lf 819738698689347608) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 8265060189303468556360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 8707908129171172032550) (lf 130306960629957) (lf 130306960629957)) (lf 3326211)) (node (node (lf 83418980840614172431630340) (lf 7895981168451274506268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 7305739390291907379208) (lf 103915996881045) (lf 103915996881045)) (lf 6510157849) (lf 3211591)) (node (node (lf 101165338640520) (lf 1008911876090232872) (lf 101165338640520) (lf 101165338640520)) (node (lf 417835) (lf 8707601874500905631764) (lf 417835) (lf 417835)) (lf 15906676933) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 810727101253877776) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 7822320306140008218676) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 129755660517446) (lf 5839069255) (lf 5839069255)) (lf 13798732086116386390102)) (node (node (lf 122887) (lf 9371729699350954491928) (lf 122887) (lf 122887)) (node (lf 3288719377) (lf 139652204838996) (lf 3288719377) (lf 3288719377)) (node (lf 5839167571) (lf 8781541988576371720240) (lf 5839167571) (lf 5839167571)) (lf 3326231)) (node (node (lf 117110136348821) (lf 7896026204447548293148) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 78074720927756) (lf 101717107957927) (lf 101717107957927)) (lf 6510321693) (lf 3359067)) (node (node (lf 19193315342) (lf 7084333445201925619756) (lf 19193315342) (lf 19193315342)) (node (lf 12953559221) (lf 130851950936086) (lf 12953559221) (lf 12953559221)) (lf 16577847527) (lf 11544059948)))) (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 7896161321232462676012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 101165136543766) (lf 17114341567) (lf 17114341567)) (lf 130307497500845)) (node (node (lf 684626317392527492) (lf 7084360451406527102992) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 8707655926492527198244) (lf 57729259970569) (lf 57729259970569)) (lf 2023657)) (node (node (lf 79724190736521) (lf 8265042148516679974936) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 96766150443016) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 130855037943876) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3457321)) (node (node (lf 118207768879239) (lf 783720896249823272) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 96766553096206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925349) (lf 3277173))) (node (node (node (lf 2483134469) (lf 14362001475) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 7527136368864564609070) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 107763280150566) (lf 12953526449) (lf 12953526449)) (lf 139654017663150)) (node (node (lf 80999653353768227677749252) (lf 112159850332176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122137102) (lf 8265060184905422045248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772246155) (lf 8707655927592038826022) (lf 15772246155) (lf 15772246155)) (lf 17114718399)) (node (node (lf 14161207443) (lf 819740897712603164) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7305658325498614562824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1108003719927611542) (lf 3408193)) (node (node (lf 31337759285257) (lf 963869282075574312) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 135249460641806) (lf 106115288719513) (lf 106115288719513)) (lf 7047258181) (lf 9664225296))) (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 9371909855430677545006) (lf 31339370061833) (lf 31339370061833)) (node (lf 125907840344261) (lf 1507384) (lf 125907840344261) (lf 125907840344261)) (lf 1675403390463279188)) (node (node (lf 112710479093893) (lf 1008889885857480728) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 9371909869724328706120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990904631520952460) (lf 7305739412282139934768) (lf 990904631520952460) (lf 990904631520952460)) (lf 3547567)) (node (node (lf 117108257235091) (lf 7822203199355556839452) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 107761266884616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761931) (lf 3457357)) (node (node (lf 1279072873654419468) (lf 13422362664) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548459) (lf 127553281785876) (lf 1548459) (lf 1548459)) (lf 15369543845) (lf 95668450738216))) (node (node (node (lf 13356032135) (lf 918813493921382416) (lf 13356032135) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 8265060178308352278580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127007083520135) (lf 1933420) (lf 127007083520135) (lf 127007083520135)) (lf 17114783987)) (node (node (lf 783705509597364358) (lf 7527082313574408159256) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 76974940848136) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309215443) (lf 130853695766576) (lf 16309215443) (lf 16309215443)) (lf 3490077)) (node (node (lf 7822230220957885309074) (lf 7822284264148849655836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091735) (lf 96766418878476) (lf 105015777091735) (lf 105015777091735)) (lf 15101305045) (lf 3318163)) (node (node (lf 303139) (lf 7527082324569524437036) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 6789140491931134230550) (lf 12685058205) (lf 12685058205)) (lf 16577781927) (lf 1144021519279570988)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 117659287601196) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019871287656622) (lf 9003074039953478221846) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 130307833036972)) (node (node (lf 900803498022609030) (lf 7084369458605781860368) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 116560447045686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 8707691955289546227748) (lf 128106595147913) (lf 128106595147913)) (lf 2007225)) (node (node (lf 792713258540826760) (lf 112160387203096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308936883) (lf 1114120) (lf 16308936883) (lf 16308936883)) (node (lf 7986667591) (lf 130855172161606) (lf 7986667591) (lf 7986667591)) (lf 3457327)) (node (node (lf 819738705199775878) (lf 954857684640038952) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772813337) (lf 1163278) (lf 31339772813337) (lf 31339772813337)) (lf 1925351) (lf 3449251))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 105564793733166) (lf 31339370061863) (lf 31339370061863)) (node (lf 614467) (lf 129753513033766) (lf 614467) (lf 614467)) (lf 7449944113)) (node (node (lf 95117487743115) (lf 117657408552976) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221927) (lf 116561118134336) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7305739406784581795878) (lf 59928551661581) (lf 59928551661581)) (lf 1843393)) (node (node (lf 29139004465171) (lf 10469310492) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 6789194527430081380360) (lf 101716973740181) (lf 101716973740181)) (lf 5839167561) (lf 3547567)) (node (node (lf 84122774184073) (lf 864791188308672552) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 91269397528596) (lf 12953526453) (lf 12953526453)) (lf 7852564549) (lf 10201096216))) (node (node (node (lf 1543626759) (lf 6641530507245635469328) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826477860678582308) (lf 7084369478396991160372) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377247941) (lf 134152767569976) (lf 125908377247941) (lf 125908377247941)) (lf 16443662517)) (node (node (lf 7526974222789667537028) (lf 7822194189957278826520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 116561923440716) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 8781478938181588418608) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3326217)) (node (node (lf 86321931657349) (lf 7527082315773431414812) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 8707754990291166740488) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 3408207)) (node (node (lf 103914386137229) (lf 14227767336) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222563498) (lf 91269531746326) (lf 104466222563498) (lf 104466222563498)) (lf 7047274535) (lf 123156241842216))) (node (node (node (lf 79791760533807327459983364) (lf 1143993478645350416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 8265105214304626065460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035937878814244998) (lf 129757942218856) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114783959)) (node (node (lf 95667176464518) (lf 98966247473176) (lf 95667176464518) (lf 95667176464518)) (node (lf 4362477609) (lf 78074452492296) (lf 4362477609) (lf 4362477609)) (node (lf 5704933445) (lf 8781695110963702595632) (lf 5704933445) (lf 5704933445)) (lf 3440927)) (node (node (lf 1237015) (lf 9371810766343270563868) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 8707610877302113878028) (lf 135802102669463) (lf 135802102669463)) (lf 14832803997) (lf 3490145)) (node (node (lf 1400995) (lf 7896026213243641315372) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 9076536757075279380502) (lf 4362592311) (lf 4362592311)) (lf 7047028777) (lf 11677491246))))))
set_option maxRecDepth 524288 in
private def p28778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14143d187670aa93a5615e8e009d27134c23344d189a213342b34e918332073a33bc6770b5d3a3e02e847087130e0c1c483de9d1b126c3034e418e661e72119c1fd0465021e2f28e40810b021400080869d170df41194e778c1618d271ac6f30df919d613783de8ce338d43a145918cea164433845e38bda3812238c43d0bc6147c2384e33858603f22d9c5df06c239dc71985b29d130a3c14183de9d0f36bc3a74e858ac613522d9c5b30c013a0e15482229c5f10ec2df850308a514e6222849d1c5d14de29b85610a71374e03b8dd29d0313c429a4e7f8a0a114a6b6c4431ad91b763bb86dc872b019c04e439387260f641ca4e7d8082045c726471183ee1c4273bc1f91ced39ee008800d033d39e600681a09cef177c030822488f7111423d435d80e211fa1acc35d07aa0d6273ac4111ce71aac738cd4d03e139be2bb8e6d8b0616326d6c0771b5939ae0b1857f0a2939a65358e6787c60f944fc41a7837a06e45e141a3834e00640d14e659cca399c616825118b1399e12a825d184939965908b1904a62c4a731c1fb0096084a730c3ab073a0e9c4814e5f9cbe2f0c0da8bb89cbf06ec0d88be29cbb04bc0b946218aee163230fc6210b2e187a38dc7930e35396e13282b486f3175c10d437386f20dcc1ef4e5988320e3272bc12f034139562ca85970c651e1607587849ac7358c15a4e538b9e3682728c12f02f1393e05280f69c9b02940704cf599ea33dc31d8cf29c93056c72442358bee08d2262c4150989392e22185770af211aa398c7b307a21cfc39847ad86da1e7e3d687298f3e1ca2724c57f03cd391e27986528caf195c3c487958f461e52722c0a501f11ac635886309c8707fc13480289c830d8c1124e3f882a10e271ec2c10d6e18ca3cbc70b0f1b1e343cb4e3b86360f7a71cc05102e938de0fe85f30b5d1c263848e358f461b6a719cd6b0f0d1d36040874d0f421b62718c267059d38be02384689c5b10042124451887611425b8c037007e2dc2715ce2b1c5a30f411b8c2c9c5b093c1218c209c57308c714cc4d047a30ca103c1f7040d389e03380989c4b095c425472b8c6a099c1ef4711865a16e401d8208875f0ebc38887a10e55388e5bd8107173d388609781749c3f12c42b684c29c3b15f422a84d69c3710240c281f09c33103407881f29c2f162c21484c98efe1e0439d44c584ce0c1416a417d898a155c264417782ee00440be40a183f601142ea834b0431027e050800d013d385602884648d93007c00c80f88d8f002c36486c69c27183425c448380ea120a708c58b0d5a383e6a587789bc70c146c94007800e00046f14483888a14bc2fa84829c1b107435c4e0b8b92118a704c5cb0c0d38160fe8e049c0f07f42fc82309c0b0dec1194e038bda08ca700c1fd0bda08c26ffc32307bd37f62be84da9bf71994352476986360e3a366c05102f1154636687690aa108b60fe822c9bf3110c0fd8053005137de27885669beb126c6f44df38b9e133c2354df18bae014c2334def8ece37b63d187089bd70e6c4664de98bd637726f3c50512291c3e09883de8da31b443874de585760ae41ef4de38aa2368c2294de18f1a1da26efc0a701f111f6222847c9bbb111423f4dd3888a374a36bc7050b161b5c3c14dc5803e06a237dcdc50df5376e31182d49bb3139c6ebc6d30e01359e3bc858a8ec3359c3b04dd58c1618c26e9c5f908fd37462fb82329b9f07f411a4dcd826a067a6e5c12f033d37262bd86f69b8f0fe42164dc58f521de26e1c16d02b600a26e0c15702ce00a2216c57f085936fe2be85129b7b17d46ddc445090536e622285f9090536de0fe85f904691e6e35d86bd15911b8e3cd86e291b70f0c46d475d8f521d726dac14f0e8e1bae3c686ea9b6715ec4c44db18af2135a6d7c7a30e8536b62fc82329b571bcc3bd46d38da61d8238cc7a50e311d963c087649b5316043a4c3f303d11c363a487770e19369e1f88d869b4b15446d1c7430f461d9a69ec5811a793686305861a8c8f1e9c3234d9f8bde18c26cec26705a1366e2d085a70c6136662ca85970c61365e3128d950c921e9e3d387a90f1d05c60b884610a311e4636987909b2b18943544d9387e210e26c8c3bd1a8d363e1cb8d8d87ba0b626c5c1ff04020f7a6c4c4050c4a34fe69f84269b0f099c14f4d3f9a7e1ab26a1c6251a853616032809b001e03e26c1c06d01f1360636986e9022135fe39b86f38f4a1bca6bec3e514251c963d287249af7111c22485669af30c0c2144d77863635d613383f507bd35ce1fb816103cd35c60f481e507ee05e26b7c16903a135b62e984688e0f1c1c6b5c7a10e2135a607887848c7334fc21546378c6e167c31c47858c522e8a07fc0e91aa503f607e801701fd1cf63d984250e471b5c39e46c58dae1c8a2c9c6c50f0a164a6b1cd630d59359e3c987ae9acb06540e74d638f5e1c7e3c9871e8e3b1ea438e4d61825e00a26afc4f10a29357603280f89ab70c0c20184291ab307cc6abc7351aab1ea437d4d538c4a10446a8c6ad1a9f07cc6a6c7b10e071e043814d4b8f521e9a6a4c3d5071d351e1f784389a8b0fd414d4d43880a1ab46a0c4291a7f1e9c3d487349a7b036c37bc3f903d11b5636a86f69a771bcc3d286e6885b058c0f3442b885a0f1c2154d398ade0f9c0ec4d37880607c269ac4b309a934ce1d183ff0855) (ReplayFast.packedGroup 6 0xee421c43d18632087c1e8871f0561353e2088d4f0d551c162fa847a8a4f03c431584e90ebe1d8c36986cb0e0a1ebc0fa85270d5d1d863b084e49f4712c47cf4fa1828207627cfc6ad0ec213a27cec4f10a213e6e1ed829a9f3305bc0f347338e661ec27cbc41505a93e5633686aa9f2715842884f9186321cb27c7c14903b93e366cc8eaa8d8b1b143b14f8b8eae1bd27c4c5f508fd3e1e2ea82149f0b12e42b34f83819e07a27c0c26b0c31351e20983b11a8d3dfe02782129efb05fc335839096fb2bec5be825117093dee2e582149ef308541098595001a08c27bbc57b03d13dd603a847c9ee71ba43804f7188323afc16c4f6f837e395a7b6c1bb0a0a00f46d284529ed7172c7b4c045042d1cfe24f873e9d1b17247464f49807e3d243868e2e83c301240bd81e10acd35860368d609ecf04c41934f0d80de3c32754c06d1d5206a27b2c033037a3ac67588e2e9dd31424774477380de1dca7b1c0f110993cb601784951e593d8602582169ebf10c41ef4f558bae3d52384c70904113d460278f509ebb003410c464d8c9a0c9a792c5d700a63c927adc04f0baa0d4410c4f59809a1192296c52d1b753d5e2eb805308d50d2e1a582189eab014c2344f139e260822769c0511da53d4e26387570edd3d062e48f409d0717847414f518b963d3e1a482189e930cbc7a44f4d80ea37a27a5c5c308a13d262e082089e8f12cc3074f4586360e42789cf13029d3ca62428f289e8717ac3034f418936119a79fc06901393cf618d841907213cee2ad85349e730fd46c34f37832604ea79ac06703860272799c04500d23c9a798c5cb042d3cbe2b0858c9e5b14142294f2b849e124c794c5c3040e1c342294f278bda172c792c233046208646bb82169e47175c10c4f2187e210e478fc3db053d3c762eb82168ea30a2c10b45518aa21d4278dc0670386025a78cc04504253c5e03480969e2b01ac24f809a9d4b01ac7524f138dd61c2a788c0470942026a787c16107ee16040f344df80ca391226cc4d90abe137a786c2cb1e1717cc6e7477385961dca5ffc52117fd3c261db84389e0f14845fb4f0586360d4a781c5f704613c0613785ae9dff1994331846a9dfb143c2354ca78b3e18625fccca717f13bee33285109df3179c73b4ef78a422fd277ac06b012d3bce20d83de9bc311c428f8de09de3366c3494e9380c23a4a3a1c7430b6d3bbe2f88dba9ddb15e426a4eeb82ba04ea774c5bf08a53b9e1e983969dcb011c771c5c908cd2ffe28f8bfe9bc31d446f085529dc301a404d4edf83fa17cc11980291dbb0c8409d47778eee3274645824319253b6e2be8ed98a26159426b4ed78ac616323bac0690ee9329e2908523194d3b5617c8d429da7143c6b64ed180d611f239fc06b0e7d3b3e25a80a89b1f10646c74ecd8b8a181a765c06703411ea620c838e8f4b179c30386bb1b311e8605e80288f27179c6ea47818af60fdc0f4477f8af607923bbc777192a08fc6474777848e09646444775857e1dce2f982308ee317e4240473f8bd61202376c1b10dd90ebe02d83ae8b67091c2d942a380820a8a339c3630ce505c62be8170841707dc105420983ee0822227c43b089d089e0fc8226844307e4110422383f2088a2dbc4930b6d1c1639f87048df31cfc37c47598f021dfa399c7810eb11b3e39986ce8dbf1ccc36f476b8eee1daa3abc7930ead1c5e3c987168dd31e4c37446cb8f4a1b2a3aac7a50ea91cbe3d4872e8e4f1ea439346c38f421b0a2acc7750ab11dbe3b985588e5f1dbc2ac46cb8ee215621e8c72f07a1002e365800a8d871b0c00546cf8d9e002a764c5f108f53a3e2478e8e86bb11141ae437983f60de25b8c03b16e1384e2238e128e23094c3884e15888638526f1c4151bc537ce2218df29c17110c7054e0580e63812704c5ed1c1136ce2bc8db2846307f4118422f83fa08ba25cc4470971086e0fd821a843307ec10c421583f6085210bc1fb042d1196221846488d7110c2354481888a1202193c201064d084e0fd821288cf110c23344638886118a6e8c0731ba1178e03985e29d2b01bc74a4db780ee36da6f8c4431be13b1e1ee83db071d368e01485a304610a8e08e8096853b0a741eb82a28aab38bc6d185549d8b01ac6dd45b7807a16da761c5f11bb91e8e2e787a29aef10646bb4e7f80d239fa38ac7330e293a4e1238e929d8312d426d4ebf86de0f7a75ec5871c1903ee04b800f01f537460fe838b1ba13a2e0fe837d0bee08ba73fc1fd1d1516de21d85b71cfd3aee6bf84229d730a4c18a4db980ee36e2229c43b08a508960fc82249d2707e42ef8e92846b01cc0fe838b046936b60fe8dac9d6f00bc0dc80829d0707e47414dad86f636b275ac0711b753a2e2fb8e8a8d63182c3584eb38c161862758c67101053abe2be85149d5b17ac23fc44500d611fa339c24500b617943394eab8bce181a1d7c24506c60ebc0434ea9803e0402396c7a90e5a0f42753c0db02e91bbe39986ee9d4b11142f5849f08fd39060fe8dac8ce7021c32586731c821c52751c68707253a860df809c9c0707f470145198086025a28bc5170aba146274fc6870a6d11a622184689d3b15fc0f24e9b8b2e18d274cc3dd059d3a5e1eb82ce8ddb00f4282812d08a6063c3a087a10dd93a4e1b082248f47110c0268e928ecf0d1c19f83de810f07e404347438e86)) (q (ReplayFast.packedGroup 6 0xa27dccfb90e71176630b820f0c0a198c2ec512587ea35d46c5831f0b5d1c8670c840d0e41448e2c081eaa24302ac0f5511f82d2434a88ec2d1221e0b5288dc26d05b11a3e20e868f0d163c0288ccc75185608f461d5117809a12b2886c1e7221a07a2780cd8b1e020f7a88ac04b1e61441e2009106a227100c870511180e212a2887c06f0465443602480e0a21735fc215510981d22e7a711ce231895441e1ff8a2ea20b0c7c1ef510381ce07ca1add0cf06b544061ef8d8b04d616ba87fc0fd01d22e5a87ed0711c3543ee6ab8422a1f3013423547078e0e0822875c6e921d53b162568ec5094543de034822c85630f3c15850f5867a0f7a879c16f03d543c61a4829ca1df3834876c62f0b5d43ae0748112a1d309ac7a350e7880607ca872c0e91ab5438e3168f46a1c303a40f950df8e4610a23a8c04b0ea13e661fb8f98a1bb06340f850db8aca135286cc1690a2d435e0b790d2a1ab099c6a245d988ae1762869c4550a2d43461d6842aa18f16bc863822b071d433e1ee82a0a19b0d0415050cb880610a2864c29d0542099c18950c78cf61a142d750b387ee079a809c40f20253fee8588ffa9bcf12546f34f8b87da3e2a830c05b20c1020e24780828e9b123c3a64f2b807e3caa3a1c4930e8541ae332906aa0af15fc85950238836408a81cc4f120713eee1fb8fba9f430fac7d04f9587da415a7a5c40b1f293ba601f8f4a807b00f4774452d8be214b27b7c0671edd3e0e1fc8f829f3315fc7cc442d87e610b277ec5d31df93c760298f1c9dcb1284772477180ee1dc21bcc05306f143062088d551a964302862cfed2187383c2c550c19b2a07c4335817f0a6942fe2b6858aa0af15d482b50bd9be21e8c14c50bb82da07aa835c31b02de41aa85cc3e505ee108a85bc57320851aae6aa8d4b03e20d94355467d8aea19f285ac1b3182142ce0b786650a293f561fc8fd4a163033c80e50af81a240ea856c1851a6d42ae3408390a1530e842154f7383e63dcc08950a787ee10b2852c18703e1428e2c58e110ef2188c6aa84c5214303940f9509f9c1e1aaa2acc4b10ae2156284ec55b0ac21e9e33287a6a13716040f4467d8162076a33bc67d0ced133e26584cf0acd42666ec81ee9dfb014477e4ead89423ab284bc03f0b86114a84ac5f10c61424e0068ddc8e1b1624360445188aa12b2103c5c3007e114438682069bcf06e46f348499092213c0a1885e909305240a28848a1231b7c042508f876a0f040d1508180964202846c053202d422e1468f7aa1130a3430f50878d220e5a842c1990395420e0df8096a103174414b8216a0ff128c04d507d808a405a83dc49f0a613d0e2e28f42a0f3167c30d5017851a405a82fc1c320be3c6a338c6711d6d0d2e2ea834a9e2717041998f12a0ef1c1c1035075801a0402839ce1920e3355c2134e0780ee381a837c68707213a362f58e8ca0db109c264c4c90b1541ae1da8356a0d3171430d474d80ba1d3474746b18bde1ac2833c0511cb941963058e36a0c7083414c408380ba09440415061848a020e0de80828173028c08380b8a0bf0dec73d4da383fa368a82ec3e720b7100c21350598cfe14c22a8c51f0aa211c2792c5f900ee3c9282bc0b503b53e2e2b680b503b63e2c6b150558c1a159a829c1ff03fa0b3a828c56f1f41413e2b786caa09b13c42894d638ada400a075c26501d6358a825c4ad094a17ac6dd50498ade410a6b1c2e1081e358a823c56f208636ae6d5858aa08b035c0f5427f8aca158c29a427b84fe0f2c13d504387da02bc0ed50419ff21d4a807c411201d40fe04481d0a07b2cbc654824919210b5e2d3866885a70b5c1ed82d2a077058c74e501d87ee4072811c691204540e60b18512a06f13fc3975035832e073a819c2f90c264002818c57b1ae540be06881e4a05b17dc1174d638c4e358a815c4111ac54046208866d202140a6037822ca04f099410f82b0a04b189c810502383320e42810c4110d59407e20a8309087140760b081e2a0372b4480cc6132025405e2e882168d8b10341328629096203c415ac2b50d8a13a2802c415200940560788baea0270b8c7d75011831a1abc807cd4d03e9376e0728dda8e431c8415a500d80e608b2805c5d104291c863818720866f0bd41028279079e0cda804c40b1f89401e0688da8a00b0c246c850038962131a800c4050f3d3ffe1148e589ffb10143554e2d874e38b2784c4131e113fee1fc80cf03c6054c0af8f830abe02240148e431f82046c0544ff99a963fb27fbc4b10e5d3fd633f8ff388da14c27f8c5790b193f9e0658fe69fdf099c183841d05a93fb62088fc49fd70e9c7ed4fe9884a1cd46a58fc49fcf02fc0144fe58ac6136a7f1c4b51fc3136c7efc4d71fbb173c2344fdb85fe10927ecc17f07251e7e312864686db19b41b6879f0d553f5e25884c08f4f05a428a46438f4e190a7eac57b1b92079c02480c302a600a27e9c7290dfd3f462e984669f9f17cc1174fcd8af6079a7e1c3f91f853f2e2c2858c9f9313d409d4fc7847632d27e2c6250d593f0e2bd8f829f83033c0f1829f0532057c7de4fbf85323ef62e882189f7705841ab4fb98f2219227dbc4f10a653ed625884e89f673b5c26d4fb182d20d5a7d7c6270c8d3eb603281009f5703c40fa4fa980ea372a323c6470d593e9e6eb84e89de317bc7784fa58826) (ReplayFast.packedGroup 6 0x10446ed50dd88124372901c66b1ff9480637981d8a3ff014c79151fda3fa29841d38a8ea3fb0e741d08a68a3f7004400c8096a3f319842d751a9a35231628fbc56309ad1c6e38d8734a3eb10147e2427987ca09e2876c62d21d947ce2dc8208a3e300340ba51ef85aa0b440378e44a3db005c00680e0a2db008c00a80dc8d571aac3785141882207c2895c0411dc143fe20881f28f370fdc8f442038f362b24201914114460bdc1f28203073241be8958422840743fc8b6841906361e6c56482031256100c8a08a2305ee41bc39a9172a0df2b242018d55214a07c48378af0a2db1e6c8b68ac8a3d7475402283528f3710843cd80ff15e941be0bf906ea3d305847b0901c91af235c5478911074a273a8f3c4730955479613680c51d9d478e3c88700a3c3172c2e38358a3bf188c07282d2a3bb13c48edc4551b7d47662e6861a842305ac10883588c8b1e4432251d78b0e1ae27e9cfd306d547561a985d5042d474e33686ae8cbf0c6c331865f218d474627891cf8afa1154288436781d236048e442639a96098c311902084c710246aa8d4b03e60d9c07282630e5947366a5902084c7098c16a51cba38a01cc16751c9881243828e3c57d1abd0d9e2058d9506ce07c28e2c2d5059e470e2f982329bef15f46fb4b1396422c5411e8b12a383003c04b4ba9a32a010400b80dc97032d145d48105170141162c083f7208946fe27c8566a2e70f9421450ff820645048b9831114b20bbc87f416f8cca15fc0b74f618baa3d841a951bd8e3e1ebc81251bb81fe296a7bec4111ef917561a985d506ad46c613291b082df05bc6af51b98f621aba38dcd4b1b2909f638d827ca36f101421451b580ca025a8d9c57d09a946c63148720822303a408851ab84a632d28c4cb33164e094c59d4fc7a33e3c0c1c84d3ba3122c6461a824918b132566bf8426822b34ec08a4c898ae646aa594cb29192a3f1c5a34b299652092412a8c88a35f10247b951ad8ae60f9c8d5c14303b146a611e8c34a34f019403482ce9fff06547ff519d87ea0cf48ce4b29965208f45984e7382fe39ca0ebc0b103ad469612b825b0482330a59ac23f1669468e27b86790cbe44ca875c40921d643828d0c0e51aa539c62088e71204143ae87587009aa310446a8519f86360e328cec28707bd466e0c48bf2a3330fd40b580d503c5465e04b91950086078a628cc33172e0ab462851958082025a8c9c067033d46461ee8298a31f39ec0338096a31b10447a5818d1ce145be206916ea317462c12882451841462e58a8239162546268c48247048a2c828c4cc3d04ba2c528c3c34107bd03ee03280faa30b094c6105183874a30d28c0c31b0d020e3a8bec067034945068a08ac9077e45f28bfc041053145f68be91411592351c8a08ac9060a45ce52c840d22e545f68a08ac91bc645f26a8c267059e367407286231aa145f6554840914b245ce35e9172a2f70b5416785f322f301a411951779a9a4092300c4850c013c2e0348f0aa2e72bd48b7c627220635348105141884245041da916d95520ffc101892b13d20eb4181912b085545062108203125627a41d683030856040c8a08d7715520ffc8954fbb883a3eea8a0c92b13d20eb4210916ea1e715fc879502da05a36dc11680730a6d44961f38d4283ab04f40ea48d791ae0eb41d189c291af24241d088d68f2f1e5c32d50efa2c610aa871d16d1551433e34886b8a08719ac6ca41d581560752101c20314331a9c360468f8cca19de0b4835889e70c0c6a142af8bde1a4a13bc3f5219e0d4a101c2af15ea09dc347899307ce27a420190e105fa1bf46bb820284ef2aa41ff830322824382101ca23015e210441e83c10de61c6450c867d216e410c5728aed0ad2199484e85170a2a0d642eb84f3040609ec13b861104c6438c33b90eea20f18bc7064fbb8c5e18b489242af87823eec18d8af514b2106c34082eb08020e3c10e80e722921c046aa871f0e6a0abc1e584289f773eec52c80e702c20f041758aa9220e45cc0898079039a05fc0f691419aaa1cd485489e89f77441c52c82eb13260f9c21487351aaa452452c468f86360fdc20c83df1aee05841d983531f76175457a88410d1e0e3c1639140a2eb43840748d80a2e71b943748d550e3a1ce40f6842b08520d841e582aea2e344fc33e4a19827a05a40ec81d50ae602bc50c516f862631128b6c9e9043e29628b5c40322d34554214512d9c8214da0a8c19708ea14da0a6c2f72259000e0a8800302993df66aa8d4b1b2a3df40f851678aba159426e51658402449a6edd0211bb607ca8b1c73522c335548894fe58ab63f928afc5691ae5457613583dea2b70fd4107866306a94566032809aa247036c8915157841e198c1ac4d819b021c028aacd5703e1454e0e881cb00ce026a8a8c4f11cd5453e18e8d74a29b18148a5c6630d4941160b59044974f2e9c8148caca2830c6c1fb81611f760d4c2ea868f042e38340259140a293039c20681f2a28f2e648148c348e371c6c37a4e4f9c9e0034726514580e608c28a1c15902d600a28a0c55b03d544fe6bf8428a27b05fc0e6513b8e6a44e66aa8e189d37165474d4ea780923a9a89bc3dd07ae3c02493c18d124d44d60aa8028954724240c38aa2a2670c7c329513186aa0d5c897c04f042d3af633f8ebca25b10a4895c735225335548705127863a))) (q (q (ReplayFast.packedGroup 6 0x3e762bb8f9ca62f184c4d153158aee357a989c00f001a024c94453119c6a07c2908d21108554c3e17c9172a61b0be4212530b840a30aa984c5eb08f54c1e30184a29f4f03c47d3473184ca1cc4812530587d60762981c06f1c014c0620881f49ebb08bc11685951eb94bfe1098215001a16541195181876a46020ebc57503ad435e33290d6810700c404152f187ce4bc2835c3f720d541461f5905089f70c9427d452d80ea14b297ec0311855428e20890a28a4f1044293433787d20cda7e0c3f91f811bb621d86eca5f711747758028997b0f9c65e52f9849e08dc66452f78d0e14c297ac9d3231a26fa979c1991d3d4bc61f68a0c95a74bc456a853d15a54bc62a1854915d11a3e1e0868e9e6f005c00680e2997b32540ed4b4d82aa3cda59acb35197a09045a64b3584ae2cd2977cb41195e091466a52ed88064292975c0731cad4ba63bd858aa313005c00680dc970346242c54b6f94a214f452a4afd957e14f456241079702041c57e810b16dd4b0e0268466a1f3134c87c4853a586214a973c8790a96212a972cdd10a614ac69588b9e84e309c4307435b86b61192971c59509014b861f681d8a13f427c2c54cfb85e20bf44464cf999b22d146598cfb0ce633e296fc3d907a60d5296ec16103a14b6e00f801101c112fe25f8b7aa5b304cc0ba52d7880a384296ac56d13b538fe1f78e3ea5a715bc43352d18ade2612967c011063a05748ea50f387ee43ca775c4f51dd54b3627a81a8a5972c5c626824918654b267aa92c785161362457c0d906b61362429c8af10a52d1e8a181e696772cec5a352c587ce076a961c54f0a92215279bc4f91e6d4b066f884631c2a174c1ac52bf968a091465945c78b8e172c1aa52bd8b9211a295dc56b157d4a866ab9172a34b4694491854515d146962a5853d12510d6e029835a96a74a846254b3ba34a2cec121825916652cee8d28b3b047e2d4a95cc3c103a14ade36b81eea56b03340144eeb863a3baa959c40d134d3cde18e8f36a563312c0848b1ea55f15bc2b68988a55b15b445b510187ea4402955c56f0ad6263a954c3d30d714a9e54890dd158944d62e78462a1f3173c87c4af7808644d404e468b88361a2c91841078212041c57b52a587ce0f944a852a380d6011404d51898df607c26acc4031ab143d602291589de70d1487a4c9d86363bca647c1c90692073a596cb2d193a323c11e825523113276596825d048e4622647cb2b0492322a596cb2d191e08e41289188991f330c11d8b52965b3274647824516590d6e1fa804d00a20d6a950cb7b02162c7a5a3cb47195a32d412e8b30968f4a845a38247167d4a86124824519b54a7e18e815502754a7611c8c2291030f943f742dd91020b7294dc56d1571449e6c5912707bd4a460358126932f0aac1538c4085bb265c94882dd1335265e4f789a705e6223a440c9971101426e068909aa533100c94bc58b0df607ca16ec2dd05c221ca94ac56d0ad62b7a949c3ad074621c2440d29311020bc4436499785ee0bac17e8996a16b42d45a248af8a9622ba949c2df05ca21aa948c2e705ba22126edcd4b1aaa099c18384191bb54a3e2bf8f82a3f30064006817a8cbb19748fc528d9f2a35fc8b9528b881a4292322c6450f5d0f4620582f507d20f42943c29f009e3ef2158ce1b0e021c7c31382e9043e0ac4943502785ea189c81352899b820742943c411030a3f4c70d42d785ae1862942c3e321c94a0e0ca822907254a067318f7f03c50e0e1c18de49547058c0f54927924e2a8a81cc57f207149fe2bf81e8a4fb01b40d04dcf80e6373a10dc3790436174426a4927830a249a8fed1fd138626e41cd89cea44b4894541527b8afe144a93cc0d502be078a8e0c065238203e293bc00f001a03e28bed1fb22f949d60228096a4e708e46155271828629ea837c40320dd49be5bd8b1f020a2e7a327c64f064d49b620f83de9f1f0fac7c7526b840a273a7c7c5731f1d49a620880e924c949562c0815f24a9499e39e8f4aa4cb18947d14fb18cca3ec20a3c18d028d498e0cb8065039d448e1fc912286db06141b650bb8afe0fe406a90baa3a7102c8e952618e4a0cd2881c40f220526360a0898ca4bf106415b525d840a308a92dc22b07250f46313826507a149661ea81e8a4af148c0f8525581ae0792929c7351a9647d2928c67909ee14c2927c40908222aaa926cd991d65492e5728613144549261f390e4a48f35642135245873643ea921cd5724094906010801b01ed48fe33f8e80a47b039c6ad4f91880e3e4291dc6911d0148e60248172a46f194427c8326a433355490c523585b6350a919c41121f948c6191838ea45f43745784d3f880a34fa27dc4fb0ca548b628985150cc2119a915c5a50b5618c2914c01f0022037a913cd551a96376a8b8c3e722e126360a2898ca44b0e6c5545223875232547d052218c4a18a452d521f86420e42908d2110e69487602081cca19f106c867521b882245d2393c62909d11b3e6ab90dc86db10243938d5506d607b410e80e5059d051e205836c827f04fc0a386cea433104487052178ba2483a90ac5cb0431484e15c8ec6a423355487f520f808a086215bcd551a963df41ee8dda85670adc1e682b2a41b1a1c0cc8ea31c0e14da905c5cb05394826330865d21d9443e2f6910ea40f0fac2b9814903b148161ff84269bb7) (ReplayFast.packedGroup 6 0xf741eb83529047014c78e8f391e4509ee102827a903b005406092b48f43005406487a0835b2f8c58c81ad17850cc64668330902300542e89064901b004473c468b802a1a2c8764805a596201459082411879201612d8243162911261d382f1085500569af8841002a11249ae4801a04a353470c47cb87663cf23e0c2fd08551ee61f18fea888b162c90c8778802b4de422280151df511163e087b9100211142a2880d108e20e41f183a9080a109c3e587349003005441147d384ce0c1c16a47d18992416a3e2c3e30f891f2e6aa8d4b20ad1f161d484268b530ed47be459b8ada4312040c62525ad00761f38b34802b020400e830b24f631cc2cd8015188616a23b4c0e5132d16a666187688b37020400e830b07e216a42cd87c5019e401c30c8f1f10011f163e587d126be2104639858b0ef235543e28e190fa51f163e8935f108231cc2c5877b0de61de46aa8081003a0c2c85187c51c36414440e8d4710211f4e6a58fed10091f2e3e8935f108231cc2c587791a9602043e9902521461f2a3e8c01d01024d7c42085690ade3e0c3e848018102007418585a90b36033c8038ebf26da4cec30c90f08ed3211c400917721fd044e2b790c480470c0403e8112803b49ec011801d01f21114398cb9f18f2138c63545a388261cc21d8c3b10ed1009e2078e10802b020493d85a3002a10541828267076e447200ac027003a00540118da2988710541828d9c974b310c64382ad1749330e072927b1002265e4cb8c509693033c14c482d830a2e023fbc13d03b11dde1f68c888e630ec47a2461d8c3a325c64f8257165d187630e8b55049a337230ed31d04962d2226ac4112149111e3bb84470496093c11b8cc2888f4dec11c91aa8887103c3984081a6be21043dc80810fee49ec7a440818c3a110c6bd808122d9110e30e85a90b36111c221855b0c361352040c61d105a4d6424284bb24f6166c2228015088631946358c790102085c615408182063ba401f874b0dbe138c5cf811702322c7c625805d05ea0202416c443105a13623f9c3f31e1118762d4859b0c3a1fcc63b50138c26404a9bec0d309ad322e6458c9304822caa9bdccad047a336a9bcd35f10810ede1db8de2a6ef43ec9765375815604929b9c403261d20b62d4859b0c351fce3f98613105912fe63284bf18ed3e2e3098f8aa4f716a42d18c730c6138c61828e30a48731ac2908be8a2db16a42cd844322da186c26c4ebf87e610e2639d35f0f722102419c17f1701209e20183e71af1206692190dc8fc74bb46ab905a8f73112463988390a8a1f0226ec56f07ce4cda224c4dd1d7e31cc22486bd0fa220e441188270fc60bfc29e8efb106620341d3842b0e6e1cec37987591a7242fc09e91db105913762c4927b0d7a206426e88330f72208a40cc6bd24f6162400a8833104620b43f190bf05fe1e0c39190a9085620641cc83a7101a1ee41fb816121620c6c8ea53718eae1df29a6c46f09c94d2e9a6934a9af716046bd50d98cca436293dc16324f54dbe10282f119254db6013801507f24db2390c26501e21c829b6c0cf251e05e40f144dd8b52166c22384430b02034426e8f830c354dae2c080d103d549ee221844924f54d8e1f79362a05f160481753698636106c855536789162c829b2c09503a135fe6bf81d8a6c70c6c1d883568f7321043dc87e30ad60c0c94c858b266e039c3c183e307ca2004391880d0fe635dc8548818a657462c9955361874e0bfc21551818836460296ec3c12407025496e50579ffa19ac29b817f1a6d3bee2c488231df620cc29e883918e61b0277dc445088611243328efb20ae145c2ad87d1027a05a469c87c10de215146a5883918e614c490188468a4f12c4293535f8d764d726d3c3051b4d4d7642386250b52168c3188c78a6b7160c29853599d7e209a9abc4110f3d4bbe2c18532a22f0ef471f4e31882a38c275fd2ef091a445c2218ebf18cd4bbe2219117088a318a88bc4870926111475f8c6ca0b3161c2b34c738b0e31ca5c0c40917013d263128c789d7f12142d1859b0c0d36d61848d4698e711142249058966b101421349b5966a4bba49dc041222d24d611c8f4886eb0dd475f48cd828a050449d4331936a24d40a188cc807b142401e83311b692fce5f98be70a4631ca5f9c5210a3e2fca5e6d355178a140c5e653558a0e1414634534d849e4d329a9c3bb03954d466f880d31e394d3e63a848d18d53166127824b18b14d369a5825319b14d2e685824b19e54d2625085c91d553ebe1748faea68f47fc3328f54a68b12747685343876a37ea841c0a121050ebe0de83aea1073d3c757455180ce420a003c51f000e15429a0d1fb02f13d3e0278f4ea39b19248e6878ea67f1894523533d8c2622da99dc3f303c5196e28185bf0cb50d061a08f66a6732c4c12a8249184146e62078e190c561c0c8dc4e118c4e384299bc4031c2d46c607891b0a66b03a494c5333806616ec2295331807617041054ea180ce010c750532f8966136a996c28b1e3944561459114a657309461a823b16314ca601f820aa64f44fc69c53259682121c5a14e0f8b16383c6ca532387e649fa990c5650abe1442696cd2d0a06345298fd31f165e2d5411c8b3ca63f4c7c128824519214c7e64f823b19894c7612b8251192d4c6e2be8510a63301a411845558a0615528f8c01923e1)) (q (ReplayFast.packedGroup 6 0x16b45fc84e107a639cc1c644e1880a004c1f3820103f60d4c09e81d90de235546a5872f03e613843574bf9908620d48c68814804b1f34012840303f6004c34783c107ce20d4421882f0ae616b4838817f17f2063440a4bf9878207f41008e5923721ff22d6c1fd040207ec335866d102a0e4c1c7817f07a607c41a986fd027a4802012c0130b4a07f400d80250b5a08045fc8693076a0c341e981a107192fe6009802500362fe40d28815106a210c3de866d23352fe60fe83b517f20e4a7d9c6910a693e4e1d190fc9ea713242154cad8c4215dc7c94c9587ce32548d647eda1fe477c81047e79c362052192c3250fce0be43fc432585c60bb43f6420b9ea60c941058c0c864b0da41928cac9ea7338c1928c129e3718ac078901097b70efc21c4bd599162cfc11d8cac979f2f545ed832f179d2ffe0fe81fb26552fe600d802503412f8607c926e974310149298fea972703fc4214b798af23eca589c6a310134ce45898c3d047630b23d4c1fd04021ea2009c0130d7e207a009c80907c6167400980250b5a100c3f083a705fe2de472585770af619a4417817b17992de67e58fe910852dde2bb8fca96eb0f8c42343398caa0ce25b9c30322e91fae17f8d428fb32ffc5fc45278ae2149a3ebc1991d451f562588f528f771c0c3d88fc48e5b0fac91146ed893a14c2195c587247d0c360098025040207ec1aa83530cca05d2170c40322aa4dca06ec10317260b8406e87d506be0ee43f682fd061903763ea801300420cac06e872d0dda45f2396c0130042037407087d503fa006c0fd918b235646543f68f0f074e1faa170c7e105c22e4c081801300420bcc19580dd08661bb68d58314886745948be432b83fa07ec5b98b7504722de2170c10306be0b841798f1b0dd90b865c982e102060ee43ee82f7062a2dda170c1030026008406e83b905c2077c19587dd05ee0eec08180130036025c2198315162d10ce3dd810303720c545e0432b82060ee41af82f3061b0c5437642e182060ee42d2859d0b5a08041af82e105e61bb4195830c85c30b842d2859d0b5a08043eb832b88323bea170c3b90206004c0108b93054a0b8421980dd04ca0e640ff820106be0c3437687dd07ca100485c87351aaa1cb419583df0836440c3f2432b83f6308c0ef83f717820cac3ec443396ee10cc1864b9381d2040c5f0916d003607ec01080f904eb2e4c13a8ba09ab335642154be197c21f528b6c5ab0b3a186a5f0d16d17c146ae20983f31b152f860818be118ae3c6e18a8433882610cc6c54be182060d7c8be83010ddb07f461981fb184607f47158013003608ec58b8f1b0136025c78a8f1117c212140e28c49188e01842908bc10b861bb28bec1fd03f645de6128c35046e31128b6c1fb185607f411c8c3aa2cb07f40fd929d1865450e20c826705aa0fe41ef83210646204406180d5005144de34885871c8e3c8c70651278bd63ad288ed33d1115440616a8edf059d43c610188b0a1db489c3bc40df802e003406f5071a0e207c283bd0d91be21a3a834c31b07660d5a833c12f03cd07b60bf81ec9fef13bc7fb4fa78ad61112344c68d0d1216ba408c26710213ba613387d3060e20461678d8710220a626bfc3c1039500761f38d7f003932ee28a90670a2131860749210980305fc5e2cd551a6d23ee2c5937109811dd67d38e188d6b178c6d684a28d170dec87b4295806208ec02d907704490a1e143829507bd0d862c28636864b0d941b08cba8417304c1b18c00840f179c30586310bce17143058619269241a41498291050a38f4351869d0d2e419424f848520fa1dd435e86b507be362c18985af0d160b0c78083250ca24944615820b0abe15f40548206841712142888567096a081e863917d04e612ec69e81771cbe2dc447d85c31dd2081c3a586d10416398462a8c61179a001a47dcbc517ca314c19688faa18f024c04680289d0709047415083814a012400a4e438b3e0ed418d85a10b2a390a832c5e71d99415e038847c86f313641bc8c2a9ac306440ca881c802b00546b04ffb802a4c4a7f3c01525f52d1e00a8b469fab00548804fbb802a45927c4c01525113d2600a912695ef005457b4f2d802a450a32ec0150cb9197e00a865e9e4700548764f03802a4822780c0151f753bee00a8f009dd7005489b4edf802a4192756c0151fa9390e00a90c69b8300546e04dc3802a370a71bc0151fcd37e600a8ffa98df005476f4be7802a390a43dc0151c6d16be00a85ae8053005401445b39bba167c25c44cb89963c0c63544cb899637c425a8f5523fe175c2d98f4f02d205746fc8c6b0ac63d546f88621099a3c940388d3b024249bc42588750a9e21ea2d9cf551be215948ff86651d5d132e00a8df1096a132c2b28f5523fe014c2eb81fb1d5a16cc04e80291dd62d347ba8c6a8b6701a40338efb00d630e45f38c6f269e16cc6364ead9d5a31aa781c0151be212cc8ff85d703f617ac2d791a308f53bee035908318a939e60278f268ce319c47964e119c222c742438b1a9c2312542478c629bc3011c2324da39e060e441164d7b873648126a6cf890a65330e183809a990f29e430989f898e70e8c9194c438bda45e247dc1af11e2063447d405d80ba123c6f04b35845618c258ac6290c4a295a4cbc629267d23360218067037e0262423c3a90fc521061818e169073) (ReplayFast.packedGroup 6 0x6c3da82db036e1ff407b881e836f006c18887fd103e080400e8dc9036e3a2206ec84301fe1ed2010c55106a5006e3da8b93082e006c1f88d8a80371ed416d85ab0b3a006c010861b0fde037440a840901f207ec8ba80e904e906de31487f8829744ec214413f87f20a8201ec65d007902ee78e804f0a2d02b66e08dca80ff1a8c402405995ce19f44ca404b88221024556403d8afe370c6af402f9c824b92016c4051f8a0bfc39e4009841a3eea002c38707020f7a001cea5000a000c58f803d0e1231940048c3b1ea23d6c02d8c5718f609147b2400997923a940028003163e445480b921509b212fc004834b26aa145c0dc83c1123500267528b1f00061c2461d805b1792315c0db8245005d000e0278bc9000a00f4632843b1d4a2c7c88a8b7b005a052c24a80590372141463d85171c5e30ec3a087450e8e1d2c0fc805b0dc61bac36f906100fe315c0568009000602bc09f804b11f2083446f4003a22a2dec2e580030652422c10a84bf04e602ea025d115016204fc1e0908b09b229d201ec053099500be632814b1d6231ea002cea5163e312c0028f51179206e4017807700e201d461d92b1024e0724120884a805f3a9458f80051ea22f2401781b9189637d4632814b0a2e2f3424a8c7b1c5e1d2c36f803d048230ec7938dad009607240948b5310a900f658f8bc90372235475b81c900b636b461d40059d4a2c7c6258c5704ae06f42278df518ca052c24a803318f63ac4002805b007a30ec73c8bc8889f01c403a92b1024e073c425414b98ca3a947ad814b187601dc79380590096312c0948b530d422c7c5e481b918ae0744712414b98ca3a9458f84951eb62f2402d814b1896090475b86710db2163c2dd8d6b044631dc74182a51df231e20a5cea5163e31947ad8bc90a0a00cc24a814b0e961b7c83086a118ad052e019814a80b32c7c0198495222a01dc73c8e9517922e7c93785050372016403f86db1b5e052e999844f18ee12ec84440ad8d8602b40a55123825a017c361470980ee3c9a041c5c10062020c19782510e1137f62eb8f4e8997445480b846d09363d047aa84cb1bf942ae24e809aa0a719ec19183909d6300cc24a8eb09ecb12547b241a5802200340d2436f86f60dbc09d4ee9860e049420c830720a6099c16782291dd238dc1ef83f107c2034c05591431aee27444ed89bb127e15d40ed86f10aea100c20c872d24be236485589ec98df064463750ab832242aa881d34b18553ba620c83d506420c8c71b8ee8a1fb0f9486f50e9812a073a7fac5871fe9437e17c9336a1730f9c39a87371aaa1bcc69b81b103b1409e20c83dd0646440232fc3b50cbd3f068588fc0a0230b8c8d84ff5833248ea741c05b1d051f5e1dd87d68aa3010c2a843b188260ec27f5c3b526d13fa62e193289f630ccc9984eeb87b63baa7b9c5cb241d101e30a90e88563101c158465f8832197a1add13506b52d1e1fb8b469cb30a349644e3d880e409a6b4c3c11f61353e0748d59037a3dca645c3230ca5277e055840316e5211e1f290e48ec7497c39a43cb82c6448a0a6c56f0ad624fc96a89df079621f442389ed08221d8c46c8163085a448c0a689d08ec71d8c2a289e4908f1d8c4f283cb10fa15ac4ef92d50ade24fc423854511b1211e35e816313a2448c201814d93460f940a647638ec6274442386bd13d91d8e3b189ed108f0f2c07f887c8ec7100c2b589df09e20f2c43e85570b0e03a487087010da63fd427343cb8ad6277c96a856f127e034480390af21e6274446c89bb08060f8c1d49071108e05fc4f283cb065627b21e5d2d50ade24fc80389d1080615ac4ef80d121e626ec85783cb11b113a620283cba4a61f1215ac4010aae13a415a87630796437a628c68f1e3a4362610c40325652e9689c8778972b0c840c88e58969310741ef4b3387f22d223fccc790d6e48aa3f3c6a318b91da618c814683ab07540e442a98ed231445d182a9172910ce21981fd03f61a8c715443383fa07ec8be843304961f7e11f8c20849b322c11b824d16651f76201924521b918e6176863920491f261b18d4e8daf1b5c8a440f7820649040ff820101ce48f45cb83e107be03dc18847c787ce4c9a359c6f30ef642fa322c3eb0cf903de21880f708361b0207bc2db086216ac2d28e3d0c8a1f1c20f86b3103e006c01080f703fa1ed43fe8ba501ce2e546ac836310291f1e218841d0d8119162d585a51c7a10c41e982db03fe07ec18387e70f920a84067811d0ff219143ee87c709ba1f7a3fcc01d0ff11f263f383070b56169471e843107fa0b6c35587c91fd21fe66b487f88f9335a43e44fe987ce10a439a8d551c321ff27edc3bb241939ce1f3857503b12fe63138e708fcf0c1c00d802102011aae2d5859d1a7a1862322c1fd03f613822d6c6452041138640483258d464caa186c40320e1009641e801d804a00743e68013061a0fd41f383250d761382192c7ef05e21f82012c3990f9a0f9c00983b5102a1f841ff8fdb003a1ef439a8d550fcd00760fe802500260f043eb81fb0d1e1f3400986bb07ce108400e83d307ea0c94270cd431085007620183e7040207ec1a9813d108620bc40a8573003a1aac0ec40258d76009427087bd075a1f82192c1fd03fe0b6c192922b05a1138601287cd03f6004c347839907ce07f41008835108620bc202857309de)))) (q (q (q (ReplayFast.packedGroup 6 0x258e1f383e312c520d627a883498e318a472d4bff876a3cf25c9c6291f6902be45f8dc1015d20466cd8326815f2e4c50f88bf102226440578e7924362bca408c8110d7e2b145c98a1f18e220448188a8107d239e4721481195e22e4c45f881117fe22fc6388af11cf22bcc2168fa715d139e635e8bff972622fc50f884715892e4e45f8bff0d762e4a721cd4315e537d61f581da97272bc46fa8e431a7a39e435e8b929cf32bc445f8df51a7a26442b786d714a9390e6fa8af1158a137469e89909beb2bc445f8ae31c8639e46fa8a549cf315b401386bd15e5390e578856d266a2b1271bc067035138d6182826707e2369c14c85d11e9e47fc28b40df81be3912717c44d098538961fc92789c3f0f0c6f14df9860a445a6fac30518951bee2c586fb2391376671a904885130a0414483de9baf05840e54dc382be035499d4dc1860227926d7c18505c1363609d8028887710ec891400b8876002a361c43b0d85164e21d85928d8f10ec3634d819b0243fa6c5c4a30bea3b126b0cf591c2a1dfa6afc3ad075226da6a7c56f132131c663888bf12522b1420183031a9d34ce8568aa498e31af445f8bff81fe2bca5c9c99115e615bc85148119322411c50f43239b0e0a644088323050d2dee6a590428ec310143b04b478c563e8a59bc62901e238646eb8fb495ef0f048ab48fb87ca3b52440c2ed0802385a06ec2ed01b9052e176814a908b2e9485f483f88060b7c9508e188177084c7c380ba907b4a0461148378ef242fa41ac15b23b520c61f387ea90570c14410c3bf1c7d205e37e87ab1b2a4504335817f0b45202e22c904a8fff19fc63e47fd82fe0caa220c0951bb910fe33291d0887720fc21d856f088210fc82792e88fe319949b146798d0619e410047cf87ce063483847bf87f2033c0f547b7832a035a21dc43b107d1d8692987ee887b199488f443b8f9e10f421d88310ad61ff43af883c887b10ec21e40d7818a035c014443d908a20c42b5853d106e10f444086231d7a1ffa21dc761108a202c3df842d104210ec41590af15ee1eda21dc80b0f7e058c2bf856d087610fc41a90bf0c261dec3f8875507f24484261480b8a8a20dc59b84f102de161c40583e30752205a41ac43b087e15b447d44d788aa4c8426b47618afe20d43a48760906b02ac208843b088210fc41a87b701a220ac2b68b468ec31d84410443d887a162a5a7c161169a407432f8197011207225a3c72f0ea6387a59bc6bd104110f63bc875d087a10fc2724b278322065432f4af7880620d247ad1290ef120fe47a883e94eb0e1c74e4a6f80d64b8c29c4981876a3d124aec6d30f5e3fb248dc13d26a52206206888091eb1afc47a8820922b160c74048f9886600a4230851283fb49540fe48f58d7621143b0c43d087e1d8246fc47b08fa16540068466906b03a441a48d5808e01ac04c48c59f7210a2440c0f11069212e181917090870c6c1d99022907b10f421f862509c920d621e843f1bb207ca3b0d1f50c4a1d82417c187105318947384817a0b61cd46aa840320e2386c0bf8fb3102d20962bd858c903f02540e4481d812a073240dc3ef1c7520561b48294901f0df415f86b89007080c46047fd887e110436547f9a5be467a3fac1530cbd11c611c808680c7018c24384711d0e425a3f7c3e526191f9e89f81da8fcb0be426e41a5834a3cd23f0c2d102360b623eec41b23ae20323e6d0f114e11f0e13680a88f7b00a40b98179018649fa3dac04f24291ea613382d88f430f646c64797969e08fc59b474b8a3e31c23a3c2ed1a851c8631287208c8747d431286428e8b1d143a388c5029224523a3c141028a26023a2c95d11ea050c537473d86661e5c10446e38ca6391c2ae856509b63d5a01ec1172329004e009803c815b004c05646df8026420a36dc013226d1b6600990c68d57004c6b0468980261a22338c0131c85197e00987a08cbb004c40e40158026005230dc0131ff516ee0098fe68b5f004c5a345ab80263e222d2c01315ed16760098f2c8b1f004c32e44cb8026197a227c0131e4510d60098f028867004c6e043878026370a1a5c0131c6d0ad60098df884eb004c7564201802616ba014c013005107fe143821683fb15e42c68563215e03440fdcfdf16f1004e3f08013086507e611f824b164d06de1f18c7281ef15ec7364025a07a0094667823b16cd009612a823d167900761fb909a8027004c21a84311b15004e40f80130f7a007416d840301ee355439a84291a660f84012881481ef100c0fe82011c32386c97681f10ffa205441a817f083a421a06ec62901e20ad494c401b9c36355c6994013802620f400d82db080603743e681f9110210a439d8759217e20a42c590af0ad620ba06ec56f07ce0b6c70b401d803a207c06e840500360b6c6a1879f0c2203dc440401d903e007436040dd81ba06dc3f241f98d5603da009c013206200720dbc1fd03f6446206ec8250b4a167406e88030c0e006c18387f507ca100c3f282db0d2e1a8c3d4881b0742109439a8d551c361f0c04a8bfe81bb0a94314859d0b4a181c91587e5104a0c3c3f3801b040207ec1cc83a7075a203c3e183f506aa025406e413f87c61f7207bc1ff03f6033c09f40dd83fa07ec34f869d1659009620d8d8a80370b6c00d881f01ba1f3426e802481bb006c06e80f7083a362c1fc831481ef) (ReplayFast.packedGroup 6 0x18603088ab00060184969858b0ef2355469b817f0f061c8c3bd86f308061adc1f187c520b60e641d3885b1a7204f40e588568d6f05fc42f83e71a72416c09e8399035e072c427452b87764212030c0610b1202b2267c56f12f902b627886c10b0e19fc19585311e9a01d463a8ec31bba3af48678c790d7216542cf80fd07b618ec31f8c7718961864149857d1d9e133c0568ed889ef15bc2b5897680c314ac2c480030d8219fc2c386a70d6e0184706862f19822d242ae856509ee13e40cb861509b6391406c874480c303f40308193032e1d1406c8b648a57162400186c10cfe161c4aa841d1c1a1adc66084f7089e14ac5a4c5371d8647e47d1452b8b62146c0cc81970a5648dc6358b4901be38cc07c8b53001e45625a4c26716924ac4711912b059d2d26744926f037e330c0e18bc91692315c63284871ed9330629a8531032e3b0a4aac5890d8219fc35392ab0d6e2554030c06120e214da4aac17f033225525f0c6831ff52ede5438aef240e26525c5d1f9039928b61f3899492ab4adc5c0858b01ce1e0c51689550e46209a24bc3e710cd12265c5849709124d9a24bcc6d092e2c725c5cc6318ce124458d4b658626388a5a4cf59008e49ba49ac67f0d810b9e023805103910896028817a80c32fa428d8c7d0a6e36dc61d80610bca0da42c8879d0e2a089c11282e70626312a3a2cfe7018e00a235bc17717921adc3a248499092219442a814111311ade2a4854f124506de2438c6480070fe40db86b7000615fc85d816303d6030c7b2832a8e5709ac14f434384ce2d22001c6b7036e000c97981990fae0d0c1148e0680071adc6bf86b7036e19fc2c383f9000605441a181931b8234f47128be71eca3ab407e841d1c1a18b439582c30c32361a3a7cb511982090466c400380063f1235bc1b70d6e1d3a482c59508d5205625284ab0c0a11aa3a7c003210d1cae2ca85990b2e0c9c39546f780da372a001c1b707f2000c2bf90bb06561adc0b18f65018607aa35bc32b0cfe161c278853100ea15fc0b790bb07f216bc0ad87bc8b5f0fe40f34003836e19fc1fc80030d6e065c2d746b7836e19fc0018537068601c4035800d0d6e374c79d82731a7a31f437b92b108ca0a2c5f48c3b163e319461585e50b862052366cb8b16ca04145db46b7836e19fc1fc8151068616be0c98dc103c6064c6e0858702be06fc7b28be71d5a03f470682c316a50d0e33f85871e7614d427c904e800706dc33f858707f234f400183430b5e078c0f38bc901aa3d642ae8c650a62379c03a8099163d16be69e8587119a385463285af00ea3b0c8678dca8b5f2c7c63e82730a6231ac2ae8fb31d1e1bdc194874f0dbe37b49588fe9212d0d0e33f8c7d1a7a161c79d85350a6e2fa437b84f91f66374c7ac8dc11fd630ec632806b06d22c7c0d984951209000e69e81b70cfe161c1fc85af0686078c0f380d50aba14c403a8dc11c8a04d400190f9093a3d049588e890d6e31dc63a863b18f1000e0cd867f0b0e14c42428c650d9a1a8c34e8003005e315c63d8c2b126a30ea366d1fb09590d0e2c3867f0b5e34f409783430d9a0144693846b1b96181423a806709550d0e2c3867f0b5e04bc1fc8bd700ea067c6e0841b1a4e0d0c0bc849f001e2f82693c3b521152f5e2a884a48b5f14d42d78fb2868712b40218be702f21d9c1ef83430d491cf66948d2717ae344c28485bf0c961cf284bc28b1855422e20d869107f2466464e8f4504d206740cd802896e71cec3ac90be836f06dc5b98d3d1f8a42ec7e888b30a9e215a844d2f320e3374c3eb4fc59176152445941b796e6230c5b98d3d255a06dc455840511360f8c2648427074e21f2453c801112506de0db8b731a7a4ab4453907102a23f142ae855b2182359a838d2ad0cd6430c7fe48a7836e2dcc69e92ad20e235dc453507196e6422c33581511f8a3cec0bf9096836f2dcc461908902de42ec2bf8b731a7a4ab41fc8e4903ce1ef423a90710a6e05fc0ce909710ae226c0db88a2a12f2e0444f507182de19ac34392ad211610147fe87b30e4641c2845c89f0816427a844cb73210f215c841c54b117516be29b8f3b08ea16bc37b507190ae1f1444d50618a6e3cec038904f9b821bda7e8cfd120713f161fc8161169a3f1279dc55d1e753f467e89150a0870f7486646158c2e18541004fe79fce00a281ec56b117540de90a91ff095140d634a869906ad408e3018605040116ce2d985669ff713c42c7867908be4c6a7f3cbe71d9d3e1600f84f91f090bf617e90a89fbf06643e54d7b87c635ea7b2c1971ec93f160f58dc1818637027dcc1970a663e8e03581c895c315ac5704b7381fe2b342018fa30afe1bdc0558b729f4703fc7d18acc9f670fe42ae84f90dee079c06a81789f4734f494a933491eb23d42c54f9f8736242a570c56d15c13e26278857d0f4d1306258903709813e0601481510d323ada7b2c19300513cb606182989e4711d42524b47881a03c45a34f038326054c0e54d7fa33235fa76acbe707bd3ade01486d92069229e447840d01e2229a6bfc161169a40740618029032e35fa758c299053a17147c04ead818602a42af86f68b5f030c2d748a7911e22b45a388a69d2b03a407e8b9e9d0f006400681789d07010c9a04e798c4a3e7a72dc4550949390e2b793348fcf0f9c3f3439786420e5a6e0c0d50051)) (q (ReplayFast.packedGroup 6 0x4afc12b881091d723ac123918491d723ac6164a49985646a412988eb847233222ecd1d1080e163a2cecf4d0a610ab600186bd07e20ab4133882b060a105467a92770b1247bc7228d9900e201b410c85370d620a6a2c4c30504ce0fc47df8da6855b03f415644fb98ea315c1238c3a86db069c58181bb16310ab61b680030d7a0ab431b85891492101c2ce83c31fb60234049902d0e8a2d342ec869d0d2e13ec81145d99672111c7de86370c79167600186bd0c6e29242038589055a0db42ce83f11f4a47ec81691931afe49d403585370d2a1a6433c8be10bb2115c9558e87179a397c36b88ea94931624156836d00061674524869d0d2e128424f853717ae2f2428b93551a51292635e8637194d162695882ad86da000c35e83f1086e10c46918fdb205a349c04680930c6e2ce415687450326072c6bf81310b110ab65cf8c57187631e411c8247055a30ac63a828d05020a2c7b9869d094212fc8c390d9179a2922693cd231fb640b40018431086e1af41f881d1167234ec9958281230e1ed2691c36d1a4e348c6958f171c0e11c402384a29a57000c35e83f106da10dc6938d2316721a1c218859d1d463b1c91880670aa2465493a80971a560a8402384a30d3a180c28b8615179a34a2691cd27000610dc1b686bd1672348c70384710955349e001836d0d7a40b469391fb0c6e464c6bf828d050249d403585370d2e128c29b85d70cf2101c3078f570ac63eda6bfc0030d7a2ce41b68d2b0a6e1a5c88c4d2b893e4462694d2af0dae2942693d02d000610dc35e8b391a474cac145926e994f31e4625863f18e9234e2ca8ca686db0db484480031d2a0db41f8841511a60f0c41582670d920f7c327864d064e1a942cc85a10c0d270613391a7013601148bf48d3a1120c1441586bd0f090db60018e95082a0c1413383f1013e33d421c8fa507321a8c5a9836d00fe0b2c8f7436d829a359c58f8c7507be126418b89c106da234a67ac4c51c6217cc6f183b90d32330e702912c974b315c58f824518752d968b38530967305342c586d70ef23fe44d748e99caa3aaa43dcc57037a2c7a31eccf50c7a348c31f8d2a8c7b18f43208d24903715b448f4811847e2ce23c2c41507e2131471887851b36366433a887a84d709ac01484b70f191e1620a8267238a131400c88108c2f2d1459c824316c1167669e88e902de4a54001882b0d7a18dc2ce83f11afe3e9407e87850c2d167669e859c8da3408c255459d800623a441586bd0c6e31e46bf843102de4a542ce8283103603f48168b9f18760ab430bc6d10c2d1676001882b07e207a499d855d0ab603f432d926f0b3a019c550c06b0a652a2e14f85d1053128ce2788fb291d334f4474496b9bfe1852474c0030d7a0fc474a8267060a10546f18fa507321a7c1e183df062e23a47248e35064e366c8f748e9a52a162c3bc9227125e152c1b68aa0833b08a40ce8ea2915f48dc1ef478d80523704054470b8ada2932368c58b0ef2355470d84451465196e1348eac8c2f23bc93488e88b130fc41408f5e88e3381c2f691451d3d0d6e6db86970bda373c29b420f8932124c5ab40ad8a922b72030c4451599000e03080030b1202b436040618e1a000c20e86a704ce0184139851b23463af433f844f041e198c1ad8605229a31f46158c7b18ea1d9c32585dd179219bc7d886d10f390d6e03080031d7a468c2278663041e19fc20e914f0d4e099c1fa82730a3630ac1ad8617115e432414d80c7057e00a402b8c7d18f630ec32585e50cde1e643ce8ded0e2a3ec42388bc90ece315a1adc67f065209cc1ad8c7d18f631943258fe90e161e3432d452b974a162a001ce95000622aa281c4a3008e12aa0aec4730bf5000e386852b00c2057400191a31d7a19fc227850306360ed48ad49558aba436a281c66318fa083c96982730b1631ec615877b0f061bcc39189550b9e17146328c7510ce140c79584dc92ab099c1fa82a11a8a02ac16d82bf258a10ac61d836310c1243e0ce819b0e892246176886c8c8b39ec710452b8b1224d42c480610a56191442186c08c8b31f4030852b0782057462b8313205a312c61d823f06c621c2295c52b0006057496985890d820cac0bf858b178a1de2295c00302ba4b4c07e8b9f0b163d8c3bc854b1aaa386444844eb8bea17a4255435b88c6174c1ad417189e214c403a8e8082bb000c275815d255e4cd2056c58900c2468c33284f10b0e0cac33f8ebd0a62113c03a80ad041e116c6bb868f1b96145a0aec0610cca13c41fa85891f123abc0b8815d126a1b042c3832b0a6201d45f38dcb000a4602275c00325564cd2030c0611156000c03092d309d619142c5877b0f061bcc3918d3920a235ec09e88570a56228a322c00300c2191427546b78962139a275c00300c24b4c2c587830e4613aa322c3e30c8a1e0c391905b074e216a322d2d30b1513ae3bc877b1aaa1bcc35b8d3680c30184001895516ca13ac4be856f0b161de43bd8d550de619149829051027a4774487844523922aec7fa8a8889d72d944aa800312d615bc2c587790ef635543ae86f3240e111407491c915824adc545858702fe13aa4b5c9770ad603a4222858b252e4adc4bf8779081205fc2c3875d09d625aa5b2c95514d529b607f8a6c9693161c275c691219e13ac29b4955a50a000c42fce4312cd13ae311846d09d5) (ReplayFast.packedGroup 6 0xb3c5e280ab258a232a0c7c56d0b161dec37987791aaa1a9c28d835f0b22244c3ce92991a6e1bbc02f818f025a39cc46546eb8046166c49740398006187c7078c768047008c2b686630072162c3bc875d1d7a188c0748fb4807300e400186ea8fb7101498740238072166c00188c30ada008c2c546eb8c3e1b0e88e8c76804715b43bd8755004602cc309900280471df437480e900462692155cd4b1aaa45043f6817f2259074e20c8e3a835f0fe406783071b0e18641fc8267019e2a2a0c1c2671665060619581711f0a067a0bec16d02b602de07980f5005100e685f82ab035e15b433187790f0635543918e1b016e34dc9b99299146e280c0c081830ef2355470d877b0eaa074c08183f9019e0c1c6c386110fb600e205bc2ab02fa1baa01cc56d01da358c7eb80390d8602da155d0bf0556100c0d786630ef21e0c6aa87231a6e07cc3e2817f01ca0c8c3438bff261e28dc4cc432388320fe413380cf060e0c8c3e942ab82fa198c2cd90bf0ef21a1c2b68acd0b0e3af431182aa92e70f94513494588da3a7a0d7c17d0cc625cc75690bf08061de43bd87831aaa1bcc3918e1b1a6e1f140bf81af1d1e34a49b989449a531a1c6948f3c9d5b42fc4be877b0de63e545064d2987320ed482d83e512852f168bc811e92e705f43318973217e19fc3318ebd0c46161c3bc856d055525ce4b990be93030f9c7568d2920b61bc40da8bc492e715b43bc877b0f06355437987231c363b5469b81af130202044b94ed58ef2355470d8d4b13023fb454949818d0e2602756cd3907ce34a40dd905a930310643bc877b0f0635546ed86f30e462b342018d370f8a05fc0d7898112d13a3e20187c51d0b4dcc4a1490f921e25fa0bec663082a0c2474283f31d7e3e9434f817d217e1de46aa8e1b1d17152c54f444b86123a2a0bec4f10afe4a3c99185110156112c85f87790ef635543aa8e1b1bfe05f2745c267112928c60678a309d0b198c35e859b132a15b47c590bf144e1dec41586f31f422a1a741d227106d39261a58a8a9c6b03c48154e31a37e00a2399cfed0e66358a362c2e30d8909f67ca80b504f938a62a78a98912b0fcc0678b33250e4cea385c3f106163e92331c70b0cc62254711c6bd15cd1c2e400870b2189198e42288950d7a15b4276d0c514b90aae3ae84b109ca11b429884ed0e5d0a9e62582ab01ca312c15386629c1f184c4714dff8c26280a11ac2350a61375e1f28a1488e311c41ad478d97ce1e323e7c4090f9d135e2be84d6834b070c0d2480f883a203a0ffc5d103fd34a62b790b887030e04816434f869e461a693c3bd1bad2efe1fa9042976311548d94ba5800602ba537c49d14dd235624e88d4807b019401e4671883219c2518cde304ce105418283f11a4d103e2078fae800f121c00342b1874a0ac201dc03b1e250cc60d58330941f0f9c4c445d987461762487cf95141d225644a890f146229743858080946f0bfc8684a31921e225451b859b1481243e06e890e835f0f9c69c81af20b5243e44a852b0ada200455d4895912a100c487870b0b161de43c18d550e4607c40bf88ed215a1f145188feb1455243e06e8895909228fa436c1f110a705fc7f546eba536162c3bc8d551226386c54840b78dc202da005c6eb0015212694d852a8cc7049c63c8f0b1875100620082df22e517661f3920489f74abc2c542ada346198c1004271896e09c206fc6990a6d008634c85348007000c0108e1f01bd090e457905881bf000c010882b0006008418283f11f4a090c00184f10042105413383f101be378c69e869f1c6a3abc06c870f02e5037e12180030d7a008420a830504ce0fc46f186990d3e0f7c3c28e351a521b2483080de8487000c0108415060a099c15686bd207a230c876858a8043176415680030042388c27d83c3004e1a0c7c48ba517ae3dcc12145d9855a388c81e85d9112913ee436880110fd090e27d843704851a0e7ed902c8bb3200446143819c0e3a2c1bd85368503011c235424398ea30ec1218c4a8043000c35e802109e20a041c08e07205a1a1c2388e9f0a6238a407e890f0ab6115458c84a887030ab400186bd00420a0431b83810bb2009a1c0c4730c061a0a140c637013e31e458f8997091e126424a8c6b18ea3a34632402180061af415683f1207a00847d2902d01fa0ab46ff402190a6000c1f884371c520a04703902d0d0e11c474f86a501fa45141c08bb10b42165422c866909520834010428180061af431b82ad207a4b9c42984371c52101c69e843110920a04524849f0d2e408c29b9231231d0a06156800307e249d4140847500ce397c29b88590cd6383a424cd3b2046468c424817717862efc1228b029c53000c35e82ad004d214e15688529173193c76a4027a55a225401388b89c471af40014dff8c6e0aa444a426ba2ba0c841354895a18a225245ccb3711711a0e34185fa9bcf37c485e829a9b9f18dc3984dcd8afa117c28942818502461c7ad91d11d0535fe5f382988c67182c2f386329a574be47144d2980da3732693cef30531348e2e2920a99eb156c7424cb39676381c255472b9cee1caa616c24719652f862c390ce97af30ec9398c569763381c816890f0a6d04265d88cd902122d4259cc26901512c6602380430a251cae39586348a67019c0358fb6846b08d42994811853e2a2c30c474f8e9e))) (q (q (ReplayFast.packedGroup 6 0x343c5aa8249198909ae5dc81b31605018e03181af14960c1c3058a831f0a0f8c1354b5d96c212345ae4c1580a2119a525cfe71f66273a031c063249631da0d0c0750341263600790748fbb0244045802880c7187c03181af03560f143518291050a27a41ba828d2231182e5258ab684d73cac52c40638c3e0a4414688d31c723b342e286190c1606bc18381ab00c6380400c800d00d20db4743928f02e5018e34b81af13d23f9c135932b09fa3b9424f8c3518a6309462a806318f909ae34b81af13d23f9c0d587dd0236127c048808b04d6078c4c6426b82ee39447c1826b1e76249c60e8b919722138c60a47dda65627a2135c41b07261f741354e398c3e234c71c89e89fcf0eac1d68a689c730c1c1468e39046201a47324e39851a29226d1c12f1c710e366d1838c9d773aec51e82e9139d29de0068172949729dc52583e31e5526360d58177131a2f0c93889648e5b15d43964fd7832a06441a54fc980e6073a7e2c30b1e113f068f581c69f6f0c840ab8fc8931b05dc4c68bc29f6b0bc416f89aa9f670ea44dc4fb19cc63ebe78c811e9c7b46f471e47ad8822063433687ad23a53e8e825807509493a461dd8e909f430eec0e74c9985ea326252dca5b1556087c4f546858d0a496a7c2cb371479367e1378d9e9edb02540904f679f763bcc1ab448389061a927afd1d119813cae89d905a863f0f7418f91008ec71d8c2134f01840a270a0d7c1af15c9286618382671f8106be50c81ae9db318942d64c99840a32620a3c147079210149334d898776362276ac3190736051a6ebc0e524c91f9e2ba87e69b132c9c0e74b7b87ce3622155cb7b055534ce1f38dd6835f06bc56445d58df207722d3c7b503a10cde81d8163164e072a0d7c82f066e2bd42ea8d33035e169a699c30713d20bfc6bb83bb15060e9c62247ef9b7212a22d3ced9132506be1fc90b1035e34cc06785a71ece078a2eacb3714b10cde3608a23080620bc9258f2b066e3b542ea87371e021fba2eac75513262a0c80e8d73096202ac2b484c68a1302240144337865247f43f787370e321c943aa89e9066e175413c80ab016a04f44c98e9d03ca2bb42b485091fad3cae4178ed51e553d0618d879a9e570eec925861f1e5627a41948205074e327c79ecf7f1e320742795c993150640745938fea9e270f0404a8d6e972703c45c94f0b82fe073a0f6c0e503da0722779c15502ca00a276cced91de63c0655483a113d13bce20183e7084e1cd439b8d550de607cc73980e5027a2a0c7f78af71e013b6619491fd08060f9c213830d0e6a1cdc0bf8d550de6481c5768aa9065648ba724c681083a0c1c13390530722113c1ea83211c913b5637a8a229d770bfc17689aa8d9f1b3c9b94e358c4e0bbc8e6420d841a00a2717c571096238ba315c62b1c693ab6258934c9bd73ab41d08dea9d5b233c1d388f09d1f15dc28a4e3b87ae09b48864e2387ee42cc0ac865f03d1375e90383a71d75131626291ef24ee162237ac5750c261bd25d1c6371745358e1cd87ce9a270be409f48e79a2612545b0435d9bba0d74948484d9ac6239c181884c9ac70bb41778850905f24ac35f882e8eaf437445f459f8b8a18642cf8ecc8deb3e5405a86f50eae400a417c82f0d7624aa699c3f9068520be497882f125634a44898fc311f6238a694c0ff10ad2f166e08dc894630bfc2144845925e4634485482f925e244c46583e70fd6236236dc62507ce0e6c69f46b987c60c3233ed2db23da06822cdc0230306151457143cf83062b9c0c18023105e2b8a0c1cb7300460f3c0c1854526e6287a0c1c67d079e166c01186db0a8a42fc3bc8d55108a29540d7862d1a660c1c20d8681064603d435c855b04ce0fe4067818301e607ac027870f005124e61f287ed8ada437a33ec3cf004615144c08990878f0f1c33e46ef86de197a1e7c59b0d7a15140118ac483a709b40e9427987c60bc41028279079e0cd2375c70f02f10ec62d183b1101a01cc72b91d48db7151401180ae8b37166c01186638a8a2bca2eac2f504f5112e518844a88b70c247d241819ede0e4a011c1810046247a0c0c0230cc61bbc0c080030dd6161c75e867f1bae188c22d8a9b07460ffc902873b0eb2162c2ab92950baa13c47f945d59bae109c39a875d09c9116e33186eb0302000c37787ed0046116a0c0c6ef0fda008c3318bc50dd63af46eb862d08b6100c0c092951271060633f85870afe060222dc21108b6100c94a8dd714f20ea4836445b8cfe3af42c384f10afe0cac21a85150a6205c4288816d1d863d0422d86a506e21b6a108c68708320fdc1da86710636468c5ff819d0cea08040cd84cb0baa0844014835504da0d3a5e2c6630fda1bac75e862d035d1bae375870c96670614414499988063e4a49cce1705f2285241ecdab20a11fb6377802313024abc50793370f3b0bfc49c473381ca3ba2377c6eb00462ae2375c6eb0d7a008c57346eb8dd603fc95690c48dd7008c711866300461bbc20a83091d7e0efc22583f30dd51bbe95790c48dd7285453c89db040a0bd441e43cd85ea497213ec61305f20f9494683cd04f9063e055873280730bd41028c968047008c01c80230dd61af40c7856d0b23162c3c1872312264dcc471418f80461bac33186bd060e3af431681af0cfe31f40c7862f04ce15b42c5877b0de61074489929901ca) (ReplayFast.packedGroup 6 0x4dcc4b8873508320c6c2d442638d7a098c4978f5f2189098e39c82630a8a287a131c7390cc61ce41df91a504c6205c3f883b10de604f433589251cea061c4c842638cca0ca43fb84150a8a02bc4c88aa50a9e0c241f6826315aa1bc4869813d12491ce639c8ff30cca4744862854f25a13fce95590c49aaf4bb46ab93729fd3166c01189289fcf09b407984b5018202a27ecc7dd024e04a407a865c863f03d418f4fc1932243744b84fb39c8245e4383c5f70a6d016e02d823b0e0e08821d8c31b07de0ec27d6cd350c613eae364927c9f130bfc17a8884895f161c29a853120b205fc23684af21313e1666b8b4304ba33b2265c6750995171e2e39130958318945604e399896093c63a492587da15bc0ec48559b720b4c1678d9b1b3217c47754845860e099c1fa90628d2716642ca86928fef2ee40c187f71c721af442288551ebe14aa42ad007125e2d1c48f48458d7a0efc422841306363e143bc853d10aa41ac7af858a90ab21548b789249f0b35547be914910b13d8e0748f629ebf15bc4654e398a8a060a48ecaef231a2a7a3fbc1831772151406e89128f230bb400d418397721e443618e3903060fbc5d2830b1b220f6420b8d690fee2b8c5a38af28fef2e9418580d316de2b4a0c1c1830fee247271cc6c31c7212ec30f8a1f0c2631da0c1c4bb030624a271ccbb90f221b0c57187f79b1a353c295431787da15bc3139025088639c43d5831702fe1bcc3fb8fc09b1b401c0574d338ade14aa361c7911c722ee43618d33077a36347af4f7982fe43a2699cf891a6502b60568aee9a670ef46998d8d969a058480e80bd0192197c7b28089038d1b0e71c8bb90d8636347afd2af0a5536365dc8e391b1a1b0e0018d731e1e15a430f86d70d8538e63c88bb90d7a03c4011840d03e61c0c3d88e39204a1ce2795c08f0a113b9e9b2809516de049c732c6df039d36de853920315a524762cd891c846b36dc11a4e5d8ad62ba272ac8e31302254271cc801125d212613481251f5a04a23c8c791177203745624791977203745dc8791109134c677983588f232ee43c88d309c6f244c2a58abe8f231c343c88b4f1b1b3e24699d2ab0a551e46699843f8b0e19fc195843f09e21e440b885311b9637a49a14d33a57614aa698cbb9000640445064c1da27a07c25dcc4ed14552dbe04a812889db2ee45b784ed02262972276c9591ae615a42764b6f8d7a2dba5b9c31b07ee058480e8b271f812dbe5b78b73147e2ee48588959135a0bfc26e4b7396e6256451f87e513e52dce5dc8f0f149a2dcc60e4b6f97720f0469883f500062dbc0b486651ad241a418e81cb1c6e35ba5b7cd3100062dba698cbb918a229444f9856b147e224c20183e51081334e77981d092af15bc2b58956999f352c7f6895a98e315ac8624bb9945631c447686bd17722974089895898e323b45dc8a3f1302256260eca3f26e627ca5dccf990a9629425b5c18d17012d862b58a5096ab0be44a0465185c631c2193c651064d292e2238f19167513ae275869291f34aac2c548e78a9e2b52407c3e7101d20ee1348ece8e73153c2a2854b15ba1ce4579480f8ade22023ffc56f07ce21023e7c995144e412446147918cca471a39cc43f15dd1c5e72e80490086047a389d007066a187c64b46c788064dda31cc5871d7a19fc21a8f5e8bc310347d544d78afa23e21bcc6ab1f6e197219ac3f3250109862018d3283ab023c0e28d8c80c7018c18581d500c60c2452c425f9856402c1bc42159cee16546d041d5a022288a0c5c13d26c9018e0318ac881df064490f40ed88aa135c70e40639506018c03dc3a713d1018e1f182db0806109439a8d5500c60c1c70c8a5880c70f8c4f4880f1446018c20182db07c6109439a871d00f603b452c89e9040a1cdc3928d5501de24ac5ba801b03e22bc4554817f0d222f8415f86ef213503be20e806324aa426c81783d5027a054c19a831915521a041dd9283071e00a415e91e481db288c16d80f118e101ee1f189e9101e0b6c4c983e30806109439b86f3240e2bb439a8d5503e205fc03d892b16ea0cac578407b85b608546ac80e507c6100c21287351aaa07c40bf8a2313d21cdc379807b15b23db404a81d480f7356407780ed07c6100c21287351aaa07c410287370de6481c57687390f221c5c41d85ff04c2097c324807b0bc218e455482271fea1c4c578818b0d8d18e610283e30806109439c871704be1f3c1b487ff15e1135e25984d923b2135a10ac83f144507d631480f1056607d410e8fd8835f16047c1406393d20854031830b1445018e10a8063060e288a031c063035e292c57a8ac90c722962407c02d15e9085603182730c3e492c3608309042a4c2c5414215842a39549108f7b1e323de46988b6b0492334a377c3d51dcd182e008800d0351018e35e806286eb182c1ba824704ba2cf21bacccf048a2d9a12ac37504aa09441298b6684ab2d5412a8d0e86eb327c654825d165d018e0d78a4b06ea018c183861f24961a8c62d406380c60dd488a81af149606ac08e830f13d2033c06583251c02006403981730d4606b21bac1af149606ac031811d06ea0c1c30f924b1cc627a44048c5b078a0c1c08c82b9057e08a44078f710ac20fec0ef86ee86eb06bc0d5811d061e0a3c141828b13d2202473283750789083e10788e696072c8c0dc8bca8c17)) (q (ReplayFast.packedGroup 6 0x243c27b8a1e926301844fc490f8fca15bc20180610a8627e450980ed0156268c1d38cbc9207137417f89a48fd3112403087e9121e250c096858a8fd34dcc39a8d551a6e05fc39d87590b1623ec4ca86390656353a31ccfe70a363f041dd868113f6307227bc4f10c71053e7d78c2a825b100c3c1872300bf1ee4498400b80be018474287e91a724b1401a812d029e028c0054449889213dc4bb8903140d13de22484f712fa018497486f3240e29aa432c52b177120661d3936e8fe30e6c40c4449889215bc1f387f110ca220c99b82ff133d21963f284488fe301843f289f8889325444c787f110ca1e0c391844912611fc603089610fe2250a4faca63140e481c4fa4a639f2a249455a814914c5355e0558e2e9a4f1bcc693425f940e272c102825e9a4f4dd46fa493188064c3c4984c1d87764a0c20c80ef005101567c3805497af459c6df4b558afa159c25a84d6969f058c2bf8e6b0a26198496149fb82ce118490e8eda938f3b54451491d82ce118428b47c78f8e2b8a454c2f91ea52276903889d216e27ea441d2070de61dec432c56b0b151f1e52a9013143d13b61768b548997182c79b8dc501c510060b2809303a10c5e7f38fd885bf40644c442ab85ea1e7a030c26305be457c194826305be01841e081830a3636dc4e3831706520b7c03081830a360aac19481830a7a13b42068bd70a7a1b5c45442aba0d60aac87943178652098c16f80610782060c21686bd1e82132a16fc32900c2098c0c189c7062e14f443282df18a2263a16fc32900c2060c27682630782146c628840d15fa2b4c16f84010f8e025439a813d1aaa3072432c32900c2060c29e8317138e13b4131888318a225dc43292a52479220e131888318a222ea18bc6bd0e1a271c19480610306247429e83ef04c60c6c6b4898f04c60fbc18d8d690652098c1e0806109da0c5c577491d865201840c1853d04c6314448e49c7865201840c1826318a236ba441cdd92291102e205926486cf0d9c37dcac5031a2a421b3c7791aaa34dc0f8840915210aae05580af05560d9c9b987350d9f355486e883686cf280c445830306cd0aae5068a9111560bec1b34211815e1de43c18d550e464374108840326e607cc07488828423271c057406184c6314413186fb078208440308db704c5018613186fb0556084403080af169e349c2b586cf153d349e201853d17af0f9442088ba969f084472a44cb8a7a2472155c16107ee0c6c20c84cb20d10846030842104c61bec1e08b4f04220aac5c0d29521f90aae5a6816107ee41142c091d503d60c545c0421180c2108413186fb02c2355c5a782110806253418a8bd70556359a5ebc97310822232030c2630df60f040b083f700c2407405e80c923d240fc7dd406184c61bec0b080610d7a355c57e49c7a1ba2a42030c2630df6457c1e08061015e271c18a858b0ef2355486e8acd24be2a424e3c3c102c24cec78791ed25b63d040d48d2680c3271c0304b8187b20f7406280d71eca469c0e649c784c61bec10883c102c20fdc6b9933b1e1e1054693855d0ab63d840e8817f005e0f7473e804105b2188c7388d99042e2e045eb89c680c301844554b7387662dca4a6c56b14351bee4a686fb2556098c4459005141a3e4c0408a269f27253450d8263078214f42a48a1f1246284a6abc3c10c5f468c33f8ebd0c5e18b422782ad23c21a924a6cd57129a4aac745d0c51329355e4a682630782263c29e85491322248c4c2494da556355c4a687e51ceb43145664d578df64aac4a68263200a253e86288c2929b1af413183c1120614f42a487e5158a248c55849498a7a22ea481c7e5157d1bee955826307821bec481894d0a7a15244a78949124611144a949038206390c6ab89031cab02bc6d7c53d1435240e13186bd1086240a6abd0c5144d1bee82381030df602bc56ac53d131d1bee82392ab04c61bec3438fde8fff10143ff4923a34619fc75e914d089d1bee37d8970921f15bc4a849038df627f241bd113114520ae72082330bda12aa383ce410e0e08ca40bc31b1ffe074c7794663921e2aea131c26306521fdc6bb826306521fdc40b87390cc60c7c40d858b0ef23554011882b125120b617f88d8902f098c19487f71aee098c5d28739102e206c2c587791aaa20ae86e890a902f0ca43fb826310562e9439c8d3d1ebe205c5b58902902f215c72188ca8e73098c19487f70b36198c18f854517490c7e20e914f07ea0d0c1fa8267060e034c7f38845053e2a2c18f80288cc7098c19487f710561c322c8c56b1245098e13186630b36206c2c8466384c63fa419487f7082a166c48f8739106d0ec6259902284c70ec41318f990cc6238c48989230fe30be41f2856b266d198e33182631f324692331c3290fee098c1d88f990422198c4168e8a8cc715ac95d8a1b1b5e2a7a1d8c2630762198c6c691a50a86435c48c4739877e355486e890b06361af47be892e8cc70ec413186bd02de248c638892e8763098c1d885451b190ec6131900706521fdc35e816f04220ec42b5903d0b5303fc57743b1905a431455642638762098c48988cb0fca238a1d8c3b104c616a44be89911aae25422d4c263130210fe2a28ac487630ec421f8e55254a26042018f9326e626544b8873518023faa21fc2631c6e10fc56643b184c60ca43fb8411022625f44a892a51f26) (ReplayFast.packedGroup 6 0x12c056850900160f0c1f9901f200e28545a389f28a13012c00584c18d7a289a056c04b0016142435e80ad1f4e1302284c00b0d7a002c02589310786254490386f10a9235545138a131ef2450227bc3d71f2d13062b5806112a636ac44e40ad8ad613da025c04b015a002c35e85a8809702b402588ba895f3a9429b40ad895e02b42b5804b0a12130400586bd07e615ac03092811856081422289ec8983002c35e83c31186104429e88bf1e06130488e88b72032224c20a8ebf05b61e7a284c00b0d7a018444d8445150d130692a8da9018a3ada257c00b0d7a12bc82384af0ad611144ca44af80161af40258c71118502b6025800b0d7a15ac2578445015912be2a4856b218a22d2221ce6503a108d604a8e6526c9012e005804b0d7a08d41e1900707e6407c2608aee846b012c00583c3095e4d940af8153012a401c30f83f3203e1af403085090d12104435b8eb71d2202f43a4855d0ab608d419a83e90e26110c80c831915351c4e4d68a4d0c264c7a35bc04b0016401c29e83f30786407c3e3868980160f0c80383f3203e1af457386c514b9142600583c3012a073c0bf806117722fe454344af8016012c35e900707e60f0c80f84af015a13062088adf20322942257c549015a104480d8a4480ab07440e7813d02fe4c44492404b8096002c35e898f02262bba025c055095e002c03083c30d7a1104284936521d205fc0c9817b009e1a2402584c08d1326541e8c971127e081417a83d1073a0c2464945098a9231c456e44c1a622481a02ac4af07d2002c03092ab15a6044404a83c300aa4d940e7813d02fe06440bd804903b21bc46aa81ef01ca0482257c00b00c21af495590c5150d11266ff8a9a87a325c41e8895887cb0f0c0e74337840a0bd438942f38786407a088cad5132102ce0898a8680ab0f0c9b2809523f2073c09781a880170cdc506800b07ca15b419b88ab0b161df437489d101660bcc088400b80160f9419b8055095e1124309856d157e42fc3bc877b0eaa1302257c3370016018428481631d3a398c2574509866e2bf2257ca6b261627420fad00903e911063eb92f31d2201a4341822b08810f9619b805515710cde25783e5066e15b40308e670b161e0c391905b074e268a257c061066e27e21f2c33700aa285219bc939066e01541f24337866e0154005844900aa2e02224c16320723a7402680bd1fa23d9440f44358ada219219bc93900aa2b8c02a833707cb0f9487288b6866f002c19b805500c207cc53c8d1315350cde1f287ed00aa2b8c02a853d15bd09e61d3827884232a1c3f88aac83e70eec19b405583e6283435b81f300aa002c2c084350b0e22ac108816309e237dc6e684b301d21a24257421183e608443f44435801607cc1088055015e1adc3f481630a862ac486991db0892158421a86951c1908463bc86b703e60844284875d1aaa03a48e481ef02fe2d24548421180aa14243bc8d5501d207bc0bf82110efa1ba435b800b0b020bec08880ab08360eec340925907211fa695d858a8d6f14240f980ff159914260f98055115507ce0f985090e6a45840f94509880601847338d7883e701540f9888a89db253499a41f3908e018400580550e1a226c0f980af26e643f439a87e9207907ce4a481630b024dcc39a82f91aaa04fc69b88a302fe0eec3598681083607341c9839100d2035c1ea81ea80ab015450680550892015400590af157e40bc0a9925501a202dc7b6814f8a922ac202ac00b21360f5c1f0902f02a6495406890af0b02100c02a80e5016e07cc6aa873508520b6c5b7812901123f8c080405f81ba2d8202acecf0a120482005c80f0ade017c00580e500c2015494b858b256e104420487790ef6053c3ae86f313ea13b47ca8ab889db28144fe84b10d6e3fd4365852514110156407805f00aa22ac8238a0c80ab13b402f880f0ade002c072806114d6220c55f929710ba102420689fd00aa27ba42ec05f101e01845358883157e13b42b7800b01ca4a5c20484491522015607980f506f210cc02a44ed80be13b4407c05f12f91f962088e7880bf017c00580e50ade4a62359c1911f6d017e00580e5080607cc6aa873500c2017c742400b80161acc3f2880f22122212407d04711551f964be86b380161acc72187e511151ace03086b310ba4a144a146b387ca100c9b982f90e6a385c6aa911325a5198e07f897e89ef431444644618a5628fa0a7c6630d662aea005c14f001611844a38d3313dd11860a7800b0893404451f414f829e002c2248a0d1f162ae2224c14f0016112427684f708c22b1403085431562025422a84a501da27447318db907764caa230c56f06ce162a02acfe70d023074047846100aa2472276c56f1ce907d68628a92829f25f4005c00b0892053c0fa84ec8fd3300419544ed901e27ca0fac44900161f940a7c14f01ba25020a7d3730e6a355469b817f09da053c0fa832b132107d66aa8e19199d053e9b987351aaa34dc38e8d4b21ba053c4b8840307761a040fa8958829f148c7fe8994825b1a0460e400b889213f40d587e9025a15bc3f2800b07ce15bc20180610b161dec3c186f30e4634e4962905b08520cb405582db029d002e03089f7217e4a643bc877b0f0635543798723001634da096c0611206252c4a1812d217d240e9b9873b0eb242fc4c447e988921fa43f281131206))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b421f80138cfe161c2788df70a6212cc25a817100260e1c2f892a926d510fe01180550d7a38da096c02300aa1af421f891280471a2409685870cfe008c2788df702e212d41c38a7509a236fa096c6bd015e04b42a28912825b1af4344857f0016058c1fc8549217607ac45580c30a4a162c3bc8d55025a4a9a344c6bd1c6e1a24370cd3d00151a2635e92bb0046162c55c8779015e3fdc55f45258dae28fa0c7cd3d031d139e29284e68c73387425a86388047008c001800a8c73477422a88350fba3c8c1c3417d8f7e05f4191459996ea29522a4d29b25760f2c26744dd80c2226a262c00b0983018447f44bb8016411c471446184ce0fc44b58da68897099c18284c4887715bc41e4435a00e0442207d1c922262a4a1a0d1cb17150cee714890c866f398c7bf81ea866b15fc55142f39112081443c42b79cc63dfc0f241e387f20a2c144821903c616641a042a787d208141d5833a83eb3b4423e8071023d062e0c88edc829f387422a84b30b1e4c820a4cb4f207502e602a80b88223052435e8110829301547f4805504c6063c2608111029e0c2420a814911ee24045b590bf11e21de41dc82b68293063c02a892f0222053c184805504c6062c1f9859b1f4a112c0a4418b82220c240c780550316044c463418b8316232c7c588e2831710541338e82829f063c02a892f00aa063c48f8055031e2d1c47641498732063c02a814912421da4483414982220cd41cc818f00aa052447288db1c1e0cda0a4c61f031e1da470788cf00722372088c18f00aa244c02a811104c6063c47f411180aa0f8c0c784c10b161e0c391905b074e236205cd36111b1028e0e581cf011210ca02ac03500160c2c1f883c308720ff41798509022215bc2c59297054e1dec0728d27177100d60518055006a04442b7858b0ef235540a480b900162afc4418a6b1aee0f0449192a6817300d405c8acc829300d4051814f157d02e6088856f006a162c3bc8d4b0016052402a40a38172015401a81110ade002c2c587790ef6355437990c50316028c953418b877635dc535818b260905266ed81f4817304442b78035218a02e484480a281732ac42a18ac481472b34548883306550156088856f08c200d60058435029212ec207831f022215bc0058055253213742c580e50ef21dec3c18d550de61c8c69b92c51a72417401a80a301720e64370843b100e0e9c1cd8ee91025103e02a8111086a052425d856f253213742c587790ef635543798d37258a34e401a80a301721b8421d8e190ff505260058149083a099c18381110ade4a642c580e50ef21dec3c18fef1aaa1bcc3918d37258a41740bf80ab0732048c0448e4922f50526088856f0b16103c3bc8d551c321dec3798d39177205245284435822215bc26e82ff218a27b2207c1110ade162c3bc877b0f06355437987231a6e34e482e817f027a0e6440e9077081e0e9c29589ac881f10d453c42e58a562902153c2a7252d060e1f182e51c59044631c800b02220c2c85883c31d7e0f6c3444111801618e42848971001618e408883c306161af40c187130c6e24fc31482e9073a337a0c1c71312b10446005863906160fc41e1843907b21af40c187131772103c2a48110881f2d1c4b441119ad204420c1c713001618e428483f106160f0c35e843903060f6c069829f0c222ee449f840f13291c4e0058e1f0c71060e5dc895f12da262c78d81828c73002c31c8f83143215a423086390016033c7c1856914321b641f19299266e039416d81248d6f155c3ba463992fa18e406e89588c731c4c39c92af25561df431c86b71a9d18e695792ab08060f8c0a687b9074e1cd41868d5502fe18e23bec7130e7226541f187eb02991ce639c83e3266e220417f89328e73002c1f19299266e162c07282ff0f061c8c82d8d7b07323ba449b47138e26259c21a90bf0f061c8c3bc875d0ada4a64072800b1d163fbc31184b1127e139417f90a908da25c497987388e27259c38986d88e73100c2c587791aaa07c44298fc08e27100c005870d063e4abc507879d1c2d1b6606e8bb88d8702fc13383070b522d341a58f650112323c6a246b78b0e13c41958193032e2d5202dc3b3102d00c6018805a8d130c2c44a461ba1622dca2d4c0cb1089166e1f9901e8a93146c361450987e23f12260c81b105d11065dc8a2880ab09cc02a43d183561ce2193c3290fed060e1948182827304e419343cf818e20ea16fc1ab079d063e0d5859a82af0c143c2404b82fe0f92005c00b009615bc02a90c50981012e005804b085a01544a840b3894a449c256405580161af40c78055208e15bc4a74055831e002c1e1804b016602549b281cf00aa055c20883d11f162b9a0c7c00b009610b422080ff0096002c0c7842d10cd063e025800b016602541e181cf26ca055c1e8861b085a11044c4861308220b7c4ac8309016e063c08f43d188aa03b425280750cb902ce00586bd07a215bc059858b0ef61bcc005804b085a044c3e743d18016012c059842d07a2110635e899487a310b405dc0ff10cd02ce00586bd07a202cc08989ec81670f44025806101764c2c05943d18016012c21683d1130e4b4486243d18096018405d80610016012c2168967078626541e884410a862642168c6d91aca00a2056cd9905a1012e0258a1b015a012c00586bd0ad6289c222888a815b) (ReplayFast.packedGroup 6 0x411c3ff88e31226162c18283f10ef2352c7a58fa51215017e2b7883d10ad016605c8035801600d400188c3125e151402f400b8176044c02c80bb07d615bc0e985430a7a008c005826700062bbc56e858b0ef21dec6aa86f31bea4c14055813d23b6037420a83c307e20f7c040813881bb000c386405981760fac2b780270006230c6d58058817700d405cc027017502060118da7060a0fc41338a8b08320a64143902701ca009c00188c300b207bc230817f0d0900d606e8027817204b447d8081006a009c1e889f88173053421a80350172009a0a6c14d01fe04b20a6c035004e0f4444d412d806a009c1e8807d80062a1a02dc0e9114100d601a802707520f8c82d87351a9647d402d8027006a0ea41f1830d02fe26645ba800305be06ac03e814d025a0cec09680d10b021a1c74f8dd30dde07a20a6c00315e501f602d8027006a0ea41f1905b0e761d6439a8d55061a05fc4cc8b750842000c5d280af0b1606cc03e840f114901f627880270356108400182df0b023a7c18a814d19f62c5c58c8ef480b700d401383a907c6416c39a8d4b23ea009c2a5800315dd00d603e805b0006009c16f85451b1a10d45d2854f006a05c4459888b23ba47447f6813d0caa1eac39282a710f905c602d8027086a420a040c18f004d016e02d807d81fe00d202dc05b006a009c5998a9080b7000c01382df0b02008c02d88ab01a205f4076854f1561016e455802707a2000c16f85811f0603442a5825e806b00d402d800300fa2ab418c8027073e040c00182df0b02386c2a586fd15de1c942a78add0a8a11545d280af209a289c8e8813d07d20ce203ec3f30206000c01382df0b020f440d58023077202045d280af144e06744f68337232e0eac03e8205165502062a2802680b7000c5664035806a000c21a8acc804f016c07f802680b7000c49786e1004e03fc02d856d00160fe40018ae1085a0cd44ef8aba80b7111499a81d30016008c00188f501d2162c20492b70ef2016c2588abb153a0c143f9405b8eba139c397402780b605c4202802700aa098c01180810aae23fc1f18e7911f6189407288e31a7e0c8c7cf408182e2020402d4171804e10d40b8405b804e0154001892e804f215c01a80230016074c70f8027231a016c0e98035231a008c0058e1f004e07ac6bb853d114107ae29e8898804f074c4558035080a07ac01392ad138e002c1fc8335018642ec0118c1d0cd6427a0f5c94903a7002c02a8ba4835f1a7c65d405f974a411c513402380be2ee40e9843b0046017c4ac40238046017c0d781d303d62ee40888545041a04b417283e3075234fc001854f132d0b9608884350a8a0834096854f1469083621a8bb9000628ec1f183a9162a34fa0f5cbb9218a15ac4ab843509d228e20e9c05f0046015447641af8046015402f800311de2ee40d7843b12b506be02f8003004601544778bb9022210d45208b7514ae152c529812d0a9e291a02fcd331002017c06ec0031329017e4008023086a037402f412d81a218e202fc0030c521adc172405b914641ac44d40358006230a011c03501fe008a01ac0350006297201ac02322921c0436980e70dae155c39340238046224a013c3cb0015008e40080230006009c5d290111119009e00180270a8a2162013c003001614ac2b592d3079622f2011ce950006009a009c3f91b82361a001c01300c21af41318035174a016c00184fb0a86162c968843d2555000e02f801304c6000c03086bd006a2e943bc8d5521ba1af4131803500c210748a78023106d016e02f801304c6000c030841d229e008c35e8035174a099c1fa8d3d02c2441457b844f00b6162c2b4929503d61a3c14591ee80b71b3c3bc400380be004c030841d229e098c01186bd0a92162c01a800306cd008e1fa83b303a6016c18d8f051ffe0832009c1af00aa008c009812d11fe26044b341af8046004c096885f1135004e0118327022201540d784c1025a151401186bd1cd204444fc8a8105f2004c99b856b14f90c9e1938023025a1af473490e509b90c9e69e812d0806008c44d8a790ada23d2096c0230d7a29aa02fc05f00461b6202fc0230d7a017c02a832714d5017e01186bd00be02e61e88a6a80bf008c35e84c500be1524489405f80462ee436b86bd070d008e02f843b00be02e41d483e300462dd482d830d13221cec0bf8759065623e205cc0230d7a25f202fc12d00be01540118f5f099202e2096c02300be0f8c87292d302590e1e295888e80bf1af402f817180aa244a02fc0230d7a25f426788ab1226162c47a80e90ef6102495b86f3152205fc48d9304804705c408880d100460f8c1c383a900be004c21f84031332491c06e8aa501ca166419180ed11cd017e011838707520f8c21f805f0fa2155c2b58e5d1d7a266482d830d0c462a7c39a817f0eba2514272405f88061f1439d875900be162a21fc02316ea0e1e0b8811101a2015401183e3070e004c49487f101ba242c47688d9074e0bfc6ac80e50646150c0768918870f05c402a802307c61644416933682e305c41c3800b00460f8c21f90e510ad10fe1f183a916ea0c343fe80ae870f34f401183e321ca4ab4096417182e2000c0118387108e13b21c3c00b10ae222c81e83a9115105c60b8800b234905c669e8023252a04b62c587830e460f8c20188410f7221f2011c0230222)) (q (ReplayFast.packedGroup 6 0x27146eb8ee8833b0f9c3f583e70e8e26b20c7c3e70fd626ea0bec96707c626545d0893e82e301c477741518af24df20a7c0b7024d052e20183e7029504e600280af01ee000c4608039000a02bc0a785811cd900e60a786bb027200e20a7c003159204e60098e6721c904b60018a228223000c505926b14d1030e0018aaf1162318456d401380261afc00280af0026387c7ed83c31e06370c1fc812d0862078c08880c30e9215742ad8139032e2a841f2413997ce22e41ef82a10a6219347a186a481873c0c0618e890c9e02e2088c005015e004c70f83c31e06370c0888f80825b000c0098e1f000a02bc34183c31e061af46e183f91d7e0f6c0968113018637047b292630c6e02e41f2869700d64d3c1548a42825b0f0c7818dc31f0204b40618fbd1e4104b66e183f91e063afc75b83db1e59044e7df8f20822303f432d4013800a02bc07b8005015e24d400986c081733d940148eb70a6e073c23c847e8027001405780b90222099c71283f90b0e107475e88af198214d40a88f650026196a088ce2507f21a1c0cc8c1d1e76030c0f440b9800a02bc05c867f01ee1b0205cc0fd000a02bc71283f90cb63d9429b827f1e76079c05c806b000a02bc1898e6d021f4ac405d401384ce0fe400280af083a3af43648e451bbe18b471982cb00262a2c3eb86190b02090a075c003244902e60af81530f19001600290310101001605c86bf000a02e40758d3d1cd21aec535889b09e62a1a075c00501d6043c05c86bb14f22a1c81989f8821f02e4002889b13be3722002c0b90d7e0012075c0b90d7600e601c8acc81bb3cbc7574005817203ac69e80050d76044408780dc81d700140758039021f100c08787351aaa352c7a5883681d702e400286bb159a230c18180ea82232b344618a2705ee03aa087c14f138d03ae09f8aac81bb02e400286bb159a0316548800b13a1017e558853f157d00e655c92691155009e2028d411ff9001601380b901ba001481d83bb02c6072c0bf805f0af6371c71d8419062a47bc3118e70800b02e41dd857b004e001469e925500720c54062915903a2073c0ca86df1bbe3f82062c3bb0d76043c089811107ae3dda01cc0b9000a495469e80dd0776009c20c857b1fe203ac2b1821b018a1dfc7bb8db11fca0f543088e53062a00e4202812d16a606fc1c8866b02e104b6445881910f900e601c8a0d05f64d5a01cc315110a21cc3128c98800b037405c83bb0d7615ec01380050072187c71d82b7062a044c93b8e4d22b22d4c88e812d0c3a21ac819887682270eec20c810f059e0b546cd8d991f1a19a4352838b0396073c0af809a8073001406e80b90776009c20c851b07f2099c13a8229032a4a0c0e7866b0d2e1c144e0806505b60b6431186a90f661c8c01c83e3236d00e69a78ab0800b037405c83bb004e106435d857b022638ec002877f1eee057c0a983d505a20adc18a813902fa2d4c0df83910cd600e4202817182e23ff201cc61f141a27440a6803882fb039430f911d025a10140be41838cf6322a0bed265116d04e620c80a9059e0b543068b34800b02e42bd80270776044c71d80dd08321aec28d91ed1c8a0adc18a91ef10aa188c6cd8d990cd2001409c84050d5a05c63d98723029f0f8c6bc41398c3e053409c815f08d6128c2fe8a0d05f616b20a6ca0d0c262ae2002c02708320c54167861f223a04e40af81df08d60e2400287d91a5a0bca09ccbcf18560ccc1968d10825b0c5443980391109044e13a8dc91c4a030c00c82d08223495406b809b02a60742087c41904523a647ff40eba4aa3fc4168856102a6062a06ec0b901ba15ec35d82b7062a289c1e689ec81bb0eec01384190d76146c1fc82751b92389406180190452065494182d1039e1a5c38289c105164d3c52489d8817301f400180b901ba1af44f48aa900162bd206ec0b9004e0fcc1db92810006288c98589e88177000c46040b98006015494288c0804f02e48188027145602e435f80bb0172009c06e80eb017602e4818802714d639a491e40eba06237240558a6b01ce0bac6c040dd81721aec8188027150d02ee05c9031004e226a05cc02700fa0206001880280fb000c54140618006080a02fc1630efe0eec02f40598006016202fc6b30f6e072a013c02707c6017c449806109e62972030c00300be1aec52c405f80be009c1f1923c80bf009c1f1805f0d76230c31390210f661c8c0c1887c80bf000c91e88c080b33c04500402780b21afc001805f1a7a009c4608a5901d6288a02fc0590d7e000c02c842d004e2b944608a5915da15c431382ef0822039c27790211c6a191c3d587af0d961ba438f84bd021e0acc12489e880b3009c02c8d3d05ba0c4435380fd0c6e18945d780e90d4e18dc44786252029016601388ab147e2ae407382ef00b2371c81d861f0622393c50686131759016655c8527157d01560018ac8804f009c01ac6bd00061afc57a402780062b24011c6bb1599002e1ce87688007000c0308263004637e406e40038006044c0054003800601f2005c003004e259a001c035001615bc41e856f00aa000c862892e806b002c0888055004e000c4ca88cb0a8a152c2a78991131e26142be91d108aa00d40a7858f01a634d44a8861108220aac49f403588e64c1a005c00b006a01642b7805f01022e9441e84ba8103017c2a2856f0046) (ReplayFast.packedGroup 6 0x308415385491c31193603183f50236025404780890e8a055418e83c106a635a472c44b784d202fc05484b71021191e81884e88c7313c427c81788197032c17f82f50669189e1a58d2289870bb426145278a4e015230ec3ef17b50bde17482e305ed18660548f2a8bab1a7496f45b7a64a12542478ce48b5b101473c45998782334a2c8ca1f0b224a943a389f3080a4634501831b076a10647be89a30e6a28c22c8ca1f025a40c44718f990a82286a2c7d0250f621c0c945458b822e110a2bfd1791f9208ca2b7c56f0afb1af407f82748ae31a5c83d4383972a0e0c077456f89820c2405d456d8b2a41e22b5c56b037a06ec580456b961206e45dd45599baa3eb22abca270aab184c57345539bc618dc0018d0c8a9f0fdc9b5454b80f60f12065c2eb05f20bda004c3f507be3d2400480cb0a5515261f38d550e6a151627d84288a8712fc11e453d8542087c21f452b87aa46420eac1c303a914a604482308a4f0bfc17245259ce612f228ec4a1008e11a2263c1bb098d00ee283803a8a03124c6d285b689ff148463640038006488227dc0031d7513be0018fb489db000c52d40638006018a274c003105d139e00187cc80bb000c02e44e58006155226ec003124d135e00191fc89ab000c92744d18006492a267c00311ad132600190e2898f000c3a144c580062382261c00313e113060018a58897b000c57244bb8006264a240c0030aa511e60018a2e88c3000c530444580062a5221fc003151d10f60018aa88877000c555443580062bb2218c003143910b60018ac2881f000c5784409800624421f4c003156d0f960018aae87c3000c47e43d1800629ea1e5c00314fd0f260018a688737000c5424387800624221b3c00312590cee001892a8673000c48b43378006280219ac00314150cb600189e2864f000c4dc4311800626aa17bc00313410bce00189c285d7000c4e742e5800627a216fc00312f50b76001898285a3000c4b242ab800627aa153c00312790a860018a3c852b000c56c427b80062b2a13ac00315e9098e0018a2484bf000c56d423d80062b3a10dc00314e107ce0018a1081bb15dc21980dc831f100c1d1818518e6386c1e48fd2829b05340a7823d18321484683414f997e1484601414d9e0e326a0a4c065222103162f2829480bf000c0a78ab1029a2b142378ac90a8e017c48985771f962b343128411018a05fc29186fb0d5e07cc1dd87ab0f5e25f40e586f30da604f40b484e514d6155c98240c580062b240a68ac5029e017c2bb8ab10a8e244c7e58acd0822189410d8561213a29ac0a490210f621c0c2f08a3f1fce063c062414980062b2402f85771562151c4898fcb159a2ae40a484b11d5a25f43af86d30aea1ebc365851d0d5d086e001814d158a053c5588ac91fe22ae44ae8eac829b000c56485831fe2097c55f821b12fa1aec566814d04c628fa0a6cacd1572053c55884b1029a3fb43f283070f56039409287551aad098e0018ac90b063fc45a38ab884bf000c7378ac8829b2ae42588575141a053405a9041098d086e00180f715910846346910683bb160c7f8414f80062b240a785830046244c73686bb0aba2b343128e7102fe06d40108c56829f000c1088ac48047000c564821b0af22ae42b48023029e400c30881dc829f000c0118ac9043615a42bc857b12fa15dc55f825f158a098c55c80950ea61d6c3ae86f917263e3c51f8a6b060e2d342d4814e83bb000c0118ac9043615a42bc857b12fa15dc55f825f158a098c55c84b104ea13fc28084c30ea61d6c3ae86f917263e3c0ee8a3f14d60f8418386c31b0d008e0018ac9043615e455c84b1012a02ac09080e50fca008a13ac0031592086c2b485790af625f42bb8abf04be2b141318ab9096202542ac876f0df21b4c5c98a3f060e04a405586c31f1e29aa131cab9141a4bc40a680b520061f543ad85010ba9097e00182119592084401142439dd60b5210dc003159239b4562858d0b0a2b34108c62520421ec4381821104362afc27787650daa1c0c04a824326020394093812105b6097c548866d0a5211b425585fd1b2d097e0558d89077625f40e781d10ae63f5c09e92f103b9090e28d825e84371c0c28d821b012a090c12fc17f1f421bea121c003012a2b2431085630bc24c0451f80e5024e04844e882db060e02ac7f68f13141a1eac535871904f618445d8814c84371c0c108c4d51225083694983a5113d080e1e98f1e83df01ac24041eb800646ea0e9cb9909c631520cec57b216506560018ac900f7000c09f807b15062bc44c981951ac62aa20cac00308062a0c03183bb0d0227a41d382ff0f72338c39a8d5524ad01ee001813f00c62a0c5788af507c610143a3819514b20eec03d8762832b000c54180eb0ed22aa209fc6bb02fa06540ce82f915e62a1c09f8aad03a620fc9b98a5d0e6e3f9c379818f176d074e13e8ae6833b23ec0be419591f626520c7c3bb0d6618840518561032a135a0bec17d031e2bcc50f83e70e8e29540f586db033a074a0f5c3e70fd626da0f1c3e70c4a1fac69f839b1389063e0c78a2702fa063c54383e703c6084418383bb13da0e9c17f8c4483c7052c52e418f82fa063c1f381e3033b034c0ce8307234204920c7c18f07ce078e3f589a2831f46340c7819d03a70f9c0e98a9b1aa61fac1dd873283a710145bd8399074e))) (q (q (ReplayFast.packedGroup 6 0x34c14d88d3203e044c284822f063e08d4093411387860c1c1ed83f1203e14240118089011e0254116811301a60b7c14d831f8b3e111c17242df9ee6485c10c8e9b0c7900261fa80230b52107418f8267229e02dc25b8009234e008c09342d185be0f241f382d085bf0f8c1f582de80b30164230455d9e7a20622a6c3d305a9141610884c58cfe330a13cc3f70636106c64e869117c23b1c1c885f304f2451222eccd70a42303222dc30105d5038e737904b08ba115407141d5811207521c5c61313110df61678d9f05a500d635f8034838f162c093403585ca36d403e830908b60fc409683cd08b60fc46da807d006a0c247bd8f7f1e3220141c5837d038e0cec1d581ac87c30814930431786120c5c06980110b1100d61dc80348283084c7318045025100d61848141203e10641ea839107ae3e5c0bf80e5006a09fe8078fec82830c2420c8ebf1b6a407c1ea83f1071e0e441658fb104fe3f9c35f85050e2e0b941f0807d075630945e18205028225421f0c3e1079a1312282c6ab01de3cac08f427f8d7e09fa191d31713b509fe1728309203e0fc430f84d11b6a10641ea838f05963ec413f424f849e0c8c64b825919510c8e129824b19f909fe6178c4f0496316a127ccdd1a1e093c64f4279858e3b1a0a2c055075a0bfc28284030856006c6ac87350e6e10f407280f11aaa352c38c872509824bb40f88fed081e05fc13a85870d222ffc195807d086a0514130854d09760a54191812d1e7609fc29b8279237e11d430884d101ae136a282c05521de02ea030c50500c201f2282d28500a91406903843488830c4422083a7054112c60dd8c54883f3404682848b16a10d562828500861734042498d0a860f008c6c942b3982e06cc5a8429181e218944d741b18c1a136a0a5cb5d0932123c68d40238296008c183830b0c9e34f402a82a705b6100c260833b097638641d683e721f5052e0d8829102960c1c18582db0d7613d41d6842b0e6a35549768b150b0609a4860862914b906c618583070522052c7e182db0d760acc20181b10af239b458a90a51aaa1cd421483e7127d0ace31489a685231aec183863718f10a1614883de85072c940d98bee84ef31740de8b2484d72fbc0da8c5c84d3157479741e39fba2de20d8c9db13da2d1c4d6417d9bd63984479414b804613a2099c133186216fc61341338b86170463440b384d606e40d88b048047008c0f183f5056612c47e18133060e02cc2bc80d316f23db4736828d0b5a0f040e78ea906360d5434e8b2d135a052c49f40b383c60fd415984b10abe04cc183830b016602fc14182930d760f0431b81d1039e183c7798fd704ed02ce18382b3026604844c6802303c60fd47e1830b05b61aec1e081d1039e005413480b3083e0f7c5df861120020a12059c1e307820c1c2588133024226340be8fdb063602cc8ad846a84ef107c03a91050da1008e258830b0045078e15984b11f8604cc183830b0d7619247ed8e6d004609dc4ac8a2b03c6297213bc56904ee1eac3d787b10de61b4c381864d07ce07b2326cb931b6509de81282768c9312c418582b31f8601ec01142b3860e1304185830700c642c4153813305b6192407886290782193438087030e3e1ec41599025043a087c13d9181087d193678585e08c93018c8588307051116b67039303095512c618384b100c642c414484b100c60c1c18582db05420bac1f285ff01e218a432491cd0f1e09ec6aa871d0bc20acc0bf821f1fd610fa2a1cde91e9a006400681cf03920f040bd44b1860e3f0c16d864d0a8612c41f38b371a861aec52e44b192b212c407885ad0d7626522a1c307026605f433085430c52293233dc6250c52293a2a1c64d060e04cc0be86610a863f0c16d8a0f0cf603c420189a90bfe231233dc67b135217fc87391e30c9119ee0a589888a8705f409983070cc2150c568466181a62de42a48121131a3f722a1cb37148907b620192c503b202ac09e81ed02411036201840d054113d63128629148105560aa89c8850b297413bc14b132905f60be816900c6058c1858e6f0cb505f609981d102fa15dc1e0806282fb05f409981d1050a09dc31042859e26018a059c0b3024105f627a817d00220034142813303a207241dd81a90d3e4c5227ac577050905f60be8284851312ec0a584c0850b018c09992b882fb04cc0e8817d04ef15840dbc69f0a2905f67f8922d02664ae427887bf0616196a0aac9d3168e269a099c543036e046c08e8095011e02242af8b391e5604cc219857709ea1454289869f0cc2072c233828516f104ce04a811d036e046c2af8b391e5609dc097813302aa150c15a82730c9a0a240be464d8616017a144c5831a9a14d213bc11d023606dc2af8b391e56150c15a83070616193433d81cb032204d420f828904ee046c0db830b056a047433d81cb011e157c59c8f650cb5157e2af8ed68cf70f0434c81c30caa196e03d805e8cab3cec736464d836e150c08e8095056a023c044830b1fba15244698ddd050a072c06f805f078201ea142c291050a046c08e8307061619542af864c8cab0a4414281b702360474183830b0b1a158c326cb391e56064409a926c8a9315e48fb8ff08a871aec0dbc11d012a022432685490b3e3b946f48543036e31aa327c4bd166e13022a4c095052a0c2c15a830718ea17fc153c2eb0622) (ReplayFast.packedGroup 6 0x468c227867f0d7a0c4c35391810b62043c28d82a902c21a942e482710a863842154c4cf065231f461a8c5f0bca192c33787990f2a19620d4c6bb0b0e1af433f81a906160204187831323e20d6c6e98de91d8637742ca84c102ea0dd41548539004604742b684d882eb26341b5817486eb34ec153435b8cfe161c18981a9061e0d6c18781a90cfe161c18991f10d760c2c040918108363d145f085f30336368c73b865d16c90d6e33f835a86270c4c6fd435b8c8a14da187c6bb06160074040430b83521aec09e86bd0cfe0d6c6fd8e15061e09e408784cf06150d6e35d81a909d2043c09e85870d7a19fc1898e15061e09e40ac835b1d4a3d34175c2eb05650d6e29b9193099e107a189ce8109e21672187c055080612ec29283e70de61cdc2a241a990861aec35e867f0a3606a41ad869d01c613ec67c82719d4212ba0d4c1610d4a0d4481680e3088e0a9a071c30f00460c4a024c6bd00a900de35f86030c0a1a5c34e80950d46073c9b2812f1dce008c30f830f088a097413486bb090a040c0d586310402322c0d4882b0a36038c136931f0092120401b90910ed909b6995832280931a5c77380230c3e321404a81cf26ca181434e825d0d7e0c3c2228603025e0124071c69d0d2e1814028846b016e1e840908e471e6e038c138902280934d9404a81cf094a32b403a8dbb0a3609b40248afb170a2e3c3398b7e84db02540e79365025e3e0405b817b04da4b7c16c425d84d2025407b8e6b02be11ac7d142559db2277202ec095039e4d9412f84ad1dfa120a019c06325ba008c04a84850356187c26882e504aa181402e80331e6e1004235904a84ab09541ba8f570fdd017617286050046134430f8063012a12140d586970d3a321412e8359263e05946dc846b006e01742258d08806f2cbc5b6803709ca2d62225c24504a201746488db91949097601184011e6100ce5be8afb170a3d5c12e8b87171a00cc34e84e5171d11162e5912e8887148428f8c12886f303c2918cf0884f21dc43f886b206621ca0cfc12f033e1a1c72b44178c4a2782202c62510fd0fc66f892c10cee142c3338467163235ba1f2ce4b1cd90f262fc80770b0636ea085ccd902162d421dec9c924d2274a1dbc47d1eea073c8f843a583a20db427441ad835a06d42b5420d839208321a5c023069602dc0924381869635fa175c1bd05d50dae00f801902010d4e221812885db0bfc17689a924ca26ba107c20f095a043a19cccd90c7e3432193cc77063f31d418bc64118950bae0da8b0c85bf1b0427d800901950b76237810e8217042c5c1429b90460a7214ac6932295097e255814b8296043a11ec0751ddd08d62538489021d08be226810e834b48a491c410f852a1afc55881a5021e2b7210dc4050f8a1cd46a583a916ea365410d830c822737946c7410f822608bc17f810f01fe23ec4438d3d224a2612089cad10226043c459422f821e21d4117811313a908be087887509e623ec1f3899d1a7a2612087c8fb1426043c1178a9713ae0e845bd422f845e043c1f384051bb61cd4213842907320bfc8d08ee8845f043c1f387471489043e14a89851f8635f40878d42843f0c0c877421b82fe19ac48a80ae841b02cc27441f3841a21ca0e3c3a514bd063e4de83a913a5055e0ab83ad07560f220abc2eb07520c9a089c29524d21aec56e410f85f20bfc4ce40c38bc6030c0e3818f021e04a4089819300e6049c052802912760134107837b0cba0d2c32f81eb05ba07cc37a823c821f030c08981c702ae178c1bd80731b5a008c816882b03d6052c0f9830907ca23ec12f40c38226071c0ab85e306f601cc1cc810f05b636b4415814b03d610dc061410f8226063c0c981c702ae178c1bd8073043a05fc1cc810f005207ac05d8b531276013410784e704be111426a914106323f4a087c1c7043602ec5a980a5021d086e089837b03d7160c134802e831f0dec0398233038e055c08985e306f601cc10e91e70bf217dc0a5817f0732067c09b85310b06097c19c844509aa386c37f872906d60c6410d83bf031e0f920e3c1570226178c1bd807303861a2c8e18e05038e00bc2ad858320be39ec6e58f350d6a07ac1df86c083d716541e281eb036e0a020f5c063062e15b431e41c786f601cc0e18137033d055e089858706f614141c0410f824e043a089cdb9038e178c0ab84ab02260dec039817f0732068c84783c30d32470c63e821f0e9607ac3128a98843f20a456b41eb8cda29cc35c8ab2838f178c0ab84ab0226069635d829482af0dec0e181a28227178c1bd8485034a052a073c097013e01ac251404b809602ec08982e5038e1af40ab856f086e0c14073916f0875039e10f80e722de08bc8a341578d7a09d40e386bd03d6012c08984151aa2055c786844a83d7012c0e386bd017607ac21d916f08f107ae02580bb0d7a07ac172804b0176044c0e386bd0786087c18080e722de2e9c117c39d0735071e35e804b01760edc07e80e900062e8a089c0810097044c011804b1b220f641de841707e237e400186370a12022411681c7024a03942a98ccb19ee13b411f87c905e5071e01180bf1de60d4c1ab82970d3a18f2089c02300960ef40e3404b845e044c1e18307082e0fc480f850900463d7402585a71675012e18882ab01e2012c13f41c7838e04a2117c3c3060e0f6c01183f10532)) (q (ReplayFast.packedGroup 6 0x48e38a876c820f041c09180ba874347ec76543679dce0fc2158ced120ae049a132c6bf0065050e2c1857709e24c5428985d30d3e1a541d286ed0285039e073820e845f3c7477690811b6108b687b8fc90459050e2338ed316320e92031cd1d05f23452019c063028600cc132842106ce12f40b0861b045d0996011812d028612f402f86c50add08be13e84ba80670994081827904ca050c25e843d05ca05841d081430046187c26882b109fa018c1e086c1009200cc960822f1a050d9e011812c861310f41728e3d04e9099601181430ade04b436284bc8287008c16d81430ade04b413286bd0c5609d20a1c06302863c3c25d8023025a0fb416d805f21960c242018735098235541b3843d063610641d98f7d10da09d21b3d0cb0e6a355486e840f0092350c13a4309804604b441f805e8287018c19d8143003a017c19d82b105b612ec18483ad05c9050e011812d056215bc80384bb0ae6050c97086f11aaa352c9459025081e012413a4309a21646b2158c0630046122c024848d07de0efc21a866518a20ac418d86870b8e4d0a158c56f061240b415882ab06ce10ec27691828917018c011848b0d7a15bc0318023086a314424742b185ca10f4158833a891f103c13a858f067512360318023091710d462881608493092458244899ad61e1c300444d86321eb2086c3c30077070c0868423089a3b440e2833504d211e401d8487815e121634c8bf289070fd4864444d8906108c22681c3038a1cfc350851707821a6c5f980af00f62f3455e448388460434768841f883e31b417c8c6689030da4632442383860cd40868140883f0c3c1b48c62828f2e7417c8b9a821b0254240844d021a051c2118663089a0254240810d028e0c0c201839908561cd46aa841f03e1108e211844d012a120408681470732120a20fc0af0a46107a211c44d012a1204086814701fe043456644098a462faa0a3c0af0732051c20488ad07760f0444f8769112d10261cc83e7081221fc2028d3e88130f9c201839905fe108c39a8d5521ba0eec1f38d431149051e1cc885b10c621a417f814707762182086c095090202bc226810d10ce09e41f38403073221f417f84230e6a355486e83bb1145043619a85851fe211341cc80790812121408689c901d20c048d783bb151112161cc844d0812120e18183e720dd10264be8409127d120619a81c3078f160c1348020821b02c4074810d0dca1b9c6aa86f3078e438223cc04708ca0f762bb922c83c7328c17c8ca08283160c1348d4d0ca900ee19a8ff10b0616142b08089011e02542bc844d038607140d583bb07821a8c34f854b0a2a00ec095c1e30a9100ee069865d022e04740a0812b027630ac1ec83dd22f618dc27a8c811a5e0dd401d8bd888df33a417c8cec88a70c3c672444d866a11340eac1c50af6079c1ea877f017a09a40ea444d866a001407b80ae85df0bbc43982e9111d0bbe18082ef134d112e27f8bea866b0eec1e183348837145c2788eaf1dc9103602486c0866b103405d808903860cd415a841b078201ec3838023011e0254172844b1d4a0d742ca82191c55112e20680bb066a0ad420d83c100f6070c06f443f99620be4657438180460e0220dc40d04f10cd620680bb05ca0f0478c806308360cd408882f51845106e1e0807d05ca103405d83c100c63c64096820505e2308a206c41b0206103403c90ea883f1a6463e441b86020b92206c40d078610fa206c0bb05ca0e64204d1630f811006242848087d312142294085890a0212087c495021d0dd62ff810e86d3124c087435b8a8e043a19cc53f021d0cae248810e8627123c087430f891a043a185c48b021d0be6243810e855b126408742a98672342a150c0230c4d00e608180388273108409c427980be22aa138c5c90a390986006880a84230eb41d483a3136105f66f5817d11a105762bd877f008635c2078ca1715d623ec55e40eb803229da024c6bb01d602ec88480eb0176012418180f11d7a0b0c62540f19d2a02ea075c15d01e2018c35e805500fa098407582e502c228641dd855d025903ae130815d0d7a0154078807d07c6161c108806301d610f44cc833b143204b417c867f061a31f46228369098a30ca130c6bd00aa03c403e83e309760984075905b061a1cdc0bf86f306561402130c0f100fa1af402a852705ca05841308ff50869057635e805505121af402a80f100fa100c260815d00c601541f181a906760ea483941a9819e0ad4094415d898203c40248e6702ba06a4096807d04ca1af47ed840d01e2135c21287351f2210f20d4c6bd02c1057627784c281e31aec35e80f107820582078c6bb010206a40ae86bb01e20a242a7864e835303c43174161867605160a282e482bb1aec02440f18d761af40d4892301e20584144805481e31aec35e80550d7606a40788923051103c635d81a90d7a248c33f914d04f20aa41388409087e0614150840d234603c42f087010e3e1b4c3288b93066a0fa42038201204640b40ae42a98d7606a435e80810cfe09e4491840d02b20fdc2608271081210fc0c280f10bc21c0438f8651066a033c011872b0be2179c8f391930a6d09c619d84c10f2210f20d4c6bb0102161c0d482111d7a18b415691a3089e1af435d867f0552374c15f86a5021e172413882df0b6d0aa60d486bb0b0e084475e862d055a) (ReplayFast.packedGroup 6 0x3d4076851b004a008c24a855725da16446aa87350fb5033603a8e5706d901761ad8024803b009400e80ed0cca017422a835a80bb32b4019401d81da0074012851b00ba03340b681c10bd6083a066c05d006604742a4405d82da00cc012851b01da007453781c10bd6008c2b685951b72065c07a8329030e06ac132826916f20334060846908ee00a47dd81d51b4631f45ef805d160a0ebc1a48be283ab0db4847813a838306ac6dd91f100ea02ca0cbc025035617d434c836d23e236ea0b6c03301da007428d8025035605b4406908f1c420db408e8b7920fa0d6434a8c7d0a3e12c45e3416d804a056e0c38be880bb146c6dc818703560b6c0ad81ad165a47c40718dbb0ce2017497a415b830e0ed402e880925e903d635d803281db0b6c01281030066008c13280f4810b00dc01281ab0046187c2b680852136034481780ed1baa046c1e983d702da3cfc16c411983562c0c591815b037a068462d86a309550216011861f0ada0344076808481eb09e473392ed0d8e35541d4873513f21aec3ed8a86810b3b3423d825e806f2ddc0194025806e00cc01280850d7624bc24a80d116f2184416d9000810b099402f80f5006e021401940f580464a9491a40858d7624ba01bc033004a008c35d855f006e191c07a8119010a030411783c1039e07440bf8ef300e6070420881968383099401182db265601744e9419784ca008c16d805f254a45a2042c0f50232099404241198066157c2bc811d012a023c0fd40f580463142042c0e302423f9c07a8598806f00cc01285791cda099401b809504c2038c042902f01a2054c05b8f6c810b00cc2bc8e6d032d00de01985791cda07f40cb402589d2009401b80330abe0704042826500460eec07183fb083204640ea811b01e603d42d5822483ab106409087c307063caa08cc0330046046408e8f37044a097c0e783a50866188429683c92235070604281d5023a07020eac26501c6021420c80330abe0eec34b921301de070408d861883833a440cbc07b092902160198265010a065c3bf850502be13bc0714197810a3622054cbfb161e08ec60340858066046c08e808f01123ddc282855f00520f5c0544037804a13a401b8089023a046c019802304d2157c0428f2b1de6062a042c3b3063602a43e183db07ae47ac0df8fc6806f13a401283b30066191c0e7817f032d00962748033006e07040ea86470af60e64132802305b6040c73682690b1a161415b825d0d461a7c34c80e30c3e083c12f8e6b054a119423583c90b6216546dd805700ea072409e8025089212541918c870aae0ffc3b48e67084a0c6450f83e10e6d0096642802518fe177430087870f1635ac36e8223010a2cf20e0c03709d209b40e0803304d2025413280230206187c0f682c30d4612b478e802504f90706136803709d21a8c0198143009207aa0a1c583028613c40e0802083d7099401d80230c3e0e6413781eb092a0e2c5bd855684df099401d80230c3e3c7470a846508c6072400685951c0a37741378809064507b60198e6d0ad20e64132802305b612541c592a508561cd439b8d550de6108c0f6426f84de0c3c1568b5e8587160c720802f25dd09be5b383131a4109b601b84e904ca0f042a5805e84bb182c17382558d46083a0f5c1eb16b20da45b341eb821e0ab468c419780460b6c24a805da54a45aa01bc03309d2099401182db01c60974024861f04da12e404a90e926ca01742af819703d617f4222803704de183c161812101564cac1918255092a100c27244b984da00cc2c1826501c639bc13484b909961a5c2a1853089cb1f9c49f44cb874a3854107427d84f2268c49f827d13b509b607b803284bb13a4019802309e604740e783a5099615ec32382b702c61fd403a807304be1a5c34e826d0c0a0972136c11d00463d6413680230c3e040c98f8c8516c63474272874c89e713a4019826501c613cc08d855f0f863cac28284fe8a1316941fd870e8a0b054c3bf44ff804600cc35d8501012a0224134826501c6046c2af87c309ce3b4427f8495027e0d6434e841e8a033c647b582951ed113fe04a826501c6046c019855f0f8602242d2865a89e713a413280e3039e0e94305812f09df02dc09044ed9b320b62273cde1086611e2272cc2b25fa00fc5ab44b98066157c08d811d012a023c3e18f65028108960e783a5041e04bc112445f8b2e117c25c438b8716254224ac26500bd120624a8b2085bf3d646f0812885a3120463a41578d0e3cea040c05509760f9c040804902ae01ec7f582e502fe0bfc8b5415780c202ea040c0550676012404082d102ae1f8c2074081810200cc1da833b05ca0b7c62283ad00a91316152856f104110d60c2843c87d70cec03e8435087a12ec1f585411912103c37880491a96402413a44c38d7e0cea25ec267083235dc37544b79a5224ba237c31305f22d02229c46f06d2114a257c3d31d2d129e28f8c48873f160c97b429b853613620e3c17d038e26fc1cf89b2838f39840e342fb85f60c0e180830313a1126657c82ad171112561b48b1a89271a8c12f4491976a0c3c5d9448f963a0be458d448d8baa364217dc6bf05f5116e98a92cd1d1d0bee22d82fb00961af407f826288b70c0c22d4005800a02ba1a7c34f02f5122e081830305dd10ee18082fb0606266a1f8cd9d20ca0a721f6c62513a5)))) (q (q (q (ReplayFast.packedGroup 6 0x3b202cc07f0776016403080bb006a006c04a811f1b12099202cc02500fe08946dc81910452018405d80350bda006c3038e090b920a840658c23019e478402c8b270249033e0df803680ff0094621910f00c202ec00d812680b3018405d807b0221009606786bd019e01fc0128f7300c202ec00d861d082a01640258045077e04741ca88e90236130a08ec07f004a3dcc06783bf00c202ec00d861d07b201641fa869d06ae1a5c6a3804b1d4a022c6e5853709ba2fa2067c07f004a3dcc08e80cf00b2018405d801b03e6133c00484fb0092060208ec07f004a3a947b9805900c202ec00d8095056a033c0f98009009213ec1538289085a14f416e8cb0819f4604360402580b2033c012826500c202ec02c870b004b1a8c1058059004a012c067807f00c202ec00d8de3060e1a7402e826d0c660472105c6bd004b0164067807f00c202ec00d81f302c2025419a80491d4a082c27d82a7032a308c34780248417006c133841d059e045c1f840cf80c202ec00d83f9019e34f4758411d89d2046e001826a81db018405d801b065a10c41e683ca80b301fc7b580610176006c08e80ed04221a5c11b8c230d461a7435e8ce319c2095c246811b04de0164336820b037e2f4c19985070796106c1e8426f88263524784425780c202ec03f8f6b04de00d41c9817f04ad09be03f80610176006c1368c0d041610d41c3426d80ce068c6e5835908360faa11bc2e505ea04b2108c211046e01fc7b587df05c908de12582e4842301fc7b580610176006c6118399023a0b9411c869d19720cbc03e83ef25be10e2076c11d00fe3dac03080bb0036401c1f984d10c3e3e9410883990b363afc34e869725be32140768c23196e0d8c02c40ed85ee03b4188421180c2047405d90070c3e134403f8f6b04220bdc35180610176166c64f8cc5046e0c42108c0610176006c3518cdc830313740d186a3181902f603080bb099e135c0478089203a02f4108411d80fe04740f980490e7e3dac03080bb0036032c61182e503020e6426784d7012a3144012c2710049060603080cb0176006c3518c44823b099434b840d00fe3dac08e83b507ee0604782411d819601fc7b580610176006c611807d023a0b92132c08103e506360f980610176017c21e840f00f6063400482e10259098e21a825784ea2fe4260424d825a0b8c260407f80fe0b92122c01b03f31a8c0fc8c23048a2f520fcc24d04ae07e2130c6a3136a0974130825704820c2c65f426185f21e5a12ec46f021e2d0a122c23904a22cc203fc4e100c202ec00d807f048a0bfc17480610176006c02a825d1c7e130212ecf7b1bc61302122cc33188a091458b423f86b23dbc3fc422580c202ec844819921d1088e00d85eb06b908461e08fbb0f3506a600d81a8840b47fc3da820e83f70b3409241f384ea07cc40084c083e701840f984bb04ea02ec02f81450676286447d812c83e7018405d805f04ea0f9c3f582e4804b009411c843e83db4af4026c01b008e01320f5c03d0531077e720880880c315f403041db85661a64351869f18fa2fac5f885dd0c9616d432b860083ab01c46ef41bd80f206f415941c793b649a44f640a7814e02946d841c18b9e0a020cbc2ad168904e68188138809b01340944013a062004a083c107046a43e431e4179888610da0b6d29303e504de10881c68243335c59f832b19b50476102812c8237098c15582050735044e448887281eb0bfc17740f18af23b02076c23f04963242064ced108fe16541f24085803604a202ec3d31f3500de247810f0626318a019c36318f9009666a82f919ad008e35f805f0af63e0c35d8af311f6287a00ec1851519006e00d8037003a017424a802500461d845794025892a00941d6805d003a2792011c01b006e0074011805d0066254424a82db224a2882019c05d003a008c50f8033019203445bc805d0036099404280e28193125407a80230c3e31dc47d8554803700cc35d801d019201741328023004a006c5048abd12f21ddc3788d4b1fda2b1a064c0330d76007402e8265004603c402e801d0806008c00d802505b64a9421487370de632244c8401b892a00cc00e802300ba15ec7e58025003604743c08d5f1cce032431180ec8037008c00e805d006615ec7e5826501c6100c01282db0036357c15b8e670192188c15f8d3f09c2279a00dc01b022607c46aa8735219645cc2c88972822705fc0da82b3076a27fc3b08aa6819300cc412826501c6046c02e801d080600940d5802305b6357c733842b0e6a3554850812101920c340bf82b301661a641e2817903be04c4089411b8066046c08e8f7707a60f5c3f083c90e6103b669f8af280bb008c01980ed0ad215e42bd85770c3e31dc012802305b6017424a40ed9cda00ca05ac59508be005c6ee405da54a0e2c86587370de646b40ed8a1b016a2b7a018c57b1c4500760b6803101da008c00e861f004a061c28d8bed211e3dbc62d81bb179500c6012803300ba007407a80ed04ca008c0b6861f0652061c28d82db026e2c440de81b918362ef41da8349069a0d1c19f80e317fa307c6f282a50b823024018823b00364bd209bc1ab101a423c0cb80750342395c09b81c1041e3bfc1ac8e8f1ead070624d904a832f06ac0d1831b211e2034252825f0b923cc423580e30cca10641ac8e5700e61a5c1c7416d803a) (ReplayFast.packedGroup 6 0x31e207bcea500063fc404a801b0c420b7c16840ed8006025404781fd1fe204ac84e813e81d7072c08681c881ab31ac1878c74819f05c409340cb800617cc2bc8edf03620802062c317189902f675a8db905a502b612780c3196d020600185790bce3be469a863480ff000c2bc85e70ab101de9ad800280cb177c300405597e602ba005c0030af60fe400581e6803317142e686a48017000c00c8fc30026015472b83f9015e002c1338db917e617dc1c4823280ab000c7e1801309d2000c7e180130012002c11483c500d201cc175401980060fe42bd81e70006002c7e180130032003403b80730c724bba00cc003178a002c00c84f9025e015411986870006160c29a40558006160c2fb85f90a75002e00183f90af6079c00180bd00ca02b42c1807f00aa002c0048fc3002615ec0628e7b1b963ea431c80170ace34f4709808103a609da062c00300ca01fc02a800b00123f0c0098081056502f600180ad00163f0c00983f901761bdc51980030b0615ec97781d50acd02ee7e68002815b000c0058fc30026068c004807f00aa13a405680031f86004c27480b7830e02ba056c1bd01022c2203fc0031f86004c004800b078901960018fc3002613a202ac00300163f0c00983f900aa01648cb806500d601fa040c13702f901fe0018fc30026002400583c5015e13a40378bf31de209ac09b8187172101f65f1852118a901be35d800280c301ac777405981ee000a02bc3bd10e501560018fc300260fe42bd90672325012e2918c048017000c1fc857b0016079a00ac87316ea21ba005c0030016000c7e180130096394400a86bb04ce10641af82730aa2015490a869700ae143474685c9073e02bc72b806d05b2179c7558dd509d231f408c851f185230e458e85bd0189015e00186970d3a3f0c2a884fd025e004c1398f9d015e068401b8c7d0a3e13846318c29007e3ca202ac0031f86004c1fc826700aa1a9428780e680ab10641c283de8097000c00a8fc3002613a417580031f860e4c34b86bb0832004c133804b236a13b410c404b800600247e18ea3015e004c1fc919700061aec20c835f04ce0a9402b806500d60b64311818700aa2fdc5fd8bf5048e012a02ac35b004a012c0a78c190bbe08842dc8488809739c40c74025829a094c11c8c06802b000c35d841906be3f0c00983f904ce15ec15284e9002a12f41ef870f06e613f41b88915015e1a8c34f81e90f7a015c02a835b02923dc4025835b18fa12a40128523212a18245ee8be503ee00fc2e183e90e8235ac2c982270c96302a02ac267051602b410c404b80d62fca012c5dd081100560018fc300260fe425e8d3d0006099c1fc837308320f7c1b889151f86004c3518015013e237c12f401580063f0c00983990006245405791ff09d22fcc46a84fd030e13840ed400b81aa3722004c6bf0007002c03080bb004a1304001880104e9000e024806101761af4004800300be01f45ba840e8013002c03080bb00361af46a3800904c6000a005c145000500262628009002a018405d800b004b00d435e8003086a13540f887030f623fb413a400b8016015200ac4c1202204b2005c12d0016012400182e1030e103a005c42103e5000e19d80030016018405d801b004a3c3c92a80d11a7a012c037811f002a018405d801b0196084c3b9805880df018405d902f02a634f406885811e563f9c10a8ec08097002c03080bb004a40bc0a9909b07a60f5400d80d116de34f492a8f0f0006032c0258089066a3cac7508fe7071a02f466c404b8196018405d801b0426005408f804b016e0eec814805996520b92025c0cb00c202ec00d8213002a047c05b86c1009207d4076812105ba11043148cee804b002c03080bb0352018430f84d10176006c62780cb0007002c03080bb200e13a41f983c3203e1af4025861f09a218dc0018c828017002c19d82650d7a09d403080bb009600d4096824d0e421302005c0250676018405d805900de01fc35e804b200a0204067827500fa002c17240cf802a018405d801b05e60cdc2308a4b25fe0f32040c01500c202ec00d80ed065a4bfc525407f831a0162037c0590786063202cc061017601641e183c10329016602c804b09f60a9c03f84c900dd01fe27d80151c8243dc8148fcf0956018405d801b002a3e141ba8bab09c633fa02cc01500c202ec00d82e500b213ec0ca8c51099201bc72090f720523f3c083406f802a018405d801b167632d404a837480b30b9400a80610176006c35e822d088e140459d4025867601240f983c300c202ec00d8ee703e6012c030812d087a005405d801b05ca0c2417a83750982336c802839d00f9005600a80250bda018405d801b00b201fc2098035077208c48a28ebf010203ac2f69145263201bc26140818d2e168a037c6a30359016600a81608013018405d800903e5005603f83bb004a018405d822500b20394037811b006a03cc067809526ca073c779801502be05fc03d808104fe09ea067c07f0776089403080bb004a016408d8db901e600d403785ed0036033c30381910b920a8479580cb0221046e012930300b1044612e846f19c90166012807f0776016403080bb0bda14a42f69145039d016603f83bb00c202ec02c90e9019f009403f83bb044a36e4114841900c202ec01a85ed0036181c70486970f9603bc15080cb02f2)) (q (ReplayFast.packedGroup 6 0x42140e5840103a61dac017878b00ca03c2079c12d01ee03ac0df81d3043503c66638bd1191a1c446f7840081df3c747ab80c701e103b67498123080103ae023806b2155005e34b8536801f003c00b809a81cb03a444c40dd90fe23ec43540bf914e230a051c121042a003c2d94095a54a46da044c3e7219501ee5da82ad15fd00660b08145003201ec0e980a3041e07140df8157012a02241148a488113051400c816100f6028c107812d01ee01bc044887c812b058400c814500f6028c10781190ba20252053cc2d19e5028e0b081190c3e01bc00c81d3036204b4351869703e614c40df819901460a3402782970e1204a45a98f65116e2ce4072874f10e2102c43f40a38d2e07cc0cc8193003206fc0e9812d02c21a8c00481450362028c0f08085014e08a499540a78d4617f403786110112029a051c69703e606640c98019037e074c096853100ea058408c86a30bfa187c004861102ca0fd41c080a3014f01bc0e98229265621cc321887e81471a8c03781d304524cac044c119038d006600c869d01460224086806f039605fc842812d01ee058408c81d3045229240e3882910fd028e00c85cd0112058408c8095a0fa023e7598ca680330064044810d0396058408c8145038204b407b81d31f720d6404780450d4a14bc83f408f825a023a00cc089025a074c00c808f8d2e3a942984019828a058408c808903820b44044810d0396058408c81450382128c29786a500320b5a044c1d1011205140b08df3009a49dc87c839900b20024037926f1156219c5bd88c2811309540e8407b80a237ca031cb6f014a049a02fc01b062900d60448095021a03dc2b0855b025a11f401a815302e2065415b805f0c3e018c0d681630425018e00d8453185603b4031824b0645017e04a808901ee04b423e8035032a023c7718110806b03dc08f805f00f600d400484f4806b01ec08680350b1603dc051805f0c46047c00d80a7017e440c1f640bf803613dc80f40a78036017c311810d006a162c16980a7011e086478c85950fa610642bf40a7812a043401a808901ee04b423e80a300be188c00d80bf08a603b406e80a7210218f206ec095011203dc096847d0146047c01a805f00f604342c5849107da401414840bf812a006c3d1863c80f7028c02f8623021a00d42c58089012a03dc096847d0ab61584047801b00f6107c9a880bf06ce034c060865d1f763bcc94f91eb10721aac2a6900c817f025401a810d011203dc096847d0146107c9a8807b023e023c84e84691ada08fc14a40a3806a0254047808901463b9495e80c10d3a0372051c01b012a0434004805f011203dc096847d023e028c05f83ed01d630ac12580ed9a020be468240eb81ee043401a858b00be028c00d80090c46047c79982d309e9028e07b812d006a022404a847d023e158c086808f0036028c05fcceb05f2339a051c07b0d3a028c06980c1044234c2051c59f017e018a02fc03501ee04b42b180a3001202540a4808908fa023c34e805f1dc6347c17c8d16817f01ec07580bf07ea3d9a075c3230aae0bc42c8405f821a022406980c10442017c698807a8147043401a858b0112025407b812d08fa047c2b1808f0036028c004818d1b3203b48e184af01de368407581f70cba11a4967865a81df006c08680350b1603dc0c6808901da470c2578095025a11f406982671bce107a076c0f7023e36640c6810d006a162c047801b01da3ba46bb8219220503b607b811f1b3200d40448095025a11f42b1808f1b4203ac1bc846903ed03ae233841e814734941878d1e806b00d407b812d0ab6158400487a70cb500d600d8125006a03cc0728089012a03dc096847d023e023c09582df031a002408384530146100c17640a389ea05541ba8d24806b03dc044801b024a3cac0728095025a047c086808f006a076c09580090d66028c219817f042203b434e9347220609fc4e9403581ee158404a808f011200d42198214806b022404a80f70ac2089c00d812502023cac096847d021a08bc01a8419172a0c840c880ef05960b14075929f00f61a5c28484530c7a0aa414380a703c508be044809501ee1584113801b024a0404795812d08fa047c086822f1de608c48a78f39059a167c65342318a02187c1ac80630d3a0c7a117c0f7025a01ec116c00900bd078e4e583391399029e125825903c5000e0538002827304e400140f181e2000a064c0c90005004e009800284530b0c001422789ce000a011c023000500c601880028287050c0014225878e000a110c22f0005086e9778002842b0f74001421388f2000a108c45b0005082e1e4800283bb0774001415d82ba000a0fec21b000505060a0800283ef3bb400141f59d1e000a095c12b000507ce32a800283d32ddc00141e7904a000a0edc549000507561f2800283a709a400141b18abe000a0cec19d0005037606e800282a3054400141ad9ac2000a0d4cff1000506560fe8002831f2de4001418d86c2000a0c0cf9d000505f698a800282e340c400141619cda000a0afcf770005054e7e18002829f1dfc00141498f4a000a0a2ce6f000504fe7258002826f36c4001412d8b06000a090c5770005047e2c28002823b1634001411b8af6000a08cc579000503de00180f71fe20254001801b0c420b7c088cc6b05f23192083c0030f4a167c35d84bf0cf6) (ReplayFast.packedGroup 6 0x36e422382930261032610780b9813a00ec003849b0232036406384cd017236e440440b9825a11d4718403b80760324996800701720274792880481d704641008615265d032601d800701720274792818f211a201201dc007017200ec064859508e611dc7a78131210204dc2b284b5041e043402280971ed21f7490b831d027646741bb81a28193026c08c82010ba2043a04dc119013502e608c85eb0936172c100809b896634d484081368077001c01d801b0172034c04d8cb3093a076a05cc1b10441026e01d80350036001c069829b0c2a17e459d81b1013500ee004800708da0324035849d008a49d40178db900c236ec2ca8217017200ec07a82d3000603e2064c007041e3c9422b845916761d4480b818e81730a34963409b844201ac24e815124e9016e1008407042d001e0268007019202e4951805a804300bc04f4007819202e46e9804d000e3b443828f75015e0414010852306d20ab45ad4007809a032405c820f013e026c00340c981723d0c09840b99d1a02e406480eb0bae03b63a8818e819302746e9908d101102e604e8dd3016202e406440eb9ba6027440440c99992090430b40b98162096c30b40b1832e33ca04ec06b01d612740238035013902a62528036812b1a5c042c4a718f9018e25080c880770024107803b02c6015e0df8026806b002400d8035009a2dbc0ab812700c602e4107825f127601c4014805701ee0f041dd8699045a152c0c981f280af013400d80b9006a018c093825f00e2074c0ab843300ab1a7c0fa404f89060c52010c0a90a462da4668823b1955004e02a8027039e0724009805706ea37f401080af009e1a6c7468bf2809f20243b8844a8043009c0e783bb010a077c06f4013804e073c0098021009e07740a1404f804e073c1dd80af0d4620247208484804307a401381c902ce073c1dd83c11ea23d6c8ff8f4f1f7a40dc0c08d990d2636e405780ed18fa102429182488027009c0e783bb0782072404a812d010a037c72088091efe013c009817b09f2008204ac027039e0eec1e081c9000a47e4102882b1625015e01381cf0d46016a02ac06f00aa02bc0138225039d015601381cf0a3600241cc83bb07824bd410f8164804f05040498035004e3c5434b81f300a9009e0a0808d02d2009c0ee8dbd006a00e692180ae804f05a4335810d006a002401c8027023600140b880130d0e0adc18a8fb3088d009e037810d039604f401a80790012015c18080b1004e0254934897e812b0c0408a82fd08560e9c4ca809512e2259c8b78d7712b1045639a8d4b1b2a2652013c9751316283c01340b181622ae4573871b104d02c6058811503ad015e43382791062230a01cc06f006a002402b8403007221f40c380ff13b9061e425893e807300240b880390026109a0b4c03503e604340e586a51eb602bc5f98db902d229244e28c7d17d20d9462b4141828211b40178ed082d304341c9414182821a5c064841e828300d40a0805482cb22fc438887f10de101422641639782311462684c7188d0486090909d0239055e00d8ee7009901f65f1807d0a463a949a28d8b18f9055608c835b02c20134057400d841e003412f414f86b602ba098c1b103ed021e74481311d4d012e043804a8147028c03b413385fe279a05cc0b900361a8c773412f87560eb4533854114c903de08d80d102c203da095c0e90029048e3b38176820f2dc48f94105820e0ab4054407b89321b3403d8523020a2c32088c04d03a2011c8a9410f99ea047207bc9051d69016602c80048193011c02680f70232058405780c905ba31aa07bc04d008e37842338595028a07bc057804d03a6084c4669242803b061c00e840301ee325457440e18b5e03840a74023804602ba083cb0b06d22c3a04dc4f1024204b458c85330135035618a87a901c5021635181ce809b01340428ed10172035207bc8c9030a25ba078c41906f902e6026808501723dbc026803509d21a8c62b81b517d1020e3518082817302e402682711dca03c42b0869d1d5d03c605c804d03523b92051c4f125b1021602680b9025a05140d48de0809b006c09380b9009a021407880a304be3b8c0f681d300361a8c34e83531d5e13a436f82ea81e3048408c8f588173044411182d0816b04646df8b19025e00a2051c01b023a04b4158408384d62fcc58a4065901a389a02dc481055a043c63340338d2e01da006c03311be13c409681210ace02d42338c15001a028a019ce0b08c6378423285952126097a007c01b0d3a1a8c2f481d300ee02bc00781d317e60444019851502d206fc1028c7b18ae2c7c6358083185500ce95e827100a20742007c595024204642318110800f001c017846d01e20192003c0f1025a03dc00781bf005e11b420f869d179a1a5c63e90891886070c0c9812d01ee06ac05c8d5d008a051c099805b000e00cc62940f394da225a078c1dd1bc103b661f8c3d0c763102017c02f01e203cc1b4810d18ae17f42518473025a047428d81ab06aa2f240df8be901da30ec0ab917881e700bc63240f1825a074c078857118e903c601780f11d4a31d2078c1d3025a14c434b841e80cb005c20f4033806630da017c145008e00bc2eb81d4805f04b407b80eb185200bc09680f701d6043462a402f84e204b407b80eb18da09c409680f701d6011c086851b035616e412980f322a6))) (q (q (ReplayFast.packedGroup 6 0x97c34b92eb17e61a74011817723e24b7c7a2882a80af0064003803d0152097c2e480270c0600b478e8244805b034c07540278012009c0168019000e097c3518cd90012000c13c83ad10ad00b600c8007007a097c811860300de02a42e48e5b0012000c071805f080e03ac1609115051e021c016839900ae214434e83a706b2213a02bc39902da0eb41d58f0501e500b601e8019000e097c30180a90b92002402f80eb01b6014c13c84970059014e03788c2807b000c0aa84e8804b006400382bf0456101c10084570151006600181dd003200948fd8ecb01f602bc0ad84c31ec621340718b96804b009400c8119003604740c68ca6804b000c02b800300a6076c00c800300a607740038119023a074c67a86972102009404584e901821974700803d03463dbc05a81350d3a1a8c00d8359071e104c0979176807b000c003801903ba014c0408119023a047c34b808309d100968fd80af1d962fca00cc11902c2006400d80032382000c00c801b013e0094029803d00c61364042805e80c7006c08c8eb9021d00f600180530032006c1828415036204dc0fb8041175217141038f1707e61e842b68efa804b001c00c803d0006006c8fd8ecb013e128c2818f1708ae02bc012907d01d900f60ee80030032006c8fd8ecb015e001c242401980c601340018019007a329a02cc4d30c7900f600180631fce1f7402c8457000e0464227809300d2025420c8321011a01fc2f782011baa3bec25984db007a12bc6158e7f0496315a03fc05900c63f9c3ee8419011a115c001808b08aa006471580cb1856034403f837b18b1025602c80631fce1f74001808b238600647158f1d011a034c0fd4093825a13e482a867900ed01a60318fe70fba016422b8003003201a40d18419011a024c10e8edf018a02b2049c05900c63f9c3ee800300d2068c20c808d003238aa046d1ff229e3c72034c00300c63f9c3ee8059008e0064034803d05960b340c78e2b23fe0c740ff4069800613a40048059000e01a40bc802308aa0064046841905923044053801c811b0164001806301163f9c3ee8455003201fc16782671e3a38aa03fd1c3058e0c841c881d302460dba034c05908ae113c00180631fce1f7400c81190bde0abc1008dd508320c8425984db0cea00f406984af1e3a39fc881406380b2011c0038003013e3c5c04b91b508ae0b4c033844f03ba0b4c0578bf301e20aba02cc00700060064251800300ad006600c80538942015a00cc053003201641698c430bda10641214059807a076a02bc04d013d014e2e281308033113c03f400f84ce367416983d303d5000e0038003001e0064251809b204500660078003000e175c02991ff1e3a0fd402c83cf00d203ac049825f00ae02347dd90351e3a47fc1fa80191aea002403182c11bca17ea049c0030bae3c7400780690c0603aa034c0030bae1d44004806280b7005c05784eb02f10166007845500063c748ff80530bae00d400386c901fa099c034825f012603bc6c18059059a180c02d4059806a01641e0834f0399024e00780031e3a01a4003825f010b180c30a4069806a046400780030012023426f8ddf09b64234031cc4b0606009e17f8278801f000c01a8007004e43d403182350b9638243038261001e08d2013c003004e018e8ff81211ea9009e00180070032018c01382350b963824303800f05a5009e01a802680c7001c0018035029208d4013c045021a015c8a94019806a002407180f51895000e01a8007004e00640ee810d00ae02bc03180690bda3c4400181491dc2181c7668d8500de01048f0869717ae00d4004833918fa051c3a5851f01ca2b041d38c54800700640138063188600d40348f110bda015c00480930006021402f86150e8a25540c54085806a00640138063188601a47888003012617b498c841900ae312c04e82670c2a0f3c3a282d512aa31ba031c019004e00d40048063189603d404e8267010a128400182d3095e0b3c03f83d90685000e0018d5c810b00d40a48d8505a5018e00c802700c6002402f81310526076a01dcc2308ba09445a18521160d00be5a1851f1695006601380070152172434b802f08b2396c01a805900de180c81186a309c200ec0428eeb00321e4c06582cb059202e48c4809d1c064bcc04a40b9806a016486a80c7183a0d04415409d806a002421d8f88812b00d40578027005e408c270803b000e0252042c035001211c407a914502f202ba00cc0350076001c05485c90d2e3bac7a384d3003202bc0048b5304f20bfc042403b8012038c02f82bf080d00be01380070152172430385ed0649009e003825f005e00d40048041021a009c03384df0076312c071805f051e1d1409a8de5149100ee16d9102804b053401d8024805f001c12f810d005e292201dc253048e3bdc64640258076009411c8521198d00ee651852117f500be003825f021a440c01780070946115c12f808d0a06002401a81dd015e038c02f82b905760af43a280eb0bee2fcc09a8285031d00be003825f00ae0434088841e800f001c06c809d005e02e401d80c881b300bc0ed40b989360ec409b402f817200ec017800901b10326064880881b3017c0d4820b1c5502e6004802f0076017c05c80c9841606a205ccea503f100be05c802f0bd61854098402f8172034c01d846d019201ac8ca810d005e) (ReplayFast.packedGroup 6 0x1e1c6f68d6b0412000401f804a800f008400a800702ee006434f8e5e8033005400f812d00ea0062003c01500420094003869f06d9001e007801f00d6001c04b4025802a007c0968e87003336ec2d085950cd10056007801f025a02bc01380151d0e395c6dd8dbd08fa180c00c86a4802b007c010812d0ab615842d780bb03ca0f5400a80b302763b44752934500d6035c6c580170d4900560078021025a02bc2b081a31f5600940c18003003a017c00a4027801e007c1058021025a02bc0bb8023101a068c7d58075047a3dd46dd801d0b2a180c1b6821906ee202406a8015a5620052011c12d0ac602cc72f8ea500c24d140358017026e0a8c653401f801e007c0968038803f009c00f8021005200ac34e802304bd00ae096856103ea3dbc43d4029825a156c2b0908f035d009e00f812d101a0084710802309260db2011c12d0039007e096801d003e008c096880d102a097c007812d1f56068c08f85610d2e34f434e8c8b00be000c9588010804b003c096867c8047003c096880d00ca00dc95e814a803f003c096801f029e008200fc12d0ac2008c7b791db003d008e09681a3004221ec1bf800f025a02bc63e851f18d5007e007812d0ab620347b78ecb003e0382010c00f023e12da00ec00f0741006e00780b680331a6463e852317d1005e007801d09d2089400b801900362354243401b801e00748e08225001a128c073820b008a0024057911902562e7a00cc00f001a00741128329076a0efc0578485041612740358ec51b16039c93a91950a321a7c469802b1856006c6958018802f003c00e84e9044a083c12f80b3041637f40578809002e0ed44e2818917d1005e007820f09d202cc0578051001200540108017216a017c00580e28043003c0b981a50d9249ba00ec10d0776097c72083c1041e47fc4048225073201bc00780af00124bd40b282fb21dd006639e81070b7237b43c486010bba177c66640178876002c00b400d801a006200dc00f009e0f12006c00f001a043400d80470132019c06f848680371a8c006841e80330034351814a802f122c00780f50225003600b86a30732006400d83bb0782003c05780090ee201bc7ba847b1d92003482b87050b42000c0b282fb00f602c405580d507fa45d200dc4e9001e005c0a740199da2005e09681a9001e1a8c23680210019004600780dd10e5003e008800f003a006458f9345002d006600d8061019d005e00c800f1b72006c16980bd002e045c0ed88d28033013400c8023093e0042011c01b002e329c73b818d0352234a00cc01d163d003e09681e7028a005c01a801b001e008c093801902ea0832011c04d03a6008c24f80328047003c00b81dd11a639dc00d8ca6801f005c0ee800f00924932007c04d002e008c00c81dd11a6022c30f80910696066c8bc8135006a04b40f381451c42099c0e9801b0fc2003c1e98fbd206a01dc24f8ca68047005c0b08f3b0d62006c34b8ca6803b008c012801d003601e40948127014a005c026803504be083c49d807121f2173c0ea8029020213a400485bb1b7a009c1e281bc804f10641cb402580f2005c011801b0252013412f820f127636e42e781d48047007401a84e90d4606f200ec079002e006600d812702521b7c00c8145074a43e412a401983a6006c093812900da1b7c026904b21f201541d240178036005c0948127163e00640d981b917d21b7c5e44017809a006c008849f064d004600b8be9003200440da8c56802f004400c801d0046005c62b4023809a024404580351cae04b40f3819f014500760118b1e802f06ec5e440118d46013425180110036312c63a8641194e394c63b4011802e30ac34c86a304be0e6400d8153003a0a7402e811703a601dc01280090fa6435413382cf0c46030c5f98e39189600444e640258d46097c00d8017003a0a7408b806f1b9d007602686a304be128c2e7801d022e034c7598730803b1a7c3518699002e074c00d801d04ce212200ec01b0a56194c02684a30b9e054c12f801905320f4c1fa801d239e023a00ec0350502048c00183311791005e0378699009a1a8c12f808b0a06128c1cc91ff1bfa02842eb8f1d067a00c409f8025002e07fc21783b503a604fc00c803500ee14540d1801d17d1009606981d30a2a0a0200bd1ff067a3c742eb83450036208c10186e3053e18dc7ea8be70bf60dac00b4023804601e42494023806a13a40118be900f2006c09381290dbe069a011c1b3003300d42744017809a006c09384a1024a0164026801b024e4c6425088d3003618f2008c9631a7e01bc0994007802201040ae40038006040c00c8007007a097c05485c9001204643018017004603ac34b86a302c24cac63e80af222a0c0c253402384be02a402f8f1d03f1005e0018103002e07740574017800e002401e801904be02a400186a30206116400b8dd100e63c9c011805f087600bc6118251021639140844023807a0064039882b000e097c30191450006408c20380250ee64ac200bc007001200f400c825f0152000c3519023020601bc00b84070c6e0afc180825f015200ec02d8d7723fd005e02f843b1e3a00ea001c03d0032001c054845904be009c81184b300ae005c3518002802f04640968017237e11c40398fe70051000e02b8019000e00f4054825f0b92009c301802d1e3a000c2748e5b06da)) (q (ReplayFast.packedGroup 4 0x2bc1f1816f113500160078005235a1bcc39b8a3710f90016007886700de003c0028007116e02fc8198829111606140058d77114500460078496801b0bfc43e4007800206a2001c00f00a5000600480030002047c56640018002047c0018005801e230a000d249001e04b40008005023e2654001c4110f76003c000841103e205fc0094001825a156c2b0801f0002001c00180751cae06da001c01f0002000c0038011001a114400b4011825a156c2b093450d3e1442003c00f0006000400f812d0ab6158400393451632039a003c01f004204b406682ea8007000400f8021025a156c2b085eb1d4a4c2424d8dbb0a2201d435082ea8003007c010812d0002005440680430045000600380010006007c010812d00220db41db91f11b7636f430186a48023003c00380010006007c1058021025a02bc08f800d211e008c8f883491b763bbc30182831012150420b400387ee057c096801f033a05640d0802102d60054175811f0ac21a643519133002e000c69e80d70022017c03892b0802b003c77a4001800e007c010812d000206740ac81a100362fa2000c00f000e007c010812d015e0004406908f1c4200741b64001800202cc1a682ea80030ca4105812d1da23a949a28d8b1d8a31f42ed869f0812397c03e835111d630ac2dc86010f12) (q (ReplayFast.packedGroup 2 0x219c00387351ff2000a003c00f001a0222002c00f000a22ec00388a300de230c005886720d6226c00783e303f9002e007806f118621f41d68b7a800f003c00288bb000e22dc1ff800b0022219c2ba872d0bb2226c39a87370cca355437981d9027a05f43ab400b830a003c03788c30746001445d918d061a) (ReplayFast.packedGroup 1 0x103ce001407f8002800b01bc001800901d22b340018a2d1ab5000e0048279001e00142748139001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28778 : (runProg 6 (evenMask 217) (s28778,get4 s28778 0) p28778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h15 h16 h39 h40 h56 h62 h64 h79 h80 h84 h103 h104 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u44 := (R (R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104) u108 108)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s28778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4416 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5449,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z7320,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2652 u60 60)⟩,⟨⟨Z164,Z4799,Z164,Z164⟩,⟨Z1122,(R (R Z5641 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1815,(R (R Z7475 u16 16) u80 80),Z1815,Z1815⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4990,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1220 56),Z6748,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u44 Z2140 44),(R (R Z7689 u40 40) u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3464⟩,⟨⟨(R u15 Z513 15),Z5150,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1400,(R (R Z6974 u40 40) u104 104),Z1400,Z1400⟩,(R u109 Z2364 109),Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4547 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,Z5498,Z957,Z957⟩,⟨Z1606,(R (R Z7398 u16 16) u80 80),Z1606,Z1606⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z193 u84 84),Z4842,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1146,Z5692,Z1146,Z1146⟩,⟨Z1860,Z7525,Z1860,Z1860⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5028,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2198 44),Z7782,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3542⟩,⟨⟨(R Z560 u79 79),(R Z5322 u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1418,(R (R Z7077 u16 16) u80 80),Z1418,Z1418⟩,(R u113 Z2512 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4704 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z5541,Z995,Z995⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7419 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u56 Z2853 56)⟩,⟨⟨Z277,(R (R Z4896 u62 62) u126 126),Z277,Z277⟩,⟨Z1183,Z5737,Z1183,Z1183⟩,⟨(R Z1945 u40 40),(R (R Z7580 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z471,Z5088,Z471,Z471⟩,⟨Z1341,Z6819,Z1341,Z1341⟩,(R u44 Z2246 44),Z3632⟩,⟨⟨Z594,(R Z5353 u84 84),Z594,Z594⟩,⟨(R u124 Z1455 124),(R (R Z7190 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2531 49),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1015,Z5593,Z1015,Z1015⟩,⟨Z1756,(R (R Z7442 u16 16) u80 80),Z1756,Z1756⟩,(R u124 Z2986 124)⟩,⟨⟨Z296,Z4961,Z296,Z296⟩,⟨Z1204,Z5801,Z1204,Z1204⟩,⟨(R u39 Z1993 39),Z7640,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3372⟩,⟨⟨Z497,Z5120,Z497,Z497⟩,⟨Z1368,(R (R Z6857 u40 40) u104 104),Z1368,Z1368⟩,(R u109 Z2318 109),Z3684⟩,⟨⟨Z715,(R Z5402 u84 84),Z715,Z715⟩,⟨Z1500,(R (R Z7295 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2588 49),(R (R (R Z4306 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4462 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,Z5458,Z907,Z907⟩,⟨(R u29 (R u15 Z1565 15) 29),Z7327,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2681⟩,⟨⟨Z172,Z4806,Z172,Z172⟩,⟨Z1132,Z5654,Z1132,Z1132⟩,⟨Z1821,Z7489,Z1821,Z1821⟩,Z3037⟩,⟨⟨Z359,Z4997,Z359,Z359⟩,⟨Z1235,Z6768,Z1235,Z1235⟩,⟨Z2156,Z7700,Z2156,Z2156⟩,Z3489⟩,⟨⟨Z522,(R (R Z5163 u62 62) u126 126),Z522,Z522⟩,⟨Z1404,(R (R Z7010 u40 40) u104 104),Z1404,Z1404⟩,Z2435,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4614 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z5516,Z979,Z979⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R Z244 u77 77),Z4852,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1155,(R (R Z5700 u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z1868 u108 108),Z7552,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5045 u62 62) u126 126),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1307,Z6794,Z1307,Z1307⟩,⟨(R Z2215 u47 47),(R (R Z7806 u40 40) u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3575⟩,⟨⟨(R Z564 u79 79),(R Z5331 u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1425,(R (R Z7110 u40 40) u104 104),Z1425,Z1425⟩,(R u113 Z2516 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5552,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7425 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨Z284,Z4915,Z284,Z284⟩,⟨Z1192,(R (R Z5745 u62 62) u126 126),Z1192,Z1192⟩,⟨(R Z1950 u40 40),(R (R Z7606 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3320⟩,⟨⟨Z478,Z5092,Z478,Z478⟩,⟨Z1347,Z6824,Z1347,Z1347⟩,(R u44 Z2253 44),Z3639⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5364 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2551 113),Z4134⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R (R Z7450 u16 16) u80 80),Z1762,Z1762⟩,(R Z2997 u126 126)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4970,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u56 Z1208 56),(R (R Z5841 u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z7646,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,Z3395⟩,⟨⟨Z501,Z5126,Z501,Z501⟩,⟨Z1380,Z6872,Z1380,Z1380⟩,Z2329,Z3729⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z5410 u62 62) u84 84) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),Z4317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4468,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z5468,Z929,Z929⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z7335 u40 40) u104 104),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2734⟩,⟨⟨Z180,Z4819,Z180,Z180⟩,⟨Z1136,(R (R Z5661 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1828,Z7496,Z1828,Z1828⟩,Z3044⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5007,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1251 u120 120),Z6774,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2183 u108 108),Z7724,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3498⟩,⟨⟨Z541,(R (R Z5181 u62 62) u126 126),Z541,Z541⟩,⟨Z1409,Z7057,Z1409,Z1409⟩,(R u49 Z2496 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4667 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R (R Z5530 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u128 Z1641 128),(R (R Z7408 u16 16) u80 80),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z262,Z4863,Z262,Z262⟩,⟨Z1170,(R (R Z5715 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7569,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u65 Z440 65),(R Z5073 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z6806,Z1323,Z1323⟩,⟨(R Z2236 u108 108),Z7833,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3596⟩,⟨⟨(R u44 Z569 44),(R Z5340 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1440,(R (R Z7120 u40 40) u104 104),Z1440,Z1440⟩,Z2522,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4740,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R (R Z5570 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1735,(R (R Z7430 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2939 113)⟩,⟨⟨Z288,(R Z4941 u84 84),Z288,Z288⟩,⟨Z1196,(R (R Z5759 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1968,Z7621,Z1968,Z1968⟩,Z3328⟩,⟨⟨Z485,(R (R Z5100 u62 62) u126 126),Z485,Z485⟩,⟨Z1353,(R (R Z6831 u40 40) u104 104),Z1353,Z1353⟩,(R (R u44 Z2266 44) u60 60),Z3647⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z5371 u62 62) u84 84) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7218,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2555 113),(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4787 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),Z5612,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1789,(R (R Z7457 u16 16) u80 80),Z1789,Z1789⟩,(R Z3022 u60 60)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4979,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1212,(R (R Z5855 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u109 Z2110 109),Z7658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3451⟩,⟨⟨Z505,(R (R Z5136 u62 62) u126 126),Z505,Z505⟩,⟨Z1389,Z6907,Z1389,Z1389⟩,(R u45 Z2334 45),Z3735⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5426,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),(R (R Z7304 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2613 113),(R (R Z4363 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4508 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),Z5489,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z7347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z189,Z4831,Z189,Z189⟩,⟨Z1142,Z5671,Z1142,Z1142⟩,⟨(R u44 Z1838 44),Z7508,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z382,(R (R Z5019 u62 62) u126 126),Z382,Z382⟩,⟨(R u29 Z1255 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),Z7754,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3528⟩,⟨⟨Z548,(R Z5314 u84 84),Z548,Z548⟩,⟨Z1413,(R (R Z7071 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2508 113),Z3852⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4688 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5535,Z991,Z991⟩,⟨(R Z1653 u80 80),(R (R Z7414 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z270,Z4875,Z270,Z270⟩,⟨Z1175,(R (R Z5723 u62 62) u126 126),Z1175,Z1175⟩,⟨(R Z1920 u103 103),Z7575,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z5079 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,(R (R Z6810 u40 40) u104 104),Z1330,Z1330⟩,(R Z2240 u108 108),Z3617⟩,⟨⟨(R u44 Z580 44),(R Z5347 u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1446 124),(R (R Z7173 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2526 49),(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4750,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,(R (R Z5579 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1751,(R (R Z7438 u16 16) u80 80),Z1751,Z1751⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z292,(R (R (R Z4950 u62 62) u84 84) u126 126),Z292,Z292⟩,⟨Z1200,(R (R Z5781 u62 62) u126 126),Z1200,Z1200⟩,⟨(R Z1973 u104 104),(R (R Z7635 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3351⟩,⟨⟨Z491,(R (R Z5113 u62 62) u126 126),Z491,Z491⟩,⟨Z1357,Z6843,Z1357,Z1357⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3677⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5381 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z7268 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2574,(R Z4262 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4792 u84 84),Z141,Z141⟩,⟨Z1117,(R (R Z5623 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1811,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1811,Z1811⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4984,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 Z1216 56),(R (R Z6723 u40 40) u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2122 109),(R (R Z7664 u40 40) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3458⟩,⟨⟨Z509,Z5142,Z509,Z509⟩,⟨Z1393,(R (R Z6935 u16 16) u80 80),Z1393,Z1393⟩,(R u109 Z2357 109),Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5441 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z7311,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2617 113),Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4418,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R (R Z5452 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7321,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u124 Z2662 124)⟩,⟨⟨Z165,Z4801,Z165,Z165⟩,⟨Z1124,(R (R Z5645 u62 62) u126 126),Z1124,Z1124⟩,⟨(R Z1817 u103 103),(R (R Z7479 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z353,Z4991,Z353,Z353⟩,⟨(R u56 Z1221 56),(R (R Z6749 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u44 Z2150 44),Z7692,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3465⟩,⟨⟨(R u15 Z517 15),Z5152,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1401,(R (R Z6984 u40 40) u104 104),Z1401,Z1401⟩,(R u109 Z2409 109),Z3764⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4548 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,(R (R Z5501 u62 62) u126 126),Z959,Z959⟩,⟨(R Z1627 u16 16),(R (R Z7399 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2787⟩,⟨⟨(R u1 Z195 1),(R (R Z4847 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1147,Z5693,Z1147,Z1147⟩,⟨(R (R Z1865 u104 104) u108 108),Z7533,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z402 u104 104),(R (R Z5040 u62 62) u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1293 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2199 44),(R (R Z7803 u40 40) u104 104),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3543⟩,⟨⟨(R Z561 u79 79),(R (R (R Z5325 u62 62) u84 84) u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1419,(R (R Z7078 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2513 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4730 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,Z5546,Z996,Z996⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7421 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z281,(R (R Z4903 u62 62) u126 126),Z281,Z281⟩,⟨Z1184,Z5738,Z1184,Z1184⟩,⟨(R Z1946 u40 40),Z7582,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3317⟩,⟨⟨Z472,Z5089,Z472,Z472⟩,⟨Z1343,Z6820,Z1343,Z1343⟩,(R u44 Z2247 44),Z3633⟩,⟨⟨Z599,(R Z5358 u84 84),Z599,Z599⟩,⟨(R u124 Z1458 124),(R (R Z7191 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2532 49),Z4118⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5599,Z1042,Z1042⟩,⟨Z1759,(R (R Z7444 u16 16) u80 80),Z1759,Z1759⟩,(R u124 Z2987 124)⟩,⟨⟨Z298,(R (R Z4964 u62 62) u126 126),Z298,Z298⟩,⟨(R u56 Z1205 56),(R (R Z5805 u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1996 39),Z7641,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3375⟩,⟨⟨Z498,Z5121,Z498,Z498⟩,⟨Z1369,(R (R Z6858 u40 40) u104 104),Z1369,Z1369⟩,(R u109 Z2319 109),Z3688⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5403 u84 84),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2589 49),(R (R (R Z4308 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4463 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5459,Z908,Z908⟩,⟨(R u29 Z1566 29),Z7329,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2708 113)⟩,⟨⟨Z174,(R (R Z4811 u62 62) u126 126),Z174,Z174⟩,⟨Z1133,Z5656,Z1133,Z1133⟩,⟨Z1822,Z7490,Z1822,Z1822⟩,Z3038⟩,⟨⟨Z365,(R (R Z5000 u62 62) u126 126),Z365,Z365⟩,⟨Z1241,Z6769,Z1241,Z1241⟩,⟨Z2170,(R (R Z7706 u40 40) u104 104),Z2170,Z2170⟩,Z3493⟩,⟨⟨(R u15 Z525 15),Z5164,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1406,(R (R Z7014 u40 40) u104 104),Z1406,Z1406⟩,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨Z35,(R (R Z4615 u62 62) u126 126),Z35,Z35⟩,⟨Z980,(R (R Z5519 u62 62) u126 126),Z980,Z980⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u39 Z2807 39)⟩,⟨⟨Z247,(R (R Z4857 u62 62) u126 126),Z247,Z247⟩,⟨Z1158,Z5701,Z1158,Z1158⟩,⟨(R (R Z1869 u104 104) u108 108),Z7555,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z406,(R (R Z5049 u62 62) u126 126),Z406,Z406⟩,⟨Z1315,Z6795,Z1315,Z1315⟩,⟨Z2230,(R (R Z7808 u40 40) u104 104),Z2230,Z2230⟩,Z3581⟩,⟨⟨Z565,(R Z5335 u84 84),Z565,Z565⟩,⟨Z1427,Z7112,Z1427,Z1427⟩,(R u113 Z2517 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4735 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z5554,Z1000,Z1000⟩,⟨Z1712,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u104 104),Z1712,Z1712⟩,(R u49 Z2895 49)⟩,⟨⟨Z285,(R (R Z4919 u62 62) u126 126),Z285,Z285⟩,⟨Z1193,Z5746,Z1193,Z1193⟩,⟨Z1956,(R (R Z7608 u40 40) u104 104),Z1956,Z1956⟩,Z3323⟩,⟨⟨Z481,Z5093,Z481,Z481⟩,⟨Z1348,Z6827,Z1348,Z1348⟩,(R u44 Z2255 44),Z3641⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5366 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2552 113),Z4136⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4784 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z1763,Z1763⟩,Z2999⟩,⟨⟨(R u39 Z310 39),Z4972,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1209,Z5842,Z1209,Z1209⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z7652 u40 40) u104 104),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,Z3417⟩,⟨⟨Z502,Z5127,Z502,Z502⟩,⟨Z1381,Z6874,Z1381,Z1381⟩,(R u45 Z2330 45),Z3730⟩,⟨⟨(R Z722 u77 77),(R Z5411 u84 84),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1506 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2604 113),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4505 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R (R Z5471 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z7341,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2750 56)⟩,⟨⟨Z182,(R (R Z4824 u62 62) u126 126),Z182,Z182⟩,⟨Z1137,Z5662,Z1137,Z1137⟩,⟨(R u44 Z1832 44),Z7501,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3051⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5010 u62 62) u126 126),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6779 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z2184 u108 108),(R (R Z7742 u40 40) u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3500⟩,⟨⟨Z542,(R (R Z5185 u62 62) u126 126),Z542,Z542⟩,⟨Z1410,(R (R Z7068 u16 16) u80 80),Z1410,Z1410⟩,(R u49 Z2505 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4668 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),Z5531,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1643,(R (R Z7411 u16 16) u80 80),Z1643,Z1643⟩,(R Z2835 u120 120)⟩,⟨⟨Z263,(R (R Z4866 u62 62) u126 126),Z263,Z263⟩,⟨Z1171,Z5716,Z1171,Z1171⟩,⟨(R u109 Z1905 109),(R (R Z7570 u40 40) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u65 Z441 65),(R Z5074 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z6807,Z1327,Z1327⟩,(R Z2237 u108 108),Z3613⟩,⟨⟨(R u44 Z574 44),(R Z5341 u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1442,(R (R Z7137 u40 40) u104 104),Z1442,Z1442⟩,(R u49 Z2523 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z5571,Z1004,Z1004⟩,⟨Z1736,(R (R Z7434 u16 16) u80 80),Z1736,Z1736⟩,(R Z2942 u125 125)⟩,⟨⟨Z289,(R Z4942 u84 84),Z289,Z289⟩,⟨Z1197,(R (R Z5772 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1969,Z7623,Z1969,Z1969⟩,Z3335⟩,⟨⟨Z486,Z5101,Z486,Z486⟩,⟨Z1354,Z6833,Z1354,Z1354⟩,(R (R u44 Z2267 44) u60 60),Z3671⟩,⟨⟨Z671,(R Z5372 u84 84),Z671,Z671⟩,⟨(R u93 Z1484 93),Z7227,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2556 113),Z4188⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4788 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5616,Z1095,Z1095⟩,⟨Z1799,(R (R Z7459 u16 16) u80 80),Z1799,Z1799⟩,(R Z3023 u60 60)⟩,⟨⟨Z329,Z4980,Z329,Z329⟩,⟨Z1213,(R (R Z5862 u62 62) u126 126),Z1213,Z1213⟩,⟨(R u109 Z2115 109),(R (R Z7661 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3452⟩,⟨⟨Z506,Z5137,Z506,Z506⟩,⟨Z1390,(R (R Z6932 u16 16) u80 80),Z1390,Z1390⟩,(R u45 Z2336 45),Z3738⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z5429 u62 62) u126 126),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1529 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2614 113),(R (R Z4364 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R Z5492 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1592 93),Z7348,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R Z190 u84 84),(R (R Z4836 u62 62) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1143,(R (R Z5678 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1847,Z7513,Z1847,Z1847⟩,(R u124 Z3087 124)⟩,⟨⟨Z385,Z5022,Z385,Z385⟩,⟨(R u93 Z1281 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R (R Z7770 u40 40) u104 104),Z2189,Z2189⟩,Z3531⟩,⟨⟨Z554,(R Z5316 u84 84),Z554,Z554⟩,⟨Z1414,(R (R Z7072 u16 16) u80 80),Z1414,Z1414⟩,(R u113 Z2509 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4701 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5536,Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2841 56)⟩,⟨⟨Z272,(R (R Z4887 u62 62) u126 126),Z272,Z272⟩,⟨Z1179,Z5724,Z1179,Z1179⟩,⟨Z1924,Z7576,Z1924,Z1924⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z455 u77 77),(R Z5081 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1333,Z6812,Z1333,Z1333⟩,Z2241,Z3618⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1449 124),Z7177,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2528 49),(R Z4058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4752 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z5580,Z1008,Z1008⟩,⟨Z1752,(R (R Z7439 u16 16) u80 80),Z1752,Z1752⟩,(R Z2970 u60 60)⟩,⟨⟨Z293,(R Z4951 u84 84),Z293,Z293⟩,⟨Z1201,Z5782,Z1201,Z1201⟩,⟨(R Z1974 u104 104),Z7637,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3352⟩,⟨⟨Z492,Z5114,Z492,Z492⟩,⟨Z1358,Z6846,Z1358,Z1358⟩,(R u109 Z2313 109),Z3679⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R Z5388 u62 62) u84 84) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z7284,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2575,(R Z4265 u84 84)⟩⟩,⟨⟨⟨Z157,(R Z4794 u84 84),Z157,Z157⟩,⟨Z1118,Z5633,Z1118,Z1118⟩,⟨(R Z1812 u103 103),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z349 u103 103),Z4985,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 Z1217 56),Z6726,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2128 109),(R (R Z7665 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3460⟩,⟨⟨Z510,Z5143,Z510,Z510⟩,⟨Z1394,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1394,Z1394⟩,(R u109 Z2359 109),Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5442,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u126 126),Z7314,(R Z1552 u126 126),(R Z1552 u126 126)⟩,Z2626,(R (R Z4413 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z5455,Z894,Z894⟩,⟨(R u29 Z1557 29),Z7322,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 Z2668 124)⟩,⟨⟨Z166,Z4802,Z166,Z166⟩,⟨Z1125,Z5646,Z1125,Z1125⟩,⟨Z1818,(R (R Z7481 u16 16) u80 80),Z1818,Z1818⟩,(R u124 Z3034 124)⟩,⟨⟨Z354,Z4992,Z354,Z354⟩,⟨Z1229,(R (R Z6764 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u44 Z2151 44),(R (R Z7697 u40 40) u104 104),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3467⟩,⟨⟨(R u15 Z518 15),(R (R Z5155 u62 62) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,Z6987,Z1402,Z1402⟩,(R u109 Z2411 109),Z3765⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z5502,Z960,Z960⟩,⟨(R Z1628 u64 64),(R (R Z7400 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨(R u65 Z221 65),Z4848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,(R (R Z5696 u62 62) u126 126),Z1148,Z1148⟩,⟨(R (R Z1866 u104 104) u108 108),Z7534,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5041,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2204,(R (R Z7804 u40 40) u104 104),Z2204,Z2204⟩,Z3564⟩,⟨⟨Z562,(R Z5326 u84 84),Z562,Z562⟩,⟨Z1421,(R (R Z7080 u16 16) u80 80),Z1421,Z1421⟩,(R u113 Z2514 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4731 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z5549 u62 62) u126 126),Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7423 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z282,Z4911,Z282,Z282⟩,⟨Z1186,(R (R Z5741 u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z1947 u40 40),Z7583,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3318⟩,⟨⟨Z475,Z5090,Z475,Z475⟩,⟨Z1344,(R (R Z6821 u40 40) u104 104),Z1344,Z1344⟩,(R u44 Z2249 44),Z3635⟩,⟨⟨Z605,(R (R (R Z5361 u62 62) u84 84) u126 126),Z605,Z605⟩,⟨(R Z1460 u84 84),(R (R Z7192 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u113 Z2549 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z5601,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1760,Z1760⟩,(R u124 Z2988 124)⟩,⟨⟨Z300,Z4965,Z300,Z300⟩,⟨Z1206,(R (R Z5809 u62 62) u126 126),Z1206,Z1206⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z7643,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,Z3392⟩,⟨⟨Z499,Z5122,Z499,Z499⟩,⟨Z1370,(R (R Z6861 u40 40) u104 104),Z1370,Z1370⟩,(R u109 Z2322 109),Z3722⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z5406 u62 62) u84 84) u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z7297 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2590 49),(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4464 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5462 u62 62) u126 126),Z926,Z926⟩,⟨(R u29 (R u15 Z1567 15) 29),Z7332,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2719 113)⟩,⟨⟨Z176,Z4812,Z176,Z176⟩,⟨Z1134,Z5657,Z1134,Z1134⟩,⟨(R u44 Z1826 44),Z7492,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3042⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5001,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1248 u84 84),(R (R Z6771 u40 40) u104 104),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2171,(R (R Z7708 u40 40) u104 104),Z2171,Z2171⟩,Z3495⟩,⟨⟨(R u15 Z531 15),Z5173,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1407,Z7022,Z1407,Z1407⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4616 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),Z5521,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7405 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2828⟩,⟨⟨Z249,Z4858,Z249,Z249⟩,⟨Z1167,(R (R Z5707 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R Z1870 u104 104) u108 108),Z7567,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z5050,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z6800,Z1321,Z1321⟩,⟨Z2233,(R (R Z7809 u40 40) u104 104),Z2233,Z2233⟩,Z3589⟩,⟨⟨Z567,(R (R (R Z5338 u62 62) u84 84) u126 126),Z567,Z567⟩,⟨Z1430,Z7113,Z1430,Z1430⟩,(R u113 Z2519 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R (R Z5557 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1723,(R (R Z7428 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2928 113)⟩,⟨⟨Z286,(R Z4939 u84 84),Z286,Z286⟩,⟨Z1194,(R (R Z5752 u62 62) u126 126),Z1194,Z1194⟩,⟨Z1957,(R (R Z7610 u40 40) u104 104),Z1957,Z1957⟩,Z3324⟩,⟨⟨Z482,Z5095,Z482,Z482⟩,⟨Z1349,Z6829,Z1349,Z1349⟩,(R u44 Z2257 44),Z3642⟩,⟨⟨(R Z615 u108 108),(R Z5367 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2553 113),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4785 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z7455 u16 16) u80 80),Z1765,Z1765⟩,Z3018⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z4977 u62 62) u126 126),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u56 Z1210 56),(R (R Z5845 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2083,Z7654,Z2083,Z2083⟩,Z3422⟩,⟨⟨Z503,Z5129,Z503,Z503⟩,⟨Z1383,Z6875,Z1383,Z1383⟩,(R u45 Z2331 45),Z3732⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R (R Z5417 u62 62) u84 84) u126 126),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2605 113),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4506 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R (R Z5479 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z7344,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2770⟩,⟨⟨Z185,Z4825,Z185,Z185⟩,⟨Z1139,Z5667,Z1139,Z1139⟩,⟨(R u44 Z1833 44),Z7506,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5014,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z6780 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),(R (R Z7743 u40 40) u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3506⟩,⟨⟨Z546,(R (R Z5192 u62 62) u126 126),Z546,Z546⟩,⟨Z1411,(R (R Z7069 u16 16) u80 80),Z1411,Z1411⟩,(R u113 Z2506 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4686 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,Z5532,Z988,Z988⟩,⟨(R u128 Z1647 128),(R (R Z7412 u16 16) u80 80),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z267,Z4867,Z267,Z267⟩,⟨Z1172,Z5718,Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z7572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u65 Z446 65),(R Z5075 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,Z6808,Z1328,Z1328⟩,(R Z2238 u108 108),Z3614⟩,⟨⟨(R u44 Z575 44),(R Z5345 u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1443 124),(R (R Z7146 u40 40) u104 104),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2524 49),(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,Z4744,Z87,Z87⟩,⟨Z1005,(R (R Z5575 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1749,(R (R Z7435 u16 16) u80 80),Z1749,Z1749⟩,Z2946⟩,⟨⟨Z290,(R Z4945 u84 84),Z290,Z290⟩,⟨Z1198,(R (R Z5777 u62 62) u126 126),Z1198,Z1198⟩,⟨(R Z1971 u104 104),Z7633,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3337⟩,⟨⟨Z488,Z5103,Z488,Z488⟩,⟨Z1355,Z6834,Z1355,Z1355⟩,(R (R u44 Z2268 44) u60 60),Z3672⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5373 u84 84),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z7243,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2557 113),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4789 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5618,Z1114,Z1114⟩,⟨Z1800,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1800,Z1800⟩,(R Z3024 u60 60)⟩,⟨⟨Z332,Z4981,Z332,Z332⟩,⟨(R u56 Z1214 56),(R (R Z5868 u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2116 109),(R (R Z7662 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3455⟩,⟨⟨Z507,Z5139,Z507,Z507⟩,⟨Z1391,(R (R Z6933 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2338 45),Z3741⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5432,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1531 93),Z7307,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5494,Z936,Z936⟩,⟨(R u93 Z1594 93),Z7349,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z191 u84 84),Z4837,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1144,Z5679,Z1144,Z1144⟩,⟨Z1848,Z7516,Z1848,Z1848⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z391,Z5023,Z391,Z391⟩,⟨(R u93 Z1286 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2192 44),(R (R Z7771 u40 40) u104 104),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3536⟩,⟨⟨Z558,(R Z5317 u84 84),Z558,Z558⟩,⟨Z1415,(R (R Z7073 u16 16) u80 80),Z1415,Z1415⟩,(R u113 Z2510 113),Z3857⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4702 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5537,Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7417 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 Z2844 56)⟩,⟨⟨Z275,Z4888,Z275,Z275⟩,⟨Z1180,Z5732,Z1180,Z1180⟩,⟨Z1934,Z7578,Z1934,Z1934⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z459,(R Z5083 u84 84),Z459,Z459⟩,⟨Z1335,Z6813,Z1335,Z1335⟩,(R u44 Z2243 44),Z3619⟩,⟨⟨(R u44 Z585 44),(R Z5351 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1451,Z7183,Z1451,Z1451⟩,(R u49 Z2529 49),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4753,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,(R (R Z5586 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1753,(R (R Z7440 u16 16) u80 80),Z1753,Z1753⟩,(R u124 Z2975 124)⟩,⟨⟨Z294,Z4954,Z294,Z294⟩,⟨Z1202,(R (R Z5788 u62 62) u126 126),Z1202,Z1202⟩,⟨Z1975,Z7638,Z1975,Z1975⟩,Z3357⟩,⟨⟨Z495,Z5117,Z495,Z495⟩,⟨Z1359,(R (R Z6848 u40 40) u104 104),Z1359,Z1359⟩,(R u109 Z2314 109),Z3680⟩,⟨⟨(R Z696 u13 13),(R Z5389 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1493 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2577 49),(R Z4270 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4797 u62 62) u84 84) u126 126),Z158,Z158⟩,⟨Z1119,(R (R Z5636 u62 62) u126 126),Z1119,Z1119⟩,⟨(R Z1813 u103 103),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4986,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1218,(R (R Z6733 u16 16) u80 80),Z1218,Z1218⟩,⟨Z2136,Z7673,Z2136,Z2136⟩,Z3462⟩,⟨⟨Z511,(R (R Z5146 u62 62) u126 126),Z511,Z511⟩,⟨Z1395,Z6954,Z1395,Z1395⟩,(R u109 Z2360 109),Z3761⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5443,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z7315,Z1553,Z1553⟩,Z2628,(R (R Z4414 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4461 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,Z5457,Z906,Z906⟩,⟨(R u29 Z1564 29),Z7326,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z167,Z4803,Z167,Z167⟩,⟨Z1128,(R (R Z5652 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u44 Z1820 44),(R (R Z7484 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u124 Z3035 124)⟩,⟨⟨Z356,Z4993,Z356,Z356⟩,⟨Z1230,Z6767,Z1230,Z1230⟩,⟨(R u44 Z2152 44),Z7699,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3488⟩,⟨⟨(R u15 Z519 15),Z5156,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,Z6996,Z1403,Z1403⟩,(R u109 Z2420 109),Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4584 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R (R Z5508 u62 62) u126 126),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7401 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u56 Z2796 56)⟩,⟨⟨(R u65 Z233 65),Z4850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z5697,Z1154,Z1154⟩,⟨(R Z1867 u104 104),Z7537,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3211⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5042,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1304,Z6793,Z1304,Z1304⟩,⟨Z2205,(R (R Z7805 u40 40) u104 104),Z2205,Z2205⟩,Z3572⟩,⟨⟨(R Z563 u79 79),(R Z5329 u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1424,Z7107,Z1424,Z1424⟩,(R u113 Z2515 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4732 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5550,Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7424 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨Z283,Z4912,Z283,Z283⟩,⟨Z1187,Z5742,Z1187,Z1187⟩,⟨(R Z1948 u40 40),Z7599,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3319⟩,⟨⟨Z476,Z5091,Z476,Z476⟩,⟨Z1345,Z6823,Z1345,Z1345⟩,(R u44 Z2251 44),Z3637⟩,⟨⟨(R Z612 u80 80),(R Z5362 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2550 113),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4766 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5602,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R (R Z7447 u16 16) u80 80),Z1761,Z1761⟩,Z2992⟩,⟨⟨(R u15 Z308 15),Z4968,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1207,(R (R Z5816 u62 62) u126 126),Z1207,Z1207⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z7644 u40 40) u104 104),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,Z3393⟩,⟨⟨Z500,(R (R Z5125 u62 62) u126 126),Z500,Z500⟩,⟨Z1376,Z6869,Z1376,Z1376⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3726⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5407 u84 84),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2602 113),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4466,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z5463,Z927,Z927⟩,⟨(R u29 Z1568 29),Z7334,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2731 u125 125)⟩,⟨⟨Z178,Z4815,Z178,Z178⟩,⟨Z1135,Z5658,Z1135,Z1135⟩,⟨(R u44 Z1827 44),Z7495,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3043⟩,⟨⟨(R Z376 u40 40),Z5003,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6773,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2182,Z7718,Z2182,Z2182⟩,Z3496⟩,⟨⟨Z536,(R (R Z5176 u62 62) u126 126),Z536,Z536⟩,⟨Z1408,Z7028,Z1408,Z1408⟩,(R u49 Z2490 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4666 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u84 84),Z5527,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u128 Z1639 128),(R (R Z7406 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,Z2831⟩,⟨⟨Z261,Z4861,Z261,Z261⟩,⟨Z1169,Z5712,Z1169,Z1169⟩,⟨Z1871,Z7568,Z1871,Z1871⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z434 65),(R (R Z5056 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z6801,Z1322,Z1322⟩,⟨Z2235,(R (R Z7812 u40 40) u104 104),Z2235,Z2235⟩,Z3594⟩,⟨⟨Z568,(R Z5339 u84 84),Z568,Z568⟩,⟨(R Z1437 u60 60),Z7114,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2521 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,Z5558,Z1002,Z1002⟩,⟨Z1734,(R (R Z7429 u16 16) u80 80),Z1734,Z1734⟩,(R u113 Z2934 113)⟩,⟨⟨Z287,(R Z4940 u84 84),Z287,Z287⟩,⟨Z1195,Z5756,Z1195,Z1195⟩,⟨Z1967,Z7618,Z1967,Z1967⟩,Z3327⟩,⟨⟨Z483,Z5096,Z483,Z483⟩,⟨Z1350,Z6830,Z1350,Z1350⟩,(R u44 Z2260 44),Z3644⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5368 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z7210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2554 113),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4786 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z5610,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),(R (R Z7456 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4978,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u56 Z1211 56),(R (R Z5852 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 Z2084 45),Z7656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3430⟩,⟨⟨Z504,Z5132,Z504,Z504⟩,⟨Z1388,(R (R Z6886 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2333 45),Z3733⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5420,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1527 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2612 113),(R (R Z4362 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4507 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),Z5488,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z7345 u40 40) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2779⟩,⟨⟨(R Z188 u84 84),Z4827,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1140,(R (R Z5670 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1834,Z7507,Z1834,Z1834⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z380,Z5016,Z380,Z380⟩,⟨Z1254,(R (R Z6781 u16 16) u80 80),Z1254,Z1254⟩,⟨(R Z2186 u108 108),(R (R Z7744 u40 40) u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3512⟩,⟨⟨Z547,(R Z5313 u84 84),Z547,Z547⟩,⟨Z1412,(R (R Z7070 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2507 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4687 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5533,Z990,Z990⟩,⟨(R u128 Z1650 128),(R (R Z7413 u16 16) u80 80),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z268,(R (R Z4874 u62 62) u126 126),Z268,Z268⟩,⟨Z1173,Z5720,Z1173,Z1173⟩,⟨(R u109 Z1917 109),Z7573,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z447 65),(R Z5076 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z6809,Z1329,Z1329⟩,(R Z2239 u108 108),Z3615⟩,⟨⟨Z579,(R Z5346 u84 84),Z579,Z579⟩,⟨Z1445,(R (R Z7150 u40 40) u104 104),Z1445,Z1445⟩,(R u49 Z2525 49),(R (R Z4043 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z4749 u62 62) u126 126),Z88,Z88⟩,⟨Z1006,Z5576,Z1006,Z1006⟩,⟨Z1750,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1750,Z1750⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z291,(R Z4947 u84 84),Z291,Z291⟩,⟨Z1199,Z5778,Z1199,Z1199⟩,⟨(R Z1972 u104 104),Z7634,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3339⟩,⟨⟨Z489,Z5108,Z489,Z489⟩,⟨Z1356,(R (R Z6840 u40 40) u104 104),Z1356,Z1356⟩,(R u45 Z2299 45),Z3675⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R (R Z5380 u62 62) u84 84) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z7266 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2558 113),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4790 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1116,Z5620,Z1116,Z1116⟩,⟨Z1801,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1801,Z1801⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z347 u79 79),Z4982,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1215,(R (R Z6716 u16 16) u80 80),Z1215,Z1215⟩,⟨(R u109 Z2121 109),(R (R Z7663 u40 40) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3456⟩,⟨⟨Z508,Z5141,Z508,Z508⟩,⟨Z1392,(R (R Z6934 u16 16) u80 80),Z1392,Z1392⟩,(R u109 Z2356 109),Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5434,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z7309,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2616 113),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4546 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z5497 u62 62) u126 126),Z941,Z941⟩,⟨(R Z1604 u79 79),Z7389,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R Z192 u84 84),Z4838,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1145,(R (R Z5691 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1854,Z7517,Z1854,Z1854⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z400 u80 80),(R (R Z5027 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2197 44),(R (R Z7772 u40 40) u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3540⟩,⟨⟨(R Z559 u79 79),(R Z5320 u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1416,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z1416,Z1416⟩,(R u113 Z2511 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4703 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,(R (R Z5540 u62 62) u126 126),Z994,Z994⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7418 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 Z2847 56)⟩,⟨⟨Z276,(R (R Z4892 u62 62) u126 126),Z276,Z276⟩,⟨Z1181,(R (R Z5736 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1943,Z7579,Z1943,Z1943⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z465,(R (R (R Z5086 u62 62) u84 84) u126 126),Z465,Z465⟩,⟨Z1336,Z6818,Z1336,Z1336⟩,(R u44 Z2244 44),Z3620⟩,⟨⟨Z593,(R Z5352 u84 84),Z593,Z593⟩,⟨(R u124 Z1452 124),(R (R Z7189 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2530 49),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4755,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1011,Z5587,Z1011,Z1011⟩,⟨Z1755,(R (R Z7441 u16 16) u80 80),Z1755,Z1755⟩,(R u124 Z2976 124)⟩,⟨⟨Z295,Z4959,Z295,Z295⟩,⟨Z1203,(R (R Z5800 u62 62) u126 126),Z1203,Z1203⟩,⟨(R Z1976 u104 104),Z7639,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3359⟩,⟨⟨Z496,Z5118,Z496,Z496⟩,⟨Z1360,Z6851,Z1360,Z1360⟩,(R u109 Z2315 109),Z3682⟩,⟨⟨Z714,(R (R (R Z5401 u62 62) u84 84) u126 126),Z714,Z714⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7294 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2579 49),(R Z4294 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4798 u84 84),Z163,Z163⟩,⟨Z1121,Z5638,Z1121,Z1121⟩,⟨(R Z1814 u103 103),(R (R Z7474 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4989 u62 62) u126 126),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u56 Z1219 56),(R (R Z6740 u40 40) u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2138 44),Z7674,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3463⟩,⟨⟨Z512,Z5147,Z512,Z512⟩,⟨Z1396,Z6966,Z1396,Z1396⟩,(R u109 Z2362 109),Z3762⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5448,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z7318,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2647 56),(R (R Z4415 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28778 ok28778)
