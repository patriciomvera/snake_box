import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s23552 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135017070347386952) (lf 286725) (lf 286725)) (node (lf 101717107859607) (lf 9298059832039456702516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 130854233006190) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 1044953873959944260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161191059) (lf 11677581358) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 9372026965513663807564) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388457) (lf 14495629320) (lf 132506789388457) (lf 132506789388457)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 16107044948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 137998641561612) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735727) (lf 11006148622) (lf 140203907735727) (lf 140203907735727)) (lf 3482023)) (node (node (lf 26941189316623) (lf 9371756731943835041836) (lf 26941189316623) (lf 26941189316623)) (node (lf 761939) (lf 891797948437413910) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 828753601907441700) (lf 69826975031351) (lf 69826975031351)) (lf 774711505823563816))) (node (node (node (lf 7158066364012550996100) (lf 138549404860500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136901614280873) (lf 9372080995515052818484) (lf 136901614280873) (lf 136901614280873)) (node (lf 7315693637) (lf 13154607172) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 15571026024) (lf 3416479) (lf 3416479))) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 106115624304824) (lf 1144046255204073556) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726059) (lf 118758261948424) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 8486322024707295297670) (lf 138555109113976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232104501263) (lf 130852286480396) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662171696) (lf 675621311187435540) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3441021)) (node (node (lf 62125695688745) (lf 963864884029276204) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728667) (lf 1062939682415673380) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363734) (lf 101166210220070) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 878300894926897196))) (node (node (node (lf 1105927) (lf 94569274638376) (lf 1105927) (lf 1105927)) (node (lf 1564843) (lf 963875879145553984) (lf 1564843) (lf 1564843)) (node (lf 7449944167) (lf 130856380489838) (lf 7449944167) (lf 7449944167)) (lf 3408153)) (node (node (lf 1269907) (lf 112163071557696) (lf 1269907) (lf 1269907)) (node (lf 918844288368394372) (lf 1269883) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104127639757) (lf 14497021960) (lf 139104127639757) (lf 139104127639757)) (lf 3539285)) (node (node (lf 101166412513444) (lf 7084333443002902364200) (lf 101166412513444) (lf 101166412513444)) (node (lf 1089988771729391762) (lf 138001863180302) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306159701) (lf 12349243412) (lf 66528306159701) (lf 66528306159701)) (lf 11678277678)) (node (node (lf 16308936883) (lf 9372080991117006307372) (lf 16308936883) (lf 16308936883)) (node (lf 16980353229) (lf 1130534359494672422) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 127555697705008) (lf 136905775325369) (lf 136905775325369)) (lf 1135014320024813612))) (node (node (node (lf 9740205152082650513412) (lf 105564659515436) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8389107765) (lf 963882476215320652) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959)) (lf 3227943)) (node (node (lf 1351717) (lf 13690896460) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 108862053597192) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298226494919463764140) (lf 1099009158747635720) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260771)) (node (node (lf 26941055082509) (lf 9298077839840896450600) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 137998641790996) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205941) (lf 101165136478230) (lf 136905641205941) (lf 136905641205941)) (lf 1335380)) (node (node (lf 134702591025317) (lf 1116988373153202222) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556818524) (lf 129752774836272) (lf 193520556818524) (lf 193520556818524)) (node (lf 2089211) (lf 15570108464) (lf 2089211) (lf 2089211)) (lf 900827139937992756)))) (node (node (node (node (lf 1204357) (lf 1008918479804039244) (lf 1204357) (lf 1204357)) (node (lf 7010591510958326464662) (lf 1116991671688085556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678910) (lf 127556503011396) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5704425491) (lf 131953073193006) (lf 5704425491) (lf 5704425491)) (node (lf 12819292335) (lf 136347495596110) (lf 12819292335) (lf 12819292335)) (node (lf 136905372803241) (lf 891794094777597960) (lf 136905372803241) (lf 136905372803241)) (lf 3522875)) (node (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053954476615417994) (lf 10402267148) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9372026984762366017710) (lf 135247849455630) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3309941)) (node (node (lf 61026049810471) (lf 864785692092792876) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696389844770111562) (lf 1071941933532561430) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775538391) (lf 11006246948) (lf 136905775538391) (lf 136905775538391)) (lf 900827139132686376))) (node (node (node (lf 2483101701) (lf 1080981571400237142) (lf 2483101701) (lf 2483101701)) (node (lf 516157) (lf 918834384776822838) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 15973679214) (lf 3547567) (lf 3547567))) (node (node (lf 5838921751) (lf 105565330604086) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 9298239994716249522262) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 11006148616) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 57727112241189) (lf 6715389554328785485864) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679561) (lf 138005219033100) (lf 1679561) (lf 1679561)) (node (lf 16175194345) (lf 828752501322055700) (lf 16175194345) (lf 16175194345)) (lf 3359103)) (node (node (lf 62126769446957) (lf 1008900880974118956) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810525) (lf 91269867372582) (lf 1810525) (lf 1810525)) (node (lf 9372063017957162926262) (lf 118759605190694) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 900814494413422636))) (node (node (node (lf 4764803079) (lf 105564391079976) (lf 4764803079) (lf 4764803079)) (node (lf 1466523) (lf 9298167925027583557696) (lf 1466523) (lf 1466523)) (node (lf 7449927751) (lf 1769627) (lf 7449927751) (lf 7449927751)) (lf 3391773)) (node (node (lf 156136825651220) (lf 131954281152576) (lf 156136825651220) (lf 156136825651220)) (node (lf 1630279) (lf 16844439560) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 13153894408) (lf 132507057823917) (lf 132507057823917)) (lf 3391835)) (node (node (lf 127555698237604) (lf 783718699776720936) (lf 127555698237604) (lf 127555698237604)) (node (lf 12544308438262509879316) (lf 127553751547918) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867093) (lf 1071975468502990868) (lf 68727597867093) (lf 68727597867093)) (lf 12215148598)) (node (node (lf 64324987412517) (lf 8855247898978539700270) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510338127) (lf 1130538757541249062) (lf 6510338127) (lf 6510338127)) (node (lf 136904835801273) (lf 1507376) (lf 136904835801273) (lf 136904835801273)) (lf 900815593925050414))) (node (node (node (lf 3020005387) (lf 11543412780) (lf 3020005387) (lf 3020005387)) (node (lf 12953559221) (lf 1008918473160163404) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 16846258284) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 88255274414894044026257412) (lf 136353133035596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1477237857281671176) (lf 129752774836232) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 62129856929839) (lf 1062930883167813644) (lf 62129856929839) (lf 62129856929839)) (lf 3211625)) (node (node (lf 90673421238059478307651620) (lf 9150593959243499175976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061571222) (lf 118757658886164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863540) (lf 1044936278686892054) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 15033172003)) (node (node (lf 9002857885867424759972) (lf 8855401021365870575662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305049) (lf 138005084799024) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675347548) (lf 13154844740) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1116991674574110772)))) (node (node (node (node (lf 1204359) (lf 1144026466477916236) (lf 1204359) (lf 1204359)) (node (lf 106115288719541) (lf 1080962874132299828) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1071975471858434118) (lf 3162371) (lf 3162371))) (node (node (lf 5704687637) (lf 100067638165556) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702576) (lf 1144037459110920270) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9150666052579048063144) (lf 747680004065902600) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 107762541953036) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 13153894414) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424633)) (node (node (lf 1071961176664260774) (lf 9371810775139363586092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 140204444672183) (lf 9002902910864219226148) (lf 140204444672183) (lf 140204444672183)) (lf 1080956277062172707))) (node (node (node (lf 4630618117) (lf 1117024657037197347) (lf 4630618117) (lf 4630618117)) (node (lf 417835) (lf 1144014369366638646) (lf 417835) (lf 417835)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 130857722298476) (lf 3227913) (lf 3227913))) (node (node (lf 117659959222418) (lf 12214501430) (lf 117659959222418) (lf 117659959222418)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 1098969576328445960) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)) (node (node (lf 26940786647049) (lf 774711500521963560) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974473) (lf 85222217662478) (lf 1974473) (lf 1974473)) (node (lf 7852679251) (lf 972868788909555732) (lf 7852679251) (lf 7852679251)) (lf 3506559)) (node (node (lf 11216124835161333678120) (lf 9150548925446248644652) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 794717) (lf 882796796832153638) (lf 794717) (lf 794717)) (node (lf 206716307161204) (lf 8560181054193896308774) (lf 206716307161204) (lf 206716307161204)) (lf 94568939372588))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (node (lf 2056347) (lf 1080973869248577608) (lf 2056347) (lf 2056347)) (node (lf 6912794663) (lf 1071984265065775208) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 1835200) (lf 112163608428616) (lf 1835200) (lf 1835200)) (node (lf 98531217821732469624815622) (lf 90170355646472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590605) (lf 13288128520) (lf 139104127590605) (lf 139104127590605)) (lf 3408225)) (node (node (lf 11745468587) (lf 810740297540993064) (lf 11745468587) (lf 11745468587)) (node (lf 12618104422856248672278) (lf 138004682096654) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 9003074038853966594068) (lf 68727329169461) (lf 68727329169461)) (lf 13087801408)) (node (node (lf 11363716799950764785684) (lf 8265006131814288850990) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8523604047) (lf 16845832240) (lf 8523604047) (lf 8523604047)) (node (lf 9187586568371679461560) (lf 13153894448) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 95668451049518))) (node (node (node (lf 5167751181) (lf 136350985551916) (lf 5167751181) (lf 5167751181)) (node (lf 16980091061) (lf 8855401037858544992332) (lf 16980091061) (lf 16980091061)) (node (lf 66527500509225) (lf 15973179502) (lf 66527500509225) (lf 66527500509225)) (lf 3211569)) (node (node (lf 99517145063557) (lf 14362001486) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270279) (lf 138005084798984) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 13153894412) (lf 62129856700463) (lf 62129856700463)) (lf 3391851)) (node (node (lf 130304812884133) (lf 7379481350381815316524) (lf 130304812884133) (lf 130304812884133)) (node (lf 136904298930391) (lf 1071941933398343700) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 1062968269382451222) (lf 2023543) (lf 2023543)) (lf 16107462768)) (node (node (lf 65424633258023) (lf 9371954891426951331886) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 107764488822852) (lf 843877) (lf 843877)) (node (lf 1139548161054703804) (lf 1769656) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1144014371850010678)))) (node (node (node (node (lf 1335435) (lf 117660831105108) (lf 1335435) (lf 1335435)) (node (lf 136902151184567) (lf 9298122882434240004148) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 1071964473856475204) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443))) (node (node (lf 12080816274) (lf 12080234548) (lf 12080816274) (lf 12080816274)) (node (lf 175926223028272) (lf 1135030259721961556) (lf 175926223028272) (lf 175926223028272)) (node (lf 9150666052578913616040) (lf 10066509832) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821)) (node (node (lf 6715398561535624495238) (lf 139653010145376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601103884) (lf 16846094348) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856913457) (lf 15972810766) (lf 62129856913457) (lf 62129856913457)) (lf 3219847)) (node (node (lf 26941189365801) (lf 918828887621337132) (lf 26941189365801) (lf 26941189365801)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 127554355527716) (lf 140204310421687) (lf 140204310421687)) (lf 1144006675268616232))) (node (node (node (lf 11074183301) (lf 1135039060579942512) (lf 11074183301) (lf 11074183301)) (node (lf 1548459) (lf 918839882334961728) (lf 1548459) (lf 1548459)) (node (lf 16443547845) (lf 16845946950) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 153933104447496) (lf 136351656640566) (lf 153933104447496) (lf 153933104447496)) (node (lf 97926681079912863791333380) (lf 9298276037806919712880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 108856349163528) (lf 68726792233005) (lf 68726792233005)) (lf 3457359)) (node (node (lf 101716168335525) (lf 9297933724652820332584) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839167571) (lf 10402267150) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1098959680723877908) (lf 16577880275) (lf 16577880275)) (lf 11275624488)) (node (node (lf 3691405331) (lf 9298167914032467279916) (lf 3691405331) (lf 3691405331)) (node (lf 8389369933) (lf 1044926383417786406) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 14496874534) (lf 136905775554793) (lf 136905775554793)) (lf 1080971124496269356))) (node (node (node (lf 13356032135) (lf 139649252048936) (lf 13356032135) (lf 13356032135)) (node (lf 532541) (lf 9298239987019668127816) (lf 532541) (lf 532541)) (node (lf 15638257831) (lf 1108013062084804712) (lf 15638257831) (lf 15638257831)) (lf 3309861)) (node (node (lf 1351843) (lf 136352864600136) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 16844718088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007368016167116) (lf 1769480) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795)) (node (node (lf 1417261) (lf 7896107275837910876200) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 738675560972320788) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641320629) (lf 747680004737122326) (lf 136905641320629) (lf 136905641320629)) (lf 13691805772)) (node (node (lf 134702322573477) (lf 8265042160611307880494) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843297) (lf 138001997414448) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 127557845188656) (lf 1024123) (lf 1024123)) (lf 1135014320159031342))) (node (node (node (lf 1215997189164187654) (lf 100067235512366) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362592303) (lf 8855446073854818779212) (lf 4362592303) (lf 4362592303)) (node (lf 108807751456828358694338600) (lf 16846340214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391797)) (node (node (lf 6641602578041397330052) (lf 16912449614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 10401988620) (lf 15638012101) (lf 15638012101)) (node (lf 110620845065368920025317422) (lf 15838576652) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3285391)) (node (node (lf 129754989961386) (lf 8855220876281263800364) (lf 129754989961386) (lf 129754989961386)) (node (lf 136354476007638) (lf 1130494776001740822) (lf 136354476007638) (lf 136354476007638)) (node (lf 69827109511223) (lf 129752439291926) (lf 69827109511223) (lf 69827109511223)) (lf 16912769148)) (node (node (lf 11437512780695877238806) (lf 819754093865517108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1925349) (lf 127555698122856) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 15973417070) (lf 2089087) (lf 2089087)) (lf 107215269298240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112163272900684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669479) (lf 963869282075787316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 138004682702958) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 1062968272469459012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161207443) (lf 11677630510) (lf 14161207443) (lf 14161207443)) (node (lf 12953575607) (lf 9372062994310682837068) (lf 12953575607) (lf 12953575607)) (node (lf 136904835899561) (lf 129749619949576) (lf 136904835899561) (lf 136904835899561)) (lf 3359035)) (node (node (lf 1368103) (lf 16643981396) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 85222217662476) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485231) (lf 118758396182542) (lf 140203773485231) (lf 140203773485231)) (lf 3178869)) (node (node (lf 61026184060967) (lf 7896026213243641315372) (lf 61026184060967) (lf 61026184060967)) (node (lf 761931) (lf 138003206029334) (lf 761931) (lf 761931)) (node (lf 113038991888536552793096246) (lf 972868789983297572) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 878297596123529256))) (node (node (node (lf 1089541) (lf 138551552344148) (lf 1089541) (lf 1089541)) (node (lf 136902151184553) (lf 7527136373262611120182) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315693605) (lf 16845930564) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 1071986468182671468) (lf 3449251) (lf 3449251))) (node (node (lf 3691175955) (lf 136351522422836) (lf 3691175955) (lf 3691175955)) (node (lf 1597507) (lf 1144050653250650196) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 1062939679260966920) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 138004682096652) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662138928) (lf 972859992816402452) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3473789)) (node (node (lf 62126769446959) (lf 1008900880974069804) (lf 62126769446959) (lf 62126769446959)) (node (lf 2056395) (lf 1071946881670430756) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 118758396264486) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 819749701120606252))) (node (node (node (lf 1006706695) (lf 95668786282536) (lf 1006706695) (lf 1006706695)) (node (lf 1564827) (lf 1008911876090347584) (lf 1564827) (lf 1564827)) (node (lf 7986815079) (lf 138004682965102) (lf 7986815079) (lf 7986815079)) (lf 3424537)) (node (node (lf 1269899) (lf 12885590080) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 10401972232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639725) (lf 129754720993288) (lf 139104127639725) (lf 139104127639725)) (lf 3359063)) (node (node (lf 1044936279962468516) (lf 7379481348182792060968) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327135043605) (lf 108862053597198) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159669) (lf 972885281584218132) (lf 66528306159669) (lf 66528306159669)) (lf 13087653934)) (node (node (lf 16308953267) (lf 7379508373079091216430) (lf 16308953267) (lf 16308953267)) (node (lf 138553499295948) (lf 1098969578946330662) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238745) (lf 129754720993328) (lf 136905641238745) (lf 136905641238745)) (lf 1144021519279570988))) (node (node (node (lf 1006739467) (lf 109962706092076) (lf 1006739467) (lf 1006739467)) (node (lf 499757) (lf 1080976068271784012) (lf 499757) (lf 499757)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927)) (lf 3260711)) (node (node (lf 29140078370853) (lf 117661435084876) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 16846094344) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007367613317292) (lf 15972810760) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309923)) (node (node (lf 59926672416805) (lf 1116985074618368040) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804653068487) (lf 101165472841748) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 118757322522646) (lf 139104664461493) (lf 139104664461493)) (lf 688195)) (node (node (lf 134702591025301) (lf 1144009971320078382) (lf 134702591025301) (lf 134702591025301)) (node (lf 23623114846) (lf 138004547862576) (lf 23623114846) (lf 23623114846)) (node (lf 2056435) (lf 15838576688) (lf 2056435) (lf 2056435)) (lf 107214463942708)))) (node (node (node (node (lf 1335429) (lf 1080976073842098252) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651925158) (lf 1144013269854961716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 129755526299716) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 172037) (lf 136351119769646) (lf 172037) (lf 172037)) (node (lf 17114325175) (lf 1144031961552699470) (lf 17114325175) (lf 17114325175)) (node (lf 132506789159081) (lf 118757188075528) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 131955757547606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 16844718092) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 393230) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3252619)) (node (node (lf 61026049777679) (lf 7896071249239915102252) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827037) (lf 1130534358420930582) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 972885282657959972) (lf 136905775538359) (lf 136905775538359)) (lf 107213658636328))) (node (node (node (lf 4630585349) (lf 1080987063388209187) (lf 4630585349) (lf 4630585349)) (node (lf 499763) (lf 8855355989767643299894) (lf 499763) (lf 499763)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 16376332404) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (node (lf 1614019) (lf 9298276023513268551766) (lf 1614019) (lf 1614019)) (node (lf 62129722712141) (lf 882796790993436680) (lf 62129722712141) (lf 62129722712141)) (lf 3293511)) (node (node (lf 26940786663433) (lf 7379472340983537303592) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843405) (lf 1269772) (lf 1843405) (lf 1843405)) (node (lf 16175177961) (lf 972867689397911572) (lf 16175177961) (lf 16175177961)) (lf 3383707)) (node (node (lf 62126769446953) (lf 1080958476085788716) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321749) (lf 137999849750566) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 12349390886) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 900827139401121836))) (node (node (node (lf 2617368583) (lf 109962437656616) (lf 2617368583) (lf 2617368583)) (node (lf 2056371) (lf 9150666030031676768320) (lf 2056371) (lf 2056371)) (node (lf 7449927719) (lf 2056408) (lf 7449927719) (lf 7449927719)) (lf 3440925)) (node (node (lf 156136825651212) (lf 136352327729216) (lf 156136825651212) (lf 156136825651212)) (node (lf 47834058006599) (lf 85222083428360) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091597) (lf 118760543928328) (lf 139104396091597) (lf 139104396091597)) (lf 3473755)) (node (node (lf 1400875) (lf 8264925063722461151272) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 129752774836238) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1098997066267262996) (lf 68727597867061) (lf 68727597867061)) (lf 13087719478)) (node (node (lf 64324987297813) (lf 9371756733043346669614) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523620447) (lf 11141341222) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933528) (lf 891820483057057840) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 900827139535339566))) (node (node (node (lf 5167489035) (lf 117659287601196) (lf 5167489035) (lf 5167489035)) (node (lf 12953559213) (lf 1080976068271833164) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642313) (lf 1130537662861443182) (lf 66528037642313) (lf 66528037642313)) (lf 3457325)) (node (node (lf 99517413531813) (lf 138552156323916) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 138004547862536) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897103) (lf 101166210138124) (lf 62129856897103) (lf 62129856897103)) (lf 3309929)) (node (node (lf 90673421238059478307651596) (lf 9298167911833444024360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076770979996205891734) (lf 1044920335634071572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1117027414004498612) (lf 1062950677196406806) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 15033720928)) (node (node (lf 9002857885867424759956) (lf 8855446057362144362542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305049) (lf 138005219033136) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675216444) (lf 1062958376059502662) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1135006073083625524)))) (node (node (node (node (lf 1335431) (lf 13086916686) (lf 1335431) (lf 1335431)) (node (lf 101717107974313) (lf 1116991671688134708) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1098997069622706246) (lf 3187075) (lf 3187075))) (node (node (lf 5704687637) (lf 105565196386356) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702576) (lf 1080981565829988436) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8855486620552901755048) (lf 101165136265224) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506497)) (node (node (lf 100617059377319) (lf 131956428636256) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285601153092) (lf 108862053597196) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1974385) (lf 130856380121102) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 130853629149350) (lf 7527172396562072010796) (lf 130853629149350) (lf 130853629149350)) (node (lf 1810587) (lf 90170355744804) (lf 1810587) (lf 1810587)) (node (lf 136905775440087) (lf 1044953871812460580) (lf 136905775440087) (lf 136905775440087)) (lf 1080971124227833896))) (node (node (node (lf 2483200005) (lf 1117024657037197379) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751533025017898) (lf 9371909859828724056118) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 135255768875116) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 9298276029010826690656) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 11140382728) (lf 68727060930605) (lf 68727060930605)) (lf 3457357)) (node (node (lf 57727649128485) (lf 8264916056523206393896) (lf 57727649128485) (lf 57727649128485)) (node (lf 1974497) (lf 90170355646478) (lf 1974497) (lf 1974497)) (node (lf 7986896947) (lf 101165002260500) (lf 7986896947) (lf 7986896947)) (lf 3539327)) (node (node (lf 11216124835161333661736) (lf 9371909854331165917228) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264583272) (lf 1044953871946678310) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107213927071788))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150015983770) (lf 1135017065582329928) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463)) (lf 3178789)) (node (node (lf 303139) (lf 13422461000) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 91269867290632) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 127557845188616) (lf 139104127590573) (lf 139104127590573)) (lf 3440993)) (node (node (lf 11611234443) (lf 8264952085320225423400) (lf 11611234443) (lf 11611234443)) (node (lf 119311441748167) (lf 138005084798990) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389332) (lf 129752305074196) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13423108168)) (node (node (lf 11363716799950764670996) (lf 8855301942174068244526) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 15101321431) (lf 107762541953072) (lf 15101321431) (lf 15101321431)) (node (lf 1121531562716496056) (lf 118760543928368) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 107214061338670))) (node (node (node (lf 9887797121270128132100) (lf 138550008840236) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16980091053) (lf 9150548943038434689100) (lf 16980091053) (lf 16980091053)) (node (lf 108807751488355205487820872) (lf 16846274670) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244337)) (node (node (lf 125906229469349) (lf 15033172046) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 138005219033096) (lf 15638012103) (lf 15638012103)) (node (lf 61030076637231) (lf 129756868476940) (lf 61030076637231) (lf 61030076637231)) (lf 3244397)) (node (node (lf 103365704237220) (lf 7527055302971760164908) (lf 103365704237220) (lf 103365704237220)) (node (lf 136903762043081) (lf 1098963531162615828) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440377431) (lf 14496743446) (lf 66528440377431) (lf 66528440377431)) (lf 16107724912)) (node (node (lf 65424633159703) (lf 9150666020136072118318) (lf 65424633159703) (lf 65424633159703)) (node (lf 843811) (lf 138001864130628) (lf 843811) (lf 843811)) (node (lf 1139548161054572732) (lf 1062977067757174888) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 900827140743299136)))) (node (node (node (node (lf 1597579) (lf 123158389325908) (lf 1597579) (lf 1597579)) (node (lf 136901614297257) (lf 9371909858729212428340) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 1130534361507938372) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 130855172161606) (lf 3318163) (lf 3318163))) (node (node (lf 98966046916740) (lf 12080283700) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223011888) (lf 1144037459110920276) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449976939) (lf 747687700647411720) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 8486322024707362447522) (lf 136355548954736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906480325) (lf 127553751547916) (lf 15906480325) (lf 15906480325)) (node (lf 62129722695729) (lf 16509747214) (lf 62129722695729) (lf 62129722695729)) (lf 3375485)) (node (node (lf 35737416622125) (lf 8265060173910305767468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 9003074047650059616292) (lf 140204310323415) (lf 140204310323415)) (lf 783720904101576748))) (node (node (node (lf 13221666949) (lf 1144046259834699888) (lf 13221666949) (lf 13221666949)) (node (lf 1548443) (lf 7896125303430559924288) (lf 1548443) (lf 1548443)) (node (lf 16443547813) (lf 127557845606504) (lf 16443547813) (lf 16443547813)) (lf 3162383)) (node (node (lf 18790662164) (lf 138550679928886) (lf 18790662164) (lf 18790662164)) (node (lf 97926681115941660810297348) (lf 9372081028500401651824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016382146554406048989228) (lf 14495907848) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162451)) (node (node (lf 128104447402149) (lf 9371720700947792756776) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438002440724053245970) (lf 16844718094) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 9932505108) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087604776)) (node (node (lf 92487031301390908245950482) (lf 9150666019036560490540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761933) (lf 1130531060959739942) (lf 761933) (lf 761933)) (node (lf 136905775554745) (lf 127554489745446) (lf 136905775554745) (lf 136905775554745)) (lf 1116987276527599660))) (node (node (node (lf 108862792450183) (lf 95669054717996) (lf 108862792450183) (lf 108862792450183)) (node (lf 8389140541) (lf 9372026963314640552008) (lf 8389140541) (lf 8389140541)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527)) (lf 3326245)) (node (node (lf 1368227) (lf 138551887888456) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 16845832200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368016167084) (lf 15570108424) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539297)) (node (node (lf 26941055131685) (lf 8265042157312772997160) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441649815) (lf 747682760227078164) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 828753600967917590) (lf 139104664576181) (lf 139104664576181)) (lf 1335374)) (node (node (lf 134702322573461) (lf 9298059828740921819182) (lf 134702322573461) (lf 134702322573461)) (node (lf 193520556818524) (lf 16846094384) (lf 193520556818524) (lf 193520556818524)) (node (lf 1040507) (lf 129756868476976) (lf 1040507) (lf 1040507)) (lf 1144009971319816227))) (node (node (node (lf 9961593105863866925062) (lf 105564793733166) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8523358271) (lf 9150593979034708475980) (lf 8523358271) (lf 8523358271)) (node (lf 108807751488355205487591464) (lf 90162369511432) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424565)) (node (node (lf 8412526040113757855906) (lf 17046683726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906181) (lf 16844439564) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203907735787) (lf 15972810764) (lf 140203907735787) (lf 140203907735787)) (lf 3375473)) (node (node (lf 129754989961380) (lf 7527082324569524437036) (lf 129754989961380) (lf 129754989961380)) (node (lf 1117015867454570696) (lf 85222217875478) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440148023) (lf 130851950936086) (lf 66528440148023) (lf 66528440148023)) (lf 16913031292)) (node (node (lf 11437512784544503480342) (lf 864790090139303988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990885) (lf 138004280049768) (lf 1990885) (lf 1990885)) (node (lf 69826975227999) (lf 16376070260) (lf 69826975227999) (lf 69826975227999)) (lf 918844288233209928))))) (node (node (node (node (node (lf 1106053) (lf 112163272949836) (lf 1106053) (lf 1106053)) (node (lf 135802102669463) (lf 1008905279020580916) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 1507483) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 1098997069488488516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1220629) (lf 117659421818926) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 9372081008709192351820) (lf 12953575599) (lf 12953575599)) (node (lf 128108474212521) (lf 738671705165299720) (lf 128108474212521) (lf 128108474212521)) (lf 3391803)) (node (node (lf 30239724216359) (lf 16912449620) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 90170355646476) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 11140382734) (lf 140203773452463) (lf 140203773452463)) (lf 3195253)) (node (node (lf 34637904994319) (lf 7379562415175108132908) (lf 34637904994319) (lf 34637904994319)) (node (lf 1007709) (lf 1044920335768289302) (lf 1007709) (lf 1007709)) (node (lf 113039213249465437307715638) (lf 91270471270436) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 810740302842593320))) (node (node (node (lf 872488965) (lf 139648916504660) (lf 872488965) (lf 872488965)) (node (lf 1116998273120780468) (lf 9298059833138968330294) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852564549) (lf 118760544624710) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1099008065946943596) (lf 3482023) (lf 3482023))) (node (node (lf 5838659603) (lf 138550545711156) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 1144052852273938516) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1071946878649925640) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920488879339946054) (lf 134150821412876) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192107241) (lf 82473304375316) (lf 132507192107241) (lf 132507192107241)) (lf 3506557)) (node (node (lf 35737416605737) (lf 1080958476085739564) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663131) (lf 11007123492) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968232630) (lf 1107976775717486630) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 878301994438541356))) (node (node (node (lf 1543577607) (lf 98967321215016) (lf 1543577607) (lf 1543577607)) (node (lf 2056383) (lf 963875879145603136) (lf 2056383) (lf 2056383)) (node (lf 7047274567) (lf 138005085618292) (lf 7047274567) (lf 7047274567)) (lf 3490073)) (node (node (lf 156134677839884) (lf 117660629778496) (lf 156134677839884) (lf 156134677839884)) (node (lf 1026930679425286276) (lf 16844423176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900154029) (lf 1507336) (lf 130307900154029) (lf 130307900154029)) (lf 3490135)) (node (node (lf 127554691580068) (lf 7527055300772736909352) (lf 127554691580068) (lf 127554691580068)) (node (lf 12544308438262509879364) (lf 138001997414414) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329415253) (lf 1044953870738718740) (lf 68727329415253) (lf 68727329415253)) (lf 12080930868)) (node (node (lf 8929043885775664726162) (lf 810743595673223214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 1130537658029604902) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 134152767569968) (lf 136905641238713) (lf 136905641238713)) (lf 810743601377476654))) (node (node (node (lf 5033271307) (lf 112161729380396) (lf 5033271307) (lf 5033271307)) (node (lf 8389107757) (lf 1135019264605536332) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 123158993305676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 127553751547912) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 101165002031116) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 59926672416781) (lf 1144006672785244200) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061571270) (lf 882790749048438804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863588) (lf 10066722838) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 14362632278)) (node (node (lf 134702322458773) (lf 1008901980485746734) (lf 134702322458773) (lf 134702322458773)) (node (lf 23623114844) (lf 130852286480432) (lf 23623114844) (lf 23623114844)) (node (lf 2056427) (lf 15972810800) (lf 2056427) (lf 2056427)) (lf 98966985932852)))) (node (node (node (node (lf 1597573) (lf 1117004870861127756) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925142) (lf 963869282075836468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 118760410406980) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 1044953874094161990) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 434197) (lf 138550143057966) (lf 434197) (lf 434197)) (node (lf 17114325167) (lf 1080987063388209230) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 1062930883167813640) (lf 136904835670185) (lf 136904835670185)) (lf 3375425)) (node (node (lf 88859811084653856798556166) (lf 136353804124246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 12349300748) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262788374702) (lf 14497021966) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3277175)) (node (node (lf 91277957943850287122169894) (lf 8265006130714777223212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1810643) (lf 10403102742) (lf 1810643) (lf 1810643)) (node (lf 140204444672231) (lf 107763145932836) (lf 140204444672231) (lf 140204444672231)) (lf 1008898686447255592))) (node (node (node (lf 1409392645) (lf 1080987066810892384) (lf 1409392645) (lf 1409392645)) (node (lf 1007677) (lf 1080963973643878454) (lf 1007677) (lf 1007677)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 129757942218856) (lf 3178761) (lf 3178761))) (node (node (lf 100065692762246) (lf 112162400469046) (lf 100065692762246) (lf 100065692762246)) (node (lf 1630403) (lf 9150666047623862812768) (lf 1630403) (lf 1630403)) (node (lf 68726792478797) (lf 891803990382395400) (lf 68726792478797) (lf 68726792478797)) (lf 3342663)) (node (node (lf 57727649128487) (lf 7527046293573482151976) (lf 57727649128487) (lf 57727649128487)) (node (lf 1974477) (lf 2056204) (lf 1974477) (lf 1974477)) (node (lf 132507124990184) (lf 8707601874500905631764) (lf 132507124990184) (lf 132507124990184)) (lf 3408255)) (node (node (lf 11215908654132681343016) (lf 1135001672419541036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510321741) (lf 101166211096614) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 972885282792177702) (lf 2039929) (lf 2039929)) (lf 918828892922937388))) (node (node (node (lf 4764852231) (lf 112161460944936) (lf 4764852231) (lf 4764852231)) (node (lf 1400987) (lf 9298239982621621616704) (lf 1400987) (lf 1400987)) (node (lf 7986798663) (lf 1062977065811017832) (lf 7986798663) (lf 7986798663)) (lf 3473693)) (node (node (lf 1279072875734794252) (lf 138551351017536) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 56630687948871) (lf 137998641561608) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091565) (lf 1062958370958917640) (lf 139104396091565) (lf 139104396091565)) (lf 3318163)) (node (node (lf 3154485291) (lf 8855220874082240544808) (lf 3154485291) (lf 3154485291)) (node (lf 65426781003847) (lf 138004547862542) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306044981) (lf 14496727060) (lf 66528306044981) (lf 66528306044981)) (lf 12886237248)) (node (node (lf 11363464594523139899412) (lf 819750794927980590) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6376054863) (lf 16845684774) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 118760409694256) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 918841538044854318))) (node (node (node (lf 3020005381) (lf 123156845821996) (lf 3020005381) (lf 3020005381)) (node (lf 16980123837) (lf 1117004865827668044) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642281) (lf 1108016360619688046) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 95119098552453) (lf 139651667968076) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 130852286480392) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574799) (lf 129749620228108) (lf 69826572574799) (lf 69826572574799)) (lf 3342697)) (node (node (lf 90673421238057828838834188) (lf 9371954888128416448552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798002144061472918) (lf 1130531059751780372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 1071957876451164182) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 15033172035)) (node (node (lf 9002857884217955877012) (lf 9150593962542034059310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 1269808) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 127557845844072) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1144013272338382900)))) (node (node (node (node (lf 1597575) (lf 123158389325902) (lf 1597575) (lf 1597575)) (node (lf 136901614297269) (lf 8265105214304626065460) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 14497136710) (lf 3195139) (lf 3195139))) (node (node (lf 98966046916740) (lf 109963242962996) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028284) (lf 1144031961552699476) (lf 175926223028284) (lf 175926223028284)) (node (lf 9150634525732254580904) (lf 891795194289242120) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 96218610196615) (lf 136354475212896) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124496039062568972) (lf 138001997414412) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946281) (lf 1769486) (lf 62129856946281) (lf 62129856946281)) (lf 3539321)) (node (node (lf 130854635823274) (lf 9298059827641410191404) (lf 130854635823274) (lf 130854635823274)) (node (lf 1827027) (lf 101166076878884) (lf 1827027) (lf 1827027)) (node (lf 136905775308983) (lf 1062968270321975332) (lf 136905775308983) (lf 136905775308983)) (lf 1116985077504344104))) (node (node (node (lf 4630683653) (lf 1117024662070427760) (lf 4630683653) (lf 4630683653)) (node (lf 1564861) (lf 9298167919530025418806) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (lf 3326217)) (node (node (lf 117659959222406) (lf 123157516910646) (lf 117659959222406) (lf 117659959222406)) (node (lf 46734412161093) (lf 9372063005305799114848) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722466349) (lf 12348424200) (lf 62129722466349) (lf 62129722466349)) (lf 3490125)) (node (node (lf 57727112224777) (lf 8855211866882985787432) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429390024) (lf 91269867290638) (lf 131956429390024) (lf 131956429390024)) (node (lf 16577896691) (lf 118757188304916) (lf 16577896691) (lf 16577896691)) (lf 107213926793251)) (node (node (lf 1466419) (lf 8855446056262632734764) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 891803996086911014) (lf 8389369941) (lf 8389369941)) (node (lf 206716307161192) (lf 1062968270456193062) (lf 206716307161192) (lf 206716307161192)) (lf 107213927120940))) (node (node (node (lf 11208417415) (lf 131952670539816) (lf 11208417415) (lf 11208417415)) (node (lf 4362575925) (lf 8855446071655795523656) (lf 4362575925) (lf 4362575925)) (node (lf 16577798375) (lf 1099005862830047336) (lf 16577798375) (lf 16577798375)) (lf 3195173)) (node (node (lf 319523) (lf 123158724870216) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 137999849668616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307497500845) (lf 129756868476936) (lf 130307497500845) (lf 130307497500845)) (lf 3473761)) (node (node (lf 15772000427) (lf 7379517376979811090472) (lf 15772000427) (lf 15772000427)) (node (lf 135804250415315) (lf 1269774) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434528969722038816768052) (lf 134150351650836) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13423370312)) (node (node (lf 101716973740197) (lf 7527172397661583638574) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114603743) (lf 138001863180336) (lf 17114603743) (lf 17114603743)) (node (lf 1121530463204868280) (lf 1044943972181000240) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1080959575597277230))) (node (node (node (lf 43433863536651) (lf 139649520484396) (lf 43433863536651) (lf 43433863536651)) (node (lf 1564735) (lf 9298122895628379537484) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487820840) (lf 16375832692) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309873)) (node (node (lf 99517413499013) (lf 16107044942) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 1269768) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438291535) (lf 1769484) (lf 69826438291535) (lf 69826438291535)) (lf 3309933)) (node (node (lf 1062952877763674276) (lf 783720898397323308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 136904298930377) (lf 16845537300) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440377399) (lf 127553416003606) (lf 66528440377399) (lf 66528440377399)) (lf 16644333688)) (node (node (lf 11437512784544503578662) (lf 9298239972726016966702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 106994141370981130044981282) (lf 108864000450630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548160517701820) (lf 15570763880) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 107215269249088)))) (node (node (node (node (lf 1335443) (lf 131954482479188) (lf 1335443) (lf 1335443)) (node (lf 106115288703145) (lf 9150593965840568942644) (lf 106115288703145) (lf 106115288703145)) (node (lf 7047258149) (lf 1130537660042870852) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1062977069904658536) (lf 3326211) (lf 3326211))) (node (node (lf 98966046916740) (lf 117659824472116) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575609) (lf 1117024657037197396) (lf 12953575609) (lf 12953575609)) (node (lf 109412288176133265261412394) (lf 101166075904008) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3227973)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472097464516) (lf 138004279394316) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 6051207677487115059220) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391869)) (node (node (lf 62125695688749) (lf 8855355984270085161004) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728715) (lf 118758262923300) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 129753378816036) (lf 140204310323383) (lf 140204310323383)) (lf 878297596391964716))) (node (node (node (lf 13221798021) (lf 1135043456478969976) (lf 13221798021) (lf 13221798021)) (node (lf 2056381) (lf 8855355995265201438784) (lf 2056381) (lf 2056381)) (node (lf 15369543845) (lf 138004280311912) (lf 15369543845) (lf 15369543845)) (lf 3244303)) (node (node (lf 18790662152) (lf 139650191573046) (lf 18790662152) (lf 18790662152)) (node (lf 97926681115943859833552900) (lf 10402881548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091627) (lf 127550328537096) (lf 139104396091627) (lf 139104396091627)) (lf 3391829)) (node (node (lf 128105521160359) (lf 6641611585233067819048) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309215443) (lf 12349300750) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 118759605043220) (lf 2007157) (lf 2007157)) (lf 11544059948)) (node (node (lf 12282405043) (lf 9372026947921477763116) (lf 12282405043) (lf 12282405043)) (node (lf 1024093) (lf 1062940781927301158) (lf 1024093) (lf 1024093)) (node (lf 136905775456473) (lf 130853024677926) (lf 136905775456473) (lf 136905775456473)) (lf 1116999921515298860))) (node (node (node (lf 2751537157) (lf 98967589650476) (lf 2751537157) (lf 2751537157)) (node (lf 4094074925) (lf 9372062992111659581512) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 15570526312) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 1400995) (lf 139651399532616) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 107762541953032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855504637150434525356) (lf 1099008059235991560) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162467)) (node (node (lf 24741897609229) (lf 8855337967672552390696) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415255) (lf 1130494775867523092) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 7305658333195195957270) (lf 139104933028069) (lf 139104933028069)) (lf 1597518)) (node (node (lf 103916265447589) (lf 1008901980485697582) (lf 103916265447589) (lf 103916265447589)) (node (lf 193520556818524) (lf 127553751547952) (lf 193520556818524) (lf 193520556818524)) (node (lf 1007723) (lf 130856380121136) (lf 1007723) (lf 1007723)) (lf 1144009973803499566))) (node (node (node (lf 1543675923) (lf 109962840309806) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 9298167931624653324364) (lf 4228309039) (lf 4228309039)) (node (lf 136905372803303) (lf 91262015356936) (lf 136905372803303) (lf 136905372803303)) (lf 3506485)) (node (node (lf 8412490009117514285188) (lf 14362001492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 85222083428364) (lf 15638143177) (lf 15638143177)) (node (lf 132507192090799) (lf 101165136265230) (lf 132507192090799) (lf 132507192090799)) (lf 3408241)) (node (node (lf 1433647) (lf 810742496564248620) (lf 1433647) (lf 1433647)) (node (lf 136354476007624) (lf 882790749182656534) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975260759) (lf 135249997512726) (lf 69826975260759) (lf 69826975260759)) (lf 17046986878)) (node (node (lf 135802102669491) (lf 7896071253637961613364) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 129754721378412) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 972886384317087812) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 109964249694280))))) (node (node (node (node (node (lf 1138821) (lf 1008918477656555596) (lf 1138821) (lf 1138821)) (node (lf 135801968320663) (lf 1080962874132250676) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 2056376) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 14497120324) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 172051) (lf 123156980039726) (lf 172051) (lf 172051)) (node (lf 17114341567) (lf 123151745450062) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803273) (lf 747678904554258440) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 30239724199943) (lf 17046683732) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772246155) (lf 91269867290636) (lf 15772246155) (lf 15772246155)) (node (lf 1144046262788374758) (lf 14495907854) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3277173)) (node (node (lf 61026184060943) (lf 7527136367765052981292) (lf 61026184060943) (lf 61026184060943)) (node (lf 778323) (lf 1130531059885998102) (lf 778323) (lf 778323)) (node (lf 140204444672243) (lf 101166076002340) (lf 140204444672243) (lf 140204444672243)) (lf 819747502097350696))) (node (node (node (lf 1409359877) (lf 1080981565829988387) (lf 1409359877) (lf 1409359877)) (node (lf 1116994424628740264) (lf 9371846809433940754486) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7852564517) (lf 138003206422598) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 15839461484) (lf 3514795) (lf 3514795))) (node (node (lf 3691175943) (lf 139650057355316) (lf 3691175943) (lf 3691175943)) (node (lf 581699) (lf 9298167937122211463254) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 1098968476816801800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591)) (node (node (lf 22542605918217) (lf 6420241649148895789096) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339945998) (lf 138005084798988) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 738671705970737172) (lf 16175194349) (lf 16175194349)) (lf 3539325)) (node (node (lf 62125695672361) (lf 1135001672419491884) (lf 62125695672361) (lf 62125695672361)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9150697582724241866934) (lf 11140464678) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878307491996762156))) (node (node (node (lf 2617319431) (lf 100066832859176) (lf 2617319431) (lf 2617319431)) (node (lf 1466539) (lf 9371909865326282195008) (lf 1466539) (lf 1466539)) (node (lf 7047274535) (lf 135254427000950) (lf 7047274535) (lf 7047274535)) (lf 3375389)) (node (node (lf 156136825323532) (lf 123158187999296) (lf 156136825323532) (lf 156136825323532)) (node (lf 1026932878448541828) (lf 10401988616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091621) (lf 118760409694216) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 127555698237606) (lf 783718699374067752) (lf 127555698237606) (lf 127555698237606)) (node (lf 12544200348022960848916) (lf 14496784398) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 64329148440629) (lf 1062968269248233492) (lf 64329148440629) (lf 64329148440629)) (lf 13087703092)) (node (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135)) (node (lf 136905641107641) (lf 135252279214128) (lf 136905641107641) (lf 136905641107641)) (lf 819750800632234030))) (node (node (node (lf 111062084173963) (lf 11543363628) (lf 111062084173963) (lf 111062084173963)) (node (lf 1024061) (lf 963882476215369804) (lf 1024061) (lf 1024061)) (node (lf 9076870068535266164902) (lf 15838961772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247)) (node (node (lf 88255274414891845003001860) (lf 131955086458956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 138004279394312) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929871) (lf 118757188075532) (lf 62129856929871) (lf 62129856929871)) (lf 3178857)) (node (node (lf 59926403915789) (lf 8855446054063609479208) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191327264458147414166) (lf 891797948303196180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513076) (lf 118759605059606) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 14362894422)) (node (node (lf 6936804533563976614036) (lf 1080959575597416494) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843423) (lf 138004682096688) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 1062957276547874884) (lf 2072701) (lf 2072701)) (lf 107214463991860)))) (node (node (node (node (lf 1138823) (lf 1135019269370642508) (lf 1138823) (lf 1138823)) (node (lf 9076653868811560468630) (lf 1008905279020630068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 138003206406212) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 1062968272603676742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 696341) (lf 139649654702126) (lf 696341) (lf 696341)) (node (lf 1581121) (lf 1135030259721961550) (lf 1581121) (lf 1581121)) (node (lf 9150666052579048063176) (lf 1071938082556772360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193)) (node (node (lf 88859811120682653817520134) (lf 138552827412566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 16845832204) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341934) (lf 135252279214094) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342711)) (node (node (lf 104465350082726) (lf 8855301941074556616748) (lf 104465350082726) (lf 104465350082726)) (node (lf 1810635) (lf 16845553686) (lf 1810635) (lf 1810635)) (node (lf 140204444672215) (lf 972886382169604132) (lf 140204444672215) (lf 140204444672215)) (lf 1008913530189774888))) (node (node (node (lf 2483134469) (lf 1080987068958376032) (lf 2483134469) (lf 2483134469)) (node (lf 516147) (lf 1008906378532257846) (lf 516147) (lf 516147)) (node (lf 15638241477) (lf 1071965573368102982) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 130857453863016) (lf 3211529) (lf 3211529))) (node (node (lf 117657878806662) (lf 12214452278) (lf 117657878806662) (lf 117657878806662)) (node (lf 1663171) (lf 9298240000213807661152) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 118758396182536) (lf 68726792478765) (lf 68726792478765)) (lf 3457353)) (node (node (lf 57727112241161) (lf 774711500119310376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843401) (lf 85222083428366) (lf 1843401) (lf 1843401)) (node (lf 7986913395) (lf 828753600833699860) (lf 7986913395) (lf 7986913395)) (lf 3441023)) (node (node (lf 11216124826914795126824) (lf 1144008871808499756) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8389402717) (lf 138001058676774) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393833) (lf 107763280150566) (lf 66528440393833) (lf 66528440393833)) (lf 918841537910636588))) (node (node (node (lf 2617434119) (lf 11274977320) (lf 2617434119) (lf 2617434119)) (node (lf 2056363) (lf 9372081002112122585152) (lf 2056363) (lf 2056363)) (node (lf 7986798631) (lf 1130533264412213352) (lf 7986798631) (lf 7986798631)) (lf 3490077)) (node (node (lf 1843393) (lf 139650862661696) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 137998775795720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057627309) (lf 1098987168514752520) (lf 132507057627309) (lf 132507057627309)) (lf 3375457)) (node (node (lf 7181033515) (lf 9371729708147047514152) (lf 7181033515) (lf 7181033515)) (node (lf 65426780905495) (lf 130852286480398) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528305913909) (lf 9003056024455457079316) (lf 66528305913909) (lf 66528305913909)) (lf 12885450816)) (node (node (lf 11363716799950764785700) (lf 8855256906177794457646) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8523604055) (lf 12349300784) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521802424) (lf 1044942872669356080) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 107214061289518))) (node (node (node (lf 5167489029) (lf 131952938975276) (lf 5167489029) (lf 5167489029)) (node (lf 12685058221) (lf 1144026463994544204) (lf 12685058221) (lf 12685058221)) (node (lf 62129453998121) (lf 1130538762373087342) (lf 62129453998121) (lf 62129453998121)) (lf 3178801)) (node (node (lf 125905692598437) (lf 688206) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 138004682096648) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574767) (lf 129754720993292) (lf 69826572574767) (lf 69826572574767)) (lf 3359083)) (node (node (lf 130303739125925) (lf 9298239969427482083368) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798001593970114710) (lf 1130533258775068692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 12349259798) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 15033983072)) (node (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 2056240) (lf 1843417) (lf 1843417)) (node (lf 1139548161054703836) (lf 130856380727406) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 100066497560630)))) (node (node (node (node (lf 1204363) (lf 131954482479182) (lf 1204363) (lf 1204363)) (node (lf 106115288719529) (lf 8855401024664405458996) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 10000416900) (lf 112162266251316) (lf 10000416900) (lf 10000416900)) (node (lf 1441187619047702576) (lf 1117015860944044116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9150666052579047833768) (lf 1062931982679457800) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 127004935774343) (lf 138553498501216) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285601153036) (lf 14496784396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946225) (lf 15838576654) (lf 62129856946225) (lf 62129856946225)) (lf 3187075)) (node (node (lf 130854635823270) (lf 918828887218683948) (lf 130854635823270) (lf 130854635823270)) (node (lf 1827019) (lf 882795697320525860) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 14496858148) (lf 140204310421719) (lf 140204310421719)) (lf 1134999476013858856))) (node (node (node (lf 4630814725) (lf 1135039055815114787) (lf 4630814725) (lf 4630814725)) (node (lf 1548467) (lf 9371954895824997842998) (lf 1548467) (lf 1548467)) (node (lf 15906676901) (lf 13288824902) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 1543675913) (lf 131953610063926) (lf 1543675913) (lf 1543675913)) (node (lf 97926681115943860034904130) (lf 9372081019704308629600) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792429645) (lf 107756703318024) (lf 68726792429645) (lf 68726792429645)) (lf 3359055)) (node (node (lf 57727649128457) (lf 9150359772062875484200) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 137999849668622) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1071938082557001748) (lf 16443662547) (lf 16443662547)) (lf 131954482479139)) (node (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 761941) (lf 138003206160422) (lf 761941) (lf 761941)) (node (lf 206716307144808) (lf 1071975469710950438) (lf 206716307144808) (lf 206716307144808)) (lf 963864889196724268))) (node (node (node (lf 13355901063) (lf 138549740404776) (lf 13355901063) (lf 13355901063)) (node (lf 4362575917) (lf 9150593976835685220424) (lf 4362575917) (lf 4362575917)) (node (lf 15638257863) (lf 1130537662458789992) (lf 15638257863) (lf 15638257863)) (lf 3227941)) (node (node (lf 417827) (lf 131954818023496) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 10402267144) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127393965) (lf 134154915053576) (lf 139104127393965) (lf 139104127393965)) (lf 3490145)) (node (node (lf 15772016811) (lf 819747496795750440) (lf 15772016811) (lf 15772016811)) (node (lf 122610110881991) (lf 2056206) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104933028083) (lf 738672805482364950) (lf 139104933028083) (lf 139104933028083)) (lf 13691543628)) (node (node (lf 134702591025331) (lf 900815588220796974) (lf 134702591025331) (lf 134702591025331)) (node (lf 17114587351) (lf 108862053597232) (lf 17114587351) (lf 17114587351)) (node (lf 2056315) (lf 13288128560) (lf 2056315) (lf 2056315)) (lf 1080971124630487086))) (node (node (node (lf 43433863536647) (lf 98967723868206) (lf 43433863536647) (lf 43433863536647)) (node (lf 4362592311) (lf 9371909871923351961676) (lf 4362592311) (lf 4362592311)) (node (lf 108807456308923179341512744) (lf 16846323828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277107)) (node (node (lf 125906229502117) (lf 16643981390) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 2056200) (lf 14564270277) (lf 14564270277)) (node (lf 69826438094895) (lf 1099008059235991564) (lf 69826438094895) (lf 69826438094895)) (lf 3244399)) (node (node (lf 129753983303844) (lf 8264925065921484406828) (lf 129753983303844) (lf 129753983303844)) (node (lf 123159866687688) (lf 738675561106538518) (lf 123159866687688) (lf 123159866687688)) (node (lf 69827109511255) (lf 9003074039953478221846) (lf 69827109511255) (lf 69827109511255)) (lf 16912449571)) (node (node (lf 11437512784544503578646) (lf 9372026949020989390894) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892581) (lf 14497022107) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 15839199340) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 105564055699520)))) (node (node (node (node (lf 1597587) (lf 136350381572180) (lf 1597587) (lf 1597587)) (node (lf 136902151184565) (lf 9298167918430513791028) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 1071984269159415912) (lf 3350935) (lf 3350935))) (node (node (lf 12080816260) (lf 123157382692916) (lf 12080816260) (lf 12080816260)) (node (lf 12953559225) (lf 1135039055815114836) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 891802890870751240) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 8486322021408760414342) (lf 139654083887216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 43435743043599) (lf 129752774836236) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992432) (lf 6124994653782087483412) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3416479)) (node (node (lf 35737416622121) (lf 9371864818334892130348) (lf 35737416622121) (lf 35737416622121)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 130852890460196) (lf 140204310192311) (lf 140204310192311)) (lf 810742501865848876))) (node (node (node (lf 107763146588293) (lf 1144052856904466556) (lf 107763146588293) (lf 107763146588293)) (node (lf 1564851) (lf 9150503900445091135552) (lf 1564851) (lf 1564851)) (node (lf 1892455) (lf 138004548747372) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 18790645768) (lf 109964048269376) (lf 18790645768) (lf 18790645768)) (node (lf 1026932878649893058) (lf 10402881550) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507057873069) (lf 393224) (lf 132507057873069) (lf 132507057873069)) (lf 3424597)) (node (node (lf 128105521160357) (lf 6715398561528040243240) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 107762541953038) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 1071957876316946452) (lf 68727597867123) (lf 68727597867123)) (lf 13087637548)) (node (node (lf 12148170899) (lf 9372062976718496792620) (lf 12148170899) (lf 12148170899)) (node (lf 16980386013) (lf 1071947981182058534) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 14497022000) (lf 136905775456441) (lf 136905775456441)) (lf 1135001675037114412))) (node (node (node (lf 4899282953) (lf 100067101294636) (lf 4899282953) (lf 4899282953)) (node (lf 499765) (lf 9372081006510169096264) (lf 499765) (lf 499765)) (node (lf 16040911015) (lf 16846225512) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 1466531) (lf 13690847308) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 138001863180296) (lf 1646665) (lf 1646665)) (node (lf 9298240007368015970476) (lf 15838576648) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195235)) (node (node (lf 59926403964941) (lf 9371846801737359360040) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164807) (lf 85222083657748) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 91269531746326) (lf 139104933028021) (lf 139104933028021)) (lf 688163)) (node (node (lf 101716973625493) (lf 1080959575597367342) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556818524) (lf 138004279394352) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072827) (lf 1769520) (lf 2072827) (lf 2072827)) (lf 819754099167117364))) (node (node (node (lf 10134659219) (lf 112161863598126) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 9150666036628746534988) (lf 8523341879) (lf 8523341879)) (node (lf 136905372803301) (lf 107756703039496) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 15033172052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874296258756) (lf 81372115009548) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140203907735783) (lf 10066509838) (lf 140203907735783) (lf 140203907735783)) (lf 3457393)) (node (node (lf 26941189349415) (lf 7896017206044386557996) (lf 26941189349415) (lf 26941189349415)) (node (lf 778333) (lf 1130511268676403222) (lf 778333) (lf 778333)) (node (lf 69826975162423) (lf 747687701318516772) (lf 69826975162423) (lf 69826975162423)) (lf 17047249022)) (node (node (lf 135802505339063) (lf 8265006135112823734324) (lf 135802505339063) (lf 135802505339063)) (node (lf 1876131) (lf 138004548485228) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 108864805060676) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1080973869248479267))))))
set_option maxRecDepth 524288 in
private def p23552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117474c4ee1893e1362724c2891c91193e32782330db21a1a333c68b0ccd11ee09680d508f6060c7704ee381aa060c28c8ee29dbf3b7c23b4f5181b6080c231811a9e4b036c792456f88c215ba35ec71f0d793d3e72982909e9b118c1018eac81073b0c1d3808306813d2e04083a685770a9415d410f81aa043a73dc0db1cf50db606a836c9e933c5474c4e7b840239ea7a3c4471e2d3d1620d84410a3211da310c6210d793c962318f248c671bac366863300c13bde31a8ef708ed3cae77b863486c70d8c79542f580ae0bd216cc2ad05be0b6275cc3cb1d713d0e79a84928e1710941a185548c771c5c31d46f78e161bda782c16508420c447824f418cba06ba0d8c0d503611a0e395868304653c5e06a812b1e2d3cfe29a85a09e7b0c8c03d8f389e7710ac24f852509b93ce62248323059d3cde204850a8dbf036c73d46a98b061b7c33345958b2a0daa162c2ab058918f6167807b80f618f43544f3587f2142a799c45509213cc61ce839706c93b76248841302ae13f40ca41b1821a06c432ecedd0cb93cbe11c818e9e0b126c25d42f588ae0ab417a8f049e5b101420380209e233c443554f2b86be0e9a794c5070e1f161c20946df8d161c3a350c7190dbe0fd208fc0db023d186e30d86a085f710bc17d4f27893e1372792c203023d3c8e152802b05753c8624f850a9e3f1494229850a85f70aac17d4f1d82ae094a78dc0d5089e07cc08742fb80760bea78cc0d508a2043a17dc2fb05893c5e0c0810c9e2b001400880969e271a6c3534f118d9a19921b6c18302190dae1b5839506d93c3e02c8e929e1b14d421c84129dff07cc77f4f0b889a0d3c1684f098d9a18ca783c42d0b8a125277fc0d51dfd18f6385863c9e0b0d6c16d4f03801200140564f01800a02ba77fc447009e043a756c5350b76169a16ac2ad05a939ee02c8e7a8adf0d6416a40b587220e2c145860a816302d400880b08ad3164475644e38ade0fec2b444df89c60fe426f4efd8e4619ae380866a9df7111423c4ef9887a04020ffc4390acd07f60ff81fd04a53bde34586ec81cb034c017816701c916a603f809a8b4b169420185a88243036c23181209deb0a1474546898e6608cc34b86888d031c4c34042078b46168410383668e0b1c643824edb80923b6a779c01308253bc622882cf854e0b3a777c2a700a60b42776c04700a6333a383c6f90e0d3bae0de82529dd308ec12681729dcf036c22f84129b63011c0248db09dcb143c316465580c2195438c862e8ce71c2c3394ee388ee3b860868edf8a1e1b9a76ec7170cdd3b6e15382cf0d4b018435287170c593b660a8818e8d7f1c4c35f46fd8bb21bf229cc4130bc614e41d34ed785f6123a76ac453092103a60698e7701d13b4e13c82928c43188436883de9da309e414a4ecf84b20a52388c7210b62188e311871085730a9415c4ecd8ca63b2e38b86a49d93034c0724ec7831e142a761c5e31d853b1631c86569d8714dc1d34ec180fe025a754c5e107ae167c305469384f23aa21c1c265097217b218cc6d70db21a4a18ac31507060c6275fc5e1050e18322fac3c10be9027e2ef85f30bea14d4219841281330264004809e8c2f00ec16046158006185c30a4ebd89460c2275dc5e10b0e182c1ca853a9d730f843018eb79c821b3a321c7130c853ad6146860e9d6710bc15f4eb1886204ec249447b8a32110423d4eaf883a0392756c28b0c113aae0e18252841706f41054ea984b60a5a753c017015d183e2f0860e85af0ab416b47098556036401e80208c37186c3844ea596a22d3c1d34ea3887a00f41614ea18d9a1a8274fc7190ca90b5e1ad82f105ad3a76179865b88ae3a6230fc61f0cb5019e06180669d370ab416b4e99855a0b62749c2ad1d2517a62ec85e89d2f127c2834e958bc2048422f84630c1d3a4e23282d89d23036c0904e8f80fe02b2746c4090acd3a2e0a8819485bb0ab416e4e899cf20f82743c0db08ca0482742c1511d0713340bc4e818d3a18e638586388d6f1cac35b46f38e161bca73fc5350ac939f62ef85f48d371c6434d4e7b88ca047a361c72b0d851ae632486d08c4b189435c46698e3e19a273cc71d0da11b1636c86c49cef1a8436686589ceb0f0418e4e7384d63972738c67b0e26192a304c5e10c1139be34d87190dd139b62a582610bd539ae24f84da9cd319ec3898720893311542474497892e0fdc24c4e67880610242834e6587ee0fe42834e6387ca1c92730c4a91cb91ca622d85a28df7148c394872b0df51bfe31286fe9c97098c72545fd8bb60f4427685fc9caf097c72b4e5f81ba037c1294e5d82a205e271cc5db09da38e272dc5df04e6135c2fb4e5988da148a36ec5d90db9395e2ec83bd0a9617aa72ace430529394e34786498e3e1922728ce430525393e075826f02e519e638f86789c9b0abc15883a69c8f07547234e4b877a12cc2f64e49837a391e0a8826f04a539161de80c89c871c74347462b8c561b0c1a846dd877a17aa34ac6530a1f1c5c32e450d8a1a100428746298c521a52309c6130dba0fd2336c72b0cd91bf629085ed0dfa1c7638f871c9c831cac3944e3f846e082a71ec26f02e938ee1fa86e70e2e1b7271cc27b07a2180c71bc2971c6b1ca4395868c8c4f0f2447b43e58c4e193a14dc3c907c10a6614d822905310f8e1d8825901910dfe1f2837f07c5) (ReplayFast.packedGroup 6 0x11b42db503b84ba038c0e95039886e03f27fcc0851ff140de1dc85ec8d13176c2bc81b70d121802388c7110db940d602a8118a06710dc07d503189de17fa0e7c1b7039d40be1d583da9fbf0f2c7ef416b829a06740b5502d9c824012815c3b9070539a62a88e68a0530c0418b50278abe17ca812c6bf0691186630c86baa047138c7155021899212fc2095003879e400a80fc27b0c0140161e89004a03b1c9c7f2501b84c215442f546c58d8a0d42803c3bf04e60f541458e7d0c16183426190069fe709cc7f9501988da37b280bc459091d40562778602a02703ac0a04e519ca217aa149c2932023390c2f6500f877e17ca806c4b1060217b43458312a01711b42da4e6984c239a42f54ff3877e3fca804c45f0235401e22d809e8d83194436047158c521c52802c4ed0c05400e2bb8600a00305cc7ffc43701fd3ff613383bd095217b27fdc0eb03d13fe629e81ea9fef04140fa4ff586020c9a7e8c3fb1fa13fce2668e7c899f133c0bc4efd89661b2c77e81689fe3118416a4fef89ee180a7f6c08d019139a673481d09fd7091c0ba4fe9848205d27f3c4a906253f962a486dc9fc7160430041f7815207da7f0c27f1fbf15e430040cd84ba0ecc038809301993f76732845309253f6e22c811a8e631acc32646c58d8a1cc2345c68b0e493f6621d80fa9faf1c8431185b69fab0c241d346418c9219027e9c17302aa1362389c03b0e253f4620484d89f9f00e407c4d5d8226063a677c2170432125a4bcc97909ee26f2656c071097233ba64ac43101f526964d2807114c532466ae8c9500a601446484c959aba32b40278c949abb011402380491ab93f362148f869f97114408646a58d4a0b427e4c6551f0d3f1e01486551f6d3f1602280609f870f543054fc18a52124a786c1df013118961a18f0c871318941c44fbf80c601e279bc4031e6d3eae21e8faa9f3700e47cd4f6b9ed6039a7dec42d027a171476a4fbb827603fa7dcc0550402047a176c2ed05893ede20e8f86858f10f401e82c69f6b19cc0d74fb3888a0b94014841d06ad3ec620483f90ad53ebe20e84410a323dec7c34fad804a010c0304e7b827239ea16dc35b05da0b6a7d5c03d05890d5e77b806086a70d5c1a983a69f5301fc7d3c1df01293e9620d8fa09f470fbc1bb4fa185760ae41d98339062e1acc1c44f7582763dd21b6c44b06d93e7e2e48f9d87de0df27cdc13f08623e660ef80fe9f2f112c3714f9580ae196a7c8c44b004a3e42182c305094d3e4e0de820c9f23062c0308f8f9dca04327c6c5c905fa125a7c5c46502393e261a583ef06f53e1e01781611d913e1621d80fe9f070e2c1b44f8187ee3a627bfc26f1cb93df621880fc9ef73a7c37484769eef05847bb4f798096060422381b09eef10a47648e7705753dd622c84311ee7047c08e80ff1c9203f27b8c24102f13dbe21e80fc9edb111c097810c9ed7071c04c4f698aae104a7b3c5ad06f13d9614182a080f7013479c818700f53d8e0de81e69ec3055c2094f5f8dd211ca7aec40109b13d6e73784729d031084031803102ca01cc74082b89eb30f640684f5788a610ac29284909e8f10ac2484f3f885a11542dc84909e2f0efc2f74f13886a1362788c64907c51b8624f86e09e1b109415d4f0b88361be2782c18102193b8e22a85b91e7d3b5e78982d09d5f06a471c4e958dce11ca5cdcb9917360e9a736c6190cc9392e38f841b006a1ba434d82ba9c7f1114167472b80960604223810c8e3f106c23b47199e223c6238bce3f05411c4e21a82c28e1b07bc05842db88ca0b6a380c3b107bd020e7268082840f118c10346f9888e3b8a23dc44708f51bc606d8e948ddf010c7a346e58a2e3c12371c0471e2d1b861558f0c8db30a9c78546d781a63aba1c1c5d907051b362178ed681cf034c07342b7854a0ada15ec2a50579044606a81108217035408542d1854e0b42086c0d5021917fe2ed85fe8c0b176c30246018bb61802365c5d91c951a5e2ec8e6c8bd717642f545ed8bb217b2301c5db0c05194634b86508d6b1b6436b468b8db21ad2322c6d90c891876345861c8c6b1a2c31a46198d9a1862355c6cd0d551ace38086b28d5f1c04357467b8e2619ea363c71f0d8d19de38f86768c231c7c30846b18e3e1ac224ec72b09391a1639586848cff1cac33f41bb8df206ea364c6f90e1918de38c863686771c5c19d40038e2e000a24ec6ef09391b1e378849c87eb1b941fa46bb8dc60fd2343c6e107e90e2636583888d0b1b1c1c446778d920e2219dc6bb067508ce34382328c231a1411941bb8cee06ea001c6110005186630c80028c3b18740014f5588ba0b5279cc04d1e713c660298f189df3036477c40e588460392778c0531de13af61578ebc8beb177c2fa46178556185a16bc05705ad3ace1558eb29d631164758453b8bc614ea303c5e10c0d182e2f0860a8c1b1784306411d81b6047208dc0db02350c2615783088203036408040ff81b203fa07dc0d901f503f606c80fc8233036c08c42c185560b02163c2ab058d129e2f284a68be7177c2f945f18bbe17c22f7c5df0bdd0b6e15682da838b037c0e2434185620d0207cc0d901f117de2ef85f68dbb099c36e42c385560b0a15fc2ab057d3aa61458ea89d0f01647434ea385563a8a72dc3c11cb505ee0108405023905de0bb823902f53b8e0968ee29ea7)) (q (ReplayFast.packedGroup 6 0x2b443d487cd0cba2e423e6c42105b61ea4568823b049a05e417784f90a2e2e8401187cd0fae3a444b98979827a2e524b9c02315a205245cf820116ee01144b9806105ce02dc5cb803b16b125ce28b86310ce61e7459947d7887e119422c8b99173e012420b82e506ad1f36493818716651ea656881230f6e04dc08e8459173d0b6e21082db02461edc0988133023a116457242db85b608ec126817905de108427c849b1742145c21180e50cae1bcc25d867303660c2c5d0823b049a05e43d4828f0f5b0ccc06847a98736090c4d2860d12f10b6e11d824d02f20bbc21084f91742008c5828ac3084604c476486530a1e1ea416d8b07008e0db216dc517160a108c01181311d923a7c37482db163604f458642db888211dc17382e516222c4c58b803b05b62bf405b8b028f5308ec126817917c2249a3cec187035d13e65d08ba315da13e409888408f370c4449644f989f200ec5768b71018202dc6008c4117120fbc056821701a113e659083a507260c7460c831110c91086177823b049a05e41d280c10726030c3848039063a108460c8b2115da2dc4188816509f203c4046897a89f324b40958137177e3144245c459023910861c983a501860304384831d05de00e411d824d02f2126c28b842109f22b0c57e848b160e047421f8459163604dc592448b8256122a27cc16509f20c444b98b4b12e60e6c121811d08c6183c4cf84f7132d13e60b2851715ba13e45d8811d08ca11646048c1105ca04dc4958331126913e60c1812b124d108628b8039018603043848023024603c427c816508422b743cd8bb10cbb060c2258047035e1974086479b8186030438486f782722fc2210c16506221084372897312f61bd40c18ea105720af40498b5b159604ec1738b6a89f3048c28b849b00722b0c57e848b160e04ec58d84411649122e0c1844b008e043433086f709f22c5c57c8323162602dc16b8b0285df08ec1268179074a0304121839301860bbc3cd80d901c21c243ec8ad300420c7415687a90f5a05948348b2116222c4c583879d0322145c0c18b1b0fae122c56182e30f951eb61568393074a0c741268243163e318460a8c2b0f5a06445de818300e21f323d6c4490062048c09d8ae9189a0b8c02480610a323cac38f479b85de08ec126817904861eb40ca8ba10f3603040618b4b01b61cfc0104be1830e2be25d0cba11c962c7a5d0c16102ca2e825a5cb4b030e06045df4b4b874a0e6c1c983a1166a060c75247ad85de08ec1268179074a0304121839301862f845848be517261eb40b3831d0556008406d819117521e6c3d8c18b16710bbe11d824d02f20e94060839301860bbc5f08b0915a62e4c0b387ad0f620c723d6cb9302ce030406187ad06222f4c155802101b60ffc5d482c305f22b5c0a281270f012b4e5848be1047609340bc80c10186036438487d900422f4c09182ad062210840188bd715a60ae43518ad70c6a3ef2569c2e315ad1f6606080c315a50bbe177823b049a05e45fe80c101861ea40b18165160a03640108165018603040b18b050e120e4c1d2831d160e0934121818f15f21f640c084b90f991f66583824d0476090c1c9818f15f2060473e87d895a703f406c83fd00411ea611d824d02f21ea23d6c0c101861eb43d780208f530304061873f0f511ede3db812502622b4a3dbcb9102562b423d8c2ab0f531cf401042ef847609340bc8bfd01820e6c12180c3163e2ef47bd802101b20ffc203840d17420584092878120da30541778c2b0f6241bc3d482cb16961edc32f8e9f1f6e3134294848f0a0e163c305506f81b20be40a242ef9d320bbc0a2506d847609340bc8bbd01b22e840928b1f02c21e047e686530a1e2d2c6158e9d02892d2e228805316953dee11d824d02f22ff45de8b1f05560ab460a8c2b00621144029906d1742058421481251d923dec329506d977a0ab4615805308a20aac60a803107fa03f40918ae905c601843168f7b8a1e2d2e7828b4a97fb030406180db00420ff47bd8b1f20da2e8407e813917f941b6836813115d141b61558c15085200c41568c2b15d20b8c8364fbd809201827bdc393074a0aac18e82ad20d2058c21187af20de2c4458980371f7a2c6c28d844505c204cc7bd86d69f7b0e4c1d282ab063a058c3d7906f047614a43dc84b10f8217dc7de8b0ca0df0aac1888c20a0db01247e4506987fa0ab4155906902ca1ebc1888b97181203f409d8add18220b9428d906b8f560cc43dc5069960a03f409c8b0c8f3b2c8458f8417047609340bc8b090182090c0618b070322060c3cd8163160a0364384802116220ab4589805305c21be23cdc0c101861e743cd80209c97058c5824b25818603043848b1100722b0c57e82e71c960d0c592843b161a04e4833c1e101f5419603880caa0bf0eb403880cb0e62417a251c5e509460e9a831c3b11fd941861be836aa0bf0eb4814505d898e12f4209505b8ab6158c209505987963f7c75b83de948f0f1c1e58a46a0af100c1fb856a9fbf09fc7ef50558d720f82829c39d072e0da2793c5271e4d414619c8348a09f0a34826c58f032f0f5c3054193832e09040c94383875a3a241c1504b8a024122080c43102014126146860ca08f1394081828503214116231811aa0870ebc34b504180e233e2812c26d1cf91c868128720a07f11b40d38de0a07b) (q (ReplayFast.packedGroup 6 0x3479443b38b0e141a1c4c0c301821c2416f8f5315ea30841718c3686b7000c12680c10476030c1ad838907661c240b98b1e87670b7c7a984f905ce0b941d944f995c20b8456e438986b60b7c5f6800307121a9417382e509f22c5c5888b1306361c4c59544f989f2108460c44f9826e108428c8b97167e05847db84f90f391e3e2108c088d4b0e245f68ac315da2b4428c816102663edc32b86730f3a2b1a210c43513250e261ad8af50186030438482e718410d6e5f680c101862bd409b8b030e121a94012838906b61084222804900c218b47848ecb0dd62b4c3c7834b0dda306420d847907de3d9a376cf451e722cfa1adc38915ea2fb458186a50186030438481370f361e3c376863506b51e6e5f6824d04860bc474c846503222d2c43e478f98823d14606435b804a3eb40308b47008a0d6c5984421804a030c0608709026e30bc6048f450dd63c240308047008a2ed45c0842101590e26581838900061e6c24f843701b20e6c121878f184a0ab422e841305ba141c2cb860a8f1f13f461b43b3981a13f460443899606030c060870918422bd45f68b030d4a04dc01284451db60124030862d1d962b4c1e68f090dd6143c317869b0006139421b879b08360aec15c847907660ce4185830f07121bbc624849f09b22f2c22f850709ba16b4272824d04760e6c12183930be62b0430585350d0a0fbc565856b0d9e393c1ed878e87130c9c55f83888d4b030c060870917da04dc00184a9162e2c440158971164213f459e8b13088a0124352497197da14644b84b3d805613f45ac8b1296072fb457a8137000612a4126823b02e62c0c28c8b3d162e2c14590802909fa2c4c222804900c218b47658ad316b22d6e5888b1f886a2c7a5acc049088a2af409b8edb00c20f34317869b15f20c7c7d24b3d97da2c0c28c8af5026e2cf45ac80491f8e2e9259ecbed026e0e941cd839307422cf427e8ba31f8e010c7524b038f362fb457a813708d2000c581802516b62d645b38b3d967a2e725b3c2f112ba2d8e749814496b7111402489d500c22e7478486eb08ee1c7c20a8b9705ee264a581cbed026e2c5c582841d005227645f6813709fa2c8422084771e562c0a5acc137074a0e6c1c983a117363f1c0218b42967b04dc7e38043168d2c0e0308045160525c609b8971055a030406180d9004200e4595cafd016e2c0e1ad8b0292e303040618b1313b211140248709162200ac319871e8f372bd44b880030a4e144c5f68137074a0e6c1c983a10f3627645958b9b1f5e30ba595c513026e27545d249d9960a2c4c4eac0491f651e6e001852717da04dc06080c30e121e6c5888b21162600ac7a280490c651e6e06180c10e12144c09b89d5183230bc222879a93ab030c06087090a2604dc220879b181218f459f479b804a1c7c3758f091f5a1e6c03049718006149c2898bed15ea04dc23480c1018625c458b8c4108823ebc5ce8709181a1c7c3758f091f5a2d1a4b8c0030a4e2fb425482f1049a090c199832d1d321bdc23281911696250c4ec89d513ae051407880ed138625c412f905e8c7b018c03dc32300f50136026863c964b182c2834b1f86363c9a574cae908be116c5e34ae998da118c5df4ad380920b42565c4330a6a31c45e589a5893e3b9a4cec2ab055a0bfa3e6c4350f99264e18d82be86b703041ad80ae92f703d40b94979824604d45e78f99172525ce21a82f70f9b0c6c16146f78182030c79646cd8652124a338c42b0a560bf4247400397da000c63344fd85e23d4a177c06300e5000e0018af485b710b42e1848e80072cac16d82ef004608ec126817909fa19c40018b4906af012428d8417026e0b94222835680070124153802300c619d43668c11007a00ec5cf8b6b01a604c407280030ca51b3617187d68ceb146c20b813705ca111477b8fac8ce3008c33a81651852146c09b86cd0cbe19c40d7817d0dee00ec5b38b430e562ed405b845f1d2210845c046f7874a0e4c18e8c0906220b9c4ce833113251b3620b83a501820e6c1c983a101861a6c74f80e517361c24604831105ce0ae233ac3a50726117474c82df05d60c7437b81650fae1b34608817d0a3604dc0d78fad1e1219d237bc165167e2d24188851b06622672366c0430fae3044366813703023db47728fac8d9b010c6088bb1082e04dc08e8fc90dee2e5a001c087000513f627e813108463e1c32c8f0905b60bbc0118e9d0d9a3f247d6879b80922d0a366cc3705c631242948453180a17243668c2089fb0594177823b049a05e41d280c10726030c27e8ba50e1200e4078813f063a1e6c4bd808d16c51ea62a8809316e51e6e1888bf089fb13f45d2816505b60bbc11d824d02f20e94060839301861c2401c8431063a1e6c83385f70f5204ac5d88b5b17860c441a189988f5324b449c84b10a5224d23cdc165175a2fc4095879a89fb13f409d897889fb0b6c22982ef0016003411d824d02f2030412180c3023a047c3e68709086232543d4840909fa3b74758821505be2cf45f887d786223a023e6cb950a523e345ce47a988a60034060823b0492030c384803908623254773865d167a2fc40f583110ab23a0416f84948cbb09241d08f250cb91bd637a8ea105711976833853a89f33a7c33842db849a090c0ca82da884308045fa42db85de08ec126817908422e8427c851705b6) (ReplayFast.packedGroup 6 0x1541008118965f105c097847696570e6c121860c964b0ef413385ec96072fb40958bca95db2f940958bbe95cb2f741728bd695c30ef42f64add8cd61a42568cad1175204dc5dc4ad1825604bc5ee4acb8ca21c9c2f649d993b22c6a563c3ef01a12b0e012835685b3004c00a845305b12b060c18f4106d92afe18d8178861f0c3c34249938856124a4b8c58f06c9252606080270d4a3e9c57e493188160ff4198832909b924ae49582b5126124f67da86568f972c6c0b08b9e8e131c2458847a9874a0e6c1c983a1162605845cd479d893e3c7a384c161172d1bde5d18c011f362dc21c4c0b717090d6e09d849085b310ac12483a1093e3d5c20985c50b7e14ea102c5570be5000e1ad8bed0712081458d8c5115ca000c384879d177204ac023836d0cbe199474f8f0916920b6437b803b0072304427e8b9e8f3b0ab406080c301b61194010803b007230445cf81311f9a19647848b4905b30b647d6470980060d6c1028ae517da2c6c1c48c51049a030411d824301861e740ca8b49030e1ea43e5870902e62e7c0b08b63124d1f2e5f6835b040a2b94001824d0712090c3ce81950f522c6c5a48c5116d630443e58e9317711f2e15280630086009406a836d0cbe30ec30a82d700fa2e123d4c12302563e2c5dc479d85e230ea3cdc02502623dda001c35b040a000c6144783818200e47d3400386b60814572838918a22c6c5f6800318220b8c31e8b488007000c21a831b187618c617b82be840b2bd411d824d040a05cc001852b08560e245f68243032a1e743c182fd0c623ac42498b4b08ae250c09587d88f071e745f6824d0712090c0ca80c3018208ec10281730e1213e4001852b074a0e6c1c983a10f0610fc22c845708aa2d2c3ec87cb0c1e04ac3cd894f129a251c2768ea48f071e745f6824d0712090c0ca80c3018208ec10281730e1213e406c80030a5610ac3d487cb023a2d2c3c1802101ea00e43ec812b008e24f403089490c5a024c2878b711f2e2cba3eccb07177e2ed431e8b348f072d2c3c187cf02562efc5da832316691f2e1c48bed049a090c0ca80c3018208ec102817301b203b409d802116961d0a3d4c0d90182030c15682f30f511e7606180c10476093410281730e120364001852b08560b7c3ce86cd055a115c3d4c02101da124a3cec23b049a08140b980030a560b7c06180c10e1210ac3ce86310926115c389cbf505c62fc2318c0030a5608ec126820502e60e245f68eb11696090c0ca80d90182030c0768743004113e6012802b162108161c4824d0486065431882050712000c57a83290a562fb438987a9169613e23d4c12302561edc24b8c95043e2eb2389c23b0486116408e813d054113e6001871315ea08141c4832906563a743d4852b09f21f642e487cb0ce200fc37b47d98476090c15047cb8a561724677867106f63a3c22a906089f3000c2158bed0182030c36687cb0f92250c01081410446126427c47a98182030c06c87a90d9a1f2c4a1802101e200e44e1808d16d11ea6295823b04860a843cec13f1f1918c6102832b01a1123674684da840b000c295823b0726137c10285f285b72e8c5cc84491db5081e1038b0d17ea2fc45ca804908523f22103c13117290816001852b085613742008af507122fb41268243032a0814091812b023a12442e28bac840b09341c48243032a000c295842b09ba10045f6823b040a04742488b4b0b8a249c4a682a103522502102c2db05e60bf41c482430736000c295860d0186030421584dd08161034010840108120e8424686310b463b8c1038367040a0504078856a8c630e2412182db05e60bf416f80030a56030c060842b09ba102c206802115ea2fb411d832f09f20a8406844f987420e6c1b28023018204f409f8b4b01a202bc1478c9100c218c433981ad162e05845d18b331f222e4216dc0030a56137c06180c108561374205840d0042008c20087130926123c16d81230b72157c3ce84f9013200fa3cec0030e262bd41c48bed0f3a31b45df8b4f089e1e6a3cecbcb08962d543cdc0430dc619947848e9d0d9a0182389c42b06360be415f465d9d8a01ca27cc23b0492116409d8491192a1f6408f855f007208540f543898006127c29384f90cba0e22366cc2505c63032352c029004a2c1232ec42b1e4e136c229823b0736090c1c985070652123c2f985b90c1513f60988fcc8713000c27c8b1f06b62fb458d8ae51822009432e8389173e3f3432c8f0909fa3eb45a444fd85be0b8c7a98c2887132b9432e838909fa10fc22e845f1b622ee403087130c5913f624f8527086e136c793865d0d9a1e6c27e8043169113f621b8f270616127c293865d163e30441cd824300c218bc316869b1d960ae41f8842518aa30ec27e8c2915a60d2c283850b0c16044c29a86a50b4d1e6e5dc8329008e3d4c0308c290c5a1144389c50f0dc62d22366c0d904760e4c3ec80fb001a416c2f9465d893e048c095813117722e7c5fc80db08be10dc3ec865d001a104a27cc35b09f23172352c5c117f113e600184f90736114c293849f04862c9227cc4530006149c11d824d02e610dc27c84910276149c24f8453049a090c76344f988a6000c24f8527047609340b984370712030c06080d9072616e42f984d909f200843528e4f0d991a9606080ff013a12343fe88010f521f8227cc45301b2)))) (q (q (ReplayFast.packedGroup 6 0x184316863b168604540318c2f030e01e2013c05b00fa009401386a515fa3e6c5864249859e13e2103c0151de501f6633805b022e01f408ac453093e149412682431d8e000c009842b08a6005424f84130a4a09241d081151eae081c29d85590aae3eec77484da840f004c2158453002a127c2098525076504562298525093e0454001407d840e012416c80610c5a143c3178003054e2fb402d83a507360e4c1d0831f00aa0c841f883f308922c847528b891f92018c30a807d0ded0c8676d832105fa3102190c32305fa2d1a103cc6700b6000c17c804905b20184316850f17da045c215852b059e0c7c22c8eb10592124c09e8206863f0b245818b4b1f950be600980150856127c29284530826123c283839b0486161c30542db8a560fbc19a42cf85f21f3208bc0050005016e3778c3718ce045c37780030082001416c8c5d05ca111402d82cf004a018476d862f0c5a3c2434d8ecb0dd60c7c59c8b4705b62d3c4b986ec85b7015459884e505b50c7e001805506462e3416dc0410206319c21b8013002a08ec1c986d915d20c7c1908c41181a311c24f852706360b6a190c00518ce25cc610431f82062ba42228c67086e001400a82d904920e8420d871f0572144c1858c05027203fc0f0831f0a762694636431f8026005411d839315ae127c16d42cf888a0b9416c8c67157a2be4384862f0c5a1a6c76582cf05a20c7c1908b1712e613e47d28b108e132524586405b80060014633805b09f200944b98b1680b7000c02d844505ca010416c80610c5a143c76582d106961c243868b348e130b94222800300820b64030862d1d960b441a5850f048609340c7805b0e122ea4386c70d1e311c2616c82e518ce0e6c121872b0fb2127c293850d16c6182a371c30b0dc3106c15c438988a21b8a08ac1150a150b6e04f84d8822f1bbc001804105b2319c12682431dd21a9438480610c5e3a7c16d811702fa063c0ca811507122f745cf892f16350e26001804105b21a94030862d0c763ba41c48b331f7e2c121c4c00300820b64030862d0c760e2459c8fbf16110e2620e82d9088a319c7e38abd15f22d645ad42db98522f5c3d486d71731045e00182db028a045c02082d90d4a319c377870900c218b476586e107121f2c4ea87b11f8e1464590438998ce127c1c446e18006051408b805500820b643528c670dde1c24030862d1d9618bc74f801317ba2e7c58d8b49170a3f347e4863d0db230442138c5118b21b8462a47098006001449382df18520b9c3c742db8d4a3ba43778003000a0b6463387090f620b6c49387a91081249e17282e3187625cc60842db85b21bbc35287090f620e941cd8ee9000601041c983a100c218b476582db124e25043e58b9a924f249c4a1832f0652098c4a5905f1289250600180410d4a01843178e9f0f622504278819d0dae31424a0cee913b224be0b088408f972ccc79c8ba285b71a94497894705b605840ce89d88f632b945eb8b3917ba2f9422083231db51c2637786a51dd2000c02082d918ce127c2938b1f0e122b945ee8bd300c2106c317869b0572142c18583f71e4d1c263778c671dd22c7c29382d90f62249c4a682630f521c240d482e31282250c06783291296251482f89468f633ba442a819d10811bbe00180590dde0514121824d031e010400282d918ce12fc4bc87b117722e445d48b070f962ec24bcc2eb0f991ec600180410f622f946288ba3164230643e5c2e71f8d1ec63528ee9000601043c186651e1201845b3818b124e1ec438482e70f951ec65ee82e717a51e0e225836d0f620432377c2430006093402c818f00ae010400282d918ce25e40a384bf15a21bbc5f28bd317522ce45ee8b0905ce3e42377c2d90f061bbc5a78b49166a3c2c59f46ef929218b4784850f0dd62d7c3778f9718a12d7e5dc8bbf1e8a2ec2568c2eb15a11e0e63382df15a22d7c1738b7d0f0602dc5b24b6796920b9c59f4b5f970a1e0c05b8b6a929301847d6894892f32d7c5ee8b0900062ce402c8ba900820b646338b671f2225e45f24b6785be0b9c5688bd296bf000c121824d00b2063c16c89791696210a576ce890bd92b4618d8ea292f3090c001824d00b2063c63384bf893e11741c4c5270a150b66633812305b22bd457684370006001425f80ff03be2b4402a8979026e0e245b5497985b22bd4568800300aa25e2576caed17ba04d45c94aed826e04c45cf497985b22dec5ee8135172610dc001800512f202dc5af44bf97f204dc5e742d9824612fc16c8455085614ac24885bd17ed12fe16c8123085614ac5b342d9897e048c57a800300aa015c5b982d900be2bb40018041160604ac5848b390316018c79e8bd696071f645d444bf95ea12fc22c8b02897f2da40918003000a3df421580ff002a2bd406c824907422dc416c81e10a76104c25f8491042a2c0c1268243032a046a5b8c12308562da4001800501fe005457a80d9049a090c12483a1041a2dc45b9811b032a127c20985590a752dce5d6812b179d2dc6091842b0a5612425b4caf5174a04c45f64ad7849a090c0ca8f508f6f1edc5d48b93024e2b5a30dc61b0e150136191804c96cf16fc7994b6388b6142a5acc0490056018476d862f0c5a0c8418f869b1d963e845694631887218c234ac6951d912d5606080c301b601640104655885200dc32a8ec8967b) (q (ReplayFast.packedGroup 6 0x2a1a29cc4610a7107260a6825d0c2105a63348611039205a22cec59d14fa26e425a8aae8b3b26d4258859c936b29e44da42f384e60bca102c273040933be1398252992310dc26c49eb84be27ac6004c718a9e2a62636c4a902ed318612f808d17e32fc43804c5d850e30da62cc27b15212f0e13d8bc2831306dc0c44bdd9802398c3764a9197321c020a1c0d901b6050a546c219054127764ee8a9113e127ae0498bdc93bb2a344f584ed13b92a362778a8c98ab1cb4628c6490e0106262ed85790311313613d8294985f0f046174c478a6a168a620c4a9204930ee1428c3784460a82617c4d10aba17ba2cfc28b0b3d30ae1e085f50be613042688f6898530a0c10b82a08a87150c2a683f49563115c2094a9195222ac2612c237041930660298e6d0ded1c5e14185910e2d2ea65d4864a9813302460246458c8a19f2246c4330919305621880fe982314346fc4c0d886205da604c6510e4e395a602c3bd0e01300612f83b7012603225fec3bd012639a25fbc267077a1c745fb4bf9895205d25fbce610bd92fd613f900497e3192c33d81cc97cb052c3414be1850a0a825eece7103a12f5e39283e50e012f4e13d90048f9b140c3e64bcf84e207c42fb46199d821862345c1eb007207a218ac3150d1640aa53cc4b914f12f2e0548908978f102420085a697872c34301460f87ae183a30cc1e70c3203f25dfc43709b52ef62f28f1c97732ed402a818e976b06540c7845f023d2ec61389026975b14fc30941f78af607da14bc257052d2ea632180ba901314f40429050900f201c4048020905f1c6c2f6461983ce10ec0f541f183d210dc4174109850219b40f841078212041c30c418984fa390433f81890d052e8e72186dc8173190c05c4ba1811e2d225cfc27d050228da5cec28705412e6e14089189733394c14a46418c8202fa5c9c3b717252e5e297861a972b0edc12c8b93811e03225c8cfe905412e262ef826f124e05d41c981e10bed2c6e13e8b1a96bf32fc6d381271b11075613781d516bd2e16047905097031014205850696fb09bc2b184d30be12dee22c849096ef13342964b7384ce39122acc33d0b12156429d4b7199b604cc6544b6b893e249a5b4c27f20592d9e6598cbf025a336a583c267160d2d9665f8d3b016e3592584c267077a2c225afc16f04a52d6e095894a96b339041e74b558aca07a25a7c24702e52d2e2488ed508aa18225a4c2671c8a194480e4b1389ca2c4a5a3c28120052a3627b8a8c952313c45484b438e4a0f9425f431f81ee0c7a59fd009208a182259cc46d1be92cd66ee8dd90a2a376a599c6131d292cc613b8294837f06fc03f81e68b3f167c3074b2fa00a23ca590c4cd06412c6e2bc9030831306242ff4b1781d605da589c5710c1d132e26585f496230f447f74b0d8f961cca584c5ed1cc60be2583c71d077a17b4582c4a91efd2c0e11f81e695fb09bc07b856103d107c60f8818c831308c40c481f495f30ef413380c91cc61b7257ac05502392ba629e85b095cb127c0ba4ad787ee3cd2563c0a901752af60828da093b302a46b749d5848e08e412689d49337091c11c81e88a77070429d461b8c361892417c1e903d600e407e482d905a20bc209459d8966266a2ccc59d0b31275672f8f6104a525e6729829892930fec1fb85a6928f094c72f81550825249e1378926928b03dc0bb4941820a369a497c15104de009c7238172924f05d43ecc1d504a51f3628284128b33166420947cb8c520a523e4c50306091ec625890368f5303ac0a4478f82a205d23c1c2671df91cae2ed8eb88e27111c597470f84c6417a386c12d1ef11c26140901481871064061407d884e01f2380c25f1fd91b1e1378ffa8bbb012c782449d8bba127219dc2a9067506ee2ee86c681af035c0dd463784c618da1e7c27f079d0c86138832085f3099c17c46f780a63f2a377c43b20cd1bb61da901a8c4b00d431242ed80760bb236cc12d0e5515be156856e8d9b014436c46a5807a3dba33bc03d1df118ee1d683e08c6f0eec832462d8762161e12f83df0d72418a27cc267077a192438e80c91ff21b7225fc3b5011e099c06443cf879e3f8a224c3d50516182a1f9c3cb07bd0fc61e3870087672c6458b83a683e339042ff81f10d050e961ef8eb70c010d361448d5c8643157c2f8431f84de3fac0f442f9877a032a179c4d70be90b6e14685010c110b3e1a686768493163438741fb886626920fcc1fb045e07e208bc0471ed9045624f810d88ba141a061c4430b5e11e203ec1cb01cd01e676f810c804f009c57a405b806e10a4764402798ce016c2958c67022e009c061805b022a01f422c82df085608ec1218493027a01e203ecc6700b6009c16f807d05f2000a03ecc67022e009c061805b00fa045616786cc80fb009c0618c6700b6045c1678bed022a0b64124852b18420b8c5da804706da197c31b82df05b60c2c5a1807d16260bbc24b87a9027e1c4a08acc2f05c630644b98c408187016c013800300ae319c215845705be14ac247839b074201f45fb85bf06d20b5203ec23b0486172403cc2a1158d009e5f6811718ce016c16c824d0182090c0618249004e0ab45aa82f3031e12fc5a587c9004201045a580610c5a143c31d80790f062f2a03cc3a507360e4c1d08b211f7e3a92013c02718ce016c08b8b1317da092416c80030082) (ReplayFast.packedGroup 6 0x197c7b78447180e04fc09180d905ee03cc155803d087a3d442a086770d7625cc1098221043a20cc0bf851b08ea06ec7bc845b186616bc61a41bb8a36111c06a824f048a177c2f081910a5a26ec0c1849b0faa27dc4fa89cf0d4215e429f871082ff179412783a304a20e64122839118ca30b47bc85390322318c2968e330a32060c2d789f281e7301c17b80f10a1e1b9c3328f09008e3dbc22380f305be0bc45ec8ef7162903ce79e812318460b9c23c85ad1f3903c60238f6f180e04fc091817f05be0b9c17281bb05ee1ca407880f3044203ac10e8a2117aa302c1b686d89443150475182ab008e045c0be85e101b225cc419836d13760cb428649bb8bca0e8c1288399072231ac618852d0a7226ec2d78c6e9067111c06a85e5074609441cc839117b22fa45f185391ef22fac5f3852d0a5e16bc28a8f57093620cc71d47298e5219dc5ea472986da19dc60586d99ef2306a33bc6770d7700f4127823d1eed150620b841918ca2b4461942f78bc6177c0f085c7155d06ee5ed836d1ec105fe6038b51180e3dbc17b8bef02fe1bac7848f7b1ede0bdc5f786d9168105fe79e8123008e0db4223810f03de045c0be8f9108ee11e428985ad0a82030c35d802b054a045c0d1817f0246011c1b68447021e035477c862f1e121a6c37081bb1e451aee2f185e1183e1ca460d45418bc2143463541bb8bbe17842a785490a821aec18181bb0e5a2c6c527821d14412d462f185df03c237d217bc2f717dd2d1621e85e30bbe07842b64ac383c22c9a52ec1e1155d0bde091804706da3dbc36c8f5116a211745a28f5102463dbc22386d9008e0db47c586e70dd63c2477b8b5108b61174765810f022e05f4603813f049e08f42f08eef0a1a149c56182f7165205e42bd85810cee088452e4f8b8246011c1b68f51007a3dbc603813f1f223e2c22d8c6312e6310a7c5cf91008e0db47a88f9708ba3e2a7cbcf5108ce2b446314f918a361c4a7c5cf51022e05f42f084670a1a144c293871318d13dee0158ef89ef3179412782450bc211740c785109eef25cc0bc4f6f980e04fc62f4f6d8a2e2b027b4c5e30bc216842d1834b03de1c6638c8eee956317942f182ad15613d9e2f283a304a20e641c88c1f18160ab429c4f61984e303c621845d1ea116ae1ac85aa9eaf105c28a8474949730e461182e315ed26ee7ab89bb13e6066c5254f578a3231ca7a8c5e50bc60364155843d08252ebe2f285e1175e2fcc2238f450e3e300c289810c9e83318c7a28c169e7b106c20c8c1c9e6b09b42f94f33825a014c03c4f2d82c63b221f4c00f06110d4e1f483529e57087c5f04aed89622bb203cc44700f13ca60478ba917253c96277872a9e3f09942598aec9e3b09c41df90269e17023c5b98f058d720fc2074c42901d13bf677e8e148cc3177417786390cc13bf666c82e31c0d3bde0128ef69df3011c77bc12b00c13bbe2288eee8deb0c4401886f50dc939de01b8e76961b3c3c0c74a6b961a407a4d5c9ab097229aa074c0e905792e461358b909de716f42df8df09cef39dc15e4939896a24e2774d055018d3a461348e9105413b9613685f08c430eac1e3862120a11f2e238805f05d117a60d48296868b1f2c36d430d8a920ee42ec8339078e40bc36786d10d7a1c741a285e9061a1a12771c25b035212cc80882969dbf148476ec6ff0da93b6e13684ca9d8f0a343044ec588ae0b52182c4c106093ae612a82949d6f0f1c1ef47218dda15443904dcb85020e9265cccb905ce0b946e540fb81f203ec00283f7023d37766c987889b6309cc6d847c982ae1f22588c281162101f6019807c9b6f097c8314da3849a009c254823b02f11a2613f868895db0ebc5764d139246341e5d08906863f10b418f4d039b46340c68981831a0d368e6db8ddd1b4517ae13285ea9d2b098c065417b81b605ea740c3cb078e24426eac649097d373e731902a99a709bc663c4f9048e05e265ec465082532e66e782e31ba92c6658c8cc71d02334a65bccbd196e0b8465c4e9384e217da748c23f046a07a2040c081012d3a3606c8e8c9d1f09ec3954adb97a22b6c09b8bfa9c1b13e436841b1830606c258ccb191c020b8c7064e8d81ba05d2744cb19198e3a061708cca96330b941738dfc931310dc2704985930a0ad44c44ac3984e2c645718c3f158630f2225c42d086207a20d8c44b036139b6138905b0bed0e961e583a49b07360c65781251941360e098812b1b0536ce06c8db29cd318dc430494784de251a6d9c0db0281212632486368fb310d415f41a5834a21220eec1dd0fb1364e6c98db3025204d46574db3994204bc6c14d939b26334c0938db29cc30ebc1d688ea9caf390c14c4db7830e06046db4ddd83163772729c40307ee15925aac0d901be2d52728c25b1ca12d5620883ff16a92126424887b033221826b1c27d1fed06960d28843033621020d2c19f034a216a69acd63197602dc69a4e4b8d6a0dfa2d3c40f080a169a694c05f11a9349e02a83669883038c0d38d2685b30e4c62082d898db02646944ae184ce1c746368ae093d7153c4f54e4787761c02722c3bd17ae1b2a638cbcb11692abe21d8566943f2abc6388a1e955f152c5574df5887615b26ecc3d70c1936c6269855d0be135760978da6955f15245074a8d9fb240cc2f84a7984da26d61418a8c8cd3062c6d346118dda))) (q (ReplayFast.packedGroup 6 0x1ba4375869b1e1201840c88137031618945f4418b826e2d820bfcc070002144c226804d0322062c17b817f182603cc79e84730dce3b2c15b8ade82ff0bdc226819108c2119c20d817f03760bac57882010dce3b2c24542018a2606442398477026e0802245c44d056d0bae20d8513089a16bc1a184730dce3b2c56682b795a60d2c7d1417f88ce106c2898461007a0bdc22682a7032205fc12282b715e22b342d78f5b0c490ade2458f2282ff106c0c8803d07ee10dc7dc817f15e231945e28f231cde1c4a0bfc41b0a5e16bc23986e90d361c140bf82bb056e154c1758aea88cf013423082f7089a064462b8ae708ce122e34c8ecb15a60d2c199837688cf064431281bb16d911861cc8571073e0b241b78fa2840316bc5f4418b8ae201341648191007a0e641cf8c3d06ca2b8c1008b83069e062c4ac4201981e0004289804d187a301c5718191007a062c1cc82c90ae20e7c1b2844d0bc21c7c4af89590dce16042878f1912aa08045db418b826e2f6a000c001009a06442f285e118be31cc611841b031631a45f7851b0a1a141c0be845f1e662f321d9caf7040f04bc5e6418b883606442f285df086e13645df8b2d0616056401882b90d3a02e631c82ef16ad000605c820700020fdc05c8c4b031611340268191007a083c79e84730dd2301c34d824506eb31dc611811516e9091601c8f9883170bdc60340b9809a317a000c04d0bca178c06c818b0002104c05c8c5f05ee0912103c51917dd02e601e80d90bc61794209800d01fe081c02680b915ee0644026820f038e00f412281df06ea14645b08bd5172e2fa21bac793106a04bc10a811f1799091601e804d15b61e4c28c8bd08173083c01e800d01fe071c0c885e50bbe304c62b852f0c362db40ef80b9189e136456d83290f1102e601e824515b61e4a000c04d086e000405c8515048b145c5ef40b9809a313c28c8be28003013421d820f086e105422681910002313c23986e71d963ce45a64001809a10ec1078415089a0a9c0c8803d093600046098c1d08e614bc37486e70d423b2c06a87910d9a2ecc5bf8fb915b5000624d804d031610ec1078415089a15c416482a7032200f41cc839f00020dbc05085710bbe1784122837306e2173452d8a5912ba294452a8fb90bf60ed41ed8bcd18be31dc369812f068602e2122c5df10622ae454e8c5f18ee1514599420f98be16bc63b4001887610540c5804d0322317c24d844d054e177c23986e71d963ce400086130a5e2d4a000c44d08e61ba434d8001104e20c43ff883705760dd4785882a831711342b8804d05920a9c0c8803d07320e7c61e8c0f06ca106c0c58437087630fc6228515093614bc2d784730dd21b9c3508ecb01aa20c43668bb70ba23ee45c1418b883606442f283a30bc60e641c885df0bc20e7c06c8413031630fc26c83b317b60c2c0188519057220ec414869b0aee3d7a0c5c51509361cdc41d88290aee15f4599404d809a0bf4625404d807a10c42308245049e06540c8804d16162c8c57d81870646275a026c03d08621184122824f032a2bdc0c885e50746178c11e839907220e7c06c818b02f23df400680050826122c21f804d17ce3a9460d87d718c5062e012803d08621184122824f032a06442f283a307320e442ef839f0a56119c1078bbf1d620c2c21f8159009a2f9c5e08ea502561982026c4bb17562cec031818b009912ee31e8b370256060c4a144678bca177c29584d888c3114c7e0419183220b7c7d58a4a849717241be420f8a56124a079c5ad0b5e2fcc0798c1c8413126c28a84ba8323064416f8fab1845064623382e701b2082421e8ad50bc61794156841308ba0e641c883a304a214e45798ae3007a091412582d7159e083c0f98aef15aa093c122819115b204b42a044478a3204b40258ac08413119c17382df087610dc20d82a5048a092c7c0804100ae01645678ad515c62bac5788ac9088e3de4577849b031619dc57980f10412118233bc0d50a5e07cc1fa86658cce0442233c5ab08ce2b9a2d5c0d908622ac2233c2df007a093c1228c3d17f603c462d82d7170e119c36f8bbb03e63de46298bdf032204ac2a0c183127d119e078824504963c3c10744618bc6178423085aa887b17942f182ad197910662f285df09b20c2c56280310dc10bae25680010d4100f601e8139180d00f601e8bcc837700e47d4407f85ce2edc17b8bc501e22f2406186e90dd61a6c784807e81e3178c2f085c101e101fe015862516ba00e40ef809b00fe3f145bc411585c21892079c5e30bbe297201ec03d15ed03c623083590b4100f66038b511ede03c428786e7007a0b9409180f317de199478480471dee3cf408a80c3164d04567b780f10a1e1b9c091803d05ca111c23b85131df616b40238bef0df219947848ef7022a2ca422d8b22822b17942f085071ed231ba079cbef180e3dbc07886651e12143c373803d05ca2d143558eef0696011c77b8f9107460e641c8839f01e6045433b83b2822b16b47a882c91ede301c09f85e1042603ac56185a50b5e119c58f8e3281e73dbc60381231df610646228ac30ced00f6078850f0dce3dbc091803d01e62f6c22385e1181e0b9c38f8f451f22144c6218c27022a30fa0bfc41b05ce3c8a079c17f1f5603cc1758bd882ff2b4461340f39f560b7c1758f91185900f6078850f0dce) (q (ReplayFast.packedGroup 6 0x5fc16f801b066a006c032837f0da21c7459284a905ee1924039817f05be0abc155831d0716204c3da881d035e36dc3f3837d0e3a2c94254817f05be0ab41558cd31efe092c10f87d301e6068c3fc41af85be10141fe82ad05560ac46fe8e891c020b2c2478ef306ca2062032c01b05ee0ef403281af0da208041f041af8e3a01ce03f881c80cb006c17b817f05be0ef420283fd055a0aac03280f3091e16b4779837f0da2192438e82b716e60be438086dd006a109415e869d0d3e18e438380730e16018c2978d0882f71b441bf406585ee0dfc36786d10d6e192438e82b716e60be436e8b25006a109415e869d0de618e4372807305de019440983c9064d006e196801b06fe1b4415b875880370cb428982f702fe099c1de837f0da21b54324871d0d5e2dcc17c87010dba2c94043841f095206cc0b2801b100a0d740d7401b8a26007c00a800d0556006c3d987e3162e3dfc0bd878b0f9e017c0cf82e918fe1c3465541af87920dfc36d86290daa1abc36785d906020e0c3428531067619bc38185550f9606ba0d9c2ab1ba106be0d98ed1035d0d7615682ab059637fa17bc76f05d709141bf42dd84d23caa163c1a30d2505fe0bf82c710361d54133840b080a0ff400f8015001a103c00d83290662201c4168b430f610b1e1978754857709a415cc1bd042213e20ddc2ad056225c20bfc17f04a206ea0bfc17f06fe1b4415bc6490e3a0be41888b2483770dfc0bf86d103762012128c3290ea909166ea86d0840f068472c417f82fe081c3aa83bd0556308461182451c9a0f141f086d10c921c7417c8b2505560ab46ff8cc91a22374433a8e0905fa381a122c17f0eaa179c19483c282ff0fb40bf42078eaa205413383bd081610141fe801f002a0034207801b06620ca4416900d100d080e32586bf068d08061e4881283bf398c59241bb8c921c745b983430db9064629e808515f1062e2f083d51c9905fe1558c2118460f9c72641178b8a159a08ac3f708021372088c08f12a103e620e847681e732e465b407f84ca12cc1d785ec80f3109c0b0893d1f0d016602c8969155a11bc52b405980b2259c235895a80b311b42388a5480a339f41df80d0807b0efc79a4001807a000435282c7049e08f455f403184ce39545924023808e04ac7b64001800230e401185ab18bd008e6118af7000230e40188023082e014463985e50bc21174288850702fa144c02c8207032201fc023807880a300c462582f1009a300a018cbef006211040118515082e06440288adf026e11dc373850f01e62ecc02c8bf281e7060c08b4059807a0e641cf84650dbe016473d82031d320b74178836880a3008c20b81910dea01445628191082e1bd425481371e8a1ba434d8191007a093c11e81790dde2c9c3128b0103be3f3a028c0230322105c37a8b0e8063008c20b80010322302c37a8b148047000461c81910bca178c06c82ad0b56008c6098c4f086e2c7421e841317be00c45dd843f08ba314c0c18ae70256011c7c78ef880470ab42f285e301b2008c22e8413086e31a2026cf0f1ef1008e06c8023076610f421b804c804703cc0288bef0bca177c0118c63177e0cb4088402383223d14374869b004603e40158aea81f3008c20d8191007a0aec08a80fd01f210ec632862516de077c5ff41158072023c5b74023832200f481c811100461b8a079c0010322036460b8c1b17aa10dc21e8f67176603cc23d804715bd014615681910bca0e8c1288399072203640288bef1e823d1421b843d0a722ebc6378b51018631aa028cbef0dce143c15685e5074609441cc839101b201446318437087a14e45e08c6f1dfe2e2c16b8c4280a31ba434d841b032200f428c811512ba0bc461f843700a21064185802b05710456373850f022a0ab412785e3047a0364232902102f104565e68183022e2bda088c5e50bbe2622028c5e50bbe3242026caeb026e2f8a000cc0718960bdc63b800118f2312c0268191007a1704028812f022a2eec0888b6d048a0fdc7b481bb15cd04466098425025e2eec029845101aa0a9c2ef85e10686189434c850f1d9608047778ef108b60d2c62985a503de044427b84f315462eb455241158b8204bc08a8bcc825f178c2f084630406168a08ac51302060bdc79e84450b8206442f0812f05d63bbc1a585a503de0dd478c812d16c22f5408a869b0dd2062a028cc4b0b8201340c885e50bc61784097817f088a11342d085a306960d740f7820300a2014c15b8eef0a121ab40be866480a32ecc5ae8b790c4a014476b444d88c62f3422d846318960bdc0c8804d0b8204bc0bf85e1056e07bc2d2834b05d63bba15bcc4b05ee0dd40298191056e38fc175c2eb0d4d0dd6175865e856f014c62582f71e7a11140c88111056e062c37482eb8d360dd215bc4f118e505fe2f08c1316da18941a186990a1e3b2c100843f08c6116c5dd8c5300a63bbc778834b02fe1692100c5e30bc216842d1834b04063bbc5dd412f8b8201340c8803d048a077c1fb8227040604bc5738bbb1ed206ee0958bde825f2bdc5e6812f1ed1062e1d9847682ff07bc08884f709e22a82000c04d059205fc17f8c070002144c226804d03220bdc611818b15ce2bc420d85af08e61ba4373869b1d9604543668acd03762b3a0c5cc071e1a00046038c23009a317c015804905ee11340c8841b0402) (ReplayFast.packedGroup 6 0x3c021d1c577203d0e661d8836987e60c6618c801a868b3c44368433b868a0f7a0d7ce5d046a3a2a006c1af0019080627b872a801b003406840ff87aa181a00dc25918990056145860c801b0cec067876f01fe16841f086cf1c82006c00680150efe1c2477a874281ff0cec067876f04020ecc17b80fe8037006c3b9433b819e0ec43b742b18422082a156c3cb0e1108ee1408f2483770a1c2be401f9a1619a46f2401b803e003400d833104d614ac3aa81bb0b9202ce7b882a0803f00540068b7706d1006e06782b106621d52006c0cf0ede0034059832d003e006c11d401f819e1dbc00680b30b420cb41d8851307ba1b4432486b1003e41ac3d987af0b0e0c043d082b10f6a0c8415a8fe6803f098c31b83a301910036067876f067608041588399055a033c3b78201003e003404b837d0b4d0ab6067876f067608041588399076200541948931055a006c3e0826d1cfa0e2c75f42ad819e1dbc156881710160f241f542ad819e1dbc1568803096a4102156c26307920ab21ccc7b50ffa207419488050a8a204a19dc0cf0ede0ec419d83290b420ff43fe839905620f042c38bb10fcd0ff6067876f076216841ee86d10c921b3c7208b930452098c3dc87b3200a1f0a1f5c07107210cee067876f06fe1b44324833a878709b461b43b3802a11ca1cfc2870c110d761318b9286771d6431b873e82ff093c0bf4015802a06bc3b7431d9b02361c0958c9c802b0da400a84e507620c7413683b1002a1394395827504fe0a843a5821101fd005600a80b30efd0b3e1678324863b3a3c3a842f784d21092157cd99025a3612155c27f0e550a8e1d98db6847711dc407883f0f820f2c1cf418b99920c7466840899d5a182a00ac2a3002a2e0404482ab05ee0efc0c5823b1cf90aae15180150ede1cfc1b482af055639d41bf86d10c9218dc3ac42a3802a102c1fe84db09522e04151876f004e062a151c2a31eb10c761708cda85470c74067876f1702080400a80890ede0a8c194837c863b2e04067876f040200542f0808907160df418e832906750c765c080cf0ede080400a831d050e0e2c305857107620f04772853d08de0f7436886d30c92188c2d887bd0c6e203218ec40b07fa150426e42f78bc20f541f5840b07fa136c15782ab1c9a0c7417b8c668677102c1fe84db07860d7417bc2f710721f0425a880e8547102c1fe84dd204a106200ac33b06d22e042f0840b080a142c146827302a2094c1fe8015001a063c1518f7302e50a8e0a8801f081e0a8a0c5c3bf03150a8e1a68e4f0389094676f837e82ff00040ba4089881610142838369037609440bf876f07620054001840b080a142c14682010bc20cd44ce82a30112205c40587b907920e7e82a863681130ff4793817f066a102c202850b0b56022440187f50f6606a425a807119d90a8e00a800d04e605440b98f75031d022620283fd133a1244234817f0ede0ec42d584e505361b3c36886d50db61adc32486ff0c52147429184a901960e7c04440cb84c60594065408982fe1dbc1e48123076205f415182ab0f4e1ebc39a825907c60c0459880cb005a0c943d2806b0622044c3da8089183236b21cfc273073d16ae2d581bb04a116ae20584050a0e16ac402836904da0a1c0bf876f040217842d581bb07fa0aac1bf8c491c0e1b4432486370b5e3c9c66c82a11bbe33d43cd85d11b6e365c0ea87e08ba3102c20283fd133a142c248813d05d116be1b4826d0b561ed41cfc40b080a0e7a2d5c01f001a025c2d3c08f1a9916861e5877e8afb09b4150455384522e4a2a2c4b50e1d15061e084da8a73096c3d8453184b22cc2245c6491b6d08067ac82870a120a1c100848b05410806143801f002a41340578465001a02542028223023e1cec3a5820107621d1c04681b718c234840928d1e8a1309a423144f3851e034226ccb93011e1902158c2df056110f6146843c8977212436840b38166119e1478f58855b0f740d9c6b9172502ce05983b101ff11bc2c3874681670da420287510166077c2398501002a09a45ce821d023a149c294833107b23b941be81e108cd02ce19883d9016603fc15681ba81ff0cc4196840b07fa1fcc3fd8b9d04d609b43d584e1195a2002059c33107b210141fe801f002a003415681bb03661fcc10c821f044602cc04e80ff023e1e246c18d34855b0ab41bb448b84da0da223dc269043e2e7223bc3af075a203a239c2871d7e18241eb85a688df0f243ae446b8d7236da233c1bb1bb9119614582190b2230944da4463843e0a82230c0a91e5111460db8c6083bf08440ef444d96060a82220c273099a17c21a4cc010d820d22158c37d03750ab6156801f002a0ac475483d70b1e02b41b7443f899a409221ec5010329109e0a6819d0f0510961088f648847157c20dc27103d5106600d880f0f82105e31b83b38d720dfa1d1c08f10090e7e72e850a8733006c4114391811e3ba21bace7d0bde09c42b5436980361dea1b3c25f18b10d766338e4c8677005400142f785ee202c25c87b885ef12c425987ae85df0f4c1b342e9850a3b6215bc4231e59016e0b1805a8497392c392420181521d9a0efc269173903a601b80e883770aac1568efc83670f5c0dd401b803606be1f7817f9896312415782b107da0f9c1d3401b85ee006c40d40f383be2dca039cdcf0c6d01961358c5c8037))))) (q (q (q (ReplayFast.packedGroup 6 0x45c14287410e7a00643a282830e92033439c801d00260a1c3be80ad024e06743b884070822050c24485a30eea02542bc8d0e824f0a0c3a4828701b60a746d08407028635846e281f31b8e16e462340cd81b603640cc810501c635fa04ac01d0016025406d80d9030234bc2268d8102c233aa00cc0cd00321de201ec4e5003e061c0c18d04803300642ec8117050a0a0c14382750e7a1d143be87490e820f2c0db803d0c060724396403d89ee1d6a00cc03d00321daa066c53d0016045c11a85f30782007404e828505060a1c13a873d024e1fb43f887dd1022209412e81b7029a033403880930c8e2bfc34141278e8a176c12e87570ec21d243a080cd036e0534327403d8e7a11e408b87750a7a00f41428283050e09d411a876b0be60ea40ad83cb024e1f7c2bc83a4824f09742a787d1024e1fba0adc7ed0a9e2092093c14d0d11045e08b812702b60ffc20885df0ace11e463b415b822e0c74111815b053e1e020adc117024e006418e822304320a7c2eb85df0bc203643c287970f321e343c38261075e06dc13f8ba717de056c0b18683105d0c7608b823d0541049e08b823d08c6045c11e85df024e08745aa4127822e08f42ef8b55022e049c08b829f81b603645f78bcd024a2e9a093c2110f2a1e1c20885e1080e168c3cc857918f1045e06e801301be045c136800304a5045e08b829f04d236cc39c81270e89045e18e83ff01b6037420880df01b2094c15087b7097a1ce40a2821d022e03645f68ba518ea058c23744bd84461ce223cc479107a1fac2a7882088f312f43f285490fd10c760138e5f04d211e426d8127853e09a406d80d90a0e0c7465a81271b41141e06d80d9063a0074005809501b6038c0928131089a321a26dc0d901b61e7c5af80db01ba06640c787c4897b152c2a8881e894f02343208700893f0ef4246cbd7164911e606d80d90e720a7c0a0447584f61df2206c27708ed02be23a86ec803300640478019011a1f9200cc0cf015e00643f287f704be1de42078b730efa19241da868f16621d22057c01d001602543a28019015e15443bc40af87fe104400c856d1aa900661f7801d001602543a2825f011a1d841df80130006177c2068019076e2e4c32586bf015e0f4c195832f06121d5c3a983a7056a0cdc1a340af81b6004c00e80d90eca02bc69e8d2b1a62348c26c80a9024e1d2410d873888e711cc3a2808d003a002c23980951a8111de12f8a9088eb1c9c3148eb888e7002c00e80df01b2025c0f3446f8f761e7c2a587be889b02343cf439787aa412a1c7c4bd071e18341c583971cfa08e4253438f846a090473e838f094d082e2cd841283ff044c1054195832a07fc0c74305850a09a4150415782ae0c12224c58d0a0a3b1a221c19b1da510961fa860a883b166c2cb80e4883309ec8018e3500350a4e12d829287d70544745818f1cba0fac0b9441387ae181a207c27b081709541de8a9086930f541df860b07ea18320b8c25917322e4a087c3b701260d22023c029024e011c34a810e82df05bc0b88252880b09cc1028db11cfa130c07243f588b639f424f809e876b1644224431b87be0f2447d42fb887217da006c00d128d0bb60068e6c85af003461542a7801a1f32124c00d13a9083e00685988413003412441ff801a26920fdc00d20b904be006905a81f3003480340f1801a3b9a04fc00d013d039600684128043003401040d384d21132061c3d70b1e181a05cc3b50e41012639986291661011639c874103321cf2019cc4b0066102c62f403398962bdc60380490b8204bc5e68045006630e42228001174e00a41728f6907ee116c63980b91f122b4a05cc001174e17942ef86a70d563a7c37586d701f20564289851509b631a2024c03318722bdc1728001174e00a463c8045088a107423482a701a6177c2f080b9179a012477d85ad041e03940f780c31e321c64634865f0cce15dc2b98e9f07ea297c25786d681cb00cc61c82e500022e9c0148445083a178407281fb0af603c45698ecd1d9107ee38c8577144d03c60ac8469041e16b41728001174e00a4222841d054e034c2ef857b0aea2b4c35386ab1d3e1a8437580e7095e03e40e38c690a261232072c5df0bc2297c2bc8a248187178c2ef84330ac902e60198c3917de0034172844500022e9c20e84690bc6012477d80f9041e146428d8c7303f631a2024c2e500022e9c02480290c6501160008ba702662fba019c405189601140198c5f05ea0bec5c78b75016e2bda019cc07189601140008ba7083a02e45ba80331d3e1ba432b86f301e231e40268c7301ca030c59640e5888600045d3841d08d217942ef8631041e11d47ab85131e2631a2061c001174e1074185831b18d2059c10440b980022e9c0228c4b05da10d430b8c6906162cb4017816701ca02e432b403380022e9c01985e30bbe039c03e81c718ee171c0ff4045989603c463c8c071846103c57b804518be030c16b8b8e8187030c0008ba7006e3f12061c44300022e9c21480370bbe18bc7848e9f0dd6039c0618479038e31dc2d684e2808b00045d3845705ea17245c7867117de011463481630ca9103e611840f18be0b9c57b440f9896102e7cf8c0681e3301c0788c4a880b2fbc0008ba702622bda063c08f018d0ff6143860e87e7091c11c81e68223023408843eb801a10dc4d243b38012) (q (ReplayFast.packedGroup 6 0x150c2c246eb96fa101a374c70111251b9e4df807315051b9613786ba8dc709e419dc25906751b8604789fa8887095c22146df937a12c44e046d98ab2158407246bb8e3a1aea36bc26715d91b366e48dab0256331209ac1351b111b0605b8b65026e35d235fc1d503c217c235dcffd198d0ff628583fc8d4f1a9c285463181ca17ec3184047889e011a309c137025636ea098c137026236620ffc4fb03fd046e08d900908b214b206ec6131add007e06e801e8d6b09ac266844102f205dc120831f054111c623885b48d5f10cc0f6416982d209ac49382a08d5709ac28685e1050e0a840cb822702aa2daa0ffc28703fd1a9e0aa8ae4832f14345b181968d4b415c2f841c5801203b40e246a183ba05ca1c8c3b107211a7e4b2905912ad1a5634a89e08d3b10ac60646939e421a4a2cfc3d70b3d1a564f190591399054e07583f31c9d019e0a980668d2718c42854689911a21dc821888a8c67051c31981408b770f5c3788e871a4d16262c485ba8253369c6f081291b1116ee2c985bb0bf617c2343cf9506c919de0a8826b200239ca33ac3f71eb919c621884928cdf3f4c0bb466981d6266c72741219d0e04841b545e99bbe33640958db881e30a141358ef505d217a47338e65177a03c22f4c28502a22ed477a80110bd1199e42c884304762152332c179086e05ca330c1b7011a0742122c245205d19562af8655084519761eb904a8cab1a2c760464f9e063b02320c5fb064118f613d8277117918e60478a6e85db0f04176461b854e098219ec273071a0cf42f9861b1cf918ce218848e8c6305540bc41c98bc205440e44429889e10a402341c5838a100c08f4625871a3e0a006cafd001910762e581e30ba50c1e0339053060e152a05cc0910171062e20e818a8c3b005c19f8fd48c37134c2b5461787560eb447043db875e0f2427883db1dba396230ac3c9205d0ffe1ff8d8481370044002809a8c2702dc6a04463876e118a307ce37162118261398e84841336c4104458d84123b1a102cdb1080a0814153858d1d8d17ee26984c301c917de1bc8dde8bd3399c0e2410989de0534084871a8baf0f2447845d184f609dc5194555883e155438385c08a871b242e042a5854a150a06ac2a501a91726152861c8b830a9434345b9854a18522d8c26b136916be1f78cd88b570fbc70343eb84ca0faa2d1c9b100e629ca2d0c21d0f5116666db8a168b2306f427c458b8a923f5c7f2457d8d96390c2f4457584e60d222b9c68f058d159e0758ae08acb05441a6455189da3a3a25dc55f1d21012612d80491fc1032e1de86470e36032c592443d897618ea152c2a506fe1b4435e843d0ec510e613982f3057e1f6421c85f08a97164c2c480e48a8b08441824541867a14ea291c1b713d50e3e27d838e854b0a943b6450782aa054c7ea44db880e07fc209828d08ba142a105c4ff041512f627f80c2815f0ebc0578696893314f472d441b842a106a23cc4f70c0911d601983a688e70afc3ec84390bdd11be0d489790c6d118e12c8f4f0e010aa61468348854b118c3b182a50552080e1db808f04062e52231c0cf0e9d006e314801a889b12c4592443d876e10f2145c28b069110f615282a9011e0d1a212c2691dd5011e0f98046853306ac14c441d883a38241718e16883b0b9c1728dfe883706f420d441182a210f205cc6ed01721c941c386b5205d045e50f8a1d152e1544559410b8a561262005c28704da0f04005404b8302012c085400b8016045a0ccc00b033107fe00581fe84c3002c1304407801610721fac00b07e9101600584048693002c1a442ed80160bb216bc00b05ad0a9e00582a6841f002c1074209801608220fdc00b03f504be005812e81f3002c07c409f8016027a072c00b01c90086005802081fb05bc07e404f809e3c6a1ffc131196503660958ca88017002c0ac80d887d712cc1d786fc805f018c01743a381de1e3a106d009208a181a0e1c58b0386083218ac4b906290c7e0f08f84863b3c146db42b184e6177c14481511b463aac1f5429f9a7a02dc660416f800205ba063c3b7018d09261e583a2847b0a0c158417f848209220b4c23d02fd041e12e816881ab035408341098bb604220eac00103a90a56215831e83bb00040ee424f84321c5a124c24f049109861eb8eb502ae10720ffc3d7083a182a0ccc3d704da0a1c08bc4251d7d037e143904c81bb00f468c81811b79036639e80df01b23a3413980dd1c7a045a06fc73d01ba036406f823502e5037e254802701ba037c0cc85df19dd06660cc826f022d072614682528333037406c8172805f00bc32e8ec8830713c46f24133824a04cc6dd415b86823f520a1c5270325049e57086d0822f1de43a28bdd0ec1036e0d48e570d95033610981fe815f39e475b4095815e08bc5fe404597460a5200ec57b0b61006666c8d73016e3532005c00b00321cf40688045003a1a3a022c257052a0a6413c847503521d041cb8770803b19245ca87608033002c3a640138b621c5414c400b822e004c0058235043e11ca005c117050e1df42088117050e0a0c20385a30032004c142800b043a011439c801d0af21dd200ec0db1b4a04143a0400b8026036408b823501be002a00cc013022e0a0c11a80df01b21e8c00c8787043a002e0f3800b003a025a00cc283050a1f1c0cc80db01b22d7a009c117053a) (ReplayFast.packedGroup 6 0x75c1eb82871d7e0e341be85bb04a505ee46f88e911ce0a6c37e86d110ca1c748218897024e159c426412783420f6a036c069004a21fc1d8828104020a047928a6280d3009443f8f59004a01a403688df079223b41eb8ebf09fe23ac26380ef8c5a225a036c02505021bcc46f4069804a21fc7ac802502f60b7c0bd80ef029a09941d785d91eb2009446f83c911da0f5c1438ebf03fe3aa430584e5082a15c447488ad04fa0f7c38886cf0da214fc33686830c921c740dc8e950bda01a403684af02ca03540c640ef804a21fc7ac802506e60b7c7ac8025024e0dcc47683d7050e3afc27d81ff1d52182c47588650dd603ba1b9c2810bf214ec46f4127804a21fc7ac802502f6049c16fc0df11d9049e0bd8f59004a0ebc47688df10ca0f5c75f81ff07920f7c75480ef01ee049a0bdc02505020ebc10088de80df2e84477402d924a40ac43a4025805a05ec0128889111a099c377402d9eb200b406f817b004a0eb403782c987c2029e1e483cb11f501be1d686d10e3a139c191406189ee23d2016c37302f600b40128f5906fe1b4438e806f07920182037c8f5089a23e2030c0a707ae0b7c1bf86d30c861b4438e86490d9e19fc35b83ad09920c04293891d11761ddc48284f11fea023c1c88b93064a01d4037822d04560b24342833700c1149e22684f985d62402264c8f905d623ba238c1f104ce1ec421cc2a3114105ee198802c80c703bc0ff402d9eb20094016806302f6192444686370b0a216c1abc2690623087c35d41db9b6e2262031c37f0da23d6401680df004a076c1348509043e08fc03184f91249018e1bf86cf1c82018c36841db81be0d5c2a1402d9eb218bc01283ad06fe1b443248373005a15342e18637111e216c1eb8ebf062207fa016c37306fe1b4c31186d10c923d6431780250872076c134802d07ae0a1c75f8b9d0c1607fc10e8571062218dc420886308e221c2188c4c9128900b61bf86d10e3a249445e8923205621d438e8649164a2dcc17c86dd15c2021c25484ad096e00b4188806b0a7e3a8c07580d5023636ba0edc43906fe1b4438e852707ae3afc0ff80ef03e240ac0ed40ef84d613245ce822701de05da293c37f0da21c741d6852686e73d6401282f70a9a0bdc754837f0da21c743678e41075a149c58883728b8721e482c888a8a9b0dfc368871d0d11149e49189250d2e229a21cc37f0d9e39041d68b11115e416447b4373913223e434b88f686af0dfc3678e4116220a8c44c40638c922c4403186bb11f1029e1bf86d10e3a0eb40538323924a113448f431380aa02b2178c45f15e90b4642b844d10a907c615188a483b70a8c42e41b1896212d4439418784da157c1908b210a12087c11f81f080f7157c10f85ce808710fc5bb838d07161a1c3124025804a3d6431a82d103b60dfc3688649008601ec151818589d62c84453407b86fe1b4432486cf1c820eb41408b110e561394031844116ee170c1b94043911e0dfc1d6807b099a1b4432482f109ca010a03dc37f0da21ac432483ad0e120bc418084e5008612a42a6831280870c84772852d0132010c2e18d4c8087023c4414025808618d416881db07b20df401240638c6e219a012c37f0d9e1adc1d68ddf1a2a33d466c8185030e0094714872b0a4e14a447d8e271c420f2418083570649010e7ac863505a2076c4478513051e0dfc3688649075a0f641be8d1519ea018c1788cd90086377c0d88f0f1c2a0c8c03d870908723bf20d8cddf0bd206c46dc463585a218be1ec83348b731a9c444454d90fa0ad444145438546229a275c63710e9029e053888b20b20a8c43c844585ee21da053c23b1b96246c2bc82a3116e0bdc45040a38c6e21ba030c0bb017e028405380a306de16e42b8862f1ac601821b9cddf030e3452168c1db05a20dcc1988445075a0f2c1f086cf1c82143427387030d4e38a2273c3cb07c21b3c7208b11047623d2222c33111f6223c286891f09e238a2168c1db1eb20cc416842f18e5608a41408b9311050b461368707075a0d2c1bf86cf1c82143416882f1123e3f7c22282f709ce13dc27544e78546281a222c889162228b2178c37f0da6188c34a81ef18520bdc17884ed04760a8c4e242f189ce13c41518a0a85a30b7c7148de51a3233ec67182f105fa010c70d8e2f088a0b4409b86ad0c6a3eb2275c2a31391139e4f187db129e272c27384eb08da16d42db854d0a5e150a384c63712e91c1e48d888b075a1c1611d89228ccf068433346ab879218ea353c6ab11011a5634a823b0d4d1c0e47a88891622247a34ac6950d5713b444746a789e223ea0edcf591d520a1c0cc838d01be0f5c1ec81db06fa16ec75f825387b20df47ac828f1b720cd429485131bbe38843868d1483b7075c7ac41d9832e1aac35380eb1f61075e1eb82870c16165c0cc83931d7e116c06f826d0bbe0cc40cb8f2107f21294772856b04a607640ed81d701a516262fd8ae91dc910de1398588838b00140e240fd886e03f2330c25f0cc112ee10f84ba8dfb0f2478f442585061092144c2571d5d042e215810a819b0a24066404584b2011237cc39911d91bc613c827b111d185e1cc8171120d14ee43f8617040223b2263c38f04e21bc4097838d0be2131c0fd84070a751bd643d8dcb119d1bce27b83b10e551bc6138812f0be51bbe57683c91101161615188768a87))) (q (ReplayFast.packedGroup 6 0x1b3c72083ad079e099416f885e84cb09ac5fb826480f7009448880251d020eb403d826d0c122f8482a83ad0e0218dc4d8897f20b208444c1407b9d020eb403d83df05771b4432484e680f70eb403d890d20b222ca03dc26b1d02151431d86d117ee0dca036c06d004a01ea0c2d02f148901ee1d682bb00f624441f886d10c921c040c2407b875a0c4403d83f10d9e1b447208649079e1c0431b88911642217a03dc3d901a20eb41ec888511fa0a0404783a50ae20cc41bb807a86230f6453c80d085773a041d682bb12220fc436886490e3a1c04492802d119e0d5c45342bb875a0aec1f886cf0da2390432483cf0e0218dc0ec88bb1122217c1ab88a883b3192431b8311119a21840ec86e8862316c416fc2f705bd0aee46283ad07be1b4432487010c6e21ac135890f062222720ecc2150dc901b615d8025075a3a040ec83c907be1b3c3688649088a0e3403684ea888b390482c854c87930f2449141d99d020eb41ef86d10c92111446783ad00da0762222ce810b260f7c3678e410c5a166c2bb8b47088a1bd22cdc3d901a20bdc1bc8a0d0132169a2c9c90d07e21b44324870111960bdc45142bb804a0aec2d280b11d02164c4918911117a02a42cbc57b1af9164e1d683c920b20f7c3678e410a9b22cc5a38878879324341f886cf1c820f3c45c42bb804a0aec1d68e8107920f7c368864909d50f261d683c907be1b3c3688e410c9218dc2738b4710b5139e31b886a87930f241f886d10c9218dc43843c98b462aaa1b2c3c915150aee0128e81075a0aec49288cf0c5a0f7c13588a706ca1b4215dc3ad07be1b3c3688e410c921c7438084e70a9a2d1c43d888d05761a222a6c8c5121e0aec44e44e79196248415d88a286cb084435d42bb84221b92065c68d01960a5a155c6b9053501ce37c88c0804b3d64039802501be23b401283b109ce01cc47388df053613b436882ab0c9222b42938a79057500962a6802509ce01cc47388ed11d2237c1bf83c90da21b4c07786490c4609a42c988eb06ca159a2c9c71d0d962fdc432456790ca0d74470454d8a9a01cc1d8851c8a9b0bdc03983cb01dd139e273802500e60ec416e865d11da0f2c1f0853b8da21924293c701112d139e03980250cba23b41d884e70a3b23a482c88ac85771b4415d88ea89cf0f2c2a280ee899312d4526448b8c4616d221ec6d10d5510de10e8be0882f21bc25c891c80e701cc7ac43eb8c121b4436d83eb0c5218f476743eb8c92233458386e887b70a341eb90490c16165c282815104e617ec0bc4391854621121c6c8bd119e09dc30b431b8c6e217a0f5c63713222e544d740ab9162416448140738156037c0398025050a07ac12985090a85094e1e5828504a629e4284831b0c750c8632482de86370eb436786d11c82192438088a111222fd40ed42538c760b74368848b114907ae05580df00e6009405382dd01be0eb40f5860903ff0b7c32481fe83d7094c45240ab80e6009418d8285075a02ac0f58321071a0e441bf86d10da6192431184eb0c6e0b7c1eb81bb0c1608742b8900b10810e4605186490da2240430a88f4871b189c1c64321882e21ca0f5c0ab050a05440f585df06420dfc369862306ca0dbc2a14321924605a415188a283d7054413580ab075a249448e892111f20f5c14d81f10da21b543698305043a1c7437f862305a211b481e83210b6902ae1d683cb015607ac1c3838d20b210f442f43878bbe0f2c14283ad02a20e1c82c862d06de22421c3c3ad123622e415584ed11ed07ae1d688bb20b22482055c3cb050a0eb41c1838704da0e341ef86cf0da21b4c72086490c4618dc05182df042202ac06685710bfa219a055c1bd108211b42da85b70ae214f47c981eb0d1602ac04b438d887a21c21c3c43d10e50e0e2a282b106e718b4452436f860a2e24254892e86cb0a141eb8ebf0c1614142b885970b110c862b8853d1d6a150427282a70a3a03dc5fc431b804a197403983ad0642249403684eb0c921b4418d4321875a0f2c132863b0da2192431b82df10e2416417b885e85bf1c0431b885c84cb0f2c14283ad02a218ec36786d11c821924380826505be0c1419088bb1fbe2482190c4cd17110b7e4488fdf1145099615885451149076617b87010c6e2602039c1d9004a0b7406f8073040221d442e83cb04a736dc32486d10c7508061358bf703ff1b44053863a83b300940ec81ff00e621bc125844c83b3009432e8025040207fc0398c0910ba09a443a81d9079606f41088e0d0c7507fe13581ff06fd080601282010dce0f2c1c188708403189c135863b03ff2fdc36841fb89e206741f541d9875a21c482c885e83af12e455d416987ae0a1c305859b0b2e06641c986eb0bf605540b441b987ae0a1c305859b0b2e06641c98ebf1d52037c13685fb03b23b92087cbb107160e3410f85590abe09b432085090b2608fc2e6865508ae0dba036c441099a14f40368907114e043c1c3862c80c70f5c0318ebe831b19241ae407b80f602646a6417b8abe1564190821f030e07ec24485930b99010e13684cd06623dc42208557087e0e2c1c68db104da0a8474184370b8e05541b2804308ba0392036c177162e03d435a40698d720d72012c02510fe01b40128f5900d20ea447681991cc101a603680251eb20b7c012806902f601b40128f5907b223ac4768ea90332) (q (ReplayFast.packedGroup 6 0xec475b86cf0da2390432482ad0a4e151443f4073876203bc01681391d6e239c36786d11c8219241e782ad0a4e22b443f854500e504e61e5802d004a04e453a40a3879e02a405140ef8762009401680ef02de3adc368864907c60e6431c416f94ee0f2c5338319205d04e61228a6681df04bc01680ef076204e475b86d10c92149c590856682730ec475b86cf0da239043248527118223b4475826902720f3c4564139842a1642077c02d076201cc077851d11d903be01680251d020bdc077412f804a00b4471412d811a2ea2063c26b173902d61c7843f099a110405a80c7041d040e2af821f030e12242ea833106ed035644481a910b5031e21d8176805b119c01640af96c6142c22f823c807b08447b1402d807a009401681ff131607f431b402d805a02bc01e8025018e0eb41e383df0da2192414383d901aa040c6b980a905ee0c6a081c50906f1035613480b1076606f41088c290c31031e01e80250bae0aec31d40bd93562a7a057c03d004a02bc1d68264815f175c31d83ad040100f60ec803d1eb202bc01680250162031c20882df060a08741d683c707be1b4c32186d10e3a0f6406a80a9017602f416880851ae61b0417e833481ab0eb41e383df0da21c7406a40c7804a02c4057802d050e0f64063810303762df4284821d0bee0de45a58b3f1ae636e471080a9025a211a081c0c7004a02c41d680af078e0f7c36986430da21c74016828704de03540548d650542087405e8b3f05a204ac6af40d5830a22da063c0af005a0a1c28480d50152031a06ac02501620f646b9833106f5031e1d683c707be1b4435e86490d9e031c45840af804a02bc16f808a815f00b4143802507b222cc04581bb0a1208741bc8b3f1b72221408288508117243c17588fc80d7110421f838f025e0e2c27f8ebe807b009410981d9007a022c1d683c707be1b44324815104d600b401280b100d606ec05780a9171a0724739817305d2071409c8ffe80d700b4208806a81170094129403d83b20eb4012802d04a60f1c1ef86d30c46190c36886490d9e19fc135828707b200f404581bb01620c342c280af015209f46b28d7301aa02ec0d080650221035605880af01522e34113830f003a15ec0fb853d03f206d41bd82fd0be2040c0b78144815f1c04448408b804a00b4129803d00d70eb41e383df0da21c74324830d089a07c201ec3ad078e0f7c368864904d60a1c5ce81db007a07c421f844107163afc30584ff1d5900f61d683c707be1b4c321858506021b4438e86490d9e19fc35b828704ce1b742f684ad096e01ac187806506622cfc01e832505961c0444a406b815e14fc44880a90af62b1c04582f903f2021c03580d48623151406841d99eb20bdc01281d904270c841d6831083fb192421e8a4083b307640168025042600b41e381fd0bce0e0a0fec3ad078e0f7c368871d02a209ac0fe84708427175c0a8826b03fa18ec36886490b321b5c15182b1143107f62f08501173a3b1c59581fc83b300b40128212818f0ce45c980c7011e0762190c2a313f9084e1d68253062216c41094311878e0f7c36886490dd10c3638088a084270eb41e383df0da21924187826b0e3a16141098471087206ec6148391034211b46ef8f8d1bc1084e13583ad078e0f7c3698623061a07c421f84cd088202d4352853504250c36057830d11350c3e38088a284a7094c2eb863a84a71b443248db71139084e2b88588840f1b4c31186d50dfe11b41038b130b6907ae0de821301d6079c40486c6805b0c3c016802504a60c441d683c707be1b44324828f03d50c464d983650c6e1924368902f1529094e1d6825306220f1c1ef86d10c9209645c9833b04ee28c2188c5d10621094e1d6825312220f1c37183210bbe223c6d18e4886430eb41e383df0da21b8c137892517ee223a188c1711529094e1d68311078e094c1ef4311875a286c38086490da21aac545430f805a0eb41b4422d8abe106a0ecc347045a0c3a051c5810d8901ee5ac86ce805b00b41ec807b01a200941d68e8107be1b4438e86490146076448f844d124a094c27582df8bbe0b3e142815106dd094e36886490e02229a0ecc0b1075a3a0448883df0da21c74324888f123e150c2758323117a02a40ec84bb01d6199c6b241d9917a02a42d285971245028e17b854280f700b401283d901a20f2c1d6807b07be1b3c3688e410c921c741e780a3116e18dc11d844d10be21e445d8253070d028e1d683cb07be1b4438e86490d9e1adc72087010c6e028c167844d03b20e0c43341d9875a0f2c1ef86d10e3a1b3c72086490e02028c226823b111a29e444590030aa6220a051c6490146228413585450422222435d8b47123a29e448d407b879607641e583ad05be18ec36886490a8a01ea16fc3ad121608ec44242cf8bb60c0427682cf0bf907661d681d90bce242c459823b20b22214129890c83b30eb41ef86d10e3a242c226890e830b113445d407b8e022272036c3cf10f22d1c45c402d804a01b4016807b03b206140ffc3f10da219247344185948e262c31b86490da206120ecc3ad0c1223141f886d103b20faa03dc07b03fd099610083f083ff0b741d681fe84030c84368407b85ba182410081f0805b01b41ec80d100f60fc436886490c6e0994016860910e900b6368871d005a09ac5fb892484cb0fc436886490c6e) (ReplayFast.packedGroup 6 0x1924441888f07622e4c11486a70e55029679a81990a7a2214052888281e32e8444140e389e2067412840bf815215ec1a840bb815215ec31586ce816b0f641be8dde815f02bc2528424814b023c310409788b61a4a048c3c11761022628082db0cba14b44a48bc7065a138203dcf2107ee39aa01dc03b058501de0ae886c80eb3cdc56b856c80d721b40ae889e80c7045c6fd404381220bcc02180910bbe0344167809101a2018c021807500d612ec087821f0a1203d40588c71047e108c04b8011023235846ad8cfd192606045ad406b8086018c068806b012201d445a88871232245442988ff11e62e7c2bc83d109ee1814396872f0c921a045c9822b1ac501ae048807516fa09cc0dd828702d201ac02e8b3f16961afc1bc8d9310a501d6139821d05420904727406381de010a02ec39307360704595404380860344048860900ba0a141e18a7903e2214c16c80f080bb227c031805d008602443048077116a09fc48988e511e60eec081406380ba010c04883db116a2454479807b1211017602182b10121010e04880d100ba29e404c8063008602c46388d25011a227a031c099113e0234031850d1232221c48984ef1a6e34fc0d0822310a5018e0468a7901be019414380b118e22cfc68f88b5110e0414429405d81a2017403a889f0122018c4438b9f012201dc2ed843f0752133413988b5036e053203bc0e31569018e21f838b04e61334352844100c606ec143808880eb227c02e8075110e245445a825f0312191c72388e480eb246402e809101a206e4638889f0412239202ec09101a209cc141805d00ea133422086a518520a847d8851108822ddc1988f0680eb227c472805d07761c043238e411226221c48c8b9b165d017604880d104e63aa461480b5113e023447283bb0e02244c443876911e6214c48a89090c8e192c18084f108da0f3435b814f0c86188c1938325025a02fc03b8075059a02ec052805d0b92059a0a6c08d04be318406480e10c8e2f940ba40bb869e02ea081cc552009024e76d80d081230244081809304e2132a081c86d012602440a680d102f6040a0a6c91511fe024404980d104c605b413881ff0c8e06d42bc84d9029a2f8410e8853066234a20a6c16d04fe3904443814d11e506d604980d105ee22d20b6c093012205b40fe891882db024c06882f718e2098c79488fe829b0f4423c40e3946e148c54d409390da227c048809301a206d40e8816d1db602340db825d04da24640a681ff0c9619ec0e6888701c630ec429416d813209b462e80df151a2f2c05881d304c605b20e9c08d02ba34720e8c1b50122034476d889f03fe192c33d866111fe153c48a414d836e097413f85db029a08cc1f281fe836b024c45a407b815201ea0b6ca0f08c22852049c09101a221b444f81b501c6097476d8a79011a07fc326864b0cd619ec0e681d3046214f477284a902da01c453d809314d106d61368c2910a502460488912831b08440de844b09222dec22a823c819b27c451b810512d901ee0468ac70af60f34096807b0c7d024e2a78093180239c481d409190da03441058285012214240e88919019a22d4479818d17e9033606881d11232082c0488915036a0f040de8211019a214c5e781a708da158c6e08b7b1e7e08f2066c0cd0ae223cc2fe818d91fe0634396409181a2082c142826d113e084c1e188ff10a62a3404c80911881084e48a81d1123223cc276889f042608bc4f588fe8427246447983d1113e180c3968649180223fa105c1d11232221c277819d0a1a3792104c3bb025907fe1ae863714d1074643681d1041223fc1ae808f0c96190c0ff83d7001606d2104c4f3118d0746077886d036a074444f83c101a2066479a853d116a0234330864503fd074644f81b507820974068826d1e6a30a429e8853011a038c0e9867d07ca0d7447f41b5836a2392062c27704ae0a44062868e82cf0a942d940c5811a06dc062415d81c6214a083c1070982134430d84070ab61502083c3c11d261f2417685630a0a0982062c6790c92032406281cd03a20e140b3815d020d081610085ee82af0a34617820505ae08dc10482a702ae0392104c5571d75081620085050b19080626084d1041d07fe63880ba82d7095c0b541c187ea182a0cac247038206520fec20b098d07e6106894083ef09cc72e41f1851a08141c590490c16140c10441b590da06d4479414f860613a4255814f093905ae0b58add0885076e138834883b302c46b2419181d6393c334819107e507160c382d4836b0eec25a80710c6e1cc4814418788ba0616787819282df10c40f641398cde091c357412f8b1e03fa096c12d0e0101ee1c0862a80e73d64016c07b00e604bc016802507b202c447181391ae611ec1bc4139815222b2097c3d900f603be17b80d080f70ec4016802511c614ec75b407380e600b4476407381de01ec039802d004a04bc0518a2b144600b41d885511451028e1e5827f0b02028c1c083a480e704e40b7807b00e600b40c2822d010a0ec475b8345118106161d888c106ce225a0b7c07b01de00b40b783b11d6e1b3c3688e410c9206142bb82490bfa28e20c2ca3f172a29b20b7ca3d083229fa09cc07b01de00b4012812f94e228ec1d8855114c101ee0168025025e238c01683cb00f60e0405188ac80f73adc03d88ac825f03bc016812f11ce)))) (q (q (ReplayFast.packedGroup 6 0x38c039807f02ae00b41e08f350a7a06ec03483f10da21b4c35e86230266284c29e85b7003a11b44a8821713f1041e0c6802d00d22282016c02d00ff01a408380df032a059c0cd807f00d225fc37e8a0280ff041c06f8119032a01a40b382450762066c75b86d10e3a01fc4be419b81be04640c682451421059e0b38195820e037c0ca80c9075e0c746db86490ca21b44393829b00fe26820cac10701be06340ca83af017211ac75b8a92832b0c745544107820e06540cd82eb00d20dfc368871d0d9625f20cdc069031a0bac508419582ce041e06483af0336189c2c340e3831a041c1368195014a01cc01282f30bea12a4450889901c621720cac107005b00b40ca800a820f009408381b301be229444e8f0b113506ce45288a31742226a083c107019236dc32486d1075e037c08c83e0820f03246db86510e4e19243688c09075e009414d81068193023412f80c88337092c8214195878a18b20c6c32d00e505fe04686e082f7135c0fb416d9d3605a624b8b1882cf01a4452415d848a226a030c0610b71053e29587a8829b09a40c6413584aa073a099c3b7170904c605289c6804b071c01240c181821872064c3b111f20aac064412d9c06351c1a18e24825312e4264412784f22232087c4b31509041e50486ed1511035614488ee816b043c06a409d813a03047a540af96d21c6a055c20f1f25022636f899e80df0b1477e406d851a09bc0368da3039101b6137815102f219940ca406987b2071c012806901a209bc0a88285060a368c350406980e63d64034806d1db6071c01282dd00de06f40ef82110112049c4914089875e09a468383cb02d901be03681c7004a0b74037865d023202bc0b3406f81562e840a6824480d301b476d806d038e009416e8921076201a449285010cba077c08c8ec707be15c404486d308d2122a036c3d901a2071c01282dd00e6071c01283d906220f6406881c7004a0f64045806d06f217dc1948497038a388470a812910960b9466c406d838e0094036810701160f64194837d016a125c03781291c4101b60e3802501160f64194837d016a125c71081c7004a022c0368129826e336208cc3c70bad01be1d8885500de2102055c3b10156241a081c129055e04cc09440dd81ba04c45b840dd9bc204d465f40bf96ce184c6ae8de08177064c0c7845302fd028e06e8cc481232cd404885170a323872048ce230a36387a036c37f0da219241d8806c811709a421b406d80da023c34f896280db032413189371252416449d405d82a209bc4bd40259eb20294012805d00da09a44da406d80e63d64052802500ba024410f80bb014601b408183af1d6e1b4438e834b01620f644ec885f117a17ac6e5853d0ae2022a051c8bb01462492036c06d0232057411d8f0b120d02ee23d805c80db22dc051891e80bb01cc02e8edb02323adc36786c306960f641bc83c700da0bdc057406d9242241419c80bf1be2084445d405d84d2017403681bd042202ec1d78e0d1d6d02ee02e807307623adc0ae80bb0d9e1b4472086490d7a2d1c483835d170a126443a40bb8e0a246a036c06d120e028c458406d878e0fc419c86cf1c821b0c0368923017e22f202ec26900ba0ebc75b86d1057202be1a583d906f202c478588b1015235ca02ec34b07b20de403982690176084402e8119123a24844828eb70da21af405781eb031a406442b40af82323adc3688649120a0d74439405d850e178413483c100ba40940578201073d02ee1a583d906f201cc1e380b1025a0464490890511763adc19c80ba825b0f0417990251ae612a405488b710be038c457408b8b9a173c2438376804b00947ac808b029d040e09685088117040c0454167921e091447e414f814a3d6401280731216053c487816710d609a44858199076205a410f86bb0e5a0ab423d891082d3242c42881a1047624441438169042222cc0828b3f1b4d05a6428890b121a11b40d082691b820a540c68b7b157a22ca0b3c14f121e07ec478414f84d2053c179886a829f17d447884a901c5018603084f709e2247a030c14f11f500967ac80a500c2059c012809101be087c1348509047e04b40b483cb023201a40b6ce0d07bd01a61e5811910e601a41ee4169823224940b486490da20b220b4c4bf120d059e06f80250122059c08c8169047613e20b4c2eb120d059e08c815c80c33d6403080a4824f0f2c122890280c30184196802480c301840b68061076205a40308167004a05ec09389030c4e0912093cba110d223bc093884f033308740c8417b87ae0a1c1d8892110e623e414d820710ae087458b866909aa13147298e7f07f9059e030816702db246c48e8ba1120105a60ae823b1a25059e1d8806f82ce23e403788f682cf1bf414d806980d22412030c025078206640308167004a0f040cc83b104760bcc43a4167804a0f040cc816700c3247c14083b100c21caa0b3c0a70762098c11d83df0366241a0aec91d047624920a7c4ef11e905361e58922825b090411a84ce818715642c784bd018613ec36c80e508fe172a08cc3af07562412087c10f0346066c437410f9192067443041039db601ca052c877014a3d6423d888f079600b4048888d048a220a078d02f110502967ac80a5111600b476d80f0814b3d64445802d014a03c6078888c814b0ec444483c1014a223c1e583df0da2) (q (ReplayFast.packedGroup 6 0x4c2ef825d1b460e9c73e84c3061205cc003800f002e078418f813f16323a6c74c9057060e086c0564011824a09cc73e8011073a010c1ca812502fe019c19585370bf6130c1d08135065e004c7f985df1e3a07d42e2809905022c640ad80c106c20b4c69a8247004203b40884011808604940bf85370bf6134c26185df06560e5429b83a1065e004c210856b03c6078401f801101f60b4c77e40118026004477e417f87de010a0abc29f1acd04d6067804282230a540bf81ab0221049e6f68dbf1a1a111c6f740fb873a0cfc033802081f30b2c009407781f207c40fd80df0246049c0168449048a02c409a811f000a19dc09180fb024601dc0e681a71aad04d606f8127005a02c4122812305d201dc0e681a7011a355c7e78d20824f037c0918287024e09140588b3f046206846ac8105820a07f2093c569049e0bc423240f9850e14240f840dd981208ba062c3a9077a0eec21f822a816b0df414440a78026062c75180dc80bf017c00940499632004a022c2b50027011400988be808b033c1004013818a234405380450402004c0ed88d304ea05c2009c0a705e601242898013051e21f446980b5112a09e423140c5809203142378862818b029c1398201008a15d4120900f0a7a0efc73e84c309a612a407c88ab07aa0124062868f0d2219e437f817301c204d409381a30a4213941f786071b7e007c2038f4c824f029c1008273201e0124289801313863c7407581e111b2125c59c8942818b029c022820101f214c445540a78092004c05380c50a721c9c31482c710f9031606288d0814f012400989db0346049c05340c586560802022c04511b9029e0538a528093080419988d68027011446e804904020f541cb828d11ae06a40dc88db077e076c30588950ae211bc468815711b2004c062853d040a22aa0dcc57d04ee06e2024c04511ba0a3410080490aea218a024c0490d1e236c12c8201072e235c59881b9849222aa024c649009226540368a011802294a024c86300da19246028894808b09ec0b888d2806309ec12d840b02e200c40228049046606e45e14281877e177c0fa8b1907ce0b542018401002107d615f87d903e9056e6a28c8b05ce350a008ce9b001e00440ad427f811a0a0213ecf170085092606d886304921a3c163829910fa1594425424984b619245c988d283eb157478b4189823208c458880f0829715e413f85db036e390433f81890d0617fc0fa82310296411a01ec269007906e6297849b0afe15520a1c151028601cc0c741658292405c0a0402d819e0bdc0fd8217043216c40dc82f7039a066c016808d02ca31b210bc21705ee07ea10bc249032906e610b8285054208e41a641958086041a0b2c12302b240cc64a8fcf032a33940b28d32824b0efc02140d984fa2d7c09280d8836706cc0dc893912c106e625984b1125906ce4738935097225ba0cacdc31be604dc661418d832a06cc0dc8e4503190a5604688a085230afc3ec82fa817311f423f80b88513045c8114281811e074a084c4b3021217b213ec3ff1b4d04e61378177027205ca136c51b1c41099608c823109e207aa130cad71dc10976126850684af0b547f8845d01fd08ce13d8a6a838b095c0e281a30465095e0ce81a902b907a611085d283af06840ce81b2815f02bc36541cf8086073a012c0251359043e21981e8811302240eb84b5021d075e0eb8a8084ab06c443284b311d5094e20b88e6815302a445b41bb839e15240dd4251808639cc08384a9077a094416e848d03f509460a8826b02e6368c7398043050a0a840ea824b83f6041c124cc0903e102de05b8d52848f00840bb8421007d08de11b8b4e8017002c4ee40cd8016033203bc00b00ed010e0058042822f002c08b405980160162122c00b18e108f6005859c8477002c5cd4233801625da118c00b110d08be00589ee845b002c559422b801629f2114c00b1469087e00588fe8427002c517420f80162792105c00b1531081e0058aa68403002c46a41ff801623920fec00b116907ee005889e83ef002c46341f1801624520f5c00b1225077e0058a4883a7002c50741d1801627fa0e7c00b13710736005886c8393002c4d141c5801626320e0c00b135106ee00589b68373002c4a941b58016252a0d9c00b1265066e0058852832b002c4b5418d8016259a0bdc00b150d059e0058a4282bb002c4e84133801627b208cc00b11e5041e005891681e3002c48c40e380162ada064c42b1dc102e62f185e501c9029e12c8f4f172902961df840481270a347e1407f88620d6a039c2351ee101ae0058b2f123101a60058a8f0c222812031c00b09c6018a016c00b00d500964d584b30962266200ec4b30962261a005c0690546002c1e5801d02ba229200ec2a3003a0ec4039817b10ba098c44c829b0da219245c9889a80170a8c00588a6803b002c00e80a5111e0f2c6db86490da203c200ec01d07960094016815d017230143238e41162223ba016c01d004a01cc1ec83b1005a229411d8093114100b614083cb1b6e11dc32386491c821b44156902f1202230c76d8904803b002c0538907004a002c45383ab205e3144368400b9eb2038c039800b04d601b4179801d076222945fb86d10536226200ec00b01c601cc0a8826b02f212a417983b104be36dc56580c8801701cc03f800b07ae00b4034889d020e) (ReplayFast.packedGroup 6 0xd40748153199e32c466e82b71dda194c28786f706da05f456b8ce0825332246438c85191a014c01b82b70ca6143c37b836d02fa2b5c64740e982520d0c08684310856327c66681cb02c603a2094c343006a043409e8431090210540918033057a1a64351850f0c3e01f464d80530dee0db40be8ad7194903a601980e8821b377c24083f90906121408680b715ae15bc762841307de04460058de4816f04f405b837c821b10bc242811081d703ac6e940b7832604342b78092813b03741d14033813a056c2428045006610ac21680a502d100ce0af830b090a00cc2158c67085e0fe41fb814b026902760948485061610ac24083f907ee05940b58c67066a3a647ca800f000a0c240b6803307a6319c1a98625013a337c05b8d7882db0f4c1af83ed08e905ae242816b02b601140b4c4b1096a05a20b5c42b085a09f20b2c42b085a09f40ad8165096a12c4242804502d31a744d64165885e10ac2428134825310ac216827d085612140af81651d8a0fbc094416582b61a740d84129825233520afc481090a0c2c19a415b89021214022890082b303fc0498ad682a7364406f8ca682973a7416a800f06120d4c713412f825e299425a89a681db387470780ed19a904d666f8e1901be382a098ccd51c06004c70e412f896612c44cb412981be383a00ec8cd003a263c259812911cd049e5d0820e80d739040354109833a0422071c043020e099c122851300d2006c0478b93169203cc32381f1095212cc720805d039a3dfc0c440c3837e0c4a034c04304fe01a408b809909c63552034c1fb04fe010c06181eb17ba08a412f84611726081c323865100ba390439380e317ea01a2061c1eb0416084c0e983bd01e606dc06184a9096603840bb81c08243138c13f80991a9504466e88dd701be32fa085ccd9021603b4710410b87de3852075ccbb01be373206ec2351e5d036e1358c2881af04cc06e813081ab115c7a440cb802219d2059c04f03e61aa2043cba1003501b613580b280631b340cd401b803621a4018889b010e240410f80cf0132230c04681a91a75006e018889b043e004448283bd0036033c461806d076a1034458406d80222414018889b1812240a00dc9070036087a018c21f0196021c06b890501aa2404018890701b621a4075806d15c215cc44140d7843e033c4618271043e035c44182a90221035e0088869010e2404138821f077e39f4254816b00e2035a06ac0871202087c427810b10d2069c09083d501aa09c4154828b110607e445840d5810e24040858869120a035406d88c28243087c0658111920e00c604380308217021c10f80110222220c03680cf120e042c4614111843e004448283bd109e021c48081a101aa230c13c82930962035e19588e08037006c06540d5819e087a065c0cf1185021e199821e8063006c43480d51201006e008890504f60484018890500361c9c59284a9162e3dfc427819f110500c6482811110d20ef412d827b0bb61d7c20782971ca20a4c065868f083e12bc720864916e60be4477808702be0f4434180310c02180c29980d709ea1702088c90504b609ec08888830c1e23ba088c905077a09ec2078293160a226a085c901120a0ef413d8ee310d204444418151021606ac4278e4f0243102c44d410b84b6042a088c25b0346042e71c88ee8207109c0e640fb80e212e418b401385ce004a076c2e50025037e171801281930b8400940c384be2fc2060c05d04ad02b629280c880ff116403f40a5824a3a4a03acf1d008501be00884dc80cf0ecc2d4405d814a019c1b8805d01324134121904f025e0f5c2c783ed06663cdc56b80750b96114c07284a300de0d8400c40a580ce413411a812f077e39f4807855d00220cac793406f80ce0dc42c7836b025e413c56b83b5065e3c0c037801280bb0174033c0df01a101762c7837100ba1074061832f025e114c8268235047e019c22584930b9e079482783b50c9e3c54041c1210281019e2c7837100ba1074197812f08a6030c82782211e850176195858f01be0dc482780c3209a08fc11a8241025e3c740338083014a172c2e9856100ba3b8471e81a4814b0cbc22984930ac205ba041c58f06e208840f4832f1d66004c0ab8f951df9019e8268241046a08fc1b880c3209e04bc78e83b507ae019c0f681e70ac217141108ee1041a38f46ed81030365019e1b880c3025e163c6df805d844207842e5832f08a619c201fc043020e00fc0cc819a807f010c083807708da162c10f402184ce0ef40f881fd01e207ec34b814b0e35005e12a82528023010c1f3812504e617cc0928043065e09cc195829102fe005c00880131fe6177c73e84a90986134c013802102ae02640f28f151e3a05940b6402181060c240078ea6802f010c1f7801100860cbc009832b024a09cc1488e7d0986134c00b80a50a96174c22b8efc802f049413980431cfa134c2618da30be60cbc195829107a600440098ff30bbe005c0078f1506120e9c761833d0c62054c1698168802f010c195812507a6177c1398e7d0986134c6d1832f052200440098ff302b2005c1d3833d01f603d402e816502e6125c1208b19032e3c3c0938da8802f005c7a984db1d32061c0308dee802f004c798810b1631004609282730be60044092827309a639f2008c04307ce0494021832f04e60cac148801102fe))) (q (ReplayFast.packedGroup 6 0x860688021009604f402a819103290156010804b027604f47488055010a00340f5804501c60084025813b027a09a4061853d15f2022c03e8d6480ab0084025813b027a034a022c0ef01a201140218021009604f403140458096008409e8dc9009616c40108113027601f402a8045039a00340f584b300ee367202ac07d0042012c09d800d0a1a002c0e680771b3d012e010845901a2016c025802d0432047457a82f70136028a025c05b01a200847ed82850a12008422c811f00fe015400681eb0086026c0c6804b16c901fe0108459023e00147ed805b01a20b7433b405b804211640068f4700fe0344021805b04d605d40a88fdb029a092a02dc00d004211647a3809d0086016c6f183290479016e010845901a2003403f809d1e8e016c7dc81eb0086075c053814d065208f40718d78814f010c113802d01ad016e0068b910652016a04ec4970046123a03bc00d03d612cc0b08b0880a700340f5819b0097069c0e640458f3a15a2010c0d10042014c022802d013a16b400681eb01e2017403b80b10a12012a04ec02d03fa027417481cc813b010c083800d03d602bc08c4045804201141278219001a002c60840458042014c022805d00be091405885091abe3264095804b8336088c032804b014501160108053001a1424005850d008a36f4671812b013a09ac150822303350276006850d0016010c0c682231bf1014e14e828505061b340ca8053046200340f5809d0205014e3668053013b03840a0819a80a70ef4366819b2026014a018c0e31af5008604e80a7050a0a1c14181950062050407080b320260082059c00d03d6040c11840a7842e0274053819b02820a8413582690202012c78180a2814f1b3404ec00d03d6010c14e809d024603642188ed51696029c05282f701ae068402240a7801a048c2188491080602ea052c231024600340f581a11b4e379427780cc813b025410e819a812b010c125408f808606d4111821d01ad01f600681eb0086073c0ce822e808f010c023406d8e5a062200dc1fb012a006a02fc24503b1016e02184df047a37da025c141028e00e408040458a1a0442009ccd90b56004c710400d86660cb40ff8331001a0ccc0ca8045066600340e68301066606541dc902b0e461acc07d404582f6072402280710629003602f817700b6012c1988333033601b42948459086206bc24a811b023a001460a8215001901b6196833100b63c3c053405f865a0ccc198804b00b63c3c29580a70335016e1998331065a016c036807d00be0ccc082405f80b60cc402f8cb280fb01f407781fa80fb017c06880c5094d01b619981430461016e199804b0335013e0538f0f017d00360de8da30a56116405c807315ea070c006404b8f5a0ccc02183310096087411180b480970ccc027804b091216c40ca83bd02920384029c1fd08a207ea027c14f00d9012e19980c701b600840ca404783a2127c0ef40379c0e052c66c4035822e0de4090403397a613b437d402f925624b2015c453092e124c7ee8ef302b100a67018e1d0192383a012c5171c51008e011842f085612140178f0f004a330c6f580df1bcd0096011842f1bd200a42158431090a120419a81770616010c0178f0f085e10b42418415024604a401280eb006600ac650403382c606ec73b805a80530fbc242802f1e1e10bc014402f80461204242848307ee18ca015c0df1b1d00a62d7814b0b5500967028e1301be335a011c0250856008c09e81291b6900960918485085a10ac218810d005200940118ec51f2a00cc1a58415006a00ac7128d771b3615bc719842902c233da015c02502461054242842d085610c401480231f2a00cc762834b021a00bc1fb8e99006a00ac01b82bd0d321a8c287861f0bba113c719856f1b2a01f40738d47038e026a01bc483090a10ac01480231f2a00dc7ce8d70806f00941a18123082a1214216842b086200a40118f9500663b141a5810d07ee3a6401a842f008e00dc78a8d2c808f194c287804f1c6615bc78a812c806f00ac1a5841509fa039c2a3854f006e38cc2b78cf2806f113c05940359946325c66e8cd5006e15bc719844f0a5e013c0f9865f0cc61a6c74f86c9057a039c2a78582804704a466c84311b2e00bc0868025027a36e40c0842d1c5600ac215848109061054091805b02c6194c32b86590a1e19cc7508023009606b471481ef051e2b5c1128033013a029415e8865065606ea017cd15090612140148035005e043409e82f5086210541f7837b1a02341467f835902c6011c68d40358856345a017c0250052043409e843108561204242848307f20fdc0918c7d18f6320c02d86530a1e3a64020836d01d202dc6404025890204340148123005e12141f7842b085a3c5c218842f07ee0cac74c869d1e2a380c6c58163004a023c6a1402f886210bc21584151c163634688816300861a74678823d061600ba014c485085610bc218810d006a014c09181351bfe33246c68029056e194c28783891a21014e09e8dae806b014c1f7803480a7014c01ac485006a052e06f8e14806b00d4665812987de014e242848306f900d609e8485090600d40298f9d195d00d63298035086212142418415024604a401b8f6a82533e74650405382460434029850f0dee0db40be80e989022b5c6714035821a04f4218842b085a120424281230252) (q (ReplayFast.packedGroup 6 0x2404c800b806e3e5400c400980ea393c26f4007807e00340154001800200846ef80251c4d0016021803f00060afc0094003800200340018e65000a001c021800b001238b2005c001001a000c7328005000e010c00585190012378a005c001001a000c7328005000e010c71880098842004a003c0070a2a146c6f240079c5e145c6f04005800611a4215842d0d3a008c13e8007004e0012003c0270856010c011869d086210bc000803f1b3a382c67c8de302c200bc0d58985130d0016000803f001a00740d98089025e06ac019400387f20fdc0068045000601643068235000a049404f4005801a000c02c8b2b008a183412082350cca00240218007000200fc26f8021000900261fc83f7007e010c7f88e9907d2016a002c0050052377a003c3f71de60272002ceb30121000e01e8043001a2b5c002803f001e3af402c828d0bc2000c7878f55031e09341b1400580863d4c001c021000600340218005003e006a002c003001a2b5c0258ef30035000e02285e1007e010c1608007000a3af40018f53001200f41d34009808600fc160800907f600341a0800b06aa0162005c043007e3acc0054001807e003402180150072004400082b31d4605dc0108035007a3acc15f82c108e60fdc7328007000a3a642f08ebd000603b41d380bd066e080a000c021008600dc0088015007e00340218f55009a3d4c023800f007a3af4000850d1e6e2b5c029801f02620dd400b8da300e60d8c3054001801a005401f80431ea6015c7878011004e05f406e80511cba005c0988001003e048c78a81571a6a04fc2e28221052a354467480791a59004600a803f001a010c0168f211d2e0a3402580111e76137c58f812507ea08e40108b0d00350046021803f001a00540168f211d2e0a3400880ad1dc210d401d8021003500ee7878ed88073003401388c8803f114c04e4015802a00fc006804300763a8c01c804f1e1e064c0a2801f129900ee00a80128073010c010800a8027010c0108012802b009c006801508aa116401080490326340c4e986f102e2279a00ac00d0086027401c8045002a01242de805d001a02c448580a91ae500e600680430072124c2178021006e196c7ca8f15003100e60118063001a010c04e803f004200ec020806102ae035402a859501023c5401c808280c300fc0218f95057e00da020c043001a00fc010803b0246239c2df8221027a228404c8295008202841044041807e0034473804306d634d4673865b008234c46a48071158100ee0118ec5007604f40308d031c22277c07c89e8807700dc01d82c30766055a031c0630046010c0c2803f0042064c09e8113006e00ec1618f0302ad018e0218185001a124c217805f804200da015c40900de3f42014c26d00510006015800080b705b4000405982b2000202ac2ef0001014e06080008097024c000404981fe0002023c3d3000101161ea800080870cbc000403f8656000201ec3ed000100d61f38000806300b44c9401380260002016c0cb0229009e067800080430fbc000401b85fe0122005c10b000300040688251007900061188195001608ec00081fb001600340f58c0500d6191a005c195007a002c01085b10002006c0fb40218002010c01a800b01a200b42cf8001004200340f58043016a0264271811704fe353c69c851b1aa20ca4130400b8016000404a400b807a008402e82450162034403280551aea011464c400181a20bdc0ca800d03d6038c01f8001007a010c023802701e602140058139053a07546bc400b8062002a023c001001a07ac25881fe807f00c40058047007e066c0108b3d017d00c601882f701620f5c0238287001a00f41378dd9012e182a018c03f08f60a1c0238021001a07ac0188211167e038c6b28d751abe012c0c08cfe806300f46d1803f050e000400681eb0086014c07b80f500b203f477081bd01c635940188d6c80b300f402980f7050e09bc0bc81550156008400681eb01c635946b4851b1ad5014e000803d04de00340218177046e043c337403f807a00842d04001807a09bc0008e4f0482034410e82a08003034417b8047000200f400681eb206a00fc006850d014a007c0da400b808e00f40ca86e500d9000600082410a120bdc00681eb01c6002c1948058801700846ba4001807a368c137817300021094029800a8063008400681eb0a3235a2005c047001a1434005800d006207aa029c28703ba0a82023c0d1060a087401e800d01a207ac01680e3050a05440108bb9193235946ba8045826e066a01ec03d0086021c083403d83e213cc0fb805b00a6011c01e808b0089016e01e80d1005a01540e6800d03d6010c08381fd023202bc078405580ba017a023c043020e00340f584b30399011601e84f3001a011c0168068807b00f402281330086049c1174045807a0734010800d03d6010c0228055207e08b202ac045001a07ac0e6819d007a12cc36587230dfe07c423682650a3d011600681eb039a011401e80210086065421380e10336052410e824a809700340f5813308da023a022c1cd09e600340f58043119a07140ae84b31bc601ec0c18166807b13cc0fb8231039a00340f5819d007a0a1c02e850900be1194033827f1a7500f60e68263001a07ac021810701e212cc1de8427021203cc07081fd010a023401e81fa80430034010804500d1) (ReplayFast.packedGroup 1 0x10c0008003007e0afc0028f151ea6017a002c043000a000c01f82bf0042002a000c005008600fc00182bf001a00040168031013a001c07284a10042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23552 : (runProg 6 (evenMask 217) (s23552,get4 s23552 0) p23552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23552 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4584,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1394,Z5615,Z1394,Z1394⟩,⟨(R u113 Z2511 113),(R Z6518 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R Z7748 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1568 29),Z5813,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2667,(R (R (R Z6741 u44 44) u68 68) u71 71),Z2667,Z2667⟩,Z3575⟩,⟨⟨Z934,(R (R (R Z5294 u15 15) u79 79) u106 106),Z934,Z934⟩,⟨(R u45 Z1873 45),(R Z6036 u70 70),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2822,(R (R (R Z7094 u64 64) u71 71) u128 128),Z2822,Z2822⟩,Z3830⟩,⟨⟨Z1154,Z5442,Z1154,Z1154⟩,⟨(R u45 Z2298 45),Z6258,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,(R Z7490 u28 28),Z3018,Z3018⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4666 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1454,Z5652,Z1454,Z1454⟩,⟨(R u49 Z2528 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3331,(R (R (R Z7822 u44 44) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z512,(R (R Z5243 u15 15) u79 79),Z512,Z512⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5849 u106 106),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2714 113),(R (R Z6799 u44 44) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3639⟩,⟨⟨Z988,(R (R Z5310 u15 15) u79 79),Z988,Z988⟩,⟨Z1995,(R Z6086 u70 70),Z1995,Z1995⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7176 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3876⟩,⟨⟨Z1208,(R Z5482 u103 103),Z1208,Z1208⟩,⟨(R u109 Z2324 109),Z6382,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3046,(R (R Z7567 u28 28) u88 88),Z3046,Z3046⟩,Z4320⟩⟩,⟨⟨⟨Z88,(R (R Z5193 u15 15) u79 79),Z88,Z88⟩,⟨(R u93 Z1490 93),(R Z5726 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2576 49),(R Z6638 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5259 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1760 u106 106),(R (R Z5951 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2768,(R (R (R Z6832 u28 28) u44 44) u68 68),Z2768,Z2768⟩,Z3715⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5329,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z2133 u106 106),(R Z6132 u71 71),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2949,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2949,Z2949⟩,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R u93 Z1287 93),Z5508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2363 109),Z6436,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3088,(R (R Z7637 u28 28) u88 88),Z3088,Z3088⟩,Z4364⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5211 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1507 29),(R Z5790 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3501⟩,⟨⟨Z883,(R (R (R Z5278 u15 15) u79 79) u106 106),Z883,Z883⟩,⟨Z1821,(R Z5994 u68 68),Z1821,Z1821⟩,⟨Z2785,(R Z6878 u68 68),Z2785,Z2785⟩,Z3771⟩,⟨⟨Z1107,Z5388,Z1107,Z1107⟩,⟨Z2230,(R Z6188 u88 88),Z2230,Z2230⟩,⟨Z2987,(R (R Z7332 u28 28) u88 88),Z2987,Z2987⟩,(R (R (R Z4226 u15 15) u79 79) u106 106)⟩,⟨⟨Z1348,(R Z5563 u103 103),Z1348,Z1348⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6474 u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4604,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1407,(R Z5629 u103 103),Z1407,Z1407⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3259 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z5231 u15 15) u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1590 93),(R (R Z5820 u103 103) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2672,(R Z6755 u68 68),Z2672,Z2672⟩,Z3596⟩,⟨⟨Z954,(R (R Z5298 u15 15) u79 79),Z954,Z954⟩,⟨(R Z1920 u103 103),(R (R Z6054 u70 70) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2835,(R (R Z7116 u71 71) u88 88),Z2835,Z2835⟩,Z3848⟩,⟨⟨Z1161,(R Z5457 u106 106),Z1161,Z1161⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6278,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3028,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3028,Z3028⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1468 29),(R Z5672 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R (R (R Z7829 u44 44) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5247 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5858,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,(R (R (R Z6805 u64 64) u68 68) u128 128),Z2734,Z2734⟩,Z3645⟩,⟨⟨Z993,Z5315,Z993,Z993⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z6096 u70 70),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R u104 Z2872 104),(R Z7204 u28 28),(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z3880⟩,⟨⟨Z1216,(R Z5489 u106 106),Z1216,Z1216⟩,⟨Z2329,(R Z6402 u88 88),Z2329,Z2329⟩,⟨Z3050,(R (R Z7581 u28 28) u44 44),Z3050,Z3050⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5197 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1494 93),Z5745,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z6650 u44 44) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3452⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5264 u15 15) u79 79),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1765,(R (R Z5960 u68 68) u71 71),Z1765,Z1765⟩,⟨Z2773,(R (R (R Z6847 u64 64) u68 68) u128 128),Z2773,Z2773⟩,Z3735⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5333 u106 106),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R Z2159 u44 44),(R Z6146 u71 71),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2958,(R Z7274 u44 44),Z2958,Z2958⟩,(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z1316,Z5517,Z1316,Z1316⟩,⟨(R u45 Z2384 45),Z6444,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3098,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z3098,Z3098⟩,Z4382⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1527 93),(R Z5797 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2628,(R (R Z6688 u64 64) u128 128),Z2628,Z2628⟩,Z3528⟩,⟨⟨Z908,(R (R Z5282 u15 15) u79 79),Z908,Z908⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6010 u68 68),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2791,(R Z6912 u70 70),Z2791,Z2791⟩,Z3794⟩,⟨⟨Z1117,Z5409,Z1117,Z1117⟩,⟨Z2238,(R Z6206 u44 44),Z2238,Z2238⟩,⟨(R Z2995 u106 106),(R Z7347 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R (R Z4233 u15 15) u79 79)⟩,⟨⟨Z1355,Z5573,Z1355,Z1355⟩,⟨(R u104 Z2472 104),(R Z6484 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨(R Z3179 u64 64),(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1440,(R Z5634 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R Z7778 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5235 u15 15) u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5831 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2676,(R Z6766 u68 68),Z2676,Z2676⟩,Z3617⟩,⟨⟨Z962,(R (R Z5302 u15 15) u79 79),Z962,Z962⟩,⟨Z1943,(R Z6062 u70 70),Z1943,Z1943⟩,⟨(R Z2839 u103 103),(R (R (R Z7136 u64 64) u71 71) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3860⟩,⟨⟨(R Z1196 u88 88),Z5463,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3032,Z7536,Z3032,Z3032⟩,Z4297⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4709,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1477 29),(R Z5692 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,(R (R Z7845 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z5251 u15 15) u79 79) u106 106),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2748,(R Z6815 u68 68),Z2748,Z2748⟩,Z3672⟩,⟨⟨Z1001,(R Z5320 u106 106),Z1001,Z1001⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z6106 u71 71),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R u49 Z2901 49),(R Z7220 u44 44),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3885⟩,⟨⟨(R Z1226 u8 8),Z5496,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6410,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7599,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5202 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1498 93),(R Z5770 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2591 49),Z6658,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3458⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R (R Z5268 u15 15) u79 79),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨Z1789,(R Z5974 u68 68),Z1789,Z1789⟩,⟨Z2777,(R (R (R Z6855 u64 64) u68 68) u128 128),Z2777,Z2777⟩,Z3759⟩,⟨⟨(R u93 Z1070 93),(R Z5345 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2212 u44 44),(R Z6156 u71 71),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,Z7284,Z2965,Z2965⟩,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨(R Z1330 u28 28),Z5537,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2396 45),(R (R Z6452 u28 28) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3102,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3102,Z3102⟩,(R Z4394 u106 106)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5219 u15 15) u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1533 93),Z5803,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2648,(R (R Z6698 u64 64) u128 128),Z2648,Z2648⟩,Z3546⟩,⟨⟨Z923,(R (R (R Z5286 u15 15) u79 79) u103 103),Z923,Z923⟩,⟨(R u104 Z1849 104),(R Z6020 u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2797,(R (R (R Z7000 u64 64) u70 70) u128 128),Z2797,Z2797⟩,Z3803⟩,⟨⟨Z1139,Z5421,Z1139,Z1139⟩,⟨Z2274,Z6218,Z2274,Z2274⟩,⟨Z2999,(R Z7378 u44 44),Z2999,Z2999⟩,(R (R Z4238 u15 15) u79 79)⟩,⟨⟨Z1375,Z5580,Z1375,Z1375⟩,⟨(R u49 Z2490 49),(R Z6494 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3206 u128 128),(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4652 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1446,Z5641,Z1446,Z1446⟩,⟨(R u49 Z2524 49),Z6554,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z7790 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5239 u15 15) u79 79) u103 103),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5845 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2680,(R (R (R Z6778 u64 64) u68 68) u128 128),Z2680,Z2680⟩,Z3632⟩,⟨⟨Z983,(R (R Z5306 u15 15) u79 79),Z983,Z983⟩,⟨(R Z1950 u40 40),(R (R Z6076 u44 44) u70 70),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2847,(R (R (R Z7169 u64 64) u71 71) u128 128),Z2847,Z2847⟩,Z3868⟩,⟨⟨Z1202,(R Z5474 u106 106),Z1202,Z1202⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,(R (R Z7556 u64 64) u128 128),Z3038,Z3038⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1486 93),(R Z5717 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2556 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3375⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5255 u15 15) u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1735,Z5869,Z1735,Z1735⟩,⟨Z2754,(R (R Z6820 u68 68) u88 88),Z2754,Z2754⟩,Z3684⟩,⟨⟨Z1017,Z5325,Z1017,Z1017⟩,⟨(R u45 Z2084 45),(R (R Z6122 u71 71) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z7235 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4190 u15 15) u79 79)⟩,⟨⟨(R u29 Z1266 29),Z5501,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2337 45),Z6426,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R (R (R Z7617 u44 44) u64 64) u128 128),Z3080,Z3080⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5207 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5784,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2605 113),Z6666,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5274 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5984 u68 68) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2781,(R (R (R (R Z6868 u44 44) u64 64) u68 68) u128 128),Z2781,Z2781⟩,Z3763⟩,⟨⟨Z1095,Z5376,Z1095,Z1095⟩,⟨Z2223,Z6178,Z2223,Z2223⟩,⟨Z2976,(R Z7320 u88 88),Z2976,Z2976⟩,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z1342,Z5546,Z1342,Z1342⟩,⟨Z2435,(R Z6460 u88 88),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7667 u44 44) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4416⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5223 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1555 29),Z5807,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2652,(R (R Z6712 u64 64) u128 128),Z2652,Z2652⟩,Z3564⟩,⟨⟨Z930,(R (R (R Z5290 u15 15) u79 79) u103 103),Z930,Z930⟩,⟨(R u104 Z1856 104),(R (R Z6030 u70 70) u71 71),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2810,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2810,Z2810⟩,Z3823⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5427,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6244,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3006,(R (R Z7391 u64 64) u128 128),Z3006,Z3006⟩,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R Z1384 u28 28),(R Z5591 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2507 113),(R Z6510 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3211,Z3211⟩,(R Z4528 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4592 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1395,(R Z5626 u103 103),Z1395,Z1395⟩,⟨(R u113 Z2512 113),(R Z6520 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R Z7749 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1580 93),Z5815,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2669,(R (R Z6743 u68 68) u71 71),Z2669,Z2669⟩,Z3589⟩,⟨⟨Z936,(R (R (R Z5295 u15 15) u79 79) u106 106),Z936,Z936⟩,⟨(R u45 Z1879 45),(R Z6038 u70 70),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2828,(R (R Z7100 u44 44) u71 71),Z2828,Z2828⟩,Z3842⟩,⟨⟨Z1155,Z5448,Z1155,Z1155⟩,⟨(R u45 Z2299 45),(R Z6268 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3023,(R Z7494 u44 44),Z3023,Z3023⟩,Z4260⟩⟩,⟨⟨⟨Z35,(R Z4668 u106 106),Z35,Z35⟩,⟨Z1457,Z5654,Z1457,Z1457⟩,⟨(R u49 Z2529 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,(R Z7823 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z5244 u15 15) u79 79),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1659,(R Z5851 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2719 113),(R Z6801 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩,⟨⟨Z989,(R (R Z5311 u15 15) u79 79),Z989,Z989⟩,⟨Z1996,(R Z6088 u70 70),Z1996,Z1996⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7181 u44 44),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z3877⟩,⟨⟨Z1210,(R Z5483 u103 103),Z1210,Z1210⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,(R (R Z7571 u44 44) u88 88),Z3047,Z3047⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5194 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1491 93),(R Z5727 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2577 49),(R Z6640 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5261 u15 15) u79 79) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1761,(R (R Z5954 u68 68) u70 70),Z1761,Z1761⟩,⟨Z2769,(R (R Z6834 u28 28) u68 68),Z2769,Z2769⟩,Z3716⟩,⟨⟨(R Z1037 u88 88),Z5330,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2156,(R Z6134 u71 71),Z2156,Z2156⟩,⟨Z2950,(R Z7250 u44 44),Z2950,Z2950⟩,(R (R Z4200 u15 15) u79 79)⟩,⟨⟨(R u93 Z1293 93),Z5511,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6438,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3092,(R (R Z7638 u28 28) u88 88),Z3092,Z3092⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5212 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5792 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3503⟩,⟨⟨Z894,(R (R Z5279 u15 15) u79 79),Z894,Z894⟩,⟨Z1822,(R (R Z6004 u44 44) u68 68),Z1822,Z1822⟩,⟨Z2786,(R (R (R Z6880 u64 64) u68 68) u128 128),Z2786,Z2786⟩,Z3773⟩,⟨⟨Z1108,(R Z5400 u106 106),Z1108,Z1108⟩,⟨Z2232,(R Z6190 u28 28),Z2232,Z2232⟩,⟨Z2990,(R (R Z7336 u44 44) u88 88),Z2990,Z2990⟩,(R (R (R Z4227 u15 15) u79 79) u106 106)⟩,⟨⟨Z1349,(R Z5565 u103 103),Z1349,Z1349⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6476 u88 88),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4440 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1408,(R Z5631 u103 103),Z1408,Z1408⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z5232 u15 15) u79 79),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1592 93),(R Z5827 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2673,(R (R Z6757 u44 44) u68 68),Z2673,Z2673⟩,Z3613⟩,⟨⟨Z957,(R (R Z5299 u15 15) u79 79),Z957,Z957⟩,⟨Z1924,(R (R Z6056 u70 70) u88 88),Z1924,Z1924⟩,⟨(R Z2836 u103 103),(R (R (R (R Z7117 u64 64) u71 71) u88 88) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3854⟩,⟨⟨Z1167,Z5458,Z1167,Z1167⟩,⟨(R u109 Z2313 109),Z6280,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R Z7524 u44 44),Z3029,Z3029⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4693,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1469 29),Z5676,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,(R (R (R Z7831 u44 44) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z554,(R (R Z5248 u15 15) u79 79),Z554,Z554⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5860,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2737,(R Z6808 u68 68),Z2737,Z2737⟩,Z3649⟩,⟨⟨Z995,Z5317,Z995,Z995⟩,⟨(R u104 (R u72 Z2071 72) 104),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R u104 Z2878 104),(R Z7208 u44 44),(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z3881⟩,⟨⟨Z1219,(R Z5490 u106 106),Z1219,Z1219⟩,⟨(R u45 Z2330 45),(R Z6404 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3051,Z3051⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5198 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1495 93),Z5747,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z6652 u44 44) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3454⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5265 u15 15) u79 79),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1770,(R Z5962 u68 68),Z1770,Z1770⟩,⟨Z2774,(R (R Z6849 u44 44) u68 68),Z2774,Z2774⟩,Z3738⟩,⟨⟨Z1042,Z5335,Z1042,Z1042⟩,⟨Z2189,(R Z6150 u71 71),Z2189,Z2189⟩,⟨Z2959,(R Z7275 u44 44),Z2959,Z2959⟩,(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z1327,Z5520,Z1327,Z1327⟩,⟨(R u45 Z2385 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3099 u128 128),(R Z7643 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩,Z4384⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z5216 u15 15) u79 79),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1528 93),(R Z5798 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2645,Z6692,Z2645,Z2645⟩,Z3531⟩,⟨⟨Z920,(R (R Z5283 u15 15) u79 79),Z920,Z920⟩,⟨(R u104 Z1845 104),(R Z6012 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2793,(R (R Z6960 u28 28) u70 70),Z2793,Z2793⟩,Z3799⟩,⟨⟨Z1119,Z5410,Z1119,Z1119⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R Z2996 u106 106),(R Z7348 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1356,Z5577,Z1356,Z1356⟩,⟨(R u80 Z2474 80),(R Z6488 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3181 u64 64),(R Z7700 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4624 u103 103) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1441,(R Z5635 u106 106),Z1441,Z1441⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R Z7779 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5236 u15 15) u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5839 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2677,(R (R Z6768 u28 28) u68 68),Z2677,Z2677⟩,Z3618⟩,⟨⟨Z967,(R (R Z5303 u15 15) u79 79),Z967,Z967⟩,⟨(R Z1945 u40 40),(R Z6066 u70 70),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2840,(R (R Z7154 u44 44) u71 71),Z2840,Z2840⟩,Z3861⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z5464,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u109 Z2317 109),(R Z6354 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3033,(R Z7546 u44 44),Z3033,Z3033⟩,Z4300⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4711,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5697,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R (R Z7848 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5252 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨Z2749,(R (R (R Z6817 u64 64) u68 68) u128 128),Z2749,Z2749⟩,Z3675⟩,⟨⟨Z1002,Z5322,Z1002,Z1002⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z6114 u71 71),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R u49 Z2908 49),(R (R Z7227 u28 28) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3886⟩,⟨⟨(R Z1227 u8 8),Z5498,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z7612 u44 44),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5203 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1499 93),(R Z5772 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5270 u15 15) u79 79) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,(R Z5978 u68 68),Z1811,Z1811⟩,⟨Z2778,(R (R Z6863 u44 44) u68 68),Z2778,Z2778⟩,Z3760⟩,⟨⟨(R u93 Z1076 93),Z5347,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2217,(R Z6160 u71 71),Z2217,Z2217⟩,⟨Z2967,(R (R Z7286 u64 64) u128 128),Z2967,Z2967⟩,(R (R Z4214 u15 15) u79 79)⟩,⟨⟨(R Z1333 u28 28),Z5538,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2409 109),(R Z6454 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3103 u128 128),(R (R Z7653 u44 44) u88 88),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5220 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1535 93),Z5804,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2649,(R (R Z6700 u64 64) u128 128),Z2649,Z2649⟩,Z3547⟩,⟨⟨Z924,(R (R (R Z5287 u15 15) u79 79) u103 103),Z924,Z924⟩,⟨(R u104 Z1850 104),(R Z6024 u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2803,(R (R Z7017 u44 44) u70 70),Z2803,Z2803⟩,Z3813⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5422,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2276,Z6222,Z2276,Z2276⟩,⟨Z3002,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3002,Z3002⟩,(R (R Z4240 u15 15) u79 79)⟩,⟨⟨Z1380,Z5581,Z1380,Z1380⟩,⟨(R u49 Z2498 49),(R Z6496 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3207 u128 128),(R Z7718 u28 28),(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4656 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1448,Z5642,Z1448,Z1448⟩,⟨(R u49 Z2525 49),Z6556,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3326,(R (R Z7793 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5240 u15 15) u79 79) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5846 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2682 49),(R Z6793 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩,⟨⟨Z984,(R (R Z5307 u15 15) u79 79),Z984,Z984⟩,⟨(R u104 Z1962 104),(R Z6078 u70 70),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2853,(R (R (R Z7172 u64 64) u71 71) u128 128),Z2853,Z2853⟩,Z3873⟩,⟨⟨Z1203,Z5476,Z1203,Z1203⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,Z7558,Z3042,Z3042⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4720,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1487 93),Z5719,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2557 113),(R Z6630 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5256 u15 15) u79 79),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1736,Z5871,Z1736,Z1736⟩,⟨Z2757,(R (R (R Z6822 u44 44) u68 68) u88 88),Z2757,Z2757⟩,Z3697⟩,⟨⟨Z1019,Z5326,Z1019,Z1019⟩,⟨Z2107,(R (R Z6124 u71 71) u88 88),Z2107,Z2107⟩,⟨Z2942,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2942,Z2942⟩,(R (R Z4192 u15 15) u79 79)⟩,⟨⟨Z1278,Z5503,Z1278,Z1278⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6428,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3082,(R (R Z7622 u64 64) u128 128),Z3082,Z3082⟩,Z4358⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5208 u15 15) u79 79),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1504 29),Z5785,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5275 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R (R Z5988 u28 28) u68 68),Z1815,Z1815⟩,⟨Z2782,(R (R (R Z6873 u64 64) u68 68) u128 128),Z2782,Z2782⟩,Z3764⟩,⟨⟨Z1096,Z5377,Z1096,Z1096⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨Z2979,(R Z7321 u28 28),Z2979,Z2979⟩,(R (R (R Z4222 u15 15) u79 79) u103 103)⟩,⟨⟨Z1343,Z5549,Z1343,Z1343⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z6468 u44 44) u88 88),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7668 u44 44) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4417⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5224 u15 15) u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1557 29),Z5808,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2653,(R (R Z6734 u68 68) u71 71),Z2653,Z2653⟩,Z3566⟩,⟨⟨Z931,(R (R (R Z5291 u15 15) u79 79) u103 103),Z931,Z931⟩,⟨Z1858,(R (R Z6032 u70 70) u71 71),Z1858,Z1858⟩,⟨Z2815,(R (R (R Z7033 u64 64) u70 70) u128 128),Z2815,Z2815⟩,Z3826⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5434,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2293 u76 76),(R Z6246 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3009,(R (R Z7394 u64 64) u128 128),Z3009,Z3009⟩,(R (R Z4248 u15 15) u79 79)⟩,⟨⟨(R Z1385 u28 28),(R Z5601 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2508 113),(R Z6512 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3228,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3228,Z3228⟩,Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4596 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1396,(R Z5627 u103 103),Z1396,Z1396⟩,⟨(R u113 Z2513 113),(R (R (R Z6530 u28 28) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R Z7751 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z459,(R (R Z5229 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1581 93),Z5816,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2670,(R Z6750 u68 68),Z2670,Z2670⟩,Z3591⟩,⟨⟨Z941,(R (R (R Z5296 u15 15) u79 79) u106 106),Z941,Z941⟩,⟨(R u109 Z1905 109),(R Z6046 u70 70),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,(R (R (R Z7106 u64 64) u71 71) u128 128),Z2831,Z2831⟩,Z3843⟩,⟨⟨Z1156,Z5454,Z1156,Z1156⟩,⟨(R u45 Z2300 45),Z6270,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3025,(R (R Z7500 u64 64) u128 128),Z3025,Z3025⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4670 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1462 u76 76),Z5670,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2530 49),(R Z6574 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3335,(R Z7824 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z5245 u15 15) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),(R Z6802 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3642⟩,⟨⟨Z990,(R (R Z5312 u15 15) u79 79),Z990,Z990⟩,⟨(R Z1998 u40 40),(R Z6090 u70 70),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2867,(R (R Z7187 u64 64) u128 128),Z2867,Z2867⟩,Z3878⟩,⟨⟨Z1212,(R Z5484 u103 103),Z1212,Z1212⟩,⟨(R u109 Z2326 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3048,(R Z7576 u88 88),Z3048,Z3048⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5195 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1492 93),(R Z5732 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2578 49),(R Z6644 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3437⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5262 u15 15) u79 79),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1762 u106 106),(R (R Z5956 u68 68) u70 70),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2770,(R (R (R (R Z6838 u28 28) u64 64) u68 68) u128 128),Z2770,Z2770⟩,Z3722⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5331,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z2157 u44 44),(R Z6136 u71 71),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2952,(R Z7272 u44 44),Z2952,Z2952⟩,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z1304,(R Z5513 u103 103),Z1304,Z1304⟩,⟨Z2382,Z6440,Z2382,Z2382⟩,⟨Z3093,(R (R Z7640 u28 28) u88 88),Z3093,Z3093⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5213 u15 15) u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1509 29),(R Z5794 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩,⟨⟨Z906,(R (R Z5280 u15 15) u79 79),Z906,Z906⟩,⟨Z1828,(R Z6006 u68 68),Z1828,Z1828⟩,⟨Z2787,(R (R Z6906 u28 28) u70 70),Z2787,Z2787⟩,Z3774⟩,⟨⟨Z1111,(R Z5402 u106 106),Z1111,Z1111⟩,⟨Z2236,Z6194,Z2236,Z2236⟩,⟨(R Z2993 u106 106),(R (R (R Z7342 u64 64) u88 88) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨Z1353,(R Z5567 u106 106),Z1353,Z1353⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6478 u88 88),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4612,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1409,(R Z5632 u106 106),Z1409,Z1409⟩,⟨(R u113 Z2517 113),(R Z6542 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),(R Z7776 u44 44),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z5233 u15 15) u79 79),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1594 93),(R Z5828 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2674,(R Z6759 u68 68),Z2674,Z2674⟩,Z3614⟩,⟨⟨Z959,(R (R Z5300 u15 15) u79 79),Z959,Z959⟩,⟨Z1930,(R (R Z6058 u28 28) u70 70),Z1930,Z1930⟩,⟨(R Z2837 u103 103),(R (R (R Z7121 u28 28) u44 44) u71 71),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3855⟩,⟨⟨Z1170,Z5459,Z1170,Z1170⟩,⟨(R u109 Z2314 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3030,(R (R Z7530 u64 64) u128 128),Z3030,Z3030⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1472 29),(R Z5683 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,(R (R Z7836 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5249 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5863,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2742,(R Z6809 u68 68),Z2742,Z2742⟩,Z3651⟩,⟨⟨Z996,Z5318,Z996,Z996⟩,⟨(R u104 (R u72 Z2072 72) 104),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7210,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z3882⟩,⟨⟨(R Z1222 u8 8),(R Z5492 u106 106),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 Z2331 45),(R Z6406 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,(R Z7590 u44 44),Z3052,Z3052⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5199 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1496 93),Z5748,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2589 49),Z6654,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3455⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5266 u15 15) u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1782,(R Z5964 u68 68),Z1782,Z1782⟩,⟨Z2775,(R Z6851 u68 68),Z2775,Z2775⟩,Z3756⟩,⟨⟨(R u29 Z1044 29),Z5336,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2203,(R Z6152 u71 71),Z2203,Z2203⟩,⟨Z2961,(R (R (R Z7277 u44 44) u64 64) u128 128),Z2961,Z2961⟩,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R Z1328 u28 28),(R Z5524 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2393 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3100 u128 128),(R (R Z7645 u44 44) u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4388⟩⟩,⟨⟨⟨(R u14 Z264 14),(R (R Z5217 u15 15) u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1530 93),(R Z5799 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2646,Z6694,Z2646,Z2646⟩,Z3536⟩,⟨⟨Z921,(R (R Z5284 u15 15) u79 79),Z921,Z921⟩,⟨Z1846,(R Z6014 u68 68),Z1846,Z1846⟩,⟨Z2795,(R (R Z6977 u70 70) u88 88),Z2795,Z2795⟩,Z3800⟩,⟨⟨Z1120,Z5411,Z1120,Z1120⟩,⟨Z2240,Z6212,Z2240,Z2240⟩,⟨(R Z2997 u106 106),(R Z7349 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z1358,Z5578,Z1358,Z1358⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3182 u64 64),(R (R Z7712 u28 28) u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4632 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1443,Z5638,Z1443,Z1443⟩,⟨Z2522,Z6550,Z2522,Z2522⟩,⟨Z3319,(R (R (R Z7781 u44 44) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5237 u15 15) u79 79),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5842 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2678,(R Z6770 u68 68),Z2678,Z2678⟩,Z3619⟩,⟨⟨Z968,(R (R Z5304 u15 15) u79 79),Z968,Z968⟩,⟨(R Z1947 u40 40),(R Z6068 u70 70),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2841,(R (R (R (R Z7157 u44 44) u64 64) u71 71) u128 128),Z2841,Z2841⟩,Z3864⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z5471,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u109 Z2318 109),(R Z6358 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3035,(R Z7547 u44 44),Z3035,Z3035⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1484 93),Z5700,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3359⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5253 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1723,Z5867,Z1723,Z1723⟩,⟨Z2750,(R (R (R Z6818 u28 28) u68 68) u88 88),Z2750,Z2750⟩,Z3677⟩,⟨⟨Z1005,Z5323,Z1005,Z1005⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z6118 u71 71),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u113 Z2921 113),(R (R Z7231 u44 44) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3914⟩,⟨⟨Z1254,Z5499,Z1254,Z1254⟩,⟨(R u45 Z2335 45),Z6414,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7613 u44 44),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5204 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1501 29),Z5779,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2603 113),Z6662,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5272 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R Z5980 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2779,(R (R Z6864 u44 44) u68 68),Z2779,Z2779⟩,Z3761⟩,⟨⟨(R u93 Z1077 93),Z5353,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2218,(R (R (R Z6166 u64 64) u71 71) u128 128),Z2218,Z2218⟩,⟨Z2970,(R (R Z7291 u64 64) u128 128),Z2970,Z2970⟩,(R (R Z4216 u15 15) u79 79)⟩,⟨⟨Z1335,Z5542,Z1335,Z1335⟩,⟨(R u109 Z2411 109),(R Z6456 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3104 u128 128),(R Z7654 u88 88),(R Z3104 u128 128),(R Z3104 u128 128)⟩,Z4407⟩⟩,⟨⟨⟨Z316,(R (R Z5221 u15 15) u79 79),Z316,Z316⟩,⟨Z1553,Z5805,Z1553,Z1553⟩,⟨Z2650,(R (R Z6706 u64 64) u128 128),Z2650,Z2650⟩,Z3550⟩,⟨⟨Z926,(R (R (R Z5288 u15 15) u79 79) u103 103),Z926,Z926⟩,⟨Z1852,(R (R (R Z6026 u64 64) u68 68) u128 128),Z1852,Z1852⟩,⟨Z2804,(R (R (R (R Z7021 u44 44) u64 64) u70 70) u128 128),Z2804,Z2804⟩,Z3816⟩,⟨⟨(R Z1143 u88 88),(R Z5423 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2285,(R (R Z6232 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3003,(R (R Z7387 u64 64) u128 128),Z3003,Z3003⟩,(R (R Z4242 u15 15) u79 79)⟩,⟨⟨(R Z1382 u28 28),Z5582,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2505 49),(R Z6498 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4660 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1450,Z5644,Z1450,Z1450⟩,⟨(R u49 Z2526 49),Z6560,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3327,(R Z7818 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5241 u15 15) u79 79),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u80 Z1638 80),(R Z5847 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2705,(R (R Z6795 u28 28) u68 68),Z2705,Z2705⟩,Z3635⟩,⟨⟨Z985,(R (R Z5308 u15 15) u79 79),Z985,Z985⟩,⟨(R Z1975 u70 70),(R Z6080 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7174,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z3874⟩,⟨⟨Z1205,Z5477,Z1205,Z1205⟩,⟨(R u109 Z2322 109),(R Z6374 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,(R (R Z7560 u64 64) u128 128),Z3043,Z3043⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1488 93),Z5721,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2558 113),(R Z6632 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3385⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5257 u15 15) u79 79),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1737,(R Z5879 u70 70),Z1737,Z1737⟩,⟨Z2762,(R (R Z6823 u68 68) u88 88),Z2762,Z2762⟩,Z3708⟩,⟨⟨Z1024,Z5327,Z1024,Z1024⟩,⟨(R u109 Z2121 109),(R (R Z6126 u28 28) u71 71),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R Z7241 u28 28) u44 44),Z2946,Z2946⟩,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R u93 Z1281 93),Z5505,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6430,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3086,(R (R Z7629 u64 64) u128 128),Z3086,Z3086⟩,Z4360⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5209 u15 15) u79 79),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u29 Z1505 29),Z5787,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2613 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5276 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5990 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2783,(R Z6875 u68 68),Z2783,Z2783⟩,Z3765⟩,⟨⟨Z1101,Z5378,Z1101,Z1101⟩,⟨Z2225,Z6184,Z2225,Z2225⟩,⟨Z2983,Z7323,Z2983,Z2983⟩,(R (R (R Z4224 u15 15) u79 79) u103 103)⟩,⟨⟨Z1344,(R Z5561 u103 103),Z1344,Z1344⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6470 u88 88),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7669 u44 44) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5225 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1564 29),Z5809,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2659,(R (R Z6735 u68 68) u71 71),Z2659,Z2659⟩,Z3569⟩,⟨⟨Z932,(R (R (R Z5292 u15 15) u79 79) u106 106),Z932,Z932⟩,⟨(R u104 Z1861 104),(R Z6034 u70 70),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2817,(R (R Z7057 u28 28) u71 71),Z2817,Z2817⟩,Z3827⟩,⟨⟨Z1148,(R Z5436 u106 106),Z1148,Z1148⟩,⟨(R (R Z2294 u76 76) u106 106),Z6254,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3011,(R (R Z7397 u64 64) u128 128),Z3011,Z3011⟩,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨Z1390,Z5602,Z1390,Z1390⟩,⟨(R u113 Z2509 113),(R Z6514 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7734 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4564 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1406,(R Z5628 u103 103),Z1406,Z1406⟩,⟨(R u113 Z2514 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z7753 u44 44) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z5230 u15 15) u79 79),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1583 93),(R (R Z5818 u103 103) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2671,(R Z6751 u68 68),Z2671,Z2671⟩,Z3595⟩,⟨⟨Z953,(R (R (R Z5297 u15 15) u79 79) u106 106),Z953,Z953⟩,⟨(R u109 Z1917 109),(R Z6050 u70 70),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2834 u103 103),(R (R (R Z7111 u44 44) u71 71) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3847⟩,⟨⟨Z1158,Z5455,Z1158,Z1158⟩,⟨(R u45 Z2302 45),Z6272,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3026,(R (R Z7501 u28 28) u88 88),Z3026,Z3026⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1463 u76 76),Z5671,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2531 49),(R Z6576 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R (R (R Z7826 u44 44) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z5246 u15 15) u79 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,(R Z6803 u68 68),Z2731,Z2731⟩,Z3644⟩,⟨⟨Z992,Z5313,Z992,Z992⟩,⟨(R Z2001 u40 40),(R Z6092 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2869 104),(R Z7203 u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z3879⟩,⟨⟨Z1214,(R Z5486 u103 103),Z1214,Z1214⟩,⟨(R u109 Z2328 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3049,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3049,Z3049⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5196 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1493 93),Z5742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2579 49),(R Z6646 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5263 u15 15) u79 79),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1763 u106 106),(R (R Z5958 u68 68) u71 71),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2771,(R (R Z6841 u44 44) u68 68),Z2771,Z2771⟩,Z3733⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5332 u103 103),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z2158 u44 44),(R (R Z6142 u44 44) u71 71),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2956,(R Z7273 u44 44),Z2956,Z2956⟩,(R (R Z4204 u15 15) u79 79)⟩,⟨⟨Z1307,Z5516,Z1307,Z1307⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3094,(R (R Z7641 u28 28) u88 88),Z3094,Z3094⟩,Z4374⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R (R Z5214 u15 15) u79 79) u103 103),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5796 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2626,(R (R Z6686 u64 64) u128 128),Z2626,Z2626⟩,Z3506⟩,⟨⟨Z907,(R (R Z5281 u15 15) u79 79),Z907,Z907⟩,⟨Z1834,(R Z6008 u68 68),Z1834,Z1834⟩,⟨Z2790,(R (R Z6910 u44 44) u70 70),Z2790,Z2790⟩,Z3793⟩,⟨⟨Z1114,Z5408,Z1114,Z1114⟩,⟨Z2237,Z6198,Z2237,Z2237⟩,⟨Z2994,(R (R Z7346 u28 28) u44 44),Z2994,Z2994⟩,(R (R Z4232 u15 15) u79 79)⟩,⟨⟨Z1354,(R Z5568 u106 106),Z1354,Z1354⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z6480 u88 88),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3158,(R Z7692 u28 28),Z3158,Z3158⟩,(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1412,(R Z5633 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R Z6544 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,(R Z7777 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z5234 u15 15) u79 79),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1606,(R Z5830 u103 103),Z1606,Z1606⟩,⟨Z2675,(R Z6760 u68 68),Z2675,Z2675⟩,Z3615⟩,⟨⟨Z960,(R (R Z5301 u15 15) u79 79),Z960,Z960⟩,⟨Z1931,(R (R Z6060 u28 28) u70 70),Z1931,Z1931⟩,⟨(R Z2838 u103 103),(R (R Z7126 u28 28) u71 71),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3857⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z5460,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u109 Z2315 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3031,(R Z7532 u44 44),Z3031,Z3031⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1473 29),(R Z5688 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,(R (R Z7839 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z5250 u15 15) u79 79) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2743,(R (R Z6811 u44 44) u68 68),Z2743,Z2743⟩,Z3656⟩,⟨⟨Z999,(R Z5319 u103 103),Z999,Z999⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z6102 u71 71),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u49 Z2895 49),(R Z7216 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3883⟩,⟨⟨(R Z1224 u8 8),(R Z5493 u106 106),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2332 45),(R Z6408 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3054,(R (R Z7596 u64 64) u128 128),Z3054,Z3054⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5201 u15 15) u79 79) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1497 93),Z5752,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2590 49),Z6656,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3456⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5267 u15 15) u79 79),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1788,(R Z5968 u68 68),Z1788,Z1788⟩,⟨Z2776,(R Z6853 u68 68),Z2776,Z2776⟩,Z3758⟩,⟨⟨(R u29 Z1057 29),Z5339,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2209,(R Z6154 u71 71),Z2209,Z2209⟩,⟨Z2962,Z7280,Z2962,Z2962⟩,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R Z1329 u28 28),Z5528,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2394 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3101 u128 128),(R Z7646 u88 88),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u14 Z265 14),(R (R Z5218 u15 15) u79 79),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1531 93),(R Z5801 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2647,Z6696,Z2647,Z2647⟩,Z3545⟩,⟨⟨Z922,(R (R (R (R Z5285 u15 15) u79 79) u103 103) u106 106),Z922,Z922⟩,⟨Z1847,(R Z6016 u68 68),Z1847,Z1847⟩,⟨Z2796,(R (R Z6987 u28 28) u70 70),Z2796,Z2796⟩,Z3801⟩,⟨⟨Z1128,Z5413,Z1128,Z1128⟩,⟨Z2241,Z6216,Z2241,Z2241⟩,⟨(R Z2998 u106 106),(R (R (R Z7352 u28 28) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z1360,Z5579,Z1360,Z1360⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R Z3205 u128 128),(R (R Z7714 u28 28) u44 44),(R Z3205 u128 128),(R Z3205 u128 128)⟩,(R Z4486 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4636 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1444,Z5639,Z1444,Z1444⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R (R Z7786 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5238 u15 15) u79 79),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5844 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2679,(R Z6774 u68 68),Z2679,Z2679⟩,Z3620⟩,⟨⟨Z972,(R (R Z5305 u15 15) u79 79),Z972,Z972⟩,⟨(R Z1948 u40 40),(R (R Z6074 u44 44) u70 70),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2844,(R (R (R Z7166 u64 64) u71 71) u128 128),Z2844,Z2844⟩,Z3866⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5473 u103 103),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u109 Z2319 109),Z6362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3037,Z3037⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1485 93),Z5701,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2555 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3373⟩,⟨⟨(R u12 Z567 12),(R (R Z5254 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1733,Z5868,Z1733,Z1733⟩,⟨Z2751,(R (R Z6819 u68 68) u88 88),Z2751,Z2751⟩,Z3680⟩,⟨⟨Z1008,Z5324,Z1008,Z1008⟩,⟨Z2083,(R Z6120 u71 71),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7234 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3958⟩,⟨⟨(R u29 Z1255 29),Z5500,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6424 u44 44),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7614 u44 44),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5206 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1502 29),Z5780,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2604 113),Z6664,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5273 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z5982 u68 68) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2780,(R (R Z6866 u44 44) u68 68),Z2780,Z2780⟩,Z3762⟩,⟨⟨(R u93 Z1083 93),(R Z5356 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2220,(R (R (R Z6168 u64 64) u71 71) u128 128),Z2220,Z2220⟩,⟨Z2973,(R Z7308 u88 88),Z2973,Z2973⟩,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨Z1337,(R Z5543 u103 103),Z1337,Z1337⟩,⟨(R u109 Z2420 109),(R Z6458 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3105,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3105,Z3105⟩,Z4408⟩⟩,⟨⟨⟨Z319,(R (R Z5222 u15 15) u79 79),Z319,Z319⟩,⟨(R u29 Z1554 29),Z5806,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2651,(R (R Z6708 u64 64) u128 128),Z2651,Z2651⟩,Z3559⟩,⟨⟨Z927,(R (R (R Z5289 u15 15) u79 79) u103 103),Z927,Z927⟩,⟨(R u104 Z1855 104),(R (R (R Z6028 u64 64) u68 68) u128 128),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2807,(R Z7028 u70 70),Z2807,Z2807⟩,Z3821⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5426,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6238,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3005,Z7389,Z3005,Z3005⟩,(R (R Z4245 u15 15) u79 79)⟩,⟨⟨(R Z1383 u28 28),Z5583,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2506 113),(R (R Z6506 u28 28) u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3209,Z3209⟩,(R Z4526 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4662 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1452,Z5645,Z1452,Z1452⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,(R Z7819 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5242 u15 15) u79 79),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u80 Z1644 80),(R Z5848 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2708 113),(R Z6797 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩,⟨⟨Z986,(R (R Z5309 u15 15) u79 79),Z986,Z986⟩,⟨Z1990,(R Z6082 u70 70),Z1990,Z1990⟩,⟨(R Z2862 u64 64),Z7175,(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3875⟩,⟨⟨Z1206,Z5480,Z1206,Z1206⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,(R (R Z7563 u64 64) u128 128),Z3044,Z3044⟩,Z4318⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4732,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u93 Z1489 93),Z5722,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2575,(R Z6636 u44 44),Z2575,Z2575⟩,Z3432⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5258 u15 15) u79 79),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1759 u106 106),(R Z5883 u71 71),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2764,(R (R (R (R Z6828 u64 64) u68 68) u88 88) u128 128),Z2764,Z2764⟩,Z3710⟩,⟨⟨Z1030,Z5328,Z1030,Z1030⟩,⟨(R u109 Z2122 109),(R Z6130 u71 71),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2947,(R Z7244 u28 28),Z2947,Z2947⟩,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R u93 Z1286 93),Z5507,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2358 109),Z6434,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3087,Z3087⟩,Z4362⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5210 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5788,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2614 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5992 u68 68),Z1818,Z1818⟩,⟨Z2784,(R (R (R Z6877 u64 64) u68 68) u128 128),Z2784,Z2784⟩,Z3767⟩,⟨⟨Z1105,Z5381,Z1105,Z1105⟩,⟨Z2229,(R Z6186 u88 88),Z2229,Z2229⟩,⟨Z2985,(R (R Z7331 u64 64) u128 128),Z2985,Z2985⟩,(R (R (R Z4225 u15 15) u79 79) u106 106)⟩,⟨⟨Z1347,(R Z5562 u103 103),Z1347,Z1347⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6472 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5226 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1566 29),Z5811,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2665,(R (R Z6738 u68 68) u71 71),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z933,(R (R (R Z5293 u15 15) u79 79) u106 106),Z933,Z933⟩,⟨(R Z1868 u68 68),(R Z6035 u70 70),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2818,(R (R (R Z7067 u64 64) u71 71) u128 128),Z2818,Z2818⟩,Z3829⟩,⟨⟨Z1149,Z5437,Z1149,Z1149⟩,⟨(R u45 Z2297 45),Z6256,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3017,(R Z7489 u88 88),Z3017,Z3017⟩,(R (R Z4252 u15 15) u79 79)⟩,⟨⟨Z1393,Z5603,Z1393,Z1393⟩,⟨(R u113 Z2510 113),(R Z6516 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3233 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4573⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23552 ok23552)
