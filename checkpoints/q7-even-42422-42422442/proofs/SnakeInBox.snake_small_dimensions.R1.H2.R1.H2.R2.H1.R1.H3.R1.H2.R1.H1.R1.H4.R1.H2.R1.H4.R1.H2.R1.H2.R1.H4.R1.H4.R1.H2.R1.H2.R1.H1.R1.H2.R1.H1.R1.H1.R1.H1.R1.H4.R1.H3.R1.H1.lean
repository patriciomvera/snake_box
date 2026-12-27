import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s14736 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138003205521488) (lf 90119) (lf 90119)) (lf 96218744414351) (lf 1663131) (lf 6420223621556246741008)) (node (node (lf 11476787339) (lf 6789140486433576091660) (lf 11476787339) (lf 11476787339)) (lf 9076653869361651925158) (lf 7986798631) (lf 98966515908636)) (node (node (lf 99516339626131) (lf 17181884534) (lf 99516339626131) (lf 99516339626131)) (lf 12953575599) (lf 1135041812513980628) (lf 1130531058946473992)) (node (lf 10847144912193109426215) (lf 6510223377) (lf 3309861) (lf 16846094424))) (node (node (node (lf 2483134469) (lf 1130537662861443182) (lf 2483134469) (lf 2483134469)) (lf 4362444841) (lf 1810589) (lf 9298023783451228373008)) (node (node (lf 11610988677) (lf 17181032462) (lf 11610988677) (lf 11610988677)) (lf 106115288703145) (lf 15638241449) (lf 123155906297886)) (node (node (lf 10256777044238822162438) (lf 891813886658396216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 125358554259588) (lf 7852466233) (lf 1130522263121756172)) (node (lf 2751782949) (lf 9003002018649834406084) (lf 3408193) (lf 1130534359360454692))) (node (node (node (lf 1006706695) (lf 118756383326216) (lf 1006706695) (lf 1006706695)) (lf 64325255864341) (lf 1585320401323098192) (lf 95669054717996)) (node (node (lf 96217938911367) (lf 118758396592166) (lf 96217938911367) (lf 96217938911367)) (lf 1466523) (lf 16980484325) (lf 9298113870836938735660)) (node (lf 10478164998020038606868) (lf 5973270537) (lf 17249050817) (lf 1044920335231418382)) (node (lf 128105521160357) (lf 135804250415255) (lf 3285391) (lf 1130538757541249062))) (node (node (node (lf 11208417415) (lf 9002893888271801679880) (lf 11208417415) (lf 11208417415)) (lf 6936804533563976614036) (lf 7852564517) (lf 1572928)) (node (node (lf 5435957261) (lf 17181491270) (lf 5435957261) (lf 5435957261)) (lf 12953559221) (lf 16443662547) (lf 698136016694919176)) (node (lf 8191210140077751713934) (lf 13624713357) (lf 3162383) (lf 85222218137622)) (node (lf 7315234853) (lf 15034163412) (lf 95667175669776) (lf 1130533261996294212)))) (node (node (node (node (lf 1138821) (lf 130852286480464) (lf 1138821) (lf 1138821)) (lf 855780147877691534) (lf 6510321693) (lf 6420241635954756255760)) (node (node (lf 9887652990688889487364) (lf 747674509326467084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 9076653868811560468630) (lf 15638257863) (lf 116558702215196)) (node (node (lf 117108525670533) (lf 8560181053094384680996) (lf 117108525670533) (lf 117108525670533)) (lf 12819226783) (lf 2023543) (lf 1130537656016338952)) (node (lf 100617059377319) (lf 16309199059) (lf 3260711) (lf 16510050422))) (node (node (node (lf 9463472261) (lf 7231754255613330292744) (lf 9463472261) (lf 9463472261)) (lf 1369129474180087848) (lf 6510338079) (lf 138548129792016)) (node (node (lf 25840603766799) (lf 108861718052886) (lf 25840603766799) (lf 25840603766799)) (lf 516147) (lf 9224444023324234301610) (lf 7895981175048344272936)) (node (node (lf 118208171532423) (lf 1107986671322398776) (lf 118208171532423) (lf 118208171532423)) (lf 14362927238) (lf 1024123) (lf 1130538755796418572)) (node (lf 3825541157) (lf 1761367) (lf 3293509) (lf 1130504672680280102))) (node (node (node (lf 1543626759) (lf 7305649318299359805448) (lf 1543626759) (lf 1543626759)) (lf 93091568025198314593222676) (lf 140752589668568) (lf 1409068)) (node (node (lf 783713206245908618) (lf 118759604551736) (lf 783713206245908618) (lf 783713206245908618)) (lf 2056347) (lf 131407344877742) (lf 100067235512366)) (node (lf 990895282651873420) (lf 5436383241) (lf 3162371) (lf 1130538755930636302)) (node (lf 1044936279962468516) (lf 9076770979996205891734) (lf 3187075) (lf 101165472284728))) (node (node (node (lf 9740061023700435124228) (lf 972852292208951304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1499191) (lf 15638241477) (lf 138552827412566)) (node (node (lf 79724123619464) (lf 16375513168) (lf 79724123619464) (lf 79724123619464)) (lf 12685058221) (lf 9224480056519836713138) (lf 738675560167014408)) (node (lf 10773348927599102173188) (lf 15906414733) (lf 3375389) (lf 11007123492)) (node (lf 130303739076749) (lf 1827037) (lf 138548129792016) (lf 1130538759554515012)))) (node (node (node (node (lf 1204363) (lf 135250333057104) (lf 1204363) (lf 1204363)) (lf 1071961176664227982) (lf 15101305045) (lf 7084333429808762830864)) (node (node (lf 11610988683) (lf 7305793435686459179020) (lf 11610988683) (lf 11610988683)) (lf 4362543159) (lf 16040911015) (lf 6420223629252828135454)) (node (node (lf 954848892909928580) (lf 1153055656032239652) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115624304824) (lf 135805928128694) (lf 10403020812)) (node (lf 127005875314855) (lf 16309182611) (lf 3211569) (lf 747687708499165220))) (node (node (node (lf 10000375941) (lf 7305577260705321746440) (lf 10000375941) (lf 10000375941)) (lf 3691421747) (lf 15101321375) (lf 98966515908636)) (node (node (lf 3154370575) (lf 7305658333195195957270) (lf 3154370575) (lf 3154370575)) (lf 1548459) (lf 15906726061) (lf 105564391079976)) (node (node (lf 963870385950048390) (lf 1153030369411907652) (lf 963870385950048390) (lf 963870385950048390)) (lf 5436399685) (lf 2072701) (lf 1130494775464869902)) (node (lf 7046766601) (lf 65426781003847) (lf 3318163) (lf 91269867634726))) (node (node (node (lf 4765048839) (lf 747672310303211528) (lf 4765048839) (lf 4765048839)) (lf 134702322573477) (lf 1925349) (lf 105565196386356)) (node (node (lf 9346855575561) (lf 13153992772) (lf 9346855575561) (lf 9346855575561)) (lf 4362575901) (lf 17248919785) (lf 105565196386356)) (node (lf 10551960982613777399830) (lf 7047159889) (lf 3449251) (lf 1130512368053829652)) (node (lf 11745468587) (lf 53332287348821) (lf 3416479) (lf 1130537659237564472))) (node (node (node (lf 79174032212100) (lf 1107960283043332104) (lf 79174032212100) (lf 79174032212100)) (lf 101717107957927) (lf 15906676901) (lf 6641539521041959993372)) (node (node (lf 1543675923) (lf 129756868477016) (lf 1543675923) (lf 1543675923)) (lf 16980091053) (lf 7852433461) (lf 882790748243132424)) (node (lf 99517413499013) (lf 129757137682572) (lf 3522845) (lf 12349300792)) (node (lf 1062952877763674252) (lf 1827027) (lf 7084252365015470014480) (lf 1130522267014070342)))) (node (node (node (node (lf 1409359877) (lf 1130538760896692312) (lf 1409359877) (lf 1409359877)) (lf 3154485265) (lf 1810645) (lf 7084360451406527102992)) (node (node (lf 95118293082253) (lf 8707836057283482812428) (lf 95118293082253) (lf 95118293082253)) (lf 4362543145) (lf 9076870068535266164902) (lf 7822203200455068467230)) (node (node (lf 1237015) (lf 1153049059096592422) (lf 1237015) (lf 1237015)) (lf 140750441906360) (lf 7986815065) (lf 1130512367516958732)) (node (lf 1035923583082487942) (lf 134704738771141) (lf 3391803) (lf 1130512369127571492))) (node (node (node (lf 13221666949) (lf 101164197019656) (lf 13221666949) (lf 13221666949)) (lf 1089971177462849682) (lf 12986944728738600517712) (lf 1294366)) (node (node (lf 87420906365063) (lf 118758262374436) (lf 87420906365063) (lf 87420906365063)) (lf 1564843) (lf 15906676909) (lf 9297942734051098345516)) (node (node (lf 1286299) (lf 1153040265150922822) (lf 1286299) (lf 1286299)) (lf 5973352519) (lf 9445872513900345000124) (lf 1130512367651176462)) (node (lf 101716168335497) (lf 135804653084887) (lf 3514795) (lf 1130531060959739942))) (node (node (node (lf 13355786375) (lf 828737103596027912) (lf 13355786375) (lf 13355786375)) (lf 101716973625493) (lf 7047258181) (lf 105565330604086)) (node (node (lf 44531361898505) (lf 13288210502) (lf 44531361898505) (lf 44531361898505)) (lf 8389107765) (lf 17181802728) (lf 138552693194836)) (node (lf 855771350710796430) (lf 1663051) (lf 3211529) (lf 747682760361295894)) (node (lf 15772016811) (lf 123709622509781) (lf 3383707) (lf 107762542051396))) (node (node (node (lf 92368641532036) (lf 108861046964236) (lf 92368641532036) (lf 92368641532036)) (lf 135802505339063) (lf 7449944167) (lf 9297933718055750565916)) (node (node (lf 7748434236364146507923) (lf 135255500439656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362592287) (lf 134706483601589) (lf 85221278613512)) (node (lf 1026919682362613892) (lf 7449747471) (lf 3178789) (lf 1269840)) (node (lf 3154436111) (lf 1728715) (lf 6715326490739862650896) (lf 1071965573368102982))))) (node (node (node (node (node (lf 155659) (lf 127553751547984) (lf 155659) (lf 155659)) (lf 131403384971431) (lf 9224371956932425629850) (lf 6641584550441164013584)) (node (node (lf 7453250302387237781643) (lf 7305649320498383061004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9076653869361651925142) (lf 6912794663) (lf 9298023790048298139676)) (node (node (lf 117108525670547) (lf 8707691955289546227748) (lf 117108525670547) (lf 117108525670547)) (lf 12953575583) (lf 1135041812513980596) (lf 1130533257969762312)) (node (lf 10847144907794660253702) (lf 6510223377) (lf 3162407) (lf 15570526312))) (node (node (node (lf 2483200005) (lf 1130538762373087342) (lf 2483200005) (lf 2483200005)) (lf 3020234769) (lf 16980353181) (lf 105562780467216)) (node (node (lf 11611119757) (lf 972855590743834638) (lf 11611119757) (lf 11611119757)) (lf 105565532897460) (lf 128108541542568) (lf 138549069316126)) (node (node (lf 100615985488019) (lf 9076689898154307928120) (lf 100615985488019) (lf 100615985488019)) (lf 1630279) (lf 7047159865) (lf 1044920335097200652)) (node (lf 3825541159) (lf 8117540287063797563540) (lf 3506497) (lf 1130537657895387172))) (node (node (node (lf 1543577607) (lf 127552476479496) (lf 1543577607) (lf 1543577607)) (lf 64324987297813) (lf 123709958095064) (lf 100067101294636)) (node (node (lf 6420178585566483398790) (lf 135251071254566) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 2056371) (lf 16980484269) (lf 123156845821996)) (node (lf 10478164998020038606860) (lf 7047012361) (lf 141304224555201) (lf 1130531059349127182)) (node (lf 128104447385737) (lf 135804116066455) (lf 3252619) (lf 140748629696550))) (node (node (node (lf 13355901063) (lf 891787498379329544) (lf 13355901063) (lf 13355901063)) (lf 9002857885867424759972) (lf 6778560549) (lf 117661971955796)) (node (node (lf 5435957257) (lf 14496235600) (lf 5435957257) (lf 5435957257)) (lf 12953559213) (lf 16443662515) (lf 1130481580922486792)) (node (lf 29140078370853) (lf 15906463885) (lf 3195157) (lf 1044920335768289302)) (node (lf 7315234829) (lf 778333) (lf 100065222246416) (lf 1071964473856475204)))) (node (node (node (node (lf 1204357) (lf 138004682096720) (lf 1204357) (lf 1204357)) (lf 1071961176664260774) (lf 8389369941) (lf 9297933711458680799248)) (node (node (lf 9887652997285959254020) (lf 7305739392490930634764) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1515577) (lf 15638257831) (lf 117658213859356)) (node (node (lf 117110136348821) (lf 8707755005684329529380) (lf 117110136348821) (lf 117110136348821)) (lf 1581121) (lf 7986667575) (lf 1130538755527983112)) (node (lf 96218610196615) (lf 14295916691) (lf 3309863) (lf 16846340214))) (node (node (node (lf 10000343173) (lf 630578719991365640) (lf 10000343173) (lf 10000343173)) (lf 1369119578441187344) (lf 6376054815) (lf 86871887822876)) (node (node (lf 2080514063) (lf 10066984982) (lf 2080514063) (lf 2080514063)) (lf 94905178124558540946620442) (lf 1941613) (lf 6715398561528040243240)) (node (node (lf 118209782210711) (lf 140749837041720) (lf 118209782210711) (lf 118209782210711)) (lf 15436669062) (lf 2072827) (lf 1130485979371716622)) (node (lf 2751766537) (lf 65426915254343) (lf 3391829) (lf 1130511269750145062))) (node (node (node (lf 2617368583) (lf 8781388844198808289288) (lf 2617368583) (lf 2617368583)) (lf 101716973740197) (lf 140752589652184) (lf 100067235512366)) (node (node (lf 783713206245908614) (lf 127555697705016) (lf 783713206245908614) (lf 783713206245908614)) (lf 9224227824150015983770) (lf 16040960233) (lf 105564793733166)) (node (lf 8117414155484147122316) (lf 7047159877) (lf 3195139) (lf 1130493676355878932)) (node (lf 1044928033423917192) (lf 9076798002144061472918) (lf 3219847) (lf 138001057972280))) (node (node (node (lf 92918464454791) (lf 1062924286098538504) (lf 92918464454791) (lf 92918464454791)) (lf 31339772698647) (lf 15638241445) (lf 1753174)) (node (node (lf 9731948684) (lf 16509747280) (lf 9731948684) (lf 9731948684)) (lf 12685058205) (lf 2007157) (lf 1130493675550572552)) (node (lf 99517413531813) (lf 129757137682628) (lf 3391773) (lf 16845668388)) (node (lf 846771849111306380) (lf 1810635) (lf 1179664) (lf 108862053679174)))) (node (node (node (node (lf 80273610948740) (lf 138005219033168) (lf 80273610948740) (lf 80273610948740)) (lf 8781505959233624260750) (lf 1843421) (lf 7895990169053459496976)) (node (node (lf 86321394720901) (lf 891789697402585100) (lf 86321394720901) (lf 86321394720901)) (lf 3825655849) (lf 16577781959) (lf 6420241643651337650206)) (node (node (lf 954862087519248530) (lf 882796791798988838) (lf 954862087519248530) (lf 954862087519248530)) (lf 1153027620231151800) (lf 1112522164304265398) (lf 738675560435449868)) (node (lf 100617059360903) (lf 1744981) (lf 3244337) (lf 1130504672546062372))) (node (node (node (lf 11074117765) (lf 6124994647185017716744) (lf 11074117765) (lf 11074117765)) (lf 12282405043) (lf 14967038111) (lf 100066027552796)) (node (node (lf 81604190059559036492267526) (lf 9076626829067826954262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1548443) (lf 16980484331) (lf 123156577386536)) (node (node (lf 963870386419851398) (lf 1098986069003206724) (lf 963870386419851398) (lf 963870386419851398)) (lf 5973270597) (lf 14020088513050675216444) (lf 1130504671069667342)) (node (lf 101716168335525) (lf 65426780905495) (lf 3375457) (lf 137999850012710))) (node (node (node (lf 9597689991) (lf 8560036922513145774088) (lf 9597689991) (lf 9597689991)) (lf 103916265447589) (lf 1990885) (lf 116560312827956)) (node (node (lf 1140973581) (lf 127556503011396) (lf 1140973581) (lf 1140973581)) (lf 8389140541) (lf 15973843176) (lf 123157382692916)) (node (lf 10551960982613777399822) (lf 5973352457) (lf 3514795) (lf 85222083919892)) (node (lf 11611234443) (lf 6510288983) (lf 3441021) (lf 1130538758749208632))) (node (node (node (lf 756683911430455428) (lf 8781713103371979554824) (lf 756683911430455428) (lf 756683911430455428)) (lf 101717107957911) (lf 16443547845) (lf 9297870667660967264284)) (node (node (lf 10134659219) (lf 130856380121176) (lf 10134659219) (lf 10134659219)) (lf 16980091037) (lf 68727329169461) (lf 1130511267736879112)) (node (lf 125906229502117) (lf 129757137633420) (lf 3359007) (lf 16845832248)) (node (lf 1062952877763625100) (lf 1827019) (lf 7822122127965194256400) (lf 1044943975603830854)))) (node (node (node (node (lf 2483101701) (lf 1130533264412213352) (lf 2483101701) (lf 2483101701)) (lf 4362461225) (lf 16980353237) (lf 98965710602256)) (node (node (lf 10537279629) (lf 9530114062) (lf 10537279629) (lf 10537279629)) (lf 106115288719541) (lf 1908841) (lf 95668115193886)) (node (node (lf 30238650327059) (lf 7305793459875714990136) (lf 30238650327059) (lf 30238650327059)) (lf 1459221260487139332) (lf 7986815033) (lf 85221547048972)) (node (lf 1035927981128999046) (lf 119311307415701) (lf 3506491) (lf 1130522264732368932))) (node (node (node (lf 13221798021) (lf 107761266884616) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 1585320401457348696) (lf 100066832859176)) (node (node (lf 96216999387271) (lf 135250937036836) (lf 96216999387271) (lf 96216999387271)) (lf 1564827) (lf 2072813) (lf 95669054717996)) (node (node (lf 1302683) (lf 1153056759033544792) (lf 1302683) (lf 1302683)) (lf 7047094343) (lf 9445872513899808129212) (lf 85221681266702)) (node (lf 128105521160359) (lf 122610110881943) (lf 3539297) (lf 1071947981182058534))) (node (node (node (lf 10134610055) (lf 9076626821371245559816) (lf 10134610055) (lf 10134610055)) (lf 134702591025317) (lf 7047258149) (lf 116560447045686)) (node (node (lf 5435957263) (lf 118760544075846) (lf 5435957263) (lf 5435957263)) (lf 4094009373) (lf 1990771) (lf 138553498501216)) (node (lf 999886538786652302) (lf 1925323) (lf 3293449) (lf 1130511268676403222)) (node (lf 1053937981860438154) (lf 123159866687700) (lf 86871082516496) (lf 138001863278660))) (node (node (node (lf 1006739467) (lf 9395896332) (lf 1006739467) (lf 1006739467)) (lf 101717107859607) (lf 7047274567) (lf 94568469331996)) (node (node (lf 1220629) (lf 135255768875116) (lf 1220629) (lf 1220629)) (lf 4228309023) (lf 139104664461525) (lf 137997836746760)) (node (lf 1026919682631049348) (lf 7449665551) (lf 3195173) (lf 2056272)) (node (lf 7449468967) (lf 2056403) (lf 7084261372214724771856) (lf 1130534361642156102))))) (node (node (node (node (node (lf 1161938600137375748) (lf 138004279394384) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 131403384971407) (lf 6510321749) (lf 8264898028930557345808)) (node (node (lf 1155085) (lf 738667310071709708) (lf 1155085) (lf 1155085)) (lf 9076626847213796245654) (lf 16040927463) (lf 105563585773596)) (node (node (lf 117110136283283) (lf 7305793448880598712356) (lf 117110136283283) (lf 117110136283283)) (lf 12819292335) (lf 1135041812513849524) (lf 1071941932593037320)) (node (lf 10847144912192706764806) (lf 5839167571) (lf 3211559) (lf 16846225512))) (node (node (node (lf 4630683653) (lf 1130538762775740532) (lf 4630683653) (lf 4630683653)) (lf 4362444817) (lf 6510338135) (lf 116557896908816)) (node (node (lf 6346382602072256233604) (lf 135249863294996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 101717040857256) (lf 7449976939) (lf 6420241649148895789096)) (node (node (lf 118208171532435) (lf 1153030368606601272) (lf 118208171532435) (lf 118208171532435)) (lf 712775) (lf 1693418338862694456) (lf 1130531059214909452)) (node (lf 2751782921) (lf 9003002018649834406036) (lf 3522881) (lf 1130538757407031332))) (node (node (node (lf 2617319431) (lf 135249057988616) (lf 2617319431) (lf 2617319431)) (lf 93091568025198314593337380) (lf 1153045214564942040) (lf 116559775957036)) (node (node (lf 711647915559436422) (lf 108863999754296) (lf 711647915559436422) (lf 711647915559436422)) (lf 1400987) (lf 16040943791) (lf 138550008840236)) (node (lf 990878240020267148) (lf 5973352517) (lf 17248821441) (lf 1071941932995690510)) (node (lf 128105521160329) (lf 9076798002144061571270) (lf 3424633) (lf 1130511270958104632))) (node (node (node (lf 13356032135) (lf 8781541966586139164680) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759956) (lf 15906709733) (lf 138552693194836)) (node (node (lf 79724190736521) (lf 15570108496) (lf 79724190736521) (lf 79724190736521)) (lf 12953559197) (lf 16577880275) (lf 1130485978969063432)) (node (lf 10773132750418941878276) (lf 15906611397) (lf 3277077) (lf 1130534358420930582)) (node (lf 130303739125925) (lf 778323) (lf 105562780467216) (lf 1130534361507938372)))) (node (node (node (node (lf 1138823) (lf 134150821412944) (lf 1138823) (lf 1138823)) (lf 1071952929991475342) (lf 6241820701) (lf 94567664025616)) (node (node (lf 9731940491) (lf 8560117989505461846028) (lf 9731940491) (lf 9731940491)) (lf 35737953558581) (lf 16577847527) (lf 123155772080156)) (node (node (lf 117110136283269) (lf 9002902910864219226148) (lf 117110136283269) (lf 117110136283269)) (lf 1441187619047702584) (lf 135805928259798) (lf 140747891343368)) (node (lf 127005338443943) (lf 16309215443) (lf 3326247) (lf 2097307))) (node (node (node (lf 11074084997) (lf 78074452492296) (lf 11074084997) (lf 11074084997)) (lf 1369129474180055056) (lf 778271) (lf 92369446043676)) (node (node (lf 3154255887) (lf 118757322850326) (lf 3154255887) (lf 3154255887)) (lf 1564861) (lf 1639370194860933164) (lf 7895990182247599030312)) (node (node (lf 819742003734659206) (lf 891820483728162884) (lf 819742003734659206) (lf 819742003734659206)) (lf 126458200121478) (lf 2056435) (lf 10403037198)) (node (lf 7046766629) (lf 48934106488855) (lf 3424597) (lf 891803996086911014))) (node (node (node (lf 2617434119) (lf 7231871349203642138632) (lf 2617434119) (lf 2617434119)) (lf 101716973740181) (lf 1594336947366314084) (lf 1425454)) (node (node (lf 783713206178758790) (lf 135252279214136) (lf 783713206178758790) (lf 783713206178758790)) (lf 1548349) (lf 17248936173) (lf 116559910174766)) (node (lf 1302559) (lf 5973254153) (lf 3219847) (lf 1130504671472320532)) (node (lf 1044936279962468488) (lf 9076798001593970114710) (lf 3375485) (lf 1130522266074546232))) (node (node (node (lf 92918464454789) (lf 1071931485487497224) (lf 92918464454789) (lf 92918464454789)) (lf 65424767508503) (lf 16443613413) (lf 1835104)) (node (node (lf 9731948680) (lf 2097232) (lf 9731948680) (lf 9731948680)) (lf 16980091061) (lf 8389566549) (lf 1130494775062216712)) (node (lf 95119098552453) (lf 120959836651660) (lf 3440925) (lf 11141341222)) (node (lf 1062952877763674276) (lf 2056413) (lf 6346382602065745772560) (lf 138001997496390)))) (node (node (node (node (lf 1089541) (lf 1130533263338471512) (lf 1089541) (lf 1089541)) (lf 3154485289) (lf 16980386013) (lf 95667175669776)) (node (node (lf 95117487743109) (lf 8707754992490189996044) (lf 95117487743109) (lf 95117487743109)) (lf 4362543157) (lf 16577781927) (lf 94568603549726)) (node (node (lf 954862087049461892) (lf 891803991053746214) (lf 954862087049461892) (lf 954862087049461892)) (lf 140750441922748) (lf 135805122822326) (lf 882790748511567884)) (node (lf 127005875364007) (lf 64327135043605) (lf 3309873) (lf 1130511269615927332))) (node (node (node (lf 13221601413) (lf 7305586267904576503816) (lf 13221601413) (lf 13221601413)) (lf 12148170899) (lf 1843297) (lf 138548935098396)) (node (node (lf 87420906365067) (lf 1153040261929697302) (lf 87420906365067) (lf 87420906365067)) (lf 2056381) (lf 15906726061) (lf 138549740404776)) (node (node (lf 237595) (lf 1071965570347958342) (lf 237595) (lf 237595)) (lf 7047012421) (lf 14020088513050138345532) (lf 882790748645785614)) (node (lf 92919941079177) (lf 119311441748119) (lf 3408225) (lf 1130522264866586662))) (node (node (node (lf 10134560903) (lf 7231952413996934955016) (lf 10134560903) (lf 10134560903)) (lf 103916265447573) (lf 1990887) (lf 138550545711156)) (node (node (lf 44531361898509) (lf 135253084520516) (lf 44531361898509) (lf 44531361898509)) (lf 4094074925) (lf 17181819116) (lf 116561118134336)) (node (lf 86441664369572064459407374) (lf 7047094281) (lf 3547567) (lf 1130537656821645332)) (node (lf 15772000427) (lf 6510288981) (lf 3506557) (lf 891820488761327684))) (node (node (node (lf 92368171745412) (lf 78074720927756) (lf 92368171745412) (lf 92368171745412)) (lf 135802102669491) (lf 16443547813) (lf 86871887822876)) (node (node (lf 12013723795) (lf 135254426697816) (lf 12013723795) (lf 12013723795)) (lf 4362592311) (lf 139104664576213) (lf 891797947497889800)) (node (lf 810742502202318980) (lf 7449747527) (lf 3408159) (lf 16845930564)) (node (lf 1433647) (lf 2056415) (lf 9297861653864642740240) (lf 1130531063107223622)))) (node (node (node (node (lf 4630585349) (lf 1130534363923857512) (lf 4630585349) (lf 4630585349)) (lf 3154452497) (lf 14832803997) (lf 7084369458605781860368)) (node (node (lf 11611021453) (lf 118756785979406) (lf 11611021453) (lf 11611021453)) (lf 101717107974313) (lf 860201) (lf 98966650126366)) (node (node (lf 47830836371475) (lf 882806687403638840) (lf 47830836371475) (lf 47830836371475)) (lf 15369674949) (lf 7852597337) (lf 137998105182220)) (node (lf 1035927981531652230) (lf 134704738771093) (lf 3350935) (lf 1044925283906158628))) (node (node (node (lf 7231862348606289805445) (lf 108860778528776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 31339638464533) (lf 1585320401457348688) (lf 105564391079976)) (node (node (lf 96217938927759) (lf 17181212708) (lf 96217938927759) (lf 96217938927759)) (lf 2056383) (lf 16980484269) (lf 98967589650476)) (node (lf 1269907) (lf 5436399625) (lf 9335178535360133824700) (lf 137998239399950)) (node (lf 128104447402121) (lf 135804250415303) (lf 3342691) (lf 1130534359494672422))) (node (node (node (lf 11208351879) (lf 7305793433487435923464) (lf 11208351879) (lf 11208351879)) (lf 134702591025301) (lf 7315693605) (lf 138550679928886)) (node (node (lf 1140957193) (lf 127556637229126) (lf 1140957193) (lf 1140957193)) (lf 8389107757) (lf 7986913395) (lf 698134917183275016)) (node (lf 999903581552459926) (lf 1663115) (lf 3195149) (lf 891797948437413910)) (node (lf 1417261) (lf 14564376788) (lf 92368640737296) (lf 1130522266879852612))) (node (node (node (lf 9597722763) (lf 127552744914956) (lf 9597722763) (lf 9597722763)) (lf 135802102669479) (lf 7047274535) (lf 95667980976156)) (node (node (lf 46732801187861) (lf 135255903092846) (lf 46732801187861) (lf 46732801187861)) (lf 4228243487) (lf 139104664461493) (lf 1130522262853320712)) (node (lf 1368103) (lf 794705) (lf 3227941) (lf 14496235547)) (node (lf 7449468943) (lf 1728667) (lf 86871082516496) (lf 1130537660177088582))))) (node (node (node (node (node (lf 1106053) (lf 138004547862608) (lf 1106053) (lf 1106053)) (lf 131403384938639) (lf 8389402717) (lf 92368640737296)) (node (node (lf 24740957921293) (lf 7969732107153134878732) (lf 24740957921293) (lf 24740957921293)) (lf 9076653869361651826838) (lf 16577798375) (lf 9298113862040845713436)) (node (node (lf 99516339626117) (lf 8560172045895129923620) (lf 99516339626117) (lf 99516339626117)) (lf 12819292319) (lf 1135041811574325428) (lf 1130534357481406472)) (node (lf 10847144912193109417990) (lf 14430150867) (lf 3227943) (lf 15838961772))) (node (node (node (lf 4630814725) (lf 76974940848136) (lf 4630814725) (lf 4630814725)) (lf 4362412049) (lf 794719) (lf 123154966773776)) (node (node (lf 1171471) (lf 891794095449096212) (lf 1171471) (lf 1171471)) (lf 105565532897448) (lf 16040943787) (lf 6641602578033813061672)) (node (node (lf 100615985488007) (lf 1044936275599687736) (lf 100615985488007) (lf 100615985488007)) (lf 15436792007) (lf 1693417238545760312) (lf 1130537656284774412)) (node (lf 7046766631) (lf 9003002017000365523092) (lf 3547567) (lf 140748495478820))) (node (node (node (lf 4764803079) (lf 7231862342004387381256) (lf 4764803079) (lf 4764803079)) (lf 93091568025198314593337364) (lf 140752589668572) (lf 138550008840236)) (node (node (lf 783705509597364358) (lf 12348686392) (lf 783705509597364358) (lf 783705509597364358)) (lf 2056363) (lf 16040911023) (lf 7896026214343152943150)) (node (lf 990895282651873428) (lf 7047094341) (lf 141304157438144) (lf 1130534357884059662)) (node (lf 828755251310133384) (lf 8191327264458147414166) (lf 3449251) (lf 1130512370469748792))) (node (node (node (lf 1122313) (lf 9002902895471056437256) (lf 1122313) (lf 1122313)) (lf 9002857884217955877012) (lf 16443580645) (lf 1736788)) (node (node (lf 79724123619464) (lf 15972810832) (lf 79724123619464) (lf 79724123619464)) (lf 16980123837) (lf 16577880243) (lf 10402988040)) (node (lf 10773348923201055662084) (lf 14832672909) (lf 3277079) (lf 1130537656955863062)) (node (lf 130304812884133) (lf 104576584825608356753915930) (lf 117657408552976) (lf 1130537660042870852)))) (node (node (node (node (lf 1204359) (lf 138005084799056) (lf 1204359) (lf 1204359)) (lf 1071961176664260750) (lf 8389369885) (lf 6641611572038928285712)) (node (node (lf 10537246859) (lf 8707691942095406694412) (lf 10537246859) (lf 10537246859)) (lf 3825655861) (lf 16040911047) (lf 138548935098396)) (node (node (lf 810733704834072708) (lf 8707836070477622345764) (lf 810733704834072708) (lf 810733704834072708)) (lf 141300197744825) (lf 135805928259766) (lf 698139315498287116)) (node (lf 100616656707719) (lf 14430134419) (lf 3178801) (lf 2097403))) (node (node (node (lf 13221568645) (lf 7969633025762309292040) (lf 13221568645) (lf 13221568645)) (lf 1466419) (lf 15101321431) (lf 94568469331996)) (node (node (lf 25840603750407) (lf 135249997512726) (lf 25840603750407) (lf 25840603750407)) (lf 1548467) (lf 1941739) (lf 7896026211044618059816)) (node (node (lf 963870386419851410) (lf 9002902928456405270596) (lf 963870386419851410) (lf 963870386419851410)) (lf 126458200121478) (lf 2056427) (lf 747682759824424974)) (node (lf 3825541129) (lf 65426915254295) (lf 3391835) (lf 1130512369261789222))) (node (node (node (lf 4764917767) (lf 7305658325498614562824) (lf 4764917767) (lf 4764917767)) (lf 134702591025331) (lf 1892581) (lf 100067638165556)) (node (node (lf 1187857) (lf 108864805060676) (lf 1187857) (lf 1187857)) (lf 4362575925) (lf 17248936169) (lf 138550143057966)) (node (lf 10551960965571011592206) (lf 7046995977) (lf 3260675) (lf 1130511268542185492)) (node (lf 3154485291) (lf 1777753) (lf 3391869) (lf 1130534360702631992))) (node (node (node (lf 756683911430455428) (lf 1098953083654373384) (lf 756683911430455428) (lf 756683911430455428)) (lf 65424633159703) (lf 15906676933) (lf 2064508)) (node (node (lf 9731932296) (lf 127557845188696) (lf 9731932296) (lf 9731932296)) (lf 12684992669) (lf 8389566517) (lf 1130504670667014152)) (node (lf 99517145063557) (lf 129755929673868) (lf 3490077) (lf 16845684774)) (node (lf 1062944631225090188) (lf 1810587) (lf 6641530507245635469328) (lf 972886381565771846)))) (node (node (node (node (lf 872488965) (lf 1130534362850115672) (lf 872488965) (lf 872488965)) (lf 4362461229) (lf 15101304989) (lf 6715425569931664982032)) (node (node (lf 9731940485) (lf 1062926485121794060) (lf 9731940485) (lf 9731940485)) (lf 3825639465) (lf 15503777959) (lf 6715398556030482104350)) (node (node (lf 954862087519248516) (lf 1153040263003439142) (lf 954862087519248516) (lf 954862087519248516)) (lf 140750441922744) (lf 7986913385) (lf 891797947766325260)) (node (lf 1035927981531660455) (lf 102762974726248130400632852) (lf 3424565) (lf 891802896575283236))) (node (node (node (lf 11074183301) (lf 91268592222216) (lf 11074183301) (lf 11074183301)) (lf 16308936883) (lf 12986944728738600517712) (lf 1277980)) (node (node (lf 96216999387275) (lf 11006509092) (lf 96216999387275) (lf 96216999387275)) (lf 1564851) (lf 1941733) (lf 7895990184446622285868)) (node (node (lf 253979) (lf 1098987168514834502) (lf 253979) (lf 253979)) (lf 4765294601) (lf 9445872513900345131228) (lf 891797947900542990)) (node (lf 128104447402149) (lf 122610110881991) (lf 3490145) (lf 1044926383417786406))) (node (node (node (lf 11208302727) (lf 7305739390291907379208) (lf 11208302727) (lf 11208302727)) (lf 134702859493557) (lf 133056612319460) (lf 1474612)) (node (node (lf 1140973577) (lf 17181474884) (lf 1140973577) (lf 1140973577)) (lf 4094074909) (lf 17181819112) (lf 138551351017536)) (node (lf 122606218043535) (lf 7047159817) (lf 3178761) (lf 738675561106538518)) (node (lf 11745452171) (lf 794713) (lf 3539325) (lf 1130512371275055172))) (node (node (node (lf 92368641532038) (lf 107761535320076) (lf 92368641532038) (lf 92368641532038)) (lf 105015777091751) (lf 15369543845) (lf 92369446043676)) (node (node (lf 14161207443) (lf 17181638744) (lf 14161207443) (lf 14161207443)) (lf 4362592303) (lf 139104664576181) (lf 1130512367248523272)) (node (lf 1026915284316102788) (lf 5436399631) (lf 3490079) (lf 16845946950)) (node (lf 3154468879) (lf 1826971) (lf 85771570872336) (lf 1130533262130511942)))) (node (node (node (node (lf 1409392645) (lf 1130534364192292972) (lf 1409392645) (lf 1409392645)) (lf 4362461201) (lf 2072797) (lf 100065222246416)) (node (node (lf 10537246853) (lf 135249460641806) (lf 10537246853) (lf 10537246853)) (lf 106115288719529) (lf 15638257833) (lf 105563719991326)) (node (node (lf 47832447049751) (lf 1153029269094957112) (lf 47832447049751) (lf 47832447049751)) (lf 14295801989) (lf 7852597305) (lf 972862741059141644)) (node (lf 1384489) (lf 134704470204565) (lf 3375425) (lf 1130531060825522212))) (node (node (node (lf 1105927) (lf 9127460872) (lf 1105927) (lf 1105927)) (lf 64325255864357) (lf 1585320401457315920) (lf 1376296)) (node (node (lf 96217938911371) (lf 11140726822) (lf 96217938911371) (lf 96217938911371)) (lf 1466539) (lf 1941677) (lf 105564659515436)) (node (lf 1269899) (lf 7047159879) (lf 17249050849) (lf 972862741193359374)) (node (lf 101716168319113) (lf 119311441649815) (lf 3244397) (lf 1130537658029604902))) (node (node (node (lf 13355835527) (lf 882780299124572168) (lf 13355835527) (lf 13355835527)) (lf 134702322458773) (lf 7852564549) (lf 1490998)) (node (node (lf 44531361882121) (lf 135253218738246) (lf 44531361882121) (lf 44531361882121)) (lf 8389107741) (lf 16577896691) (lf 1130480481410842632)) (node (lf 999903581552459918) (lf 15906463941) (lf 3244301) (lf 1130512368188047382)) (node (lf 3020201997) (lf 15034163414) (lf 94567664025616) (lf 1130531062973005892))) (node (node (node (lf 13624254603) (lf 135249326424076) (lf 13624254603) (lf 13624254603)) (lf 7010591510958326464662) (lf 7449927719) (lf 7084360458003596869660)) (node (node (lf 10182981059645083369476) (lf 135256305746036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12953575607) (lf 139104664330421) (lf 1044920334828765192)) (node (lf 10846928735012546469894) (lf 663569) (lf 3260709) (lf 14496522328)) (node (lf 61026049777679) (lf 2056395) (lf 6346436645261274316816) (lf 118757658394704))))))
set_option maxRecDepth 524288 in
private def p14736 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12a2509c489138d15962b280fe942312242514a0f80ae01d2506c05301ca01c2505c02103be059a504c47502f1281e227832a940b0ba44b24a03813a0dba500c46b02ed27fe02581f908fa08b20cdc48b08d6066c0cc81790b3a05da4fec47702f11abe15c81f08aff11dc0bb45658aca15fa1b9c28b050a09ac357436f86de0fac1b94491897e134a0cec49103390e461c884e701f10f9e21d83e70b6927ee0ec845684e709cc09845e787a6179a082c10501f127e60fc818293ef0fcc22349f5890e128a4f9c2e5028d27c611a80f89343133c223497387e6110a2a5c0f1003e01ec2a5494d873e25324b3c0590651241e02c89a08f2f12144e9460586fa18122e8c35d0105172e3cb8799080516f62de8909068e24122e4c04b03f211f40c1432f891e0cba2e3c45302fd16f619d8331120d16e62a280788b6f10c40af45af882e05120a0c43507bd00162b28004822314ac0884135826a05020a9c13702a5169e2108966828704d40a14155826e05520a8c13702a1053e09b814e8b3714a44b945338a5214ca29ac5290a6915c62d385708b3316e42db45978b8e165a1f3c5d107cd153e2e8854e8abb172c2ae45498b921522226c5bd08990f9e2d783e68557166c155454f8b320aaa002c54f000915262a4800482670f64099418580a206121c4c52d0711045e29581168a7710b429d4969860225a24ccc06313312656031899481f304f407c44e98a5a13a20a2c1390289052e09c814a895314bc25445378a5614da0adc13b02b5058609d816082b304ec0ac453d8a5614f24a7c2df129d09ee030827a931701944c54963883e258a0f9c2bf05720a020f7c1ef056207ca4abc48f06550a1e1de82868b3b0c144ab458d8b3a16324f7c35d06e127b613882ca93d700bc15b4115884204522d5c5b50ba216aa4f4c23b01fd01fe03f840293a312544e849e7892e26524f2c9b500d1278e2c6844d0b3a16f24ecc06313b10486026812093c312244efc059065527762448065065515862e4856093b7114c11549cd805601d22c7c4690b070e6c4e6422d830608b4229c58f0b05095625184530a1906f624581bd13a5093612a824d059512b625284ac93b312244ca49d784e60b2a1b3c36706c2100a4eac48913a711a425149d184fa066a4e7c1d90595273601c8320830b120c0c2427b891609ea4e5c485099126460fa80cc910b001c2398399064117061f9836a87770eec1da8402879707ec0c143c987920fc41e545b180ca26422c4c473073223a22adc01b002e2212196c5b10ab50ade02a8074850f124c02c832c850b0a1415b82868acf119c251412d8016001c096412181e209ac0c281210b1217042b349c9838a01da4e3c05f065504ce208842f088504be099800f025d141e01981748a0b141c2298504822b00440478114938b01f4052427989be11cc281427584f209d416549c3860a09fa4b6c4df12d9263e08582648a2b14ac2a345118a22115428a495b8276256c201444b8602263a224c44b07d211224e0c50b0cbd052609c8148937f10c42214389871213a24dec07d018926ee0e98012821f250c08749b986020c424dbc233059526d606585568b8703ac03b457b8af6172c2ac45938b86164a2c7c5c90b1d26ce0078011018926c628b8812935f0d5419d86f6935b074410449ab8fa208f43aa45ad8b8e16b2474c02f0641171628b88e889cb115c29684e5080514962e985250aa315442e249a980aa01c22a6c52d09c2100a29cc53901c2034c44d453990ea036c43d411189fe14e2079c0f3022114ee09b82fd0162054a18cc5b70b72168a0aec13b02b9045e20f853a8227044c0058116862f00b423a825b037e05e203cc319055a0c5a03bc079000e01da2a5c0050a9a152a1e1c0630786124c197427b84f606ec0cd49a788b6059a4d2c39d07b5268e20c837093431224196499f81e604c24cec03b00251d1e0e881ea8ac7172c2b147458e8e1d1420145a98b6216a24cdc5cb0af526661df8328932f12241954995877e0cb2289c3bd0a25020e09f80829327123c24b820a8ae705b40094109821215ca4c8c4970655176607a812c821317642d941038212040c009498f83a2083a4c6c419074525fe09c897e9317125c0ce498985ca0c522afc5c30abd261e173831492fb04e44be45658b8215922dfc5c30b7d2616295853a930715ac2da49818b9e16d24bac13912e925fe210897d85ca05224bdc2e312c915be210856e92f3165c2e3856c92eb108c4ba4977827604fc062497585e605224b9c4ef05b214ca4b8c1d104151756227850e8aa7154c2ea496f810a12ac4b2496d891a143a4b5c5cf12c125a6171831092c30b5c4b04967813e05224b2c1d103e1258e29582f1098614f24a7c529129d2586294840f09de14ca4afc951061915ae2e8856a92bb05ac17481ea92b703dc0ae495981f613ac1d24957846625560e882e90595254e09a840f028125462e785a0822b05240a282eb0229253e2078532929b11cc19045a58af2032e2e485828193032400680ca8aab15542d2494b81e6004a0afc13b02bd25261c383a48b9f17442e749478b3e25162ec85728aef16e42bb4943854225061708310927f0ba40f6456f8272028c17781488aa7154c2b7493d884e10f20a3c139028d110609a840905a2050221fc35b06d50f8e22083e3087d) (q (ReplayFast.packedGroup 6 0x1c6c3d8801700f607e4059423d8e461d8c3db8047002e01ec059c0b30aae010a0ccc7b103f21cea0cbc787033e065c0cc855d047a07a401c8065033e065c0cc823d03d200e42ae805d03621d043f98377100508f60d881ab0f3906660cc86e6832f065c0cf846513e9065e0cb8199033e08f40f486e700720184031805b09961bd42e1837b034a1eb22e1c1a50e5d065e26881990dce065c24586f8832f08f40cf81e90072001c500846502f2066437382bb0582170c141819709a21be20cbc2c5057601740cb84cb041d170e23282c107fa096c2748a4c83d300cc0f4423d83321ba40d584d10f4d07a623881e902ed06663a2876d00ae170c11e81988e8b170c0d187708e2f121c4e9471581ca00e22e1c19f0b861c5402b80550eb2069c0d087630eae12fc5114715833e00e4389c02900e9170e2e18711800e00a401c45c38b8604640cf82b305760b0438880570f2211944fa828909a20c541534711833e01d22e1c19f08e205dc0f4803900a6067c2e1456588c2090c2b2470d838228422b0c1a503f209ac02089b502fd152609e813f00ca004a059c561019605fc059811b0a911c1640483cb0f611bfe20782df0a691be60d287c28deb06943dd46f1928e0c322bdc40106f20ddc3fc440188020fdc1f783fd0e761d141ba87368abb06940d887b68ab72a0425bca77045511fe0fc86a481ff07ec4ed83ca800b001407f445b80721c4406980dd0e5a014c373427b86760d1c3ea423d805a29c20ccc76903521dc2061c40107ee0fbc1fe871703be172a023c74103f21eda01cc03908020fbc1b6813d027e00bc0094039858a0aec09f813b0de211fc3f5855d101200e410580cd06f61cea01cc47f0df21bc43f5804708b62a0c38d80c30dea0b1409e82b3027e156c0cc81eb116e077c13d81bb047a004c01c84b6847b1f243a9857b047909ee45b81df0fd6156c24583f707fa1bfc13d89d1079a1d8440883b30d511bfe45b81df05660b043e48567101a098c2cac23f0d4d066606186f10dea122c2ae82c5057606dc0cc8977041d156e09e813f035622dc4ce84b7866e1f6222dc13d027e116c4ce855a88ff11fc37880c30dea1ba425b455d896e030c37884cb0de911fe25b80c30de21bd4200813d07ee0fbc1fe813f15060cf41a487170faa26742e581ab03be01a423f84cb0ff111fe09f813b08fe08ac4c8873680d3005c2c885950aba0cb4044800100d11bd637f8803067a1fca378c0c3132e1e0a374c4d10e191b8602289e507951b7640483490fc5156e00b801d0e29116e00d80170e25030e061813d027e1bc44ce855b0dba1ba437c81df004206b422d833b0afa1bd42af8a1f14fa1b822adc13f027a1bc44ce80c303620d541a1871b0ab622dc3f5845b143e160439d832d0081030e09e813f01862674378c6f1069e0d543ec46f18df20d1c37840c3827e04ec4f386dd0e0a1ba437c81df035a116c070857d0b2611fc11586e103ea03bc06149e786ae06c41aa834315061ffc38d855b101222dc3f581df08b615f42c08593065a08ac0fd87b113ce2a1602187609507038c06e871a92ef03bc4bb4a81835a116a53fc27d0a1d15ee2bd80688087010c0344a7d80f6034c0444a7b94f61fac1a987ee94f70cf41a087fe94f315740444a779336164253ac42910ad11fe0fe80d30455060e0fd847f008a08ac229818294e729cc0fe81f90f7529ce20083f707de0ff439781fb0e8929c609e813f002529be17c830c8f2329bc0d681a70f2129be3ce81a10f6d12de20083ef06e1044620d82ed022112be25784b708ad12660c6849882530494094801294db0f241e6838707c129ae27b84fd08ad29a6183843302560572533c307024e0562532c4cf0415298e2048087130610ea530c0ab0702054c08483e294bf052c4a6836e94bb027c0a5485782a60846084843a810f0b6c043814283170cc41a4885681770ac4156818b0175083610882b90419296e0c481f3041525d604d8974828b026c0a24a59880e166a4c2c2e71309293e276838505ab293c2e9424985aa058c14b8248947f03ec51f45258a4a253a222c4110889295e23a84710a7925fe04d897e94ab0f541cb424582c60912529c3dd14a310bc2234a4f8b5a0e5a526c4b108ad292e2098442949305ac0e34973813a130c4b94a4787e60dc2522c09d01dd105e17784169283064c05dc0bb0411105e20b8940948705ac1314a4185c628aa51fc4eb04c925ce4b98370947b01740094a3b80a6033251cc1bf12f928de25f809d03e128d6205859a944f0c245134a33810a12ac0f84a318b9e166a517c40b09da14ca516c4ed129d042e085814694570c0418a4a298602083a222c42f0889289e05e85b6888b0f642224a25817a083a4bec02d00e9154624989de8a4f174c2a88526928302640a448b185fe0a6c4a0483583120822419c41712f9013e0318328809b22c40268051009e20ca026c8b1109e013441a48b18086011402388b08bb7178405885da944711ac01681768083010406b80689297016c4a54a218906060a50fc05f12ad28761728310847b08f40b24a1b88ee286a50ac0371429129e219815e88b7116c50541db894e076a50dc03b064115962b28168833700ec0cd494d8072253250cc4611415066e0db819a879711fc1e54a1785120a8a50ac1c108d609640bc44a986b6) (ReplayFast.packedGroup 6 0x20b2108c4290422054231ec3d307aa198a125c253049518ee31d82910c79256e4ad887b01ba20fa4adc0e101c6209a4aac2bf0562099a02ec05b00ba1e9a396c72d059521a606b80db10d1215e22a844f0a01065e04d8196821310a417c843d0212054a3f5c2fd14e91c6e21482f910ad178e14885e2801b003438d45038856047c0aa424789e2091a138c2cb04e208220edc4750a05002600481da818b002400380c489cf1fac3b6406f805a01ba11cc4e704711cee219873a89cb124c2724953897e0bba4a3c2f1059520d616b8834880712843c3424785ae091c20640118022003c0634279931a09e41d243a78832100c1b083a68b431fe42d040c385e2030a123c0fd048d05b60b680a103dd21f6171831486270bfc14f831290f3122422b412b860e04aa1fbc30307ed21de0538119065a0afc200483592d61684408c2950619020610280808327064c104480d83a225940f68033101311ac0bc440d85ae103407e813490070bd418647f985be103c2b585cf0ff1154e27785528fff113c28147f9833225bc29a47f3807627f23f7c4670a05091e4bc82468fd7002c007806e8fc700cc01882608aef03cc2bb41c78056071a3ecc20f041601744de47d585da13fc20d853c821b0c7c086898c8f9321dc43c833510f904b609689a88f870b844dc472383ae023c2e8457784c215dc0bb4721831a08322eac52f139d049e09381230025152e296872083b7001c06340818102076a083c42105d6041a26fc4df0baa140208ac10b05d604e4210854b022a1c8c36e457784c211d413242ab8aee0aaa3ddc41f097614f23dbc035138904ae219812b02c11b862a081168aa7154c37047b180a6015c1044251857e09440f647ad85be254a3d3c23304fd1e760ae805b02bd1e46014806e8f0f127c22b4783805201c23b8c4870a1d1db602a81308ea70b7c3a944b98602250a0cec057033905ce25c81728147028c3ae476985a614ca3b1c5150f1d1d860e882ed097a14f412d81ec8ebb05ac0f74759897e07ba08bc4bb022d1d5e1f48a468ea7173c2b582e9081e116c0cc8535057e28ca3a2c2fd02a504f609e823512a91cd60608734820f041c52e45538aa6253a38fc15f00fa1c7a3a0c101020e004a39fc2eb131d1cee094815c8e6f0afc15882628e6b02fc009472f82ba256c09844e9846e13a2396c23500251c8e08080128e4308dc165471f82ba057c02d80c68e37004409845a58b4a05a238ac0ab085a054a388c17103dd092e12582ca84b30ba421080a3029609640f7470f83aa12a2382c42b02a51be617c815285df0bbc05181f08deb05ac160826082170bac08546e988560542370c40f010d1b76175814682e70ba40b9861383a207b2262c4c5098e115a300c42114bd17860d286e08ac301142b045c9884e29822e1c40514a9105620a89728b4f069c4ff411580120452023c461008d010e00c80428b170ba4521427381ea09ca2bfc04b13f1066616f81988af70144510410b883a042a2aec1a70b91155e18185b68a9704e42d34549807615fa237c1c31445116e16f840f0ad6173c09a8a3f129d10060c489c287fb01ec22b852d046e255203dc18d098e25c200fc7210e3e100a002c07b003e00121fbc541130d0d962188545088d0cb6182883485830afc157816b03d90aee105820f00fa28f213dc2d3145d06662078142832f10840a440c38986045a059c35f06ca100a033c055133d011e1218168807307fc13786c8802f005c3738039008e014c38a404780ce09ec02c80470fde1cfc1bb87fe808f00e413d805700d6015402c83f707fa019c1e382bb058a08240cb80470fd606643b083ad0d59011e3c3833906a21cdc3f984cb06f21fe201cc067016600e422d82bb00ae0b1402982090bc2030c02c804703320cec1a887ee818702cc01c805907ee0ff40338055078e0aec02b82c500a6082422d81970f0e132c53980c303861802061c03900b2014c15d8057058a082422d8a730802184c19280c281671e1c38880b280cf0cb4033805904f71c445384067802e1b9c0338787058200e41b4827b0fd60cd43ec42c18e22019c0cb878705660b0402b80530a921eb43f587370b9207e406d85870b2609ec115846f0b1223a41b481dd01860e6c0bb817b037e09922a4c0530e5a019c02b8055007e065c3c3833506761f643d8876108de23a41b485c907361c6c2c2854b0ea5019e03387828803116c16282b30c1218040e181ea865b005c373423d804e118c0b340b3827204fc25f80a480cf1e1c268878c802f1e1c162813d057604fc03380b3047a152400b84cb0aba155c1b4801300ba083c0748400802f1e1c05984cb0a9229ec3c385490aba0b1415d820b0166019c0cb855706d2163c01c845b007e1004074805b0b86162c196857b002e006438745c387961c1419e87ac8af72a1419e80430eb9100609d80c90af610041bd87ea8abb1fe419e88088a9308f405980670f0e0b1415d85490aba00e422d805f0412132c0748a730c2915760598a130f0e02cc265878706d21b743bc834906f21cd211ec23d000e00e401a85578aae0cdc1a487ea8aaf1f5419e87d8847b001c4cb80b38f0e02cc3c18355069e0da43ec40b3816608f41a1833d100508f63f983550fd502ce01c806500be018c01f845b01661d041aa873a8167065c11e83550ec2))) (q (ReplayFast.packedGroup 6 0x11c645c81ab108111661728a2a875f11840ef84b714150eb61d688a9075e237a1d6c3ad075622ba226c09d0a910ef616f895f0dfd0b2602280e3034a03fa0f4c5170a3a204c3a8880083b71c9c28b8728830f14b424a8a7e8243048419e83370fb5048637d83310de500e60ed81870072048416382b507ea0af40f48549139e122c24282c9146e082c38f80c90eee0e6437d83770dc50e6619e877a83d304841ff83ed06da07a41b5435786961bdc3f683530fe10d2e1a586fb06721bf21a5c33d06822002164c12107fe0fb4164854906d90b2616382b5097e07c20edc1db0f0909b64d786fb06861fb20edc039030e26bc0ed83430df5076e01c8187135e1fb20c3c18700a600e4297852d059220640ed87ed0e721fd42358457090a0de43fd41db869600e4164881903b609b4237434b824201da164c1210a9201dc136c2c7056a28da0fec2bd05860a240fe876506f61caa0fec1fd0e621ccc164874883fb0d2c3d487c10f7a0ecc13681fd0d8d0d2e1bd87cf10460b260d183b306e5084e3fa81db8fbe0cc4402406586a20ce43fa403980720194090802d00b201d201cc0390a26076c3ef851308ee125c3dc81210a9206943a741db80720d541ab8213139e0b2428d85170a32076c40742c987ea0fb429783ff059211dc2728812842714b43ee8213077a1fa2109c51b0a2e1f140ed87e683ff208c28b882080cb00e4379847707ea0fb429783ff0592139438585130e021bec50d83510dfa0e6428b8708807314bc16383ff0a5a0b241fa82bd07da0b0c3af834f00ca125c2728457091e07fc031805f00b21b9414482130dc61bb438580390e0d07fe3af834f00ca125c1a581870dda14b42978457091e0fd41f683ff0592139438586fd02420af416189990dca0a2413787070dda0b1c15e820b034e124a0c3c12112f901963af834b069e11d4238844f08b2271c503803f00c6019402c86e50dda1bf438187090dc611f43aa8707094a07fc0c387510e15061e26e826f089a16340c3475f8f0a144e2358550892707ec355439d8a5a124c2894121873a16c40908776892f14bc296849682430e740db81210ebe1c0419187708ebf0e740db8343067a20123a8c52d07790e76090839d0ebe1d4429783ff05920fd41f687670de611dc0ed87090a2e1c2c2728771935e1bea3b3c1210ebe1d443b387090a3a1bf429685170e160cd437b83bd89260ef4286476783b60e723afc75106861d441ce81db0ebe11dc1aa852f07fe0b241fa83ed0fda203c27289b08ebf1d441aa834f0fb51d6e2ae83cb10161fb450f873c83b714b4295825b03b51d5629782c7057a123c50f820909911d461ce81c10f091d3e0ee89cf008a123c40e880501c603fa2a8c52f0a5a21e228cc52b0a2e14643e8839910ad11ee1cc8500873b04840e6849f02420734235833f8a5e14b422b433386661bf43f883370fb90cce19986f306821f5a199c333069a1bda132c52d0ee104860cf81b5037e276c132833f0aa20482143c7cd0fba0d1c400412182420b0c15e827f07ea0fec1e3851082430a1c1ce8a1b0b1204844e187c682430a1c1ce839b0b1211ec16182bd04fe0cec28883a90f96147c3df875502421d9a1cec47b05860af413f8751066a1d6c3d587c50a5a14ac28f850f0a221f9c22783a90a0204841ce874e8ea311ec16182bd04fe14b429587c70f5e1d7c28883a902421d4428f850f0ffa113c412c39d0a011f4e4cf87d30a3e20924cfc51b133d270e28f87fc8f9b0d2c1a887da8f171e041a8877a8ee7146c3e543c38a361f1219fc9db037e1dcc28d878a84cb09944cc81bf04ca0f0c4ed87cd04ca06fc1e189c313b509960df89db04ca0cfc3bb4265805a206450d89a90736099240cc81906760d1c3eb48198fda0cd43ed4265805a0b1c15a82c308ee16241328a3702f51f3640c87cc867f0cfc3c049db83861e124e8c48f0991146628d85190f99273e297852d08ee115a23dc47b08fa1eba4e1c5230a321f4a4cfc5170fa1206628d8818933b07840b3488783c2221a039c057005a06d40394991897e13524c7c0ab07020422401c29110052636218830302b91e460da8790930f01544e6445388a608a24bbc09b06dd2526181873a882310441ec894892e7103c21b8981129d25be173854306291b8620485f689670b9c37044a9896612a24b5c2cf102113ce21283d308750b5651a84f305a9140e17d8502808f008c02342b3858a005c25582b303e1228e00d88b686e704641b946c985ee0bd4364489785ba14ca3f5c2db028502a605487ea90d310a42fe482f8ad6066404282e903e20afc22d474581521d1224bc49708ad20b621485690ad625142da815301b610f212fc25f105a038c44d43f990d20fe4071882e87f321a445143a587f20fac1d246e784321afa35dc21f044a1aea1c5c77901c61b9a11bc4230a7904161c5810481bf08dc06f487b897a1f5243ac741028d209e16881428d0f286c1b74669892e12ba331c1e103be225a306c46708d6098a27cc66507a219a21d1c60d0c2a085c31143a185fe0c044c5425185d2094211ac2ed14d614f204bc0970025041611a8104871304bc07c425f81ae036c41f40df89f20e2206cc5490746097c1d040d5880e1024202868681a3037c06a887b01a220fa06ac0d501b2209a037c05900dd037e44d887501be) (q (ReplayFast.packedGroup 6 0x1e3c07f846908ca133c19985b10241059e01c82b50586098c306846701ff15441ab408b8f0a00043c78039056a0af4161831101fe098c233808a81ff1e3c3c283ff07da03fc268836b0a5e14b4234878713d503fe3c78001057a0ad4188808b057a14ac296878f0fde000415a83110a5e151c0b380ff08d200bc19081bd08221e1c26789070a1a0b1c15e820b00ea061402981fc81ff03fc3c741678b1e03fe26881c481170fd41f684430a29019601c80650f261e8c120874a80cb26ac11f82430e990146185822c804314b4295847308f5007e40c8212800301443c781e904d2059c017806509560da426680010372283a000c3ff07ea0fb41fd80010e4a1c741328351003e1d442c481da80030b1c15e820b00720ffc1fa83ed07f607fc00088b70f3e0d4419d879b0306172a000c23d0042077c04588050f7203840fd80ff0456000453c859081170a2c295876f150215f42c9855f0af2032c23c81df004207ec1e586b9030208a400082f5077a022a0ffc81d10160d4419d88170ff61d442c481fe84cb1c9438e833b0e3108f60d681a10f71019602881e902ce099413482c707ea0af4143805700b20154029834502c20824032823d03f2099c0c381e106ee1fda133c60901561a4a11ec34b0e850196132805900ae0d140d082c7057a014c10483f500aa09a41fd806b04ce01941e386a5047a07e439c426780d60b1c02b82bd00a6082402a802f007214bc15a82c3110a134c264844f091a0c84144839b04ce0a92143c05103d2059c01782c900e20c8c40287f5050e0ddc3a1432380a207a4134816704ca0b2419181b9005e01c41a282c7057a0a1c104834b03f219040c381e106761fda1a5c73d06761ce2143c0e5050d0d163dc87af06761eca032c18703c2019440a4323805e01d2164c95709a5060e3a885890f4a145c3d1416780a2059c13688050e020cf43fa416783d201443c780390306059c18d82c90f3e078440d431b80721bac0f0870285931e3c02881e90306059c1aa81878e66201a0b3c3230072059c16488b70df606b400d8187134d0b260c182c9143e134a164c167007209a41aa86eb035a16c43718039058e0af40e5820908fe1bb20b3c183007214bc3cf880510361c0422e80e30356006c0b3857d0b7e164c11581f5095a274440e428787fe0fb41b841878af2032c14387b3092e11cc0c34287808a1d6a0c1c269007214b41b484cd0cd2072c0c18287116e1bec38e880b0f6603740fd855a850f0b1c15e820b0592069c14342c986aa1bb2143c039050e0b241aa86ea8593077c1aa86de850f1a941aa81fb0e0d060e01c879f100a1c04392881d0f721cc407181df030509a601c82c7056a07ac1b4870a83d301443c281c504d200e445b81ad0fb6118c01382bd05862064143834f0ea21bec02c81e9150205a438e823b005201c403a80cf01ca06e439e87b312ce169c1df830b142d07a601c88b708c6009c296852b0b0216a40f4880f08da14041c9831a830f203c28b818684d30d1c3ba426580721daa0e2c3ed07fe0daa0c3c813030e1eca028c78f0a5e0ffc29683ed00a2122c22b84d104c901463c7805107fe0fb40e289d509a20daa090c12104d220041a486fc84d30d341a286fa84cb11a41b541c589421542090c0390fb61eac3f086f30f2a1f940f082c880a31e3c0908777038a09a426784d104ca2724067834b07560e643d483c500a20cc43d943c58662202a028c05101fe07841988806875700e415a82bd0586163c2c489eb04ce0a24152439983421ecc1ba87bc869700e43d08375116d09961cc826484d314bc296840284cb1bec1ba8706838b1e3c090877704ca07141a5426587f60fd41e28039058e0ad415e84cf09a2082c0f682650f660ce43da426584ca09a41d581fb064a1ab21d5c0390f42078440f4269807206843cd8339116d099601c823d03421e6c3d087a5075607ec35b423d864a1aa20c2c7af00721e6416382b5057a133c26881a104161fec0f687f703f6078435241218eee099413484870a5e14b43b88717030a16144cd823d038a04842348456847b13444e984cf0ece1ea4198823d100d1ea63ed83750fc91c5e3d9833d06621bb43d581c50e2d1dc60cf89d30ece06843d983310f551d9e01c88b706621e52286c52d090e1432394c0d30ab5119e01c852d056a14ac16184670e521fba2b9c381127914f617c82d1081220b40a142b385e6108c4a6835f0a79064e0f881ed00fa15ca09fc30503a208cc2ce813d027e0acc3f1801300ba064a3b2c2bf056209822adc1ad03be156a2dec5bd116d025e04680968ebf0b44401437b91ce0dec46c47558612289225bc433096d1d3e03a80ee8e930c044b8437b86f6226a399c03903c222da385c2c70e151cc60d581a1035a214a395c205049904ae05e812a8e5320941304727924e247419a8920896f02f425b470b807207b216dc2db03c6050a18cc039058e0ad40f6430d86320c3221bc437146216d237bc41b0a8212f44c246e5897a184a088c54102211b1e4a88a6e8b1b0a8403c414b85e6052a0a2c4210289152646288390686232a28dc33710850b06160858a8a3316d42e78a34894f0c0c2534513860226b2272c45d133908f60f0823c89bb077c44c44b78612057a24ac4ed12e5124e1708314872b0e5418d427784ee27b223ec0571399) (ReplayFast.packedGroup 6 0xe1c20e813902b6057c0458129057a01fa03ec07d02b904061c78125020227c20d6c3b7077e05720bfc0b9016a004a0bec0b914cd05e620382130b35035e05c80d682ef151422441058a86030a072c545003d036e1ad845681af02d40818144819f104c4df40898a8a21f2039c2d314dd01be17089b680c70a44147865080af10c4093815c80970c1414f8a5a808f245c13788b4808b07e4025817e8087101c1eb842706fa10da020c2eb032d008e0d688bc8037101c2b94019839a00b40e44003800623e400c88d5068e23aa001c01b0006211402080431185006e00d88bb003223542358a110046237a001c0411186006446a8045119a0cdc46f8003117611ac38640458032235400e804111860cdc1a688df11ea276450988af0ac2227a00dc01b008323ac02280411089011602b88eb008a265c46f404580320cc446a404180320d2446a4019808a211402088f9003206f44614019808e006402088f90b1e23d4022884500c6261c1d683c9115e000c45d8a15119a068c0be4063808223e402288450087070c0214047808a21144f0804111f1011600c804111f2163c02288bb142a23d4466894d0a4223fa022c04111f2011446f89dd0035011600c804111f2163c1a088f48087000c45d40418032253447f851f0032253447f80411176286c1cd80448083233402188450006230c1a18040808b147447a4043803206e400dc0031185006602188bb008a006444f8053007601d400d88f9008a011c2c488ff008622ec0df82ee808f006c47c804511ea010c45d8047062e018a023c04711f1018e28e88fe808b006c47c884506aa23aa00cc0191176010e00d88f900060112020c5b111bd0066053801b11f222940208019108a010c053806e8083029c020884500c601be0da8073089a03aa031c041108a029c00d88f90087230c0fc8043003623e423b803b11d2277c247820d00c62334037899905a901be46688c3115e0a14135864a80c701640df82b702ee05e403781051376094c51b40418036010447c4047859223d2020c1b10082011646185b100870c8c46f401b914a006c44f804511be2784422801901ae27744618003034a22ec01d89971436018c1c988af01e2158402188cd0ab207042b189e910110116475801b06ee227a00dc01b00a6017c422804711bd006e4528789003622ec0cd88c3008a070c422801911d6038c2f0831a808b265c46f879711d60dd447e401b91d6000c46181bd108a277419e88de8007000c46f801b108a278447c8089113e287c47e81fb008a033c072855b10fd011602288d50036211400188df005e0bd2044c01b108a000c46f804511aa278447c88eb034207e42ae872901b6161c43f859306d208ac0f088fa808b006c422800311be01644758347132e23e200dc01b0112235200dc0450006237c0d0830d11f2006c1e5855d11fa287c44f401b803616144cd8a8109ca21fc1b488fa861b000c46f830d1426227a186c30d11ea0d4c475430d81ae000c46f84690912006c0d08583132a229445780430ab217844cd830d11f902261a488ea8007000c4228047867a23aa001c00311aa008e19888ea80070ccc24181a1005e11a41908393068a033c475833911ea16242c788ff114a008c02385790afa032c2af857f113e039443f81df0112000c2b24345866611a4017832107260684475833911ea26a42c4858f115e23fc452802301e21592199c8f906470cec475431b91fa133c480430d89ca132c47d42f580b201c2177c51f11990b5629188f48593148c466423785e608da005c25b1411001e005800702610b1e0f787f306dd09fe14a825c84db099c13f826d12ea17720c0c4bb12ed00e601c8180804b00941ca42c380ae1e420cdc039033504860228120837306e423e42bb896a1c3a15ac79d0e5d0a260b983fc84e30c14138417d82fa0dca143c2eb10e9092e01c824a84ff102433b426d84ce12cc358826985f20f5c2e44267880e1ad2132c1d112a50976186843a848702743ac42418a56251a0d6c1a1035a246211fc2f10dc908f612e82a2822f14fc08b422d880e0b4c14a86c70b3507f620381fd0427260427941ff87a608420fec4070ed100861ea80208297108c0a541eb88521d120f4c90303be223a0f3c07112b507961ea849483b71cd410741d980720b1c38581eb099a0aea0e2c6f102a106be26182ee83570c242db41a983b212a20c3c425004106161e88385087216ac1cb41838ad6173c3d689590a6506060f281e7059504860d283ca80fb01f4018894a8117057c156814880cb017c19440418aba26d40204021880a10ea002c7ad000a066200fc413088d00063c7800100ca022c090801f1332007c15e82c304fe0e740c080210306204c1a387e88307060c1a38772830700841e14181803e0af4161827f073a1f4a00fc03905860ad4136849b003e162429682bd03920c444f5851504fe1f4c2878511089e04cc474416780522832090c0650b621ddc19d877a81ff0e1420582d481171e2c032c78500021e3c01c852f058e0ffc29682b507da14ac04581670fde03fc26881ed080604840c0818300ca163c1b5418380720b1c15a81ed0d4e061c1a4833d030607843ca89d50f31060e3f089d50fed060609080390dde1bac18d85950e11048601c81210dde06a43754121807206ac0d7879281ff)))) (q (q (ReplayFast.packedGroup 6 0x48c04b40fd89e203f42068979049106fe260826880670bcc2118a570065043e148810e836718ac08f863283630b6416f8630834f0a5c12241a5853e16e20d1c5a100e5060e16f818280cb0c9c032848f0b6208320cec2990c7d03c6078800483270a2c039418f853a1e9a04cc099053a05ac4ae876503a61d04035818f1491024e295859d01260fbc3b0418d87be23da0c3c4c70e41061618289b682f706540c682a482e70f54322413f886a0aea096c64d0a7618e2056c0ad0bb5043e17d81b0818b1094062410987a2061a037c2ff00dd015e183805681930024335402588be0092062c4050309024e174813e8117101c169825c80ff1024168825c80bb1074219807f0126022a02dc6bb006f1b9c365403382f600dc019814a808b07240e6802d00e1002600485ea804323040d2884080130174010800903a20b8c21a84bf063207b402d896911620a7c3f9804501920e043bc405b8042002425f897b0142074417181ed060225a409280c5137a1ec402d838b0495016e1c0877900b5031628982c304bd016e4b4830103a207d4171830b03ba0a940cf8109018a26cc0ec82cb00b608e4001810f03661d242668193115622fc01f822904de171a087c1d10e8e184c26687d882130744171844b0a2613340d981ec80b7016c2ec40c992d20744171827502e609c413b8a6d143e1d2202cc8c103462322022c3e90b8100461c680b2801300841718045019200440048433060612fc38f824103e10116022807704bd0116096802100b20b8c18883030192067c0ee810f07060bfc18588c7113622ac02288bf07420674084404583f209ac2298044825b008402c82e306220c0c17f812d021f008402c82e306220c0c064825e80b300840e181e7061e069c12f89c900b20fa41f983b9000612fc1b58589070617144724059804214e412f802900e2003c02c89a9037e27240008387061e0a7c17183cd097e15bc24881ed021e25b416283a683cf070c21a83e08387070c010856f061e069c1c38541061e0a8412f84bf083205b4038800f00aa016408782790791070e1428316834f002406484330f3a1c7c0f3417188121014344410987020dea056c0ab015a1a6a069c8ef034e2302063c99b02c9008601080c701a50086010862281a70084311843507ae0e0415d4021821215bc01081c302e21e343c7859d027a21a406941718386008408482e90ade10d43b18547047e05c40928869083e1d8409f80d387ae034a0e1c28f0042070c06485db11410a3e21a8547021221ec1f0828e81a71b84069428f80420f5c0e180c90bb622720e1c02107ae15bc53486c90385034e069843a83871b842fb861f05a2109c0e140d38b761554069428985d21bd2069c5f70ebe187a010c021018f10d4084887b0a8e01761c188ec804304241448409004212fc5028085104e15ac2da857280430174144840901a60b4408482e9018e087c34c8803044e1a5c3488233053a05ac2c5826109d603ec220856d0ad616b42da85c307ca0082063c2890812168c2cc857280bb042409e828905a210242b985bb0aaa087c2da856b104e021408482e9097e1d741478963044e07c40f782b903a605c412d88030272031c02e86aa851f10242b9821f0b6a173c14742898ade0a243448405131e19d2144c1090ade04f414442bb87c2238a144c21f0cf909a620f823482870f5412e41098ade09a437081090c3217c416b837d084e10f42d985b5128a15ac2e78143010a296431082f1057a17ec144830c82130df42b782690dc20aec21482f9087a16ec2aa896b0dc210a421e85bb0aaa042405382f9029a17bc1eb832305a202c412e82f50c1e0a640e8832d0c050aee13482bd0bf909a61c0856f04d20ccc21482bb05e21a14204843d0b6616d44a2856b03d60ce416b8143010a0a24365433984d21b4215dc4290672102421e85b50b9e0aea19cc67f06861a0a199c26906661a7a134c2690ade0ccc19c82f10cea102416883d707c616d42dd856b0aaa050c04282890d3a204417b869a867315bc199834508120ce21a2c6730ce20d0e52c801b9302006a1a0c40901a50ce64c78638866b0c7c050836e86670e0c15eca6905790c8e4b5875f0bdd0b1e050816d058d0c6e46c88e5066a0d0c468802f107d0c5e1c188e286270c4c18b83350a350c5e46e834f10790c4e46788d3068620ea186c53b0c210bd630e86170bf20bbe17c896a85ab178c2f242bd80c60a8c4634063857a018c32c42bd80c60af2164c16b127d0af614a864e851b197c146865685771b4452c86d6851f1b3413d86ce851312f44b2428587aa199a120c2b90f3a26ea092c4330612057c0ae81250e69082631e88e281eb03d4104407b92c608fc23a82f10976259401981d1027604f41848a09048201ec27184c50576115a123c231051e091a129c2dd0389076e14f8313055e10020b9c30105c607444eb8968827b0c2409d84bf05d207440b98a050a960c6405084c5027a076a109c2e9051205ac258861283f70f7c1d240d38a7a034c07081088263104c1b240f581ea04c20e2ca2f13020082098c0610261070e148825c837b103c2b485cd05b61bfa0d7c1d1035d06e62a28458836b0a6c3e141b185a2047c21581c482b70e34274407d860610cc03e84a6827310cc0948160813f0b3c401408f811e027c009407f8866) (q (ReplayFast.packedGroup 6 0x1540c4829d031e049c07a8a650031015602888b1086a02641d4803f0c7a0f6c08685470f0208ec01c80bd027a04ec17684bb0f7601540c288f104b6080445c88c103c206841c185fe80a310d411d803900a201642a3806185da12ec3dd841f09fa13dc26281a909a6127c11a405980a208ec01c803f017a02641d4863d086a0f6c153810d0a8e015617684bb0f76107c27e84f7098a134c0d482350916016409a405181320ea411d8039007e030408a80bd0c7a04f4212854101aa10ec2da856b0b9e04341c08095023a1bfc16d85de807f02641d4863d086a0f6c11d8039061200fc079815901da2274086837906ee0154479832f11b500fe11d80390e46041c21082eb01320ea431e843507b60c2409d81f502b20a1c093803f00c201540548511041a230401083f90baa000c2408051098e1334134854681e708ec01c813d013210941d48309086a057c0ac83e907e604442a382ed0f7613f427b84c5041e08344fd8187032a03ca088c4350c7a0f6c11d8039097222c42a084e707f218f406a843b0b6a173c2b58095022202141b884ab0dfe04760ec860a81e70a9c079410d886a0f6c10440f582de071c3b2406f85c21cb4037800681e7001c2bb80a9857e03d204cc66b015208ec01c84b9021a10cc11d803901e612dc184807702ba02fc0948099063e0efc1be811c826b10d41c08604823b20fc468833711b104361be810c822306643f5860a821b0f5c09f41018b620112079c4a7015102be17684bb0f7613f427b84c503520834269848b14d502a633583d7086a08ec01c8433061204940ae80af0a8e23dc1df88e107c20c7c05488d6815f036c142843501b60df415d40a9866223b204cc3870219022e1848101020e1cd439181388073022c4588038808f101c20486348073022c00483a90c9a003c09780470c720bf43378407015200e41c9809881530ea421a810b07b618f405488ac808f0ea4288812f086a04442a083db0c7a22d449d83b31272262c023865e8153047c32f40998132047c0ff40998cba18cc1e9840701d100e61d4863d0132035410885b50366047c2e780390cb902660848425075218f421d84070cc9022e32680090cc2003c31c8099011619bc06d8099884a026416981c50ccd026633783a90c7a0264202866681330bdc05482110bd6047c32f82170436192431f809901e5022e16984070a520e4c09b82f7084a0f4c0fe84f301161c6c10884eb0b6a0a2c14c821703ee02bc08e856b0a9e0014117873f0c5e162c3164009801219aa04ac5f50be6094c2f640098c9a0254004813512fe12cc0a48387083205c41e7866f080e14ec31b81830ae905c617e866f080e074a0a4c28502e207b209ac095001e193425981490c52101c1eb8134829312cc0a48173880e19ba062c0c5029310a43a289450b6615ca09ac2fd0159002604a800f001225fc1eb84b302921a8c0b981350d2905ce213843b0b6a173c2b582dd0a6a0b6c33a40098c9a003c0048695043217f2074c2df085229d4108843b130603a204ac0950cd5031620384050db1025633081c90c9a10d404a8547032203140b9419185d20644064417382e607ec1c3841903f2087429d40c5886a151c175810b018a06440b9421d879e15d410b862f0306191a0fdc4070812085c33c417383f605cc0fc41fb880e101410b86c082e7085c0b9409581b6031404a8171050a07e6058871a818b002414280c5080a087c31240c5815203120f6c2fd03a5079617e83d703a5077636a840507aa074e0588a748393003c31c4149880e1024339413585d2032451b809d03a603c60758a3b01dd03a602480f1026902b60568a74812b0bb43dd84bb01361802007c00f0c9901ae22a87fe801f003c32b40418b6a10642b585cf0f5a06644a786ff01f6021427584ab03f60dc201bc50b0c3d003e0e4800f006e18dc4bf80410d0900de00781c9006e12cc035403780d61a1406d86d50c460bb43dd84bb07020874358803704b2094404a80c880d703a43428623043a1ac4035803681d30b8431b866f02160a14074807d0cd503a6203810b0cce13b42b784210c921b7444b80fb149d01f621089f300fa0522007c1c9001e0fdc330400f83ba07240078660807328b432d400f8cde109c007866706fa0792007c303128618fc00782150c91003e45883031286027425f8039066a1d5c00780e883bb07240ee81e7896619820eec5eb081208642b985b50c92198433784bf105e0a8410e863e83b319ac21284f914c617a20e6c2170d79072632b864d031a05fc0e484bd10f60274343824283930c2c21a854702fe0ba40c8c4bf132228dc26c81d5139505fe10b8648801f003c3a74161842e19ea074c17f01d21db40b0403985d212fc51b80390572074c39d418d819a1932014c0291389036e17684ff0f75033610f85ea818b0c2c1d140a3886a0f5c0c6409582d60ba4130858b01f613ac062406b897e028a01dc09b01d5005e1b789a3063a036a005c2f10986258c1218a37057e0ae4501803b00d6002c3f98017143501ae1788a3703a60274261896501de03ac03580cc80730254388401785e213fc3ea82630956005c01c40f3897a0b240ea82b910f612f43ae816b053a0254144873701e629ac0c8818e8387106c29b84d509f613d4262417d924624a419e885a82470c1c0be815901d6) (ReplayFast.packedGroup 6 0x6c180896f0d6a058c2a288bc8033002c2a28019000609f414f800b11620c0404485450082006c099848d04aa008a007c8b10cad000e005830112de19bc00188b1001e0a7c0164041860201f42a284d50562135c232820b02f6128a016c657081e0b7c31f8177079e13bc04a85328033294c22440038006151422c88b10d0222c4007829f0006290400d84590cf6012429884ef122214142228018803705d4283802d01dd006629884ef00821a2c33b832500ca1274486890900d6159a001c97f0005003e1828a1d00f2003c2a28002801f26e41738079001e151402a400f801e02b44dc82b11452029c18282af050604643aa82cd00f225a40258545003613bc4b085cd0ba625142cb804305520062021c42d02a9006602181a70031003e03c85451162003a056c0ad015e0c144dc82af0502062410380ed0e2603aa057c305128102b610181f281532474490833710b1027e1c684330252004c1c883cc812716244b1408d87d627da027c493009d020e01a80ee80ff10bc072407d8a8a28aa03dc349066e2452033c09d097e0dba030c0bf00ad017e455899911b1017615686ae80b712fc0b6405983d207840f188808007000c346405580061b6a021c0030d65006e00186a08033000c361400f80061b4a005c0030cd9002609b82d90a5208c41558502800f189c001c0030cae0f5c007800b001218e400384b70cd5002e214801b0016006431b8409087616d42e7805e803310a400c8409087616ec32f8555013e079a01cc09d12f5006e00d80430cdd006e00d800f00320024204866b025618e4213843b0b76155417781e68037001c007c00f003219bc05480c90bd6154c324400f8966006400d800f0bd60894324401b801217ac330834100f618e200cc00b0c6d003e00586850c461afc2138a628017002c00780030cde006c02f400f801600240d7864909660894330400b801617ac001865712fe002433780a90cc219ac11684b70c710026004864c801b265c2694009801a0024021800e801b003401d866105ee198431b84090012003c4b585a3084e16641eb843a801b00240068019019a001c06b805d0cd50066330856f12fe192410c85ea801b0024007800d0cce020c335807d0cc2085c2b78648801b19bc4ba85eb043e079a005c9750bd5002631c864d0012101c0f24009801a19bc004840905fa10a401c84b3001601641eb805500fd003600680090d1e12cc342800b02c10036004800d013619bc25d818102960acc4d1400d801225fc01c80190cae199c167800c80330bf40ee40098c72193402d80090bd607ac2ba85cf0032017e3378a590cad016e00c80030152195a00cc05b003212cc30a867d06821b2a00cc01909660bf41eb85c90745006602d805f01921bdc43d82fd00c207ac4a285b3043e006434240618bee188c046861a80b717ac259856f00b5017e02f85eb018a193202fc5eb09660184142805f080a02b202fc6cd043e1b52029c0a70df1013e1528078808f0ca4027805f02b10106024867a8067130c50140078006001c4bf84b3008e010431886550362000c21283a9086a00ca020c179000e00ee259866e800f000c00386568067071427980410ca5001e33080a9000e000c1d484350976002c324803b0136060411b8033029626941cf863d012500ee003863905f2023431b4007800e0ea401d80bd024600fa01dc64d0c6e198417b808c8057026c01d805301dd001e0cb82b1055a051407d809b075202bc00380b70ba2056407380670056049a05bc0d70ccd02be4ba866e815305e433740a3938219aa046c2d708120232030c2f900c101f6172807c807308ec01c40098476002204cc663116d025624e82970a4d024e04981e3110d024e26e890e801b101417c800c811b10941e9827e81071464084406f8692219a030c2fd0d950036214800c80b30794365404980921a0202ac295039901260b1867680331024279400d852a050a003c3d101fd001611984008007000c00282e9047600e40e88a368007001411d8039086a001c3b180030b3a1e3404985468007001400180c8800f0014064823b007206d4001400587ae015400380db000a08ec1c9810b008e19bc330863705f203a2002c055000e036c0028173053608cc1708429087616d42e7866f0c92225c22d84eb0e7e18da002c0db00a20014203804712fe17242f4400580a2036c1c9823b000a25fc2e485ea800b10a421d85b50ad601441088a750092003408d866f000a18da006c65d01d218ca003c00d000e18e4214866f0c92094c333400d85da1eec11d803909ee003426281a914d612ec25984350cc20154057806109a6029c245871b07c200641364055800e18e2028c2fb0cbd00fe001866a8043075c05b835d011a020a00cc8c101a600840d0846f117100362278451037d001e04c83a9000e028a001c3a90a2227040014007803210d400388b10019001e00c8435000e003606d8546800f006420c823b0072026421283a9061204ec2a084b90a22000c00380bd017e030400683d70002019403b877d0efe236c1d983b1115a055c03782b504020d64010826707cd003604c83a90281001e04c83a9047600e409e830902be05641f88007001a0adc076400d87520034003810b083210d427380a501a2179c30383df01b211c200cc23b007200fc05f830900a2))) (q (q (ReplayFast.packedGroup 6 0x197c09780a30a22047c0878291116618dc08582a2802304cc005400f8006001433080110c6e003c01081450056040a008c0110cde000c33082f9037a20d44a28657053a004a002c0110006198400282170c99001621686670cde000c330827b0b9a175c4a285550006198417c807302a2046400240118006198400580090c9a10b400889750c6e12ec00a853f022e195c15881c30cce103412380fd0ad2197c31f894500a60cb2002c0030cc20a2c14a82990522195c31f80050cbd00460018661001f08942f540098006085c33040038076000c32680110c92002c004865f034a003a004c00b0a8a000c326801f0c7202c40088649039e01fc33580090cae1634007c2150c7d000e005800f0c6e004432484130a8a0d9425980030c7219bc2f5842d081e021c0558569128a054c0a780510232076c111863e8023009425f8010804b12fc0058413003e009404e89ef01e1009600f8639085a193425f800b020a19bc171800f0c6e17ac3a285750ad6066404281f103aa15144c889cb09b1007e098800a8023002c082866f001e18dc171897b06321fe404280a1012215d40cc85710bae253c00f80250c7204ec2ab898d12920304008827312d1009601c85eb00a21c5200fc00b020a19bc0da84ef0cad007631f82270cc100662ba89450ea6167c0c9400985f6002200bc06103550056016800a8023074417183010595003e2b786491066026c2f581b904321932006ca45001610540498032800f255c006400180460c2409d80490182001c005841306ca0a9c1518213001e0004194851107ba042c06f8011095e005c3c189c5006a0c4c21f84028023131c24f84988003003c005800708260d9418482a3005a04ec1538213033e10c4024802303ea0f6404581ad000227240e084a1093e0cfc00e87b70022005400f8019004a220c0f08894804b077c0f1890a803f218c449809901ba01a411540158276002c218800708260d9418482a70002127c250833f00920a8c016800f07b2022c0d6801d00220c8400a802304261edc0e081bb139208ec0cf81f5003e22dc012809902ca15e42be80cb0b2615ec44480dd0455004600884ae804b2144415857b03be031c2c2401f800e002c209836506120a9c00084a1001e0f640248431054600b404581ad003a0c8400a858f004604ec109849f067e07040dd89c9033e07d419e801f049e095c280854d05960d7c04080250af620da012c58513360dd442584e510e5007e218830912aa2684105401d854e127c250833f038206ec01189c9054608ec184813b0426067c05f80c103ea00a400f801d004e009419e8847109a11842bd8585133605a450c8015014a20a2012c85f116e228c48984610049009e22f8331066e22dc4288027004b16942bd401d8046272400f833f04760c2409d803108be00dc03d8349003a22dc0b485790b02032c2d48121004a24d439588a6806f117c19f823b061204ec4278849004e05a42bc8581019616a40128831049a02044fd886502b60f2c1e0804c8063008c18481f510ba241449680e3075e24c444884cf138a00c44aa820a80530a9c0cf82a30276093c11e825709be14042a684e105960f3426d809f0102046401e83630052233c02f8349107900a60148331066e22dc428886d10d621c423184810af612944f1402991a20cf441d401f8052007c430833d126500a649b806f125d007e198833710dd000618480490182002c003841306ca0a8c045813b054e084c0118001040e081412581cb005201c4017836f06da133404640018612002c00781ad000e104c1b282a302760a9c10984310046134c000815d024a0ed41dd816f01660d8c2de831b0032077c3e4401986fe177a007c0cf0015001e0038023061204ec005841306ca018c021821305aa198414882250c85001e00f8023000e006402480c100ee01c43c1802f06de00dc01f84d1001d00fe39380e1111a0cec4454037932e040200fc01900920304011801f132e16c40228076803f104c21880190092008c184815d088e26a40b3802f06de134400f4019801610c42098447001601240608019132e00fc26884cf000202fc184813b0862104c4df815d0b1e0104158820b0336011c01b85af06ce03dc0474047882610c4184813d058e07bc39d83610569010602480190182265c01f8413137e163c21884d1099e00041848147006e04f44b8880d036e184a01bc03f0046010433585110f6e256c01b817c80830c240ae8023027604941da803512b6010200cc0c10612152450f80470032134c21982b10976057418889991496151a024c3090b6e002a021c63b05320a4c32c403f807e02a2020c31f143602cc02c85de807f062c42a833d123500b617681168047289c005401f918a231c19d88ca803712fc26c40138dd221dc382400f924a247c198892a800715141808315055e289c001800f009e02ec0098413003e294404683f1025e0db407c80968033264c195401386020c54001804f0176003c1578a2700320084209801f002629441f883888033000c180804f00da020a007c3011312124c0898003088a00fa001c00b0b72002c18080890516002c4bf800f060225bc0018509003219ec36284ef0a4a0f3c0bb401980160a7c145897f001e000c284801b09de104c2a2801908920f3c29286768037003c458800b053e) (ReplayFast.packedGroup 3 0xbc51c805d000e1cec03a8057058219ac0518511051a0c94491400580061984005814d05f200143248009001a105c04e866f0c6e12fc41a86570032281409640098006001432480090cc20be400584bf0a7e19bc007864d03a2099431b88350cae0ba449f816b033a068a007c003019a1982004c0050c92000c33082f9018619bc00485eb0e2a15d42b584bf001e099410f864c801f002c20986370332111c04287568013001432480c30cde000c33082f90016104c20b809d0c6e12fc4c8801b06e212141ad84c9140a20d432b40058006198400282210c7d001600280090c99001600280030cc20534008866b001e)) (q (ReplayFast.packedGroup 1 0x5a000c0050c7200040018661031a001e002863900461934001866102fe001431c800b082626fc0018661013a03ac07780b9016a019c12184bf0b12) (ReplayFast.packedGroup 0 0x1000e17ac00580050c72000c3308225003a087c324864d00b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14736 : (runProg 6 (evenMask 217) (s14736,get4 s14736 0) p14736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h63 h64 h76 h80 h88 h100 h102 h103 h104 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4117 u12 12) u63 63) u76 76) u127 127)
  have u81 := (R (R (R (R Z4118 u12 12) u63 63) u76 76) u127 127)
  have u33 := (R (R (R (R Z4119 u12 12) u63 63) u76 76) u127 127)
  have u97 := (R (R (R (R Z4120 u12 12) u63 63) u76 76) u127 127)
  have u36 := (R (R (R (R (R Z5020 u12 12) u63 63) u76 76) u100 100) u127 127)
  have u39 := (R (R (R (R (R Z5035 u12 12) u63 63) u76 76) u103 103) u127 127)
  have good : Claims4 f s14736 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6604 u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1186,(R u109 Z2326 109),Z4785⟩,⟨⟨(R u65 Z232 65),Z6948,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1408,(R u49 Z2590 49),(R (R Z5126 u63 63) u127 127)⟩,⟨⟨Z491,(R (R (R Z7488 u16 16) u64 64) u80 80),Z491,Z491⟩,(R u93 Z1581 93),(R Z2993 u124 124),Z6008⟩,⟨(R Z958 u17 17),(R u39 Z2039 39),Z3495,(R (R Z6324 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6692,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u24 Z1212 24),(R u109 (R u102 Z2364 102) 109),Z4857⟩,⟨⟨(R u102 Z292 102),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1450,(R u120 Z2667 120),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R Z536 u12 12),(R Z7697 u104 104),(R Z536 u12 12),(R Z536 u12 12)⟩,(R (R Z1762 u97 97) u100 100),(R u60 Z3068 60),Z6076⟩,⟨(R u24 Z990 24),Z2183,Z3615,Z6388⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6786 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1323,(R (R Z2461 u16 16) u64 64),(R (R Z4952 u12 12) u76 76)⟩,⟨⟨Z343,(R (R Z7416 u16 16) u80 80),Z343,Z343⟩,(R u93 Z1494 93),(R u102 Z2777 102),Z5492⟩,⟨(R Z694 u16 16),(R u36 Z1827 36),(R u120 Z3305 120),Z6146⟩,⟨Z1030,Z2225,Z3823,Z6444⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6845,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1354,(R u49 Z2531 49),(R (R (R (R Z5011 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u24 Z369 24),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u24 Z369 24),(R u24 Z369 24)⟩,(R u93 Z1527 93),(R u113 Z2927 113),Z5958⟩,⟨Z776,(R u102 Z1957 102),Z3382,(R Z6262 u104 104)⟩,⟨(R u24 Z1108 24),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z4737 u12 12) u76 76),Z6552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6614 u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1195 u88 88),(R u45 Z2333 45),Z4799⟩,⟨⟨(R Z270 u38 38),(R Z6963 u104 104),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1412,(R u113 Z2604 113),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨Z503,Z7533,Z503,Z503⟩,(R u93 Z1593 93),Z2999,Z6020⟩,⟨Z967,(R u109 Z2115 109),Z3503,(R (R Z6342 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6721,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u24 Z1223 24) u56 56),(R u45 Z2386 45),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z308,(R (R Z7298 u16 16) u80 80),Z308,Z308⟩,(R u29 Z1473 29),Z2731,Z5321⟩,⟨⟨Z556,(R Z7710 u104 104),Z556,Z556⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R u45 (R u29 Z3115 29) 45),Z6096⟩,⟨(R u24 Z1000 24),Z2189,Z3639,Z6408⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6797,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1333,(R (R Z2486 u80 80) u104 104),(R (R (R (R Z4965 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z350 u103 103),(R (R Z7437 u16 16) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1498 93),(R (R Z2839 u103 103) u127 127),(R (R Z5531 u63 63) u127 127)⟩,⟨(R Z721 u80 80),(R u36 Z1831 36),Z3317,Z6164⟩,⟨(R Z1037 u88 88),Z2239,Z3866,(R Z6502 u104 104)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6856 u104 104),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1360,(R u113 Z2551 113),(R (R Z5045 u12 12) u76 76)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u93 Z1531 93),Z2942,Z5974⟩,⟨(R Z907 u17 17),(R u102 Z1969 102),Z3451,(R (R Z6294 u16 16) u80 80)⟩,⟨Z1140,(R u109 Z2313 109),(R (R Z4749 u12 12) u76 76),Z6564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6622 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1199 u88 88),(R u109 Z2356 109),Z4815⟩,⟨⟨(R u102 Z283 102),Z6992,(R u102 Z283 102),(R u102 Z283 102)⟩,(R u60 Z1420 60),(R u113 Z2614 113),Z5194⟩,⟨⟨(R Z507 u76 76),(R Z7565 u64 64),(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1653 u80 80) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z6042 u16 16) u80 80)⟩,⟨Z971,(R u109 Z2128 109),Z3546,Z6350⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6755,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1255 29),(R u109 Z2412 109),(R (R Z4908 u12 12) u76 76)⟩,⟨⟨(R u39 Z320 39),Z7323,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1486 93),(R u120 Z2764 120),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R Z562 u76 76),(R Z7740 u64 64),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u36 Z1819 36),Z3158,Z6120⟩,⟨(R u24 Z1008 24),Z2203,Z3756,(R Z6418 u104 104)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6810 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1342,(R u113 Z2507 113),(R (R Z4980 u12 12) u76 76)⟩,⟨⟨Z354,(R (R (R Z7445 u16 16) u80 80) u104 104),Z354,Z354⟩,(R u29 Z1503 29),(R u120 Z2877 120),(R (R Z5607 u63 63) u127 127)⟩,⟨(R Z747 u16 16),(R u36 Z1835 36),Z3333,Z6200⟩,⟨(R u93 Z1070 93),Z2243,Z3875,Z6524⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6861 u104 104),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1388,(R u113 Z2555 113),Z5060⟩,⟨⟨(R u1 Z408 1),(R (R Z7469 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1535 93),(R u60 Z2962 60),Z5990⟩,⟨Z926,(R (R u102 Z1974 102) u104 104),Z3458,(R (R Z6306 u16 16) u80 80)⟩,⟨(R Z1145 u88 88),(R u109 Z2318 109),Z4757,Z6576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6648,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u24 Z1204 24),(R u109 (R u102 Z2360 102) 109),Z4827⟩,⟨⟨Z287,Z7017,Z287,Z287⟩,(R u60 Z1431 60),Z2626,Z5228⟩,⟨⟨Z512,(R Z7622 u64 64),Z512,Z512⟩,(R (R Z1658 u80 80) u88 88),(R u60 Z3060 60),Z6068⟩,⟨(R Z985 u81 81),Z2176,Z3591,Z6368⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6782 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1304 u81 81),(R Z2457 u16 16),(R (R (R (R Z4936 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z331,(R (R Z7404 u16 16) u80 80),Z331,Z331⟩,(R u93 Z1490 93),(R u120 Z2773 120),Z5429⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u36 Z1823 36),Z3207,Z6136⟩,⟨Z1023,Z2221,Z3763,Z6428⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6831 u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1347,(R u49 Z2525 49),(R (R Z4991 u12 12) u76 76)⟩,⟨⟨Z360,(R (R (R Z7453 u16 16) u80 80) u104 104),Z360,Z360⟩,(R u29 Z1507 29),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z5852 u63 63) u127 127)⟩,⟨(R Z771 u80 80),Z1871,Z3352,Z6242⟩,⟨(R u93 Z1083 93),Z2269,Z3881,(R Z6538 u104 104)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z6937 u16 16) u80 80),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1393,(R u49 Z2576 49),Z5100⟩,⟨⟨Z455,(R (R Z7477 u16 16) u80 80),Z455,Z455⟩,(R u29 Z1556 29),Z2982,(R Z5998 u104 104)⟩,⟨(R Z933 u81 81),(R u39 Z1987 39),Z3488,(R (R (R Z6318 u16 16) u80 80) u104 104)⟩,⟨(R u24 Z1154 24),(R u109 Z2322 109),Z4772,Z6586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6606 u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1187,(R u109 Z2328 109),Z4786⟩,⟨⟨Z244,Z6950,Z244,Z244⟩,Z1409,(R u49 Z2591 49),Z5146⟩,⟨⟨Z492,Z7517,Z492,Z492⟩,(R u93 Z1582 93),(R Z2994 u124 124),Z6012⟩,⟨(R Z959 u17 17),(R u36 Z2048 36),Z3498,(R (R Z6326 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6696,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1213 24),(R u109 Z2365 109),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u102 Z293 102),(R Z7145 u104 104),(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R Z1462 u76 76) u124 124),(R (R Z2678 u100 100) u124 124),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z550,Z7703,Z550,Z550⟩,Z1765,(R u60 Z3072 60),Z6078⟩,⟨(R u24 Z994 24),Z2184,Z3618,Z6392⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6787 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1327,(R (R Z2483 u80 80) u104 104),(R (R Z4954 u12 12) u76 76)⟩,⟨⟨Z347,(R (R Z7421 u16 16) u80 80),Z347,Z347⟩,(R u93 Z1495 93),(R u102 Z2780 102),(R (R Z5502 u63 63) u127 127)⟩,⟨(R Z695 u16 16),(R u36 Z1828 36),Z3306,Z6148⟩,⟨Z1031,Z2235,Z3854,(R Z6446 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6848 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1355,(R u49 Z2532 49),(R (R Z5036 u12 12) u76 76)⟩,⟨⟨(R u24 Z372 24),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u24 Z372 24),(R u24 Z372 24)⟩,(R u93 Z1528 93),(R u113 Z2928 113),Z5960⟩,⟨Z894,(R u102 Z1960 102),Z3413,Z6270⟩,⟨(R u24 Z1111 24),(R u45 Z2297 45),(R (R Z4739 u12 12) u76 76),Z6554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6616 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1196 u88 88),(R u45 Z2335 45),Z4811⟩,⟨⟨(R Z272 u38 38),Z6983,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1413,(R u113 Z2605 113),(R (R Z5182 u63 63) u127 127)⟩,⟨⟨Z504,Z7534,Z504,Z504⟩,Z1606,(R u60 Z3009 60),Z6024⟩,⟨Z968,(R u109 Z2116 109),Z3505,(R (R Z6344 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6723 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u24 Z1224 24) u56 56),(R u45 Z2395 45),(R (R Z4904 u12 12) u76 76)⟩,⟨⟨(R u39 Z309 39),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u29 Z1483 29),Z2734,Z5328⟩,⟨⟨Z557,(R (R Z7711 u64 64) u104 104),Z557,Z557⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R u109 (R u93 Z3141 93) 109),Z6108⟩,⟨(R u24 Z1001 24),Z2197,Z3708,Z6412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6802,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1335,(R (R Z2487 u80 80) u104 104),(R (R Z4967 u12 12) u76 76)⟩,⟨⟨(R Z351 u103 103),(R (R Z7438 u16 16) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1499 93),(R u120 Z2867 120),(R (R Z5541 u63 63) u127 127)⟩,⟨Z722,(R u36 Z1832 36),Z3319,Z6180⟩,⟨(R Z1038 u88 88),Z2240,Z3868,(R Z6504 u104 104)⟩⟩,⟨⟨⟨Z173,(R Z6858 u104 104),Z173,Z173⟩,Z1368,(R u113 Z2552 113),(R (R (R (R Z5046 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u93 Z1532 93),Z2946,Z5976⟩,⟨Z920,(R (R u102 Z1971 102) u104 104),Z3452,(R (R Z6296 u16 16) u80 80)⟩,⟨(R Z1142 u88 88),(R u109 Z2315 109),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R Z6570 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6624 u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1200,(R u109 (R u102 Z2357 102) 109),Z4820⟩,⟨⟨Z284,(R Z7001 u104 104),Z284,Z284⟩,(R u60 Z1422 60),(R u113 Z2615 113),Z5208⟩,⟨⟨(R Z508 u76 76),(R Z7589 u104 104),(R Z508 u76 76),(R Z508 u76 76)⟩,(R Z1654 u88 88),(R Z3049 u124 124),Z6046⟩,⟨Z979,Z2136,Z3547,Z6360⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6766,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1281 93),(R u109 Z2421 109),(R (R Z4909 u12 12) u76 76)⟩,⟨⟨Z321,Z7351,Z321,Z321⟩,(R u93 Z1487 93),(R u102 Z2768 102),(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R Z563 u76 76),(R Z7745 u104 104),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u36 Z1820 36),(R Z3181 u64 64),Z6128⟩,⟨Z1017,Z2209,Z3758,(R Z6420 u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6812,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1344,(R u113 Z2508 113),(R (R Z4984 u12 12) u76 76)⟩,⟨⟨(R u24 Z356 24),(R (R Z7447 u16 16) u80 80),(R u24 Z356 24),(R u24 Z356 24)⟩,(R u29 Z1504 29),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z5646 u63 63) u127 127)⟩,⟨(R Z748 u16 16),(R u36 Z1836 36),Z3337,(R Z6202 u104 104)⟩,⟨(R u93 Z1076 93),(R u60 Z2248 60),Z3876,Z6528⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6874,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1389,(R u113 Z2556 113),Z5071⟩,⟨⟨(R u65 Z434 65),(R (R Z7470 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1536 93),Z2965,Z5992⟩,⟨Z927,(R (R u102 Z1976 102) u104 104),Z3460,(R (R Z6308 u16 16) u80 80)⟩,⟨(R Z1147 u88 88),(R u109 Z2319 109),Z4761,Z6578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6656,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u24 Z1206 24),(R u109 Z2361 109),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1440,Z2628,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z524,Z7688,Z524,Z524⟩,(R (R Z1737 u33 33) u38 38),(R u60 Z3061 60),(R Z6070 u104 104)⟩,⟨(R Z986 u81 81),Z2177,Z3595,Z6376⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6783 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1307,(R (R Z2458 u16 16) u64 64),(R (R Z4940 u12 12) u76 76)⟩,⟨⟨Z332,(R (R Z7409 u16 16) u80 80),Z332,Z332⟩,(R u93 Z1491 93),(R u120 (R u102 Z2774 102) 120),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7832 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u36 Z1824 36),Z3208,(R Z6138 u104 104)⟩,⟨Z1024,Z2222,Z3764,Z6434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6837,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1348,(R u49 Z2526 49),(R (R Z4995 u12 12) u76 76)⟩,⟨⟨(R u24 Z363 24),(R (R Z7454 u16 16) u80 80),(R u24 Z363 24),(R u24 Z363 24)⟩,(R u29 Z1508 29),Z2893,(R (R Z5868 u63 63) u127 127)⟩,⟨(R Z772 u80 80),(R u109 (R u102 Z1905 102) 109),Z3357,Z6256⟩,⟨(R Z1091 u81 81),(R (R Z2291 u76 76) u124 124),(R (R Z4734 u12 12) u76 76),(R Z6540 u104 104)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1394,(R u49 Z2578 49),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z459,(R (R Z7481 u16 16) u80 80),Z459,Z459⟩,(R u29 Z1565 29),Z2989,(R Z6000 u104 104)⟩,⟨(R Z934 u81 81),(R u39 Z1996 39),Z3489,(R (R (R Z6320 u16 16) u80 80) u104 104)⟩,⟨(R u24 Z1155 24),(R u109 Z2323 109),Z4773,Z6588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6608 u104 104),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1190,(R u45 Z2330 45),Z4794⟩,⟨⟨Z247,(R Z6951 u104 104),Z247,Z247⟩,Z1410,(R u113 Z2602 113),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨Z495,Z7522,Z495,Z495⟩,(R u93 Z1590 93),(R Z2995 u124 124),Z6014⟩,⟨(R Z960 u17 17),(R u45 Z2084 45),Z3500,(R (R Z6328 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6704,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z1215 24),(R u45 Z2383 45),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z294,(R (R Z7200 u16 16) u80 80),Z294,Z294⟩,(R (R Z1463 u76 76) u124 124),(R u49 Z2682 49),Z5313⟩,⟨⟨Z551,(R Z7704 u64 64),Z551,Z551⟩,(R u39 (R u36 Z1770 36) 39),(R (R u60 Z3075 60) u64 64),Z6080⟩,⟨(R u24 Z995 24),Z2185,Z3619,Z6396⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6791 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1329,(R Z2484 u80 80),(R (R Z4959 u12 12) u76 76)⟩,⟨⟨(R Z348 u103 103),(R (R Z7435 u16 16) u80 80),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1496 93),(R u120 Z2817 120),(R (R Z5508 u63 63) u127 127)⟩,⟨(R Z719 u80 80),(R u36 Z1829 36),(R u120 Z3310 120),Z6154⟩,⟨Z1035,Z2236,Z3860,Z6496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6852,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1356,(R u113 Z2549 113),(R (R Z5040 u12 12) u76 76)⟩,⟨⟨Z380,(R (R (R Z7462 u16 16) u80 80) u104 104),Z380,Z380⟩,(R u93 Z1529 93),(R u113 Z2933 113),Z5968⟩,⟨(R Z904 u17 17),(R u102 Z1967 102),Z3417,Z6280⟩,⟨Z1128,(R u45 Z2302 45),(R (R Z4740 u12 12) u76 76),Z6556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6618 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1197 u88 88),(R u45 Z2336 45),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u102 Z277 102),Z6986,(R u102 Z277 102),(R u102 Z277 102)⟩,Z1414,(R u113 Z2612 113),(R (R Z5186 u63 63) u127 127)⟩,⟨⟨Z505,Z7536,Z505,Z505⟩,(R (R Z1629 u16 16) u64 64),(R (R Z3046 u124 124) u127 127),(R Z6026 u64 64)⟩,⟨Z969,(R u109 Z2121 109),Z3506,(R (R (R Z6346 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6733 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u24 Z1226 24) u56 56),(R u45 (R u39 Z2397 39) 45),(R (R Z4905 u12 12) u76 76)⟩,⟨⟨(R u39 Z310 39),(R (R Z7300 u16 16) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u93 Z1484 93),(R (R Z2757 u38 38) u56 56),Z5334⟩,⟨⟨(R Z559 u76 76),(R Z7733 u104 104),(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1815 u97 97) u100 100),(R u109 (R u93 Z3150 93) 109),(R (R Z6110 u16 16) u80 80)⟩,⟨(R u24 Z1002 24),Z2198,Z3710,Z6414⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6808,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1336,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R (R Z4978 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z352 u103 103),(R (R Z7442 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1500,(R u120 Z2868 120),(R (R Z5571 u63 63) u127 127)⟩,⟨Z724,(R u36 Z1833 36),Z3320,Z6192⟩,⟨(R Z1040 u88 88),Z2241,Z3873,Z6508⟩⟩,⟨⟨⟨Z179,(R Z6859 u104 104),Z179,Z179⟩,Z1370,(R u113 Z2553 113),(R (R (R (R Z5050 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R u93 Z1533 93),(R u60 Z2958 60),Z5980⟩,⟨Z921,(R (R u102 Z1972 102) u104 104),Z3454,(R (R Z6298 u16 16) u80 80)⟩,⟨(R Z1143 u88 88),(R u109 Z2316 109),Z4753,(R Z6572 u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6636,Z35,Z35⟩,(R u24 Z1202 24),(R u109 Z2358 109),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z285,Z7004,Z285,Z285⟩,(R u60 Z1426 60),(R u113 Z2616 113),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R Z509 u76 76),(R Z7597 u104 104),(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1656 u80 80) u88 88),(R (R Z3050 u124 124) u127 127),Z6062⟩,⟨Z980,Z2156,Z3550,Z6364⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6770,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1286 93),Z2435,(R (R Z4919 u12 12) u76 76)⟩,⟨⟨Z328,(R Z7382 u64 64),Z328,Z328⟩,(R u93 Z1488 93),(R u102 Z2770 102),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7772 u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u36 Z1821 36),(R Z3182 u64 64),Z6130⟩,⟨Z1018,Z2219,Z3759,Z6424⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6829,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1345,(R u113 Z2512 113),(R (R Z4989 u12 12) u76 76)⟩,⟨⟨Z357,(R (R Z7451 u16 16) u80 80),Z357,Z357⟩,(R u29 Z1505 29),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z5737 u63 63) u127 127)⟩,⟨Z750,(R u36 Z1837 36),Z3339,Z6224⟩,⟨(R u93 Z1077 93),(R u60 Z2254 60),Z3878,Z6534⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z6886 u16 16) u80 80),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1390,(R u113 Z2557 113),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z7472 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1554 29),Z2978,Z5994⟩,⟨(R Z930 u81 81),(R u39 Z1983 39),Z3462,(R (R Z6312 u16 16) u80 80)⟩,⟨Z1148,(R u109 Z2320 109),Z4766,Z6580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6660,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u24 Z1207 24),(R u109 Z2362 109),Z4838⟩,⟨⟨(R u102 Z289 102),(R (R Z7075 u16 16) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1441,(R u60 (R u36 Z2648 36) 60),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z525,(R Z7689 u104 104),Z525,Z525⟩,(R u102 Z1755 102),(R u60 Z3066 60),(R Z6072 u104 104)⟩,⟨(R Z988 u81 81),Z2178,Z3613,Z6378⟩⟩,⟨⟨⟨Z87,(R (R Z6784 u16 16) u80 80),Z87,Z87⟩,Z1321,(R (R Z2459 u16 16) u64 64),(R (R Z4941 u12 12) u76 76)⟩,⟨⟨Z334,(R (R (R Z7410 u16 16) u64 64) u80 80),Z334,Z334⟩,(R u93 Z1492 93),(R u120 Z2775 120),(R (R Z5442 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u36 Z1825 36),Z3209,(R Z6140 u104 104)⟩,⟨Z1025,Z2223,Z3774,Z6436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6839,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1349,(R u49 Z2529 49),(R (R Z5000 u12 12) u76 76)⟩,⟨⟨(R u24 Z365 24),(R (R Z7455 u16 16) u80 80),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u29 Z1509 29),(R u49 Z2895 49),Z5954⟩,⟨(R Z773 u80 80),(R u109 (R u102 Z1906 102) 109),Z3373,Z6258⟩,⟨Z1095,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z4735 u12 12) u76 76),Z6544⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6940 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1395,(R u49 Z2579 49),(R (R Z5114 u63 63) u127 127)⟩,⟨⟨Z478,(R (R Z7484 u16 16) u80 80),Z478,Z478⟩,(R u29 Z1567 29),Z2990,Z6004⟩,⟨Z936,(R u39 (R u36 Z2035 36) 39),Z3491,(R (R Z6321 u16 16) u80 80)⟩,⟨(R u24 Z1158 24),(R u109 Z2324 109),(R (R Z4783 u63 63) u127 127),Z6592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6612 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1193,(R u45 Z2332 45),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z261,Z6952,Z261,Z261⟩,Z1411,(R u113 Z2603 113),Z5176⟩,⟨⟨Z502,Z7525,Z502,Z502⟩,(R u93 Z1591 93),(R Z2998 u124 124),Z6016⟩,⟨(R Z962 u17 17),(R u109 Z2110 109),Z3501,(R (R Z6330 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6716 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z1218 24),(R u45 (R u39 Z2384 39) 45),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z300,(R Z7257 u104 104),Z300,Z300⟩,(R (R Z1464 u76 76) u124 124),(R u113 Z2720 113),Z5314⟩,⟨⟨Z555,(R Z7706 u104 104),Z555,Z555⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R u60 Z3078 60) u64 64),Z6092⟩,⟨(R u24 Z996 24),Z2187,Z3620,(R Z6398 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6796,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1330,(R (R Z2485 u80 80) u104 104),(R (R Z4964 u12 12) u76 76)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1497 93),(R u120 Z2820 120),Z5526⟩,⟨(R Z720 u80 80),(R u36 Z1830 36),(R (R Z3313 u124 124) u127 127),Z6156⟩,⟨(R Z1036 u88 88),Z2237,Z3861,Z6500⟩⟩,⟨⟨⟨Z141,Z6853,Z141,Z141⟩,Z1358,(R u113 Z2550 113),(R (R (R (R Z5041 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u93 Z1530 93),(R u113 Z2934 113),(R (R Z5970 u16 16) u80 80)⟩,⟨(R Z906 u17 17),(R u102 Z1968 102),Z3427,Z6284⟩,⟨Z1139,(R u45 Z2312 45),(R (R Z4745 u12 12) u76 76),Z6560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6620 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1198 u88 88),(R u45 Z2339 45),Z4813⟩,⟨⟨(R u102 Z282 102),Z6987,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u60 Z1417 60),(R u113 Z2613 113),(R (R Z5192 u63 63) u127 127)⟩,⟨⟨(R Z506 u76 76),Z7547,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1639,(R (R Z3047 u124 124) u127 127),Z6034⟩,⟨Z970,(R u109 Z2122 109),Z3545,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6741,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1254,(R u109 Z2409 109),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨Z317,(R (R Z7305 u16 16) u80 80),Z317,Z317⟩,(R u93 Z1485 93),(R u120 (R u102 Z2763 102) 120),Z5357⟩,⟨⟨(R Z561 u76 76),Z7738,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1817 u97 97) u103 103),(R u109 (R u93 Z3151 93) 109),Z6118⟩,⟨(R u24 Z1006 24),Z2199,Z3735,Z6416⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6809,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1337,(R u113 Z2506 113),(R (R Z4979 u12 12) u76 76)⟩,⟨⟨Z353,(R (R Z7444 u16 16) u80 80),Z353,Z353⟩,(R u29 Z1501 29),(R u120 Z2871 120),(R (R Z5586 u63 63) u127 127)⟩,⟨(R Z746 u16 16),(R u36 Z1834 36),Z3323,Z6196⟩,⟨(R u29 Z1044 29),Z2242,Z3874,Z6520⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6860 u104 104),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1380,(R u113 Z2554 113),(R (R (R (R Z5056 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z7468 u16 16) u80 80),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u93 Z1534 93),(R u60 Z2959 60),Z5988⟩,⟨Z923,(R (R u102 Z1973 102) u104 104),Z3456,(R (R Z6300 u16 16) u80 80)⟩,⟨(R Z1144 u88 88),(R u109 Z2317 109),Z4755,Z6574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6640,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u24 Z1203 24),(R u109 Z2359 109),Z4826⟩,⟨⟨(R u102 Z286 102),(R Z7011 u104 104),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u60 Z1428 60),(R u113 Z2617 113),Z5223⟩,⟨⟨(R Z511 u76 76),(R Z7617 u64 64),(R Z511 u76 76),(R Z511 u76 76)⟩,(R (R Z1657 u80 80) u88 88),(R u60 Z3054 60),Z6066⟩,⟨(R Z984 u81 81),Z2159,Z3566,Z6366⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6780 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1287 93),(R Z2456 u64 64),(R (R (R (R Z4920 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z329,(R (R (R Z7403 u16 16) u80 80) u104 104),Z329,Z329⟩,(R u93 Z1489 93),(R u120 (R u102 Z2772 102) 120),Z5425⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7773 u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u36 Z1822 36),Z3205,Z6134⟩,⟨Z1019,Z2220,Z3762,Z6426⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6830,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1346,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R (R Z4990 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u29 Z1506 29),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z5752 u63 63) u127 127)⟩,⟨Z768,(R u36 Z1838 36),Z3351,Z6238⟩,⟨(R u93 Z1082 93),(R u60 (R u36 Z2259 36) 60),Z3879,Z6536⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z6936 u16 16) u80 80),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1391,(R u113 Z2558 113),(R (R Z5087 u63 63) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1555 29),Z2979,Z5996⟩,⟨(R Z932 u81 81),(R u39 Z1984 39),Z3465,(R (R Z6316 u16 16) u80 80)⟩,⟨(R u24 Z1151 24),(R u109 Z2321 109),(R (R Z4767 u63 63) u127 127),Z6584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6676,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u24 Z1209 24),(R u109 (R u102 Z2363 102) 109),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u102 Z291 102),(R (R Z7080 u16 16) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1444,(R u120 Z2661 120),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z531,(R Z7696 u64 64),Z531,Z531⟩,(R u102 Z1756 102),(R u60 Z3067 60),Z6074⟩,⟨Z989,Z2182,Z3614,Z6380⟩⟩,⟨⟨⟨Z88,(R (R (R Z6785 u16 16) u80 80) u104 104),Z88,Z88⟩,Z1322,(R (R Z2460 u16 16) u64 64),(R (R (R (R Z4951 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z340,(R (R (R Z7415 u16 16) u80 80) u104 104),Z340,Z340⟩,(R u93 Z1493 93),(R u120 (R u102 Z2776 102) 120),(R (R Z5463 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u36 Z1826 36),(R u120 Z3304 120),Z6142⟩,⟨Z1029,Z2224,Z3813,Z6440⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6840 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1353,(R u49 Z2530 49),(R (R (R (R Z5001 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z366,(R (R Z7459 u16 16) u80 80),Z366,Z366⟩,(R u29 Z1510 29),(R u113 Z2921 113),Z5956⟩,⟨(R Z774 u80 80),(R u102 Z1956 102),Z3375,Z6260⟩,⟨(R u24 Z1107 24),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z4736 u12 12) u76 76),Z6548⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6944 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1407,(R u49 Z2588 49),Z5116⟩,⟨⟨(R Z483 u12 12),(R (R Z7486 u16 16) u80 80),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u93 Z1580 93),Z2991,Z6006⟩,⟨(R Z957 u17 17),(R u39 (R u36 Z2037 36) 39),Z3493,(R (R Z6323 u16 16) u80 80)⟩,⟨Z1167,(R u109 Z2325 109),Z4784,(R Z6602 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14736 ok14736)
