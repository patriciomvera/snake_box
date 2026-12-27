import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s13619 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181573262) (lf 155653) (lf 155653)) (lf 1564851) (lf 2007157) (lf 138548935327868)) (node (lf 149536802701320) (lf 8486466154191170060422) (lf 14093884496544902529086) (lf 1135024764311535702)) (node (lf 15369412773) (lf 48934106603593) (lf 3375437) (lf 1144037462735044660)) (node (lf 106114751783085) (lf 15638241477) (lf 94568940011564) (lf 1062934734143586324))) (node (node (node (lf 1089541) (lf 1071971071530221604) (lf 1089541) (lf 1089541)) (lf 16980091053) (lf 13798700558169410289718) (lf 12886147148)) (node (lf 7822230220957885309074) (lf 128107132035269) (lf 141304224555201) (lf 9371846803936382615596)) (node (lf 15637815463) (lf 6241820749) (lf 3391835) (lf 1144024269400817736)) (node (lf 134702322573461) (lf 15638257863) (lf 105564794544174) (lf 1062977065811017832))) (node (node (node (lf 2617434119) (lf 891820484265033796) (lf 2617434119) (lf 2617434119)) (lf 141300197744817) (lf 17249001657) (lf 1144031963297857622)) (node (lf 963870386017198226) (lf 1712328) (lf 3326231) (lf 9297978763947629002798)) (node (lf 8633859947400709554314) (lf 140752589668572) (lf 3309943) (lf 123158724706376)) (node (lf 9076653869361651925158) (lf 8389501005) (lf 116561118134339) (lf 114362497417224))) (node (node (lf 95118293049477) (lf 1663171) (lf 2056427) (lf 123156980531246)) (node (lf 990895282651873428) (lf 1098999269653364932) (lf 3408175) (lf 1144037462332391470)) (node (lf 131403519221927) (lf 1990891) (lf 3473791) (lf 9372081014206750490710)) (node (lf 12953526453) (lf 8523735087) (lf 123159664312387) (lf 792716007319142422)))) (node (node (node (node (lf 1204357) (lf 140753461428334) (lf 1204357) (lf 1204357)) (lf 9224227824150015983770) (lf 16443662517) (lf 900815593186852910)) (node (lf 14161436819) (lf 57729259987013) (lf 9445881521099734106302) (lf 7822203208151649861676)) (node (lf 10847144907794593103878) (lf 1558312547454173258) (lf 3359055) (lf 954868686333313078)) (node (lf 1466419) (lf 15906676901) (lf 12886179907) (lf 1062939682415673380))) (node (node (node (lf 4630585349) (lf 1153022670817132582) (lf 4630585349) (lf 4630585349)) (lf 516151) (lf 17114783975) (lf 139650862874750)) (node (lf 1237015) (lf 15772246155) (lf 3416479) (lf 1008923975818592300)) (node (lf 1044936280432230564) (lf 16980386013) (lf 3318163) (lf 138551351017548)) (node (lf 9002857885867424759972) (lf 16577781959) (lf 105565197197364) (lf 13959806984))) (node (node (node (lf 13355835527) (lf 140751448604740) (lf 13355835527) (lf 13355835527)) (lf 869299194305118384) (lf 16443580601) (lf 783720903631814700)) (node (lf 101715094462613) (lf 5839167571) (lf 3473695) (lf 1135012670891589678)) (node (lf 90673421238059478307602444) (lf 942181) (lf 3219847) (lf 9372081006510169096264)) (node (lf 1515577) (lf 139104127639725) (lf 15033983168) (lf 13959364616))) (node (node (lf 94568470126730) (lf 1026937276696404162) (lf 14020088513050675216444) (lf 123157517402166)) (node (lf 303139) (lf 65426915254343) (lf 3178809) (lf 9297978767246163886132)) (node (lf 7010555477762724118670) (lf 8929278100447367282850) (lf 10470228035) (lf 108862053597192)) (node (lf 12953526425) (lf 1144045712696983726) (lf 139653010448510) (lf 1062946278613024816)))) (node (node (node (node (lf 1335431) (lf 936839992964333604) (lf 1335431) (lf 1335431)) (lf 12953559221) (lf 16443547861) (lf 1135002773810544686)) (node (lf 86321931657363) (lf 57729259986953) (lf 17249067261) (lf 9297978762848117375020)) (node (lf 15503581351) (lf 2056413) (lf 3375445) (lf 9298113876334496874550)) (node (lf 16308936883) (lf 9003074085041038983332) (lf 15033663555) (lf 107762542116932))) (node (node (node (lf 13221601413) (lf 140751448440880) (lf 13221601413) (lf 13221601413)) (lf 1040447) (lf 16577781943) (lf 1135017067461705800)) (node (lf 10256777044238822162438) (lf 12249124496039062568972) (lf 3178761) (lf 6715425586424339398702)) (node (lf 3154485291) (lf 16980353181) (lf 3309929) (lf 1135023667215827028)) (node (lf 1499191) (lf 1621353597059760200) (lf 123157517459510) (lf 114360215437320))) (node (node (node (lf 1188989884648439812) (lf 114362497564742) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1153027620231119024) (lf 135256306679992) (lf 94568469594156)) (node (lf 12349284502) (lf 1744981) (lf 3162407) (lf 123156979875886)) (node (lf 130304007577741) (lf 106994141370981130044981282) (lf 3441021) (lf 1135024762163740748)) (node (lf 12953526455) (lf 130307833233580) (lf 139650862661699) (lf 17180590088))) (node (node (lf 95667109314694) (lf 1026937276495052932) (lf 9445872513900345131196) (lf 117660630351958)) (node (lf 1400995) (lf 65426780905495) (lf 3473723) (lf 963875885453852724)) (node (lf 8781505959783715618958) (lf 7047258181) (lf 12886237336) (lf 129752774836232)) (node (lf 516157) (lf 7449976937) (lf 95667981844526) (lf 114362363789380)))) (node (node (node (node (lf 1597579) (lf 936857585150640164) (lf 1597579) (lf 1597579)) (lf 12685058221) (lf 2023543) (lf 123157517369398)) (node (lf 117108525703317) (lf 57730333745161) (lf 17249067201) (lf 123158188621868)) (node (lf 8486322024707295297670) (lf 2056403) (lf 3424599) (lf 954873085050912840)) (node (lf 1482805) (lf 7047274535) (lf 783720904101576748) (lf 138001997561926))) (node (node (node (lf 1105927) (lf 140751448506424) (lf 1105927) (lf 1105927)) (lf 12819292335) (lf 17249001717) (lf 139648178307148)) (node (lf 118207768879239) (lf 7449698375) (lf 3326217) (lf 1008905284254859310)) (node (lf 15772000427) (lf 141302345490641) (lf 3408241) (lf 1144031965982212182)) (node (lf 65424633159703) (lf 16040960235) (lf 109964250579016) (lf 114362363183112))) (node (node (node (lf 1155085) (lf 17181573208) (lf 1155085) (lf 1155085)) (lf 614467) (lf 1040507) (lf 1135001674567352364)) (node (lf 1269899) (lf 64327403610133) (lf 3391789) (lf 1008923975952810030)) (node (lf 1433647) (lf 1876131) (lf 3359103) (lf 1144037464882528340)) (node (lf 1515703) (lf 8523735147) (lf 15033008195) (lf 1062963870664851468))) (node (node (lf 106505) (lf 127007083520135) (lf 2089087) (lf 123158725361736)) (node (lf 55528894341157) (lf 1108007568553951430) (lf 3195205) (lf 123157382529076)) (node (lf 3288719405) (lf 7852564517) (lf 116559172534356) (lf 130852286742638)) (node (lf 11585104751533025017898) (lf 16443662515) (lf 10470228044) (lf 129756331884652))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 130851414065240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564843) (lf 68727329169461) (lf 139648446955646)) (node (lf 10109185075051545919507) (lf 1035945575395639430) (lf 141304358953199) (lf 138553498763388)) (node (lf 125906229502117) (lf 1549287205854937160) (lf 3391821) (lf 9372080995515052818484)) (node (lf 12953460911) (lf 15638241445) (lf 95668451639342) (lf 1062934734277804054))) (node (node (node (lf 872488965) (lf 1098992669294493732) (lf 872488965) (lf 872488965)) (lf 16980091037) (lf 17114783987) (lf 117660630319190)) (node (lf 7822230218758660702340) (lf 127556839325892) (lf 17248821441) (lf 954857684640301100)) (node (lf 15637815461) (lf 8389369941) (lf 3473755) (lf 116561118134348)) (node (lf 134702591025301) (lf 16577847527) (lf 123156979630115) (lf 1099008061853302892))) (node (node (node (lf 4764917767) (lf 8560181070686570725444) (lf 4764917767) (lf 4764917767)) (lf 141300197728441) (lf 16577798329) (lf 138553498730620)) (node (lf 7896026202252887867526) (lf 1835217) (lf 3359007) (lf 105564793831470)) (node (lf 90673421238059478307651620) (lf 140752589668560) (lf 3342711) (lf 1144024264971223112)) (node (lf 9076653869361651925142) (lf 8389500973) (lf 117660630409302) (lf 108857557303304))) (node (node (lf 774704907278172292) (lf 1728707) (lf 2072701) (lf 1135002774078980142)) (node (lf 990895282651873420) (lf 990909030104334484) (lf 3457327) (lf 9372080992216517935150)) (node (lf 105015240155279) (lf 1925283) (lf 3506559) (lf 1144052858850623612)) (node (lf 12416622745) (lf 140203773485231) (lf 1135024762163740739) (lf 114360216305700)))) (node (node (node (node (lf 1335429) (lf 936838892378947604) (lf 1335429) (lf 1335429)) (lf 4094074925) (lf 16980549861) (lf 95667712786478)) (node (lf 7748434236364146507923) (lf 40136939708425) (lf 9445881521099733975230) (lf 1008901985585709100)) (node (lf 10847144912192639614982) (lf 1827037) (lf 3408207) (lf 123158188703798)) (node (lf 3691421747) (lf 16443547845) (lf 10469605443) (lf 1062940781927301158))) (node (node (node (lf 4630814725) (lf 140751448358950) (lf 4630814725) (lf 4630814725)) (lf 8523341879) (lf 17114783959) (lf 109961363947592)) (node (lf 5838659603) (lf 128656485138570) (lf 3449251) (lf 9298122878036193493036)) (node (lf 127555698213028) (lf 15101304989) (lf 3514795) (lf 139650862661708)) (node (lf 9002857885867424759956) (lf 16577781927) (lf 123157383241780) (lf 9530179592))) (node (node (node (lf 11208417415) (lf 1044942872669519940) (lf 11208417415) (lf 11208417415)) (lf 9445602264933595545776) (lf 17248886969) (lf 810742501396086828)) (node (lf 101165338640532) (lf 14430150867) (lf 3490079) (lf 1144019870146347054)) (node (lf 95119232770189) (lf 827459) (lf 3375485) (lf 123159530078284)) (node (lf 171527639580724) (lf 139104127590573) (lf 138551351337084) (lf 129756331606024))) (node (node (lf 94568470126724) (lf 954873085387358340) (lf 14020088513050138345532) (lf 109964048957512)) (node (lf 319523) (lf 48934106488855) (lf 3211577) (lf 9371765743541136310324)) (node (lf 8781505959783715651750) (lf 1876069) (lf 94568939978796) (lf 138001997414408)) (node (lf 1581241) (lf 131407344877742) (lf 139653010145347) (lf 1071953477867782192)))) (node (node (node (node (lf 1597575) (lf 936845490522554404) (lf 1597575) (lf 1597575)) (lf 12953559213) (lf 16443547829) (lf 123157383151668)) (node (lf 99516071190675) (lf 57730333745221) (lf 141304359002337) (lf 900825490133680172)) (node (lf 100617059360903) (lf 1827027) (lf 3391829) (lf 1135030263614505014)) (node (lf 12282388627) (lf 7449944167) (lf 138549405122684) (lf 138001863344196))) (node (node (node (lf 11074183301) (lf 9003083061446384140336) (lf 11074183301) (lf 11074183301)) (lf 12953575607) (lf 16577650871) (lf 1144024266716463176)) (node (lf 100615582834835) (lf 12249124504285601153036) (lf 3211529) (lf 864790096179003438)) (node (lf 3020251147) (lf 15101321431) (lf 3342697) (lf 1144030866470584404)) (node (lf 31339772698647) (lf 15638257865) (lf 123157516673078) (lf 114361020841992))) (node (node (node (lf 9597722763) (lf 140751448621126) (lf 9597722763) (lf 9597722763)) (lf 1153027620096901296) (lf 140753999036600) (lf 954857689472204844)) (node (lf 12349284500) (lf 48933972369477) (lf 3309863) (lf 1144009971320061998)) (node (lf 6936768500368374268044) (lf 1892581) (lf 3473789) (lf 138553498501196)) (node (lf 106115288719513) (lf 138554371817644) (lf 963880284506996808) (lf 936838891842076684))) (node (node (lf 11678113930) (lf 1630279) (lf 9445872513900345000124) (lf 15033958556)) (node (lf 1466531) (lf 12618104419557713788950) (lf 3522875) (lf 123158188687412)) (node (lf 8781505959233624260750) (lf 7047258149) (lf 12886147139) (lf 1062934733606715404)) (node (lf 499755) (lf 202317522370608) (lf 100066028355638) (lf 1071964472984059972)))) (node (node (node (node (lf 1335443) (lf 114360215863332) (lf 1335443) (lf 1335443)) (lf 12685058205) (lf 69826975260759) (lf 1135007171857055798)) (node (lf 99516339626117) (lf 114912455614661) (lf 141304358772929) (lf 1135012670757371948)) (node (lf 11879637157) (lf 1728667) (lf 3178841) (lf 963880284305670216)) (node (lf 64324987412517) (lf 7986798663) (lf 105564660326444) (lf 1062958374113345606))) (node (node (node (lf 1543577607) (lf 140749837107256) (lf 1543577607) (lf 1543577607)) (lf 17114325175) (lf 16577896681) (lf 1144030863786229844)) (node (lf 118209782161559) (lf 22414966854) (lf 3457297) (lf 9297969756748374245422)) (node (lf 11745452171) (lf 141302345474257) (lf 3457393) (lf 138553499058300)) (node (lf 135802102669463) (lf 15906726059) (lf 12886237260) (lf 107758045659144))) (node (node (node (lf 3020005387) (lf 140753327751276) (lf 3020005387) (lf 3020005387)) (lf 680003) (lf 2072827) (lf 1144008873822109740)) (node (lf 103914386137229) (lf 102762974726248130400632852) (lf 3440941) (lf 9298122879135705120814)) (node (lf 11142112670088899674150) (lf 1925351) (lf 3383707) (lf 9372081013107238862932)) (node (lf 12416639129) (lf 1040495) (lf 138546787221571) (lf 1071971069919608844))) (node (node (lf 3288440841) (lf 127008023044231) (lf 1720444884832141422) (lf 117658213859404)) (node (lf 10773348927598900822020) (lf 1108007568553951382) (lf 3342661) (lf 1144013269854945332)) (node (lf 401455) (lf 6778560549) (lf 15033630787) (lf 130851414171758)) (node (lf 1564861) (lf 16577880243) (lf 116558702772308) (lf 130855843512430))))) (node (node (node (node (node (lf 1106053) (lf 17181032536) (lf 1106053) (lf 1106053)) (lf 1466539) (lf 13724904574675183108148) (lf 900814493675225132)) (node (lf 10134659219) (lf 1646665) (lf 140204310388959) (lf 139653010391166)) (node (lf 8412526040113556504708) (lf 189121973370952) (lf 3457357) (lf 900825490804768822)) (node (lf 12953460909) (lf 16443613413) (lf 100066027659318) (lf 114360216412196))) (node (node (node (lf 1409359877) (lf 1107999868549251108) (lf 1409359877) (lf 1409359877)) (lf 1564735) (lf 16577880279) (lf 15033958552)) (node (lf 7822230220957683957892) (lf 127557309112518) (lf 1157564759124213952) (lf 123156845658156)) (node (lf 15637881009) (lf 8389369933) (lf 3490139) (lf 117660629778508)) (node (lf 134702322458773) (lf 16040911047) (lf 123156980588590) (lf 1108015261108060268))) (node (node (node (lf 10134610055) (lf 1153030369411907652) (lf 10134610055) (lf 10134610055)) (lf 141300197728433) (lf 17248985321) (lf 139653010358398)) (node (lf 963870386017198214) (lf 15034097864) (lf 3408159) (lf 963875885051199534)) (node (lf 90673421184014633310388236) (lf 140752589652176) (lf 3449251) (lf 1135030264822464584)) (node (lf 9076626847213796245654) (lf 7315497005) (lf 15033958563) (lf 1044943972181000200))) (node (node (lf 85771370446980) (lf 46734412161093) (lf 14020088513050675347548) (lf 123157383184436)) (node (lf 8117414155484147122316) (lf 1098999269653364884) (lf 3506479) (lf 864791196093300788)) (node (lf 131404458762415) (lf 1990851) (lf 3539327) (lf 107762541953032)) (node (lf 1515701) (lf 140203773452463) (lf 138553498820732) (lf 114360350523430)))) (node (node (node (node (lf 1138823) (lf 936838892513165334) (lf 1138823) (lf 1138823)) (lf 8389107765) (lf 16980549845) (lf 963865987970154542)) (node (lf 1220629) (lf 57730333745223) (lf 9445881521099197104318) (lf 9371729710346070769708)) (node (lf 12282355879) (lf 1810643) (lf 3457359) (lf 123157516746806)) (node (lf 12282405043) (lf 16443547813) (lf 117658213859395) (lf 891820488761327684))) (node (node (node (lf 10000375941) (lf 1153022671488221232) (lf 10000375941) (lf 10000375941)) (lf 516143) (lf 17114783927) (lf 963880281621315656)) (node (lf 5838659591) (lf 59928551710789) (lf 3482023) (lf 1135030262943416364)) (node (lf 127555698294950) (lf 16980353237) (lf 3309923) (lf 963886881375436884)) (node (lf 9002839869819446395028) (lf 15503777959) (lf 123157382455348) (lf 134149948997640))) (node (node (node (lf 13355901063) (lf 1062957271447437380) (lf 13355901063) (lf 13355901063)) (lf 1153027620231151800) (lf 140753999134952) (lf 819749700650844204)) (node (lf 10268885140) (lf 16309215443) (lf 3522847) (lf 7896107279136445759534)) (node (lf 130303739125901) (lf 827427) (lf 3391869) (lf 1144030862041055308)) (node (lf 101717107974297) (lf 138554371817700) (lf 138551351017539) (lf 17181573128))) (node (node (lf 95667109314694) (lf 1026930679425286276) (lf 114852565098911132447113276) (lf 12886179916)) (node (lf 1351843) (lf 65426915254295) (lf 3359035) (lf 900825490670551092)) (node (lf 8781442908838841073806) (lf 7315726437) (lf 95668451606574) (lf 10402594824)) (node (lf 12953526425) (lf 139654017663150) (lf 1144052852273938499) (lf 140749300678704)))) (node (node (node (node (lf 1204363) (lf 936849888569131044) (lf 1204363) (lf 1204363)) (lf 12953559197) (lf 16443416757) (lf 900819991233364022)) (node (lf 86321931657349) (lf 48933166948361) (lf 141304359002305) (lf 105564659613740)) (node (lf 127005875364007) (lf 1827019) (lf 3424597) (lf 1144037462869262390)) (node (lf 16308953267) (lf 7986815079) (lf 138548935098435) (lf 1062957274601717828))) (node (node (node (lf 13221666949) (lf 1153052358302613552) (lf 13221666949) (lf 13221666949)) (lf 12953575599) (lf 140204310192311) (lf 117657945423948)) (node (lf 118207768879251) (lf 100344827939107644646129676) (lf 3260681) (lf 810743595539005486)) (node (lf 11745468587) (lf 17114603743) (lf 3285391) (lf 123159665180758)) (node (lf 65424767508519) (lf 1908965) (lf 1135007169977540662) (lf 140749836845064))) (node (node (node (lf 11476770955) (lf 1044943972181147718) (lf 11476770955) (lf 11476770955)) (lf 565315) (lf 140753864818872) (lf 963864888726962220)) (node (lf 1286299) (lf 64327403610181) (lf 3326247) (lf 1008922876441165870)) (node (lf 8707709976289488486564) (lf 1925349) (lf 3506557) (lf 139653010145356)) (node (lf 12953526455) (lf 138554371768492) (lf 116553870311491) (lf 936845488911941644))) (node (node (lf 11678113926) (lf 98531217821732469624815622) (lf 9445872513899808129212) (lf 138551351279740)) (node (lf 1351717) (lf 12618104419007622332438) (lf 3350935) (lf 1135012671294242868)) (node (lf 1450033) (lf 7852630117) (lf 10939990092) (lf 13959807099)) (node (lf 516147) (lf 202317522337840) (lf 12886179992) (lf 140750642856004)))) (node (node (node (node (lf 1597587) (lf 1044949473765949476) (lf 1597587) (lf 1597587)) (lf 16980091061) (lf 69826975162455) (lf 1144014371111813174)) (node (lf 117110136348821) (lf 128106595147973) (lf 17249050849) (lf 1144019870012129324)) (node (lf 15637733541) (lf 9224371956932425629850) (lf 3342681) (lf 123158725656648)) (node (lf 64325255864357) (lf 7986798631) (lf 123156846370860) (lf 129756331991148))) (node (node (node (lf 2617319431) (lf 1153055657374416952) (lf 2617319431) (lf 2617319431)) (lf 17114325167) (lf 16577896633) (lf 123159664853078)) (node (lf 819738705199775878) (lf 22415261770) (lf 3358995) (lf 9371756733043346669614)) (node (lf 15772016811) (lf 1153045214564942032) (lf 3482023) (lf 139653010686078)) (node (lf 135801968320663) (lf 9224444023324234301610) (lf 12885524547) (lf 1044942872669356040))) (node (node (node (lf 5167751181) (lf 140753864622196) (lf 5167751181) (lf 5167751181)) (lf 1614019) (lf 2089211) (lf 105564794486830)) (node (lf 846763051944411276) (lf 102762974726246480931749908) (lf 3457325) (lf 9371909855430677545006)) (node (lf 11142328850567662002218) (lf 1990887) (lf 3408255) (lf 1135030265761988694)) (node (lf 12953526453) (lf 8523735087) (lf 139646433067075) (lf 140751448145932))) (node (node (lf 401421) (lf 963880284776317062) (lf 1720444884832141374) (lf 15033663564)) (node (lf 12148121765) (lf 1108003719927611542) (lf 3162439) (lf 9371900851529957670964)) (node (lf 401453) (lf 15906709733) (lf 138549405089916) (lf 138004682358894)) (node (lf 1548467) (lf 16309182643) (lf 117658214400086) (lf 134154378395764))))) (node (node (node (node (node (lf 1138821) (lf 140753327210604) (lf 1138821) (lf 1138821)) (lf 1400987) (lf 16980549875) (lf 123156846280748)) (node (lf 12013707411) (lf 48933166964805) (lf 9445881521099734106334) (lf 864786797509853228)) (node (lf 1368103) (lf 761931) (lf 3490125) (lf 105565330702390)) (node (lf 105564995961004) (lf 15906676933) (lf 12886237340) (lf 138002669273124))) (node (node (node (lf 2483101701) (lf 140751448342564) (lf 2483101701) (lf 2483101701)) (lf 4228309039) (lf 16577880247) (lf 138551351246972)) (node (lf 7822230220957885309060) (lf 630859) (lf 3293443) (lf 1008922876306948140)) (node (lf 101166882275492) (lf 15101305045) (lf 3539291) (lf 15033958476)) (node (lf 6936804533563976614036) (lf 16040911015) (lf 1144009973803499566) (lf 114358604627976))) (node (node (node (lf 11208351879) (lf 114362363347012) (lf 11208351879) (lf 11208351879)) (lf 141300197695665) (lf 17248985273) (lf 1144052854018785404)) (node (lf 963870385950048390) (lf 15034097864) (lf 3440927) (lf 123158188638254)) (node (lf 90673421238059478307651596) (lf 843877) (lf 3187075) (lf 1144037464077221960)) (node (lf 9076653869361651826838) (lf 68726792233005) (lf 15033958467) (lf 140750776483848))) (node (node (lf 94567463469188) (lf 97926681115941660810297348) (lf 14020088513050675347516) (lf 105565331357750)) (node (lf 19193643030) (lf 1761367) (lf 3424565) (lf 1008906384169156660)) (node (lf 131403519221903) (lf 1990819) (lf 10940022936) (lf 138001863180296)) (node (lf 12416622745) (lf 139654017663206) (lf 138553498501187) (lf 96766553423920)))) (node (node (node (node (lf 1204359) (lf 140751448227862) (lf 1204359) (lf 1204359)) (lf 8389107757) (lf 16980549813) (lf 123156980498478)) (node (lf 46732801122323) (lf 48933166964745) (lf 9408965512754617893054) (lf 864790096044785708)) (node (lf 11745419399) (lf 1810635) (lf 3539279) (lf 1135007169977614390)) (node (lf 12148170899) (lf 15369543845) (lf 15033720988) (lf 1130512371275055172))) (node (node (node (lf 11074117765) (lf 1062963873080770608) (lf 11074117765) (lf 11074117765)) (lf 8523341871) (lf 16577781975) (lf 123158725328968)) (node (lf 5838921751) (lf 12249124504285601153092) (lf 3383707) (lf 1144037462198173740)) (node (lf 127555698294948) (lf 14832803997) (lf 3178857) (lf 123159530963028)) (node (lf 9002857885867424645268) (lf 1908841) (lf 100060658950198) (lf 17181032456))) (node (node (node (lf 13356032135) (lf 140750642413636) (lf 13356032135) (lf 13356032135)) (lf 1153027620231151792) (lf 140753999134904) (lf 105564660269100)) (node (lf 101165338640532) (lf 14430134419) (lf 3195173) (lf 1008916279371300910)) (node (lf 103915728511117) (lf 942183) (lf 3416479) (lf 123159664312396)) (node (lf 12416639157) (lf 1135037413930598572) (lf 139650862964862) (lf 127550328864776))) (node (node (lf 9597698182) (lf 8412670170696942895236) (lf 141304224719085) (lf 116561118724180)) (node (lf 1368227) (lf 65426781003799) (lf 3391803) (lf 105565196484660)) (node (lf 8781505959783715651726) (lf 7852597349) (lf 98966986489908) (lf 16845045768)) (node (lf 1515673) (lf 139654017630382) (lf 94568470216748) (lf 114361558483000)))) (node (node (node (node (lf 1335435) (lf 936856485638996004) (lf 1335435) (lf 1335435)) (lf 16980123837) (lf 9298262528114529304756) (lf 100065759297590)) (node (lf 99516339658901) (lf 57729259970569) (lf 17249067233) (lf 963875884916981804)) (node (lf 127005875298439) (lf 1728715) (lf 3359063) (lf 109964048302152)) (node (lf 8929043885775664726162) (lf 7047274567) (lf 139648916750462) (lf 108862053744710))) (node (node (node (lf 13221798021) (lf 1153029269094957112) (lf 13221798021) (lf 13221798021)) (lf 17114341567) (lf 9372058511608756486326) (lf 15033630796)) (node (lf 100615582834823) (lf 12249124504285601103884) (lf 3293449) (lf 7822230230848925761582)) (node (lf 11611234443) (lf 17114587351) (lf 3375473) (lf 1135024766727454806)) (node (lf 65424767508503) (lf 1908937) (lf 109964049014856) (lf 891820483057057800))) (node (node (node (lf 7453250302387237781643) (lf 140750776631366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 581699) (lf 1024123) (lf 123156846313516)) (node (lf 1269907) (lf 48933972254741) (lf 3375405) (lf 9371900848231422787630)) (node (lf 8707709976289488486540) (lf 1990885) (lf 3539325) (lf 1144052852273938508)) (node (lf 12416639129) (lf 1957999) (lf 117653516156995) (lf 1153022669072302092))) (node (node (lf 95667109314694) (lf 118210990497927) (lf 9335178535360133824700) (lf 139650862907518)) (node (lf 29140078338053) (lf 135804116066455) (lf 3547567) (lf 1144019870549000244)) (node (lf 3288719405) (lf 7852564549) (lf 10201169987) (lf 129752775114860)) (node (lf 417835) (lf 202317388120112) (lf 109961633005640) (lf 13959807064)))) (node (node (node (node (lf 7158066364012550996100) (lf 1062963872275464228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12684992669) (lf 69826975031351) (lf 109964048924744)) (node (lf 6641530511650192507012) (lf 128107132035271) (lf 17249050817) (lf 1008916279237083180)) (node (lf 12416589991) (lf 1810525) (lf 3359067) (lf 1135017070146060360)) (node (lf 93091568025198314593337364) (lf 6912794663) (lf 1144008874291871788) (lf 129752774836312))) (node (node (node (lf 4764803079) (lf 936857587298123844) (lf 4764803079) (lf 4764803079)) (lf 1144019871287656622) (lf 17249001705) (lf 1135024764043100246)) (node (lf 963853893275631750) (lf 15034097864) (lf 3277079) (lf 1008906383766503470)) (node (lf 15771984011) (lf 123709958095056) (lf 3195253) (lf 1144052856703139964)) (node (lf 7010591510958326464662) (lf 1941613) (lf 116561118781524) (lf 140750642249736))) (node (node (lf 95118293049483) (lf 1630403) (lf 2056435) (lf 963865988238589998)) (node (lf 990878240020267148) (lf 134704470204565) (lf 3359023) (lf 1135030263077634094)) (node (lf 97318524477583) (lf 1892515) (lf 3441023) (lf 1144037465016746070)) (node (lf 106115288703129) (lf 909359) (lf 123159530078275) (lf 1153051256375050252))) (node (node (lf 401417) (lf 1035937878814244998) (lf 1720444884832075838) (lf 123159664885846)) (node (lf 15369347237) (lf 1108007568553853078) (lf 3293511) (lf 1135030263480287284)) (node (lf 11879702701) (lf 16443580645) (lf 138548666662979) (lf 17181139086)) (node (lf 1548459) (lf 9224480056519836713138) (lf 15033663640) (lf 135253890023542))))))
set_option maxRecDepth 524288 in
private def p13619 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x61a580050f6220741a3825f00020a1440d8295102e0e04136434b868e000414288a310390d1e40c800110360a3c3d84077802a01da14ec55b09da07e2000c001053a01243f1429d903a0004225829c85b30b64181429d902a206401c881b053a2044092880d05ff01143f1412585d6049214ec0470fc509fe1b083ea824b095c1cf81250366243a000c0010f61058e12e826e824b12fc13a40b1865e037a03dc35507d5018e46c87e280032074031800101621124411837506ee207c40b82ff0fa601ec092881281632054031827f0742097c000834d068e01fc40980b10242204402884b70a52134c0b1810b104a245c21d828110460a741bb881685e306cc08540638896206403187d3004e0e72031c8151036206401f800105e2203403f80db00c50bc61b5834b068e0bac1788275104a13f421d85471046146c1bb8303102e0b44210c25d006209c21cec07b00c7018c409434984ba00c413642f186960d241a382f111fe06dc27f85410841018e000834700c600fc02887e30a6a014c4844001923a02c40008914816300f4031c12110210006000881904fe014425b852909a6018c4128163016220420b1c0eb073902c6090891c80c712e427a851d0966152427c827f0876206c41184b5120e1f52000c91d02422044484881b0fc60e7c01f87870f0a014c46c853502c6014401080010052009405888171016203412e808500c6238248bc1b50366245c412490980f21f4a13fc3a104be00a413f453581d612dc29484d3121a042225fc90909fd0bfe12f837d00620a7413640b1807a06cc17580b1097e14d417f491d80fe204a464c42306d1229e01f839a8a8314a42a047d58702205a25ac3a10faa0a7440b8255005212d23eac25f0502229c16887d4873b0e74464491b87720f4248cc3b907d522be06488ae922f0bdc4064915902a112e22588268fab0b5416c88170faa202a489c13d041109fe40b829d04fd230646084f8922300a4483490f81d60e7c085490d82b201da1cdc25707360ba413a43f18f62207c03f87e310260fc4410890b82ce01ca484c52909a50db60a88066829f0db41d840db804a202c0428029102e097401380210f0e1e1403f88130fc6014c00f80f301e2018c104816311b1018e0a780db00c5241e12a8377096b0b5413342ff896a014401388cb0fc50bf617e831305fd0b5e16b8266920b0a6440d4903807602c4000805091f306e447c4027804e008c3e9490185d618b247fc39b05e209d247ec8f1007e23ee2988051038f14a425b41c5838a08040e348f981d60e64020810a835f012413f41ad835e07f40d6433f86660cfa062c099065e0b92060c0c5001e030245cc42d117123de042809e87ab0c9c19f43d387aa0d541e948f588ae0c9402e82b1078e051c479c55309bb14f426e48f1872e0ec2477c8270872208a476c13102b923ae1c7810491d30f6c254c17d0951018e029806291cf097413848e5847206fa471c38707a9238629c801e90ef057422c887691bf017433e48dd89ea14ca46dc08501452366029806c91af014c03348d581de0eae1d5811891a7128c1a148d1830a0d160f5825086870d1418583428acb1594279c1f909ee13ca071c0d501c5233e0f58248919b08d41f4406581b20354032453f8a9214fa465c05300dd23260da810a918f08d412448c580220da2461c18d041123062a484b290e313f42a384b08a2b151428a47d5806a09ba233c54709f9119622b8466860f01e403f87d4856f115c232406b86e20a4c1d8406980d2001c03542b1841e0f1c235425385620c1c15b40a7864a0f0443840a181420024053425184a607ec12848bf806a09aa45ec015001e01ba45dc04d117521fe0c0887e9177097c17b83a90505123e11e848e84d30e0413448b98476122245bc2d104dd22d62108349076122ce01a82df014522c626784ea915f0214061448f88ba123a456c25d01da00dc00f48ab853a228a454c38f006e09b2267c549099d229e1738302914b0a7c451c3a110f5015e06c805684fb097c13e487b84be09fa286c87b0a1922860778118913f021405e48618656218244ec21f01c1226e09a816e81c30cbc070489984be0a0a44bc1e90426061412443ad84be0eb4141489581de0eb408c489381aa224a23ac45b08e914662a484f88a2f156c28b44ad895a143226cc54f09b112ae2558518911703544454893842a038a445c331111522460f5888f876e114a244c45d0911223606c806e9117088c07148678306219a2acc55907e5222627385450aa1221e09a816a910b0d741b083e691070d4c1aa83e68ab315642ad85368a7712b429d488190d6152a23dc45907b611ea43fc2130491219e0f4824890c7077c431454d840a05ca29cc0f101e608220abc13502ad142607e821902a512be09a8219041112a622b820f07860fcc29b8539095e12a4284854d10cd21f610d809710bd0fbe0eb80d087db151c268407587da0d6c1f7407380e6003403a447f88b211fa43bc87708fd21ee29e856090f302dc06848778ac2138e29e84e290eb057429b84df8ab6137a439c085003d21c61f9846b0a7221be2a7854c8987156c261486d8ac6132e29584ca90d7156c2ac48698ab2158425784ad0a961434433c46b060e0af2432c1dd10c708441244861843e038a070c0d50132038242fc0d501c1) (ReplayFast.packedGroup 6 0x158a243c40d0371120611a824e88fb0cac1d64375883e0dd2239c4a308e511de199834088e70c9c1a0447189460d121a8c3510aa911b6086816888d70f1c3ef4469895a0aea22fc32b1125112e19580e287e3013413e41d38466074c1264109807a0a3c1cf805110e204221d0c3a1033a0fc21cec04510e507e6043819680ef011403b80c681b7057427181f8804b00941ce88c101b50e6625682f686bb071c298839907610a7614e84d7028d09fe1ae827e87f30fe40cb41bd806206f21c7c38f006e239a224c02900a10e061c082a1069110d6159834b05ed0ffe02788aa874306741ff41af874206ba1ffc37901d10fc645881ca835f0a7c0d74041808206cc26043bb86160bea045c0b501150d5611a88648087010c1aa414d83a609220a0c14d077605021f5c18d034d04f609e8368828301540a043bd847608221d2c3a511310eb610a885e8757128c12843a9892e0d0a06fc32b01bd0e8e22282508737115c4344393852223f2053c457014d0ac610788f484eb115c15840fb88ae11b2074c0e901f5042612b827481d703ac084437788b212021bac45908f90dbe22b846886db115c235436b89ee1332176c52b05d90d462958506869b13d425c40038a52000a1a5c53d0a090d1e29e84ba8613151427342e98a9e0ba216fc54f05bd0c162a7850285e3156c17840838ab6020a181c52d06a10bfe293830885ef148c18442f18a3e0c22176c52506110ba6290830883f313c40fc42df89de07e2041c4bd0105000e25380028163035405842d9851e229a0d7c25f035d0b5e07688ea8557097445f42a5846a21fa134c25d04d10a0e06a88608117035c045428188be0ffa0a0c0f1028109c622e848684df1174245426d88ba1232135c2610555037606a80dc81bf035406f40e581aa0392082c0ed020906f612e826a837711841de41b988b611ca0dbc45b08e1065e07981968363116c23b415f84ba09b20a7c3a9050104960278894823f09744544119840a080c0e040db85260462064c3a510f501ae16f88e680c70c3417c4027866e123a000c7b100022414013403b8a9e144a013c7b1023e204401e8001023e20441cc806b04be206c3d8803b1016009c40680db069a0002013c7b11036032408f881100020e641ba8813069a205c03183b1029e0dbc40f88230376009c092805080c700ec40580010f62206c08f881107320d3440b803501d614bc29885470a52134425b810900a20564031403b8f62206c01d80c905ce0e7425c84f50a3a0b641bb4125896e14a426988f9087a209208fc3a30191046612a837105ad03261ba88130f62032401c803d10221f8c0af807911b21f4a064c06b04be206c3d880010076032408c82f7104a0e541a680db902e047c2988529096e036a08fc03500020ec41b5836f10460b7c138411980d600041d78119009e04aa08cc03b0002206c40a806b0f6220340db8825023e0ea41ba8813024a06f41c98399104220440b08119086a01d2092c0010f62203429785310a8e14a426884b705e2014417f8810823f00041d7810b81de04aa064c81b0f6200ec173880b073a12e427a851d060901ae40d87b1000200ec17383af10320a9412b8397007e09d41a684ff09fa205c29485470a6212c41d8805106d60d24013403b90360dd440987b10002049401d81b9104a0e5414180c9010a01ac026811f115e20440d880eb007a042c26a84f50a660faa035c283000206e441283950076049440d87b1075e2064152803f07360ba427f85d30a52076429888af00d60ec41a58005102e0dac1378822850704941ba88130f62047c408803d0f6206e4412880b00020e54092839d097213d422441bb860611bc41341b9807604940dd81b91016032406041b9824a0dd440987b1000210f408f882310220dbc1cc803d07620d1c1ce403b90361ec4000880d00760eac4088283104a0bb40dc84be850720343d8812500760eac40883ad00a2009c010836d000220341f883a9075620441cc87b1103600ec1a6881704ba0a0a1f8c125103600041d78819054a07bc48043ad80020e6425c84b709ea14a429984d3076223e41b78825087a208a1d5c12507470dd408f881286ab095c1aa434d805223ec035430382a2238a092c001075e049409541b785da06da17fc02706ea204c3f1815f11b10496092804f075906f6000834d0761049640d87b1102a00041d78819054a00fc092880d060620940de88110746036e02882ff01b50c0e01f8001072e0e6c17484ff09fa174c29485470a6212c428d83b100d60144181836b102e008445b41bd86ea06f440941258f62206401f8001075e0a9440d837510260494175881107560fc436641b7836e12d427a844a896b0e5425a426784aa099a260c0eb02150bc6075839905e10eae0ac8001072e095c3d8803f04ea13f42a384b100a20084031c02706da018a1d1c0eb00020e5c25c84b709ea14a429984d3021205640a7881f07be20841d18918837b0fc402580ef037a0eaa1f8c15f0fc50db61ba8813000200341b683f0897f0e64075810b09aa13d425ac5330a8622d2225c4b90982240a224c53307620dbc1bb43eb80d60ec440b836f1046068c459439d804a01421bbc823088e209a1bac07f0f610d561758274869b0dbc477434b86de23c21a3c8dd09710a0612f804d05ee0a02137c2df04dd)) (q (ReplayFast.packedGroup 6 0x134201bc03705ad044611e83e50222221a0d2c0e3062e019a08ec10d11c9042619a823b04dd03ae10f851a81d308e423640d9881e06da043c20503fa03f40aa406b82d605bc02984e680cb011c46a40438852232201fc08707f100e601a806a8057031c067401380262312012c0d50b1d008e3b8879f004a1e6c01f80230f2a010c3c4802b0cd60a14028866b004a008c151879b0f2a0a1425984b10a32119c48882d905d50096011879500861e24015866b050a00e402880250f02010c3c4879d0cd60a7c3d0879f00461e541bd802b050a035425981c70a32133c298891104ce03a41ca87a305a206643d280a1117610f406840258f3a19ac14f87a10f3e008c3ca8285004a00e601c86ce8087010c3b8802f00f21dca021c0230f2a19ac142879d00861e8414f87710f3e1e6c014803f023a01443c584b102120fb407540438ee2008c3ca837101da19ac14280d701aa036401480430f36097c00f879f007200943c0805109661464133891105a206943d1404380460ebc33582730545008e01180650ee5008e3ce866b0ee21e7c1b9878901b2035c456802305361e6c01f82a10f420e5c14280510962119c02186ec86e71e74335877100460a843d0837305360e4c3cd466b8d2607243bb80490cd61e6a084c1090ddb1e0c02287768d9f22343bb46938d261e843b881c905321e7a032c03100c91a4e3ce88a50f360724335c771051e1e7a175c7a308761e92084c2eb0211093e24f824e8c57101c0dc431580660c521d8c3b105160a543cb43b18f1a0a3c3c8439f806a23da0d2c1a5014904a607680ef02510d6e1ad83d0872b0e541d840eb81b20e7c075890d0eed075e08681d702590e3607880ef02d10c5e445802d0c610c560d2838c82ef04c40bb822f0c55052618b831505f505160a481f3028918ce197849d081a134230fc32b0681134611181b8839313440e4861e8a8308c42a041c989a2072438e4529866214a2318c3310c610e361c681048a8f0cc4319436f847a080e215833704dd05c60f780d082db05c4101816c8163026405842b38436151a0e4c1ef09a20724335832b0cf20acc38f86cf0e2e1c7c376871908061a4c105836f0a9621ac27c85270e411c5e04c80d28d9f0c9438b42b38656088c44580e10e321c5c19080590d260f1415382b30a02127429384770e421c6c22c86cd85920bc234fc2d305e109b619a8497047a09b233cc32b10f918ce04b86318446217a317c34b0991151611b849b0aa114f619485448a6b08dc2dc42b1826205dc15844d18a6a07242688679042a14f434f874502fa07a430484950d9e1d1c316c22d026218ae1ee88768c2b07b424f824c8c1308d4433453d83da19e410a869f0786083c304853d0d9e08d4126849907361d1a29ec17d041e0f0c11681310a5a135c26f853c8c1301743a044bf8936085c19484bf037118161e1839b84620e6a2fbc2170942074a2e9c235042a16e60f684a3049916de11a852f83da14ba2adc21708e90dde118841f06ed1566195849b0a91154610881df04990b6e16d85508aab0f742a7c23108fd152619a8340892b08dc24a824c87370f6c1cd4547812e03722a2c4a108e9150e192836c86ef02bc1bb854190da039a29ac535094618ba29ac5f7039218bc10a84b90c2a08a4302832b08ee18b405781eb04a209340ba8183046e1824319813107ba14d40ae453d87be057229ac0e709961392299c32708ed120e0ff81fb03fa04340b58483038114be10a824c87130e341c481b08a5b04c40bc81468a570f1c19280fa8a53088c23a4527866a125c1a04275864a09d2292c22301c1148e15382b28a2b12742464513870a246a16dc51505b50536119814c875707b41d544b5841a100c1b744718426141426941c988e2072430f871d0cd6227438c821f0b7216dc195851b10be023404b86ed096a1c7c289871b0a4302e406845138806083422b87170642144c24b836f0e42147e2a5886b09f1144e164871706420d0419a8721054e08c417882ff05ee14441b584ad05b6039c17582ba85ab0b5417944f98462140a0e4c4f908e2187c0f386ed0e3a0724200851f0e3e100c289451f8442127419481b883931c740e4871f096b12741a141c98392079c37684b50a271c6444e866a896b062c28983230969146e195851a89270cd424983408a3b0f04157451b8506217c016805f0122007a289c08d0cd6087c42f832b0e3912d610684b506dd13e623884f90c3d141e435847e8a070f6c23f44f983b61c1225fc237066a093421e826e88e311c425f84d109f113f60f480d089f31d1c11b8499042607b412644bf842613e427e82a50a0612fc24f86790a0b222c198815108e9140e1528251093e12fa27fc097035512fe11886cf0e8a0f740bd84bf0e8113f60f684708903084c0c0848089f311c427bc4a309eb07b4278c18504a113be194847689db0a9c15e44e7808e007a26ac3dd0979134e0f6825089a3128c1a1c2c1068511c610984710bee18bc22f832b02a2128c31584750c620f04160885a88e311c4317439b873611fa266c2370932093a260c04d113d12fe1e084bd8ab211fa25dc23303aa092225cc23303aa0932177c45907c20af4285850f095a0ba41b5856101ce0bbc1bb44b7854e129a25ac889033d129e23f850d0579027604e885e891b103c0dc448b85da) (q (ReplayFast.packedGroup 6 0x11b2103c1ef076e09a40e482c701a201dc3fb87a9052a1fc20e1c1ef072a034c06880910072031c02682a2836b06d43f241b781b222e448582c31001067e06d80d9042a08dc1f3418980c2025406e40db81b619ca0a2c3070f4e01f43d940db81b6036411b8213040e0932003c007000a01ba08bc3cb081606da06dc67301b6036411b83750bfd036e06d867282030fec0cb40db8bfe036411b85510cca1a0c32b85ff03d209440c186610262036411b824d03fa05d41068457040619fc11680db0cd2062c05782df098a039a06dc22d085a06240e180a901cd036606c873d01b6040406c811708e2191208bc0d90e7a0364357810101b605f432285470e02082c44580590c62023429483bf038e100411181d30e2a062c26c86090dc204c429684d709b6130c26f830901ce056c0d9819e8203036439e811709ea040208bc0db01b21d8c357817d0202045c27f81310b6e1b8208bc1ed03421d64200840306e61c02080c0d90c89036e34280d981b6051408085291116071c318811701b21c2c02f85c50b920c5c1158091003e0f241c28331032a0da41ed871901720a7211fc23f04110a7613d842f05f9045e06d8101028a222c02f80d90b8a172418b86310456024400f85290792071c1c28331016e076c0ca839306d2045c0e240db828a036c080422b81b21892080c67301b312dc27a814501b2036e0e3852911160c5c1c288d707a20ee41ed82c30ff503660a284b7084e085c32b81d30cd208ac22c866107ba05ec09880db0cca077c2a882010cae1bb406c840f03520e5408082c70a0e01a41e883b90fb5036e098818b0416036a06cc65701b2141c14e8664896f05140f5821708b209441268175044a08cc11a860f0bfe18640e3852905d6222c1df860700b212dc2078612896f04c414ec20b03160a720a2c145082b1c9c1bdc23107b612da0cdc3c30a3505160cd814503da190a0a2c19b028a12040f6860f02ba18da103c1ed0bfd069e1ed80a6833713c40a2415d878212d20a2c69303da1a4c1288175028a1ab41188683042a093411a86df07ba04c40ae84e50996039c05480d0828b09440ba8693028a08c432b82150342093411a868b07ba15542ae856110de138c0ae81f3040d0516349819b028a08d42a8824d042a19920a2c3c3041e09440ba8747042a0934100837b0d72025c1598373034e016420a80f50289066e1e1825102ea1a4c0c1874703420dec36a82d70a96154c435853b08f610640cd84528e8f0dec330414591e60512349c6070c861d1c0ea86190c0e1a4c32147478bfe08541268251046a05d4307837b87ba0f0c1bd853707e502fe21980be8267085c196405b8266016c0a3462b82a2061a26cc22904621c5216fc13104160b7a268c3e109d903ee10680fa823b076408e44958c620c5c051419b875e0fda0a1c86f08ca136416f819b0285062626284c905be138c0c484d102b50f9e0f5824c871b0e343a983c50d590e361e08494832b08843154153802e00441c6401982fe08f409a810d01d20f9c21681d9089e07140798045003205fc11e8135021a03a40ec844f038a07f40ca804502de232c07fc0ff02a51d1616288308e8305ec363406d802e0044036410783ee0624083815a80e3005400780708e3b14e41048155003a0fec07f836887fb0ff416781968e3706540e0471986ee1cd21f3c17f021a08e4443436586be0d8c1f3401d86ca00740cb471787ba0dda243c20d072d0cb619684868327064c0e1444f83b20702206c40d089d092e0e8824a8ddb0f1433e46cf876e04b2352c23b085a1264137469384560f0c0be851a8cd708d40c0824a891b08742464615805e00b40d34427846a0dd20b7c3e3084d011e0b7816b008e232a1c1c00d000a019a1bfc06701c906b61c1837f0359150e0be86988a7b0db43934531809605b2295c0f101de05aa1c6c06f071910260c6841308120452230c4611225146e1ed84bc8a3321ac2a7450791be195a282c40f0922071a083c107037d12c620084b084eb09d447984e689ff1d8c14d8754882b100407d8323082a1b52273c05d078e05121b9c37304021542268c10703810dee11785068537083c14d88f306f5089e113822f0e2904be0a8812e899f04d40bf8154896b05ec10cc22f09a9064616684250812064204dc2190136018406e44b3876e04aa249c23d07ca0f8c24944b181ea06a213bc0b904ee0bf2257c3c30262050a081c103082606b206bc0d7031e12ba236c82b101e06cc41c436d84ea0d461a8836c87f3236400288d686db0c941e383f880330064037407b86a601ea103c3970d4a0db42364205840a07fc103813c83230644140449587861a92013c42b004d124e10c84af0a7206441b4446d8e9609d4353446790be119c071413d8a7204f41044467805a019a21ec0e310be00b446b401380260da400c8070886308f444d436d86460f0c1b6442787ca0da21fcc05d0a450dee1e3837a827304e40dd409d843602721cbc3c10a850e561db8454822b0da41c9811503810e4e213843106d10dee02e814680a300f40284375842e18521b9c21b09fd0bae1108504822305fc08842d984560dd206cc21d01b10b5e19184b48543085c24a429f852a244214dc20f0a550276197809c84e70ca424941a1842a038201fc1a1007d00e61c5803884cf085c29e41c78662) (ReplayFast.packedGroup 6 0x27c07e82e28043004410c81c9094614cc1af889906b2117c1a48020843300042b8411386c60d6410f8101879a044a000c16d000204042e5836306b203b41e685bb0782161c195821f0a4e133c08985cf0b4205d410c410182da172c2d4820d0b360f0c2c3832b0a4e0e6c2e740a58b260f0c2c0400183de128c0778011003603cc08080d101a60edc0528477018e08cc0e4800103810296005801b01490b160f780d2814b0c9c19580a4837f07bc06d41a5864e149a05fc0ef0022006c0798233017e03bc07981be82db12741948017058a088c31982c70a4e069417584d30b7e088c194849d08ee03bc008801700de06941b282eb02da134c2e185cf0b760afc2d042c7858a18cc00d8494858b159c16285f70b0d0b1624e832908ee149c0f7835f0016004400d8367018e10dc067840d01490afe1908092853f0c8414ec2a708690a6624e84ee852b0d940b9429381aa116c1118538817f02fc0e0429183721eda0e6c18d039a06aa146c45706460ba208fc497023d0a2e199849d068108be0f5822e84df0cd424d823704dd0486172839f05c1047e195854880a70cd403a403d86e200f41ae8120805b014c016811e851308840ca811708ea0f241384109885a0422127c217049d00c601880d911ce0e2c0d8411f823e0e7207ec11f01f90a1e08f840882df047c0b74041823e010209ec11f027901ae08f806a8087047c02140eb823e03aa08ac11f02290a1608f839284e3047c1b4401f823e007a135c337085609c20afc32302bd09a61ef83db0db9098e19a827084c3127c269425f84261822117c183049505861178160829b08540a6425d83e20e5a128c49f0971092e10a8248845708dc24c852e843b103c24f81c6840f22042a740e584460392102c3970782154c1a58252837f08cc0df41b583ce054a049c2a70125047e0da811e839708c428d411f823e07220d9c1df025d047e08f8285057e06ca085c10b051e0a6414a884283730a1c14687bc836706cc102411f84ba097c08f81cb036606e4143828f0eca081a105c2930f8906e60e581b304ba097c08f81b90ed2081a0dcc1cb0366097412f811f07620a540dc88448397097412f811f03960814103c1b9004108163e4825f04ba211c14588508397097c12e83b10ed906e6130826306720cec18e41b38366097c12e87b9050e1f020d9c295036506d612f825d076e0a8a0d9c25f04ba0a3c41f41af86a60d6a0cec7e700fe1eaa0b1c0d90072039206ec32901b9053e1fa85190a6d048614b8448823f047c3b7879905161e4a08fc11f0ece0a3c3c7411f850e0a543b540dd842e06e2028c21501b9010622e84928053087419485148043014410287c6800310fc000802110921fd40d780511089008621f800100420a1c14a81b50f8e06bc3d7402190b201443e88857035e0482000c43f0416000441583ff040d0006105843f040e10fc21d820b10ba0084142811f00010086014843f04160a140a7880f03660ed40ce83790042058c16881cb09d613a429f83ed0081008601083a084170a1416042078f9a21641478852840b211414a88568243201414a87f480a301443e8828b109d0146143828f0f7d00a6221843f0f6a10fc221802900f21f5c1c088388053110c21f87b5005201fc4164029887e110c41b883b087620f43da829f09f60d340148205024201444144205888610fc41b820510750106202834f0081081614a87b4838b0c4c19e41c3893a071a0dcc4a1037106de0c282130299067e24f855a8267127c099418f847a12220b0c459026215942aa415f85ae100c16d41558462039a08bc221022d0226114808880d714ac035409384620bba045c093011504fe09f81ba8223042c3dd81110f9d054e04b80d2802b00540048066822703b40894145866206c2097c211118d042e085884b05162152089c0f102a9044614487c282170a4414b884081170b3c045410181da042a06dc0ed01b503f60af800b06d1022e0c7808a81b703bc09340d9870e108205bc45d031a0ef2044c0af01cd021e0e385130a5101962aa8881072d011e1ef87ea803b02dc08981c48033036c06a80d908ba01940ba819f0e82150c11e821f026a082400c80fd0a12021c31285c9008e078c249837d025d006606c8065033e1d0411e80db003200741378489066e0f5c3858735045202bc07384c9095a13b4393401d88ba1d0411e80d50a86087c09a8209003a1bcc088817502a60fec0808015011222f421882c3090a0f8c0b7871d04d60e141e5831d065e1cec39784030ff90066032817501b6036411d81450e8200642a14145842a092a03bc09901c9004e036801280cb036406d806500ee051431281ef111e1d120a2c0d902c208f410180db00ca01dc2168423085218942e4814503861d120a2c23d02a611741db83b5058a05bc10280470289058603280730fd901de10a84cc80cb03640cf81b700ca08f431281ef040e12240b081670e16082c1db8076841707bc22942078b9203640bf80db040e0e3416183d310b5081e2148423047a1174282820680ef0b1403b420781aa088c19881c7081604f4080803f002a00241bf4065836e067c032862503de061c06d889d08a60edc13481c9058e06d642c8849052a1f3203bc7ff036a1fba032c0d9085618940f7818701b6227410381c3058e1c2c400806500ee)))) (q (q (ReplayFast.packedGroup 6 0x3f403f80bf02fa1aaa05fc07f03d602fc07e825f02f61b6a05fc73700ff03f40ba81eb030201fc1d5817d0d2d01fe0c080fd02ea07ac1d58109030203f40f581ef02ea01fc3388679113a004c378872d021e100c09680d1017e1ebc22287ac8213042407e418181fa06040be86a8830307ac39a80fd02f6097c36c410982f61b1207ec1090d0204240c081a70d5607ac0d48559042a1d8431680fd0db5069e0f581810352084c07e810903d606040d481f10ec2069c36d41f1842614d20d4c1090e6d069e0d4875083031d74084c181034e07c411a81eb03da128c084852f0caa01a40fa83d308d619ea0f8c18103d6069c0f8807300ea128c134880883e308dc2ac865f0cf616e410981f0834f07ac0c082030e7219c433c86f1041a069c3924203823e19c20d9c40105b9060633f8735030207ac115875f03da0a9447486a88313087c0c441818e6a19fc36c81eb0e9e08ac0ae875e814b06040d94003800602920fac67b00ba195204ac097019d014604a806100a107ae0f5863e814b02941814003814a000a0f8c2b10ca9073e1ef81ce83d707ac31181290bf907ae31e86230c1a17f42ac864107ba073c31a41dd8782148a07dc323080603ea0e7c3c102f6029c1f981f303e221d20dfc3c1064a148c280834b10d6154c12e8502837b06140b041b9837a0aac06f41b187be12a20d4c4d10a1a15520c5c8790025058611981d10495054e13c82a2829706041aa4113894612e2079c42f084a004206dc3cb03610296052859104b609640d485df0226179c22b832301e617842bd82f10a96052c2f580db05ae16cc2d681db02a5052e052859102c215ea079c0a50af602940d485df0226179c191859104aa09640c585eb029614042a582d70b5a0acc2ec805901e5062e052818a822702942c8857b022617ac0b0c22b0b8d044e05281a90bbe05842ec8591029606e424881130bd506e629483bf038e100412a825b04b2140428882b505ba01640468020835302940d48591065e0eb42e341a9814a164404c857a819b02e4066418b81ca171a0b0c0a502c2177a0b7c49f003100d625280188063088c1988031004200d401c88e7070e00220b0c3210bb1052e12d825908b20bc2078c33508e503be251861e81d70ca4250834081b7116412d825909160b6205fc32b043e0a0c000885e814b029407782730ba203bc19480a504e6118c25083410bba0ccc078850b0a1e0c141b580ea814b03bc24e80a501de0ca4231825704b20aec287836b08ee02fa052c45901de0ca412b82590576142c2878305014a0dac190814b094211dc06d414b8ae61704292858881fb08d42dc40ef81de03f2079c3c1056903be12d8259029616f42bb80f301e203bc146850a8297115c12a825b04b20c9417885010a3903f607e83350bda044e118825907b6129a07ec25904ae0aec256856101fa173424d84f90bd903f61a0832b0b2903ce0d080f3064a162a079c45704b6096417b84ad01e3095c12c82ba81df115c12d825704b21754192846905ed03ae06d85e30b2a15fc044821503a616d206dc25504ce085c1df825300b2117c2c685690112074c2c240bf8bb6175c04485af0aee17dc2de40bd8422230a033c14b00cd029612c825b05d1027e10f80e280db08042a6402d892e098a000c0010059010e0008288805300040794025800205ba011c0010085007e00080fc802f00041424013800203aa008c00104e1002e00f80018002004400581bf0ae1002e0008113001500460148587000201b40054001800200a42f28001005215f406d8592800300442c380110b8a000433c8570802300a40088213042a09140c1835906c60f3c1af8367002602944034011804a02f4014835906c606041e78011002e008c05f806f01de03c414a402381aa02940114025817a0d8c1af835906ce004c0b08025013e126c3bf80be813f0d8c1af83e9031614e406a809f0ef1062e1ef877c804b0d9c1ac836306be004c01280bf0a720fa42f483dd0ef905862d284a3049a058400c40bd86ce0d641b1835f046a004c11b80bd048200a40c283cf0316169c47485988317202440383dd0786167a0b6c3dd101105860f08000828b0c9415382fe81870f0414e400984460512002c009000a030a079c1cf01e5044e0148112825308d41174115851e06e2076c17901d90426109866a820f125c084410183ea041a07ec239022903ce11c828681db083c25740e5846e126410140db8cf2000205fc0f101e6117411b820880db084c03640bd86c60d7c11b88cc80db0d8c1ac8100805301b401485c480db00a405e8293046a01b41b1835f046e0fa42d280190bd209040bd83dd0fd502f62c780298052000204fc58307ba165a010c33101c9002e07980ed001607ec04f81e103520e8c010409f813e000405e81790b3902f600582350b49027e04f800b046a08dc1b1835f000207ac1f485e90b4a04a41ee8835088a20ca04fc09f0002002c11a8233046e16742f485b10b4a16ac2f2818b041a058204fc0010802127c0e3858e80430774094400b868a233c12180da8003000410c816d001615bc2be8579080607ac06d8175030606142b6856b02620a6c2ba401b83aa02f2005c219094600041af8367064e14cc293800b03d6224405f84368017000400d821908e60c4c193836306be0d6400583670042) (ReplayFast.packedGroup 6 0x39a001c3c3041a016c164810f09ce07dc00180ab011e020a032c03b00ca068444e814480cb00ec1068065028a08ac0f6814705ae152c261886b011204042aa8714820308cc0a681750201051e0c88758820308b422b854b0aae130c43584df01ce02a408084f302621554357414583621a62032c03b041a058c115814505ae152c2618089037a1c54032870c828b1d64032874a807700ec10a81470326065c0d684a303a6051436041ad828e00ec0c98197034208540d681d303760f841bb82bf0e1d06ee38b8710835b00ec2518192832f0664010c4a1034200820c9c03b028e05bc36f83dd02f608c41bb84bd0e2606f41c6419182ee1a9a092c47900e601d40c8405384061b1c31686988077051c01d80530d921ca40bd8125113a02c41e9818707f21a6c1e287e8824b1ca415f873080a7222c3188091093a14a40a0862b038e0c5c111845b08f2066406a861f080e014c07b807303b6049402f820303230f6c3f540f783f208fa01dc4590e761c9c36382310a4a18c42aa817b0e5e02342ae856309aa0b24190803b05da0efc15680f6808f01cc03a8046828f06440cb8193032100860a380208327051c0c94197834201cc11586e30eae065c3ad419183221494039816304e61b2c399872b032f01d41ef82c906420a9c05f877b0731058e03987270d8e1cbc16182a705920c840b180be832706840cc816f09420086010834283231cec08f873e82af087c030815682e3060c0e884830975058e3ba839880ef0cbc03b40c5818a02c2011c1bb0045053e21580c904d5005e1ab801682870c2c0f8412590f2002a06cc10b0391008624f81ed042e0084445852f0a52094411a80d9024904f60cb813c80030004069413381320b12094c18f02e1021e1048491010d02ce0ed801d047202cc00540c581320cbc06282e308220d22092c3b7025604941514119917607d2015c2b30706005404b81e700520094015403382360462014c097043603540c6823900520732012c1e7032210ac01383e507c6009401981ad08a104860228530822b0acc00a8383018d044639582d90e0d042e088824102160454105402988c200a2065c1ff0241019e0c780ca8003000406840558c2a01540334121845a039a084c0d3062a1152075c0eb041a115c0a140ef847610b40ed80b38166064a075c4e1021101ee13f807b082d001600288f680fb0b2c090402184460cc41c4802080d304a40e780ef0bf203bc034813301d618041e082310a3601f40df413381de01a4072860281e30f740bd814e81df01a4038c33301dd01a6038806900fe03c42fc8215094612e40a2861681e301a431c85590bf101a6034807100fe0dec09980f10c0504ce22f82150ab2016432383250782128c25c861d0a4618bc044406980e204cc25181630c020f040348481096a17c20b1c0710266117c02c81bf0946085425c807f0c3605161ed8376826701c403f81330c0617ec30083350d4a0b242f98163028a08a41b580e682c702bc2f9413388be156402c86470c76115c051c32507820762034c3d300d208bc3ef407182c617e4099847d062e18d425080dd042e103c0518251092a236c17584810c2e01c430580af02f61f820b1c4a111a2085c12880f901ba101c25f8267094206bc034822f086e058c3ee40f9894203e405140eb866603aa0ecc2c90539073e0948621039e0dec31441cf823e17d2094c6370c4a076432185ff039e04a20ecc16f0c49005e11c810d03b2005c38d41ff86d6051209dc1ff0276119a051c49d01450906088810b052104a6094860e845f01742f74221892e0dba016c42b0059086610b82508427099442640a384460cc444583170c620cb4051421187820f14348410f82fa043a0a2c457028902560ef8094817b08cc05e4209892209aa051c48d002a028a101c17b02fa1a1a09fc17d0d2900ce0c88413002100be154813e80430414019802f004100f614b803c81ff03fc1e6403980720a8a09bc31b026d07d621f82a283e30c340d984c105f104de18c83fd0411015e09b805683871c2438382650e09032617d82f90172032206dc2210816036a05ac0b9016a070a0f5c12b071e0a8a0e1c061111503ce198842f01e6010a0d9c30d077506ae21c84410355068e22681a308a503ce212843901f9002600483cb079203cc0d9801081fb03f400441b3859a0a020c7c0b9031d018602f806083531ca439182d70ddd069e05c84fc833f0a9c34f82ae813f002c13b8441013d063e05a800a82a702d404880ce828f127c238409f8a42002a02bc05f00ae0c3c04f4117822e01fc0188147038e101c13082eb04560cc42ad821703a606bc21b81530303234c0b1c8910581054e00c814780fe127c018411780fe00c410e8133092a0cc44498015006201fc24f80f98662224c0cf8151068900fe198803e806319c4018807f0e6a188c292872d1116016418b8223065212740e1811f081614a439c83bf1236058c46b84590e4a0c841ed829d10060b4c3f9403180fe1cd43118525002600c4194849d00860d0c1d9815281ef06cc004406180c2002a001c0f701f2000a01fc117047a088c06a845b0a0a12440e38529080e102c0d78025027a22e401f8197002a008208bc491022e010c0ca80250852063a087c05d078a051a084c3df11d903f61e583c9002102fe1ef84ec80ff)) (q (ReplayFast.packedGroup 6 0x19a005c00d000e047c0058033046200bc1bd8695027e066a006c00b000e1a643798727001a04cc397400d8e760f1c1a880fa8017000c08b800708c60cc4043828b0e7a004402940098d321cec39382b10d8d001e0018117000e07b40a9825f00a2069c005807300ad001e0018117031200340018117000e10ac0798034800f000c08b801d002600d400780b50c62222c17e81490122018400480068027000c08b801d001e04d40c4821f007e0cdc11e8027026e032417d8277031e005c02b400f8312087c21980bb016606cc02f80e2801b0cac19f8013001a003c1998341013e0b0200ec0730312000c08b80570251005e09a821f0006045c01388bd11960f8c48580ff02ad002605c804905f9001e19880db001e09ec0278043002e01b40038008802f0cc402180db08b6087c06a888501fa04f4223844502ca04b2008c4150041001e203846f02720042001c003000e0054052802905ce045404a4015802e001c33c8015000600ac01a4017802a001c0f380030cf2025c06a8103056621f404d830b061e0c4401a8135047a010406b806b091e054401140158a8e001e001801d0ba6001c00e86ef023e0dec37b4007803a000c2e98133003a001c00a834305ce07bc01d401583de007424e8007023e0b9c00b8045002a06e402383d3006e007c2a5886b05b204440e187050e120844180884c806f0f4c38f80550e521cc401b8212802b026405883830029011e00e8045002e127408f8046802b037c0678015018d011e390873f0e661a74395820d04ca01741024045800e0b9c099803b858a0edc04880d1018e012c02681ea806700cc39f401f890e06a200bc01d002603440258045002e000c09a817f02d2048411283d7003a227424e811f003e11fc2ae886f0352067424380378e3e0c043984017803a004c06880030096005a017c37b0e51007e44e805b0e7d005e0bf86ce800f007400381db00060d0c0c581db021a12cc1db8108800f04cc00e80370372011c24e81db000608e408f832b05ce043443c801304fa0f4c09d800702ea016401d843d00de059c0fe802f0382005c00f8439087e0e4201dc17307ae00ec0e5405982460362003c32b0276043411c80e902d6001c4418105024d00de00e81db0006062c02c844b03fa00da01dc0550076081c16b40558d360f143944047803a000c023889d01c207f401b82c1018a0c4c1ea4047803a015422581fd008e12740ed80030472047c173810d023a00dc0e083f1037210fc09581d7021603d40ba87490d4209d43a1403783b608e408684b3023a070401b811880ab0074023849d023e0cac001813b0706232c11c810d01d205cc0ba83d70e7e083402a4059803a011c1c188cb0656000c09d82e703b608e408683b702e60e940f54055814e1caa019c69d06da1caa00ec00300661bcc001801d00670854304401d8066007429e8698803b00cc001820d08c600d400e87270e160e5c2a5803d8986022200ec21f08ae076c077842d003a018403b872f06460b5c2a586cd054e1c9a019c4150006008639d803f0e79000e00180330cf2008402a82150342156435b86bd059200f435d85b904661ac4057841f02aa020c1bb4055806619e400180210d6500f600180330cf2008429286b70592222c02c811f0d7a116424e8529077e0a7c35a40218066047c01e84a300ea01cc0b68033007a08542dc82330342008408f867900061bf437582c9015e032c37d403d807a00cc33c800300ca015438b86e480cb008401980030cf21a3c15886ee80ab076c0c58032804300cc08f86790006015410a85b90466008438187170dd1008633c802080ab00cc08f832b0cf2000c02a821f0506011c42f86f5043e0cac06a845b093a0654294814101ed015601e8203030e0492023c1db031500f6019811f0cf2000c37b4033800600f435c809d0daa0b2443e831f0da20acc02c85470dbe1b1c11586e100320f0401986bf015e107c16c855d0abe0c1443784ab04a60b5415b403390fa0c440f38097043603540c683eb02c202f40d58032807b000c02a80470456019410e82b300b2020401e815d07ba0ddc386403d844e1c543aa8089098a1324182886f068e138c29d803c81031c4c38b876280cb1b9c38b8700808f000c02a86f304360384023870b0e4e1cbc0578064807b05ec1e083970102094c1fb81f3007a056a032c2c90195015600181db00aa085410c822b097208cc0a68065012e06341f581ab0236113a032c7010dfe057437c405580061bcc02a887d063e1cf4049872680ab086c04b81db031a0fac06a80b700aa0aca023c73b0a8e1bca01dc3c307821a8a001c047000600ec0324083898a131c14684ab05720bd201dc4f708fa023422f80590ab2068401d820d0946020c04786050d11023e16482d702be152c180886b039211ec20c88908107115c36b80a30da5019602380030076083408f86cb0d860f041cd4047800600ec02381ed08be01642ac81a1045a034405480e7098a132c182886f0ac6155416b874d064a0772023c0030076047c03281870406011a032c89d0332019402dc05b0e650196231815d0aaa22040d4405b86460b24141805908ae030c39540038076019436385a3034208ac36a86e105ae08c42a58553098621ac26e82d908f6153c35f841d08360f640a68175037a1a2c3688003015a) (q (ReplayFast.packedGroup 5 0x128c014401b893e006424f802901f10056339803b004d002e339801909321a140058175003e1984316801a801700840058665003e19842ff800d04c200b2005c0230d0a007c33080350d0607842aa886b002a07ec100801d004a002a011c5ff003e19840068863003a19940f48249042e00aa00fc01f00721a1200fc037004619a400f80330a96002401e867e807300dc00f851f006500de00f820d004a052c332401f82b2007c11a824f0d0500ce1cb867c804705bc011402d803a00ae09881790d060f0c11680ea804717fc341800d003a0f0c0128019005619840b88022805700340d8801c80170f0c26b854b01da12c42324007800e00340ba802b02fa08d40f4824b0035000e0018116800f19cc0038033001500ae0bd817d0d1500a6195800308ee045a012c20f0039006e01286728013006c110802d092e0024215853308ee0ea401481b3009a2294226829900f5006e00480e50036009e0058624803703943394009803600d4072800880370cdc2158497020e006c0d183b7004e0cf4015814f0285009e21584970036068c1db82c08037079401b4005876e001401c84a3010a22ec026845303da006a002c4a308aa07b40ea81e1000a01c401380c0800b0284002832700f900a61998028806706d4019403b806a0022019c0330d3200d4019853d0d0500ce01a81df0cae19f401982b10d0500de0698068806b00d4312821d0bfd00d62a38673004a077c01982a102ee1a12019c01f025e1982015c30d0389009632b8015801a17fa004c625006a0054339800b0056022c04b80cd00c2009400440158e6a19cc00a8624805f150427c402b8566002a014c0630681009e10a8112803b193c2f786570ca2007419a826f097e151420c86590c96115c19283c1004e0c9c32980e50d4a03ec32a864d0a96154c05782c90a2e0d2c0cf82f2803b19442f786570cb608c4014865907820eac0ba84d5003900a632d865704ce0efc1d5837502ea08d426a8648804f149c32b402387361a12010c4990031007e0c18185003a007c00c84990dc21a2c47486de803f05bc00ec01d0306007c3318611000601c403f401f830a128410b84b904ce03741c283d106c206bc19484bf08ee10dc0c0401d803a06140c186490306061400e85590d1a01cc03a83db0946202200ec4a30786118c0c2818300e60f4c403401785861f2c03c87d880270e341e9882e80231cec3138675001f0cac43e800a801b097c44b8237036e0614003866102f61a141ee8073001e00343f5400f800e097c3308897046e1a140f48185025a0ebc078400d874e228402584fc800f001c00181e3012e045c159818900be) (ReplayFast.packedGroup 3 0xc800300d200040058677000e0074004831f0cde00c433682c9054e004422b83990009002e0348019000211e4336837b0ced000e001800b00260032000c001001d001615380bf057a19741eb801a8007006400b8069000600c400a8021000a007a010c01700d2000c00a8676803f0ddc333802f01520fba00cc069000307b406880d300320004160400587b619da000c005000100760d28000801f003c000401b84da000200cc8d30001005e1998000802b0cd40004013893a0002006c3410001002e1948000800f149c000c00b002a007400d8069058600340038019071a0f4c0098247002e00043fc401d80d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13619 : (runProg 6 (evenMask 217) (s13619,get4 s13619 0) p13619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h64 h68 h79 h80 h84 h102 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u72 := (R u8 Z353 8)
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s13619 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7151 u7 7) u40 40) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u93 Z1489 93),Z2946,(R (R Z4919 u12 12) u14 14)⟩,⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z1815,(R Z3237 u47 47),(R Z5181 u14 14)⟩,⟨(R u84 Z924 84),Z2244,Z3671,(R Z5646 u48 48)⟩,⟨Z1229,(R u113 Z2551 113),(R Z4130 u14 14),Z6214⟩⟩,⟨⟨⟨Z35,(R Z7542 u40 40),Z35,Z35⟩,(R u93 Z1535 93),(R Z3023 u60 60),(R (R (R Z5003 u12 12) u32 32) u102 102)⟩,⟨Z508,Z1856,Z3306,Z5472⟩,⟨(R u84 Z1022 84),(R u45 Z2334 45),Z3735,(R Z5716 u32 32)⟩,⟨Z1343,(R u113 Z2604 113),(R Z4378 u32 32),Z6654⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7734 u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1641,(R u124 Z3085 124),(R Z5046 u12 12)⟩,⟨(R Z561 u79 79),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z3430,Z5530⟩,⟨Z1091,(R (R Z2484 u80 80) u108 108),Z3856,(R (R Z5756 u48 48) u102 102)⟩,⟨Z1408,(R u56 Z2748 56),(R Z4527 u32 32),(R (R Z6848 u40 40) u68 68)⟩⟩,⟨⟨Z290,(R u113 (R u65 Z1704 65) 113),(R u109 (R u93 Z3151 93) 109),(R (R Z5110 u14 14) u48 48)⟩,⟨(R Z720 u80 80),(R Z2183 u108 108),Z3538,(R Z5580 u48 48)⟩,⟨Z1181,(R u113 Z2515 113),Z3884,Z5862⟩,⟨(R u124 Z1452 124),(R u39 Z2807 39),(R Z4675 u48 48),(R Z7056 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7169 u7 7) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1499 93),(R u124 Z2976 124),(R Z4969 u12 12)⟩,⟨(R u65 Z452 65),Z1821,Z3259,Z5424⟩,⟨(R Z959 u20 20),(R (R u45 (R Z2312 u13 13) 45) u47 47),Z3680,(R Z5656 u32 32)⟩,⟨Z1254,(R u113 Z2555 113),(R (R Z4147 u14 14) u32 32),Z6382⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7587 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 (R u15 Z1565 15) 29),(R u124 Z3030 124),(R (R Z5011 u12 12) u32 32)⟩,⟨Z512,(R u109 Z1917 109),Z3331,(R Z5494 u48 48)⟩,⟨(R u84 Z1037 84),(R u109 Z2358 109),Z3756,(R (R Z5723 u32 32) u102 102)⟩,⟨Z1355,(R u113 Z2615 113),(R Z4426 u32 32),(R (R (R Z6740 u7 7) u40 40) u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7747 u40 40) u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1653 u80 80),(R u124 Z3093 124),(R Z5088 u14 14)⟩,⟨Z594,(R u45 Z2084 45),Z3464,(R Z5540 u32 32)⟩,⟨Z1121,(R u49 Z2492 49),Z3868,Z5788⟩,⟨Z1413,Z2769,(R (R Z4536 u32 32) u48 48),(R (R (R Z6856 u40 40) u68 68) u108 108)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z1759 u102 102),(R Z3181 u64 64),(R (R Z5133 u14 14) u48 48)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2197,Z3581,Z5596⟩,⟨Z1195,(R u113 Z2521 113),(R (R Z4051 u12 12) u14 14),(R Z5994 u68 68)⟩,⟨(R u84 Z1456 84),(R Z2835 u120 120),(R Z4706 u48 48),(R Z7113 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7493 u40 40),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1527 93),(R u124 Z2986 124),(R Z4977 u12 12)⟩,⟨Z486,Z1828,(R u124 Z3291 124),Z5452⟩,⟨(R u84 Z969 84),(R u109 Z2316 109),Z3707,Z5691⟩,⟨(R u93 Z1287 93),Z2574,(R (R Z4171 u14 14) u48 48),(R Z6542 u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7666 u40 40) u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 (R u15 Z1569 15) 29),(R u124 Z3034 124),(R Z5019 u12 12)⟩,⟨(R Z536 u12 12),(R Z1947 u40 40),Z3351,Z5509⟩,⟨(R u29 Z1044 29),(R u109 Z2365 109),Z3799,(R Z5736 u32 32)⟩,⟨Z1360,(R (R Z2652 u20 20) u60 60),(R Z4494 u48 48),(R (R Z6798 u40 40) u68 68)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z7769 u40 40) u108 108),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R Z1657 u80 80),(R u124 (R Z3102 u108 108) 124),(R (R Z5093 u14 14) u102 102)⟩,⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z2136,Z3498,(R (R Z5554 u48 48) u102 102)⟩,⟨Z1137,(R u49 Z2505 49),Z3876,(R Z5805 u102 102)⟩,⟨(R u84 Z1444 84),(R (R Z2783 u102 102) u120 120),(R Z4551 u32 32),(R (R (R Z6868 u64 64) u68 68) u108 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z1763 u102 102),Z3206,(R (R Z5142 u14 14) u32 32)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2209,Z3594,(R Z5602 u32 32)⟩,⟨Z1199,(R u49 Z2525 49),(R (R Z4078 u12 12) u32 32),(R Z6010 u68 68)⟩,⟨(R u29 Z1468 29),(R u56 Z2841 56),(R (R Z4907 u12 12) u14 14),(R (R Z7129 u7 7) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7531 u40 40),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1531 93),Z2999,(R (R Z4997 u12 12) u48 48)⟩,⟨Z498,Z1838,(R u124 Z3297 124),(R (R Z5459 u32 32) u48 48)⟩,⟨Z988,(R u109 Z2323 109),Z3719,(R Z5710 u32 32)⟩,⟨Z1307,(R u49 Z2579 49),Z4314,(R Z6576 u108 108)⟩⟩,⟨⟨⟨Z88,(R (R Z7711 u40 40) u64 64),Z88,Z88⟩,(R u93 Z1590 93),(R u124 Z3079 124),(R (R Z5028 u12 12) u102 102)⟩,⟨Z547,(R u39 Z1989 39),Z3359,(R Z5516 u48 48)⟩,⟨(R u93 Z1077 93),Z2469,Z3827,(R Z5742 u32 32)⟩,⟨Z1380,(R u113 Z2708 113),(R Z4516 u32 32),(R (R Z6840 u40 40) u68 68)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7802 u40 40) u64 64) u108 108),Z247,Z247⟩,(R u49 (R u1 Z1678 1) 49),(R u45 (R u29 Z3121 29) 45),(R Z5100 u14 14)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2152,Z3528,(R Z5572 u48 48)⟩,⟨Z1148,(R u113 Z2510 113),Z3880,(R Z5846 u48 48)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R u56 Z2789 56),(R (R Z4603 u48 48) u102 102),(R Z7011 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z1801,Z3211,(R (R Z5152 u14 14) u48 48)⟩,⟨Z901,(R Z2236 u108 108),Z3633,(R (R Z5620 u48 48) u102 102)⟩,⟨(R u56 Z1205 56),(R u49 Z2531 49),(R Z4094 u12 12),(R Z6154 u7 7)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R u113 Z2928 113),(R (R (R Z4912 u12 12) u14 14) u102 102),(R (R Z7147 u7 7) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7154 u7 7) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1490 93),Z2965,(R (R Z4920 u12 12) u14 14)⟩,⟨(R Z429 u13 13),(R Z1817 u103 103),Z3242,(R (R Z5185 u14 14) u48 48)⟩,⟨Z927,(R (R Z2266 u12 12) u60 60),Z3672,Z5652⟩,⟨(R u84 Z1232 84),(R u113 Z2552 113),(R Z4134 u14 14),Z6274⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7543 u40 40),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1536 93),(R u124 Z3026 124),(R (R Z5006 u12 12) u32 32)⟩,⟨Z509,(R (R Z1868 u68 68) u108 108),(R u124 Z3309 124),(R Z5474 u102 102)⟩,⟨(R u84 Z1028 84),(R u45 Z2335 45),Z3738,(R (R Z5718 u32 32) u102 102)⟩,⟨Z1349,(R u113 Z2612 113),(R Z4401 u48 48),Z6678⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7735,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1645,(R u124 Z3087 124),(R (R Z5049 u12 12) u48 48)⟩,⟨Z562,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z3460,(R (R Z5533 u32 32) u102 102)⟩,⟨Z1117,(R (R Z2486 u80 80) u108 108),Z3857,(R Z5760 u102 102)⟩,⟨Z1409,(R u56 Z2749 56),(R Z4530 u32 32),(R (R Z6849 u68 68) u108 108)⟩⟩,⟨⟨(R Z294 u72 72),(R u113 (R u65 Z1705 65) 113),Z3158,(R Z5113 u14 14)⟩,⟨(R Z721 u80 80),(R Z2184 u108 108),Z3540,Z5586⟩,⟨Z1182,(R u113 Z2517 113),Z3885,(R Z5868 u48 48)⟩,⟨(R u84 Z1453 84),Z2828,Z4687,(R (R Z7087 u7 7) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7207 u40 40),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1505 29),(R u124 Z2983 124),(R (R Z4970 u12 12) u102 102)⟩,⟨Z455,Z1822,Z3260,(R Z5426 u48 48)⟩,⟨(R Z960 u20 20),(R u109 Z2313 109),Z3682,(R (R Z5658 u32 32) u48 48)⟩,⟨(R u29 Z1255 29),(R u113 Z2556 113),(R (R Z4155 u14 14) u102 102),Z6430⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7611 u40 40) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1566 29),(R u124 Z3031 124),(R (R Z5012 u12 12) u102 102)⟩,⟨(R u15 Z525 15),(R (R Z1920 u102 102) u103 103),Z3333,Z5497⟩,⟨(R u84 (R Z1039 u68 68) 84),(R u109 Z2359 109),Z3763,(R (R Z5724 u32 32) u102 102)⟩,⟨Z1356,(R u113 Z2616 113),(R Z4450 u48 48),(R (R (R Z6741 u7 7) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7748 u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1654,(R u124 Z3096 124),(R Z5089 u14 14)⟩,⟨(R (R Z612 u68 68) u80 80),(R u109 Z2110 109),Z3465,(R Z5541 u32 32)⟩,⟨Z1127,(R u49 Z2493 49),Z3873,(R (R Z5797 u48 48) u102 102)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z2778,(R Z4546 u32 32),(R (R Z6858 u40 40) u68 68)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z1760 u102 102),(R Z3182 u64 64),(R (R Z5138 u14 14) u32 32)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2198,Z3582,Z5597⟩,⟨Z1196,Z2522,(R Z4062 u12 12),(R Z5996 u68 68)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z2836 u103 103) u120 120),(R Z4707 u48 48),(R Z7114 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7504 u40 40),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1528 93),(R u124 Z2987 124),(R (R Z4986 u12 12) u48 48)⟩,⟨Z488,Z1832,Z3293,(R Z5454 u32 32)⟩,⟨Z979,(R u109 Z2318 109),Z3708,(R Z5700 u48 48)⟩,⟨(R u93 Z1292 93),(R u49 Z2576 49),(R Z4182 u14 14),(R Z6544 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7682,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1580 93),(R u124 Z3035 124),(R Z5020 u12 12)⟩,⟨Z541,(R Z1948 u40 40),Z3352,(R Z5510 u32 32)⟩,⟨(R u29 Z1050 29),(R u109 Z2409 109),Z3800,(R Z5737 u32 32)⟩,⟨Z1368,(R u124 Z2662 124),(R Z4495 u48 48),(R (R Z6821 u40 40) u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7775 u40 40) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1658 u80 80),(R u124 (R Z3103 u108 108) 124),(R Z5095 u14 14)⟩,⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z2138,Z3505,(R Z5558 u102 102)⟩,⟨Z1142,(R u113 Z2506 113),Z3877,(R (R Z5809 u48 48) u102 102)⟩,⟨Z1445,(R (R Z2784 u102 102) u120 120),Z4568,(R Z6951 u40 40)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1765,Z3207,(R (R (R Z5143 u14 14) u32 32) u48 48)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2212 u47 47),Z3596,(R (R Z5603 u32 32) u48 48)⟩,⟨Z1200,(R u49 Z2526 49),(R (R Z4079 u12 12) u32 32),Z6082⟩,⟨(R u29 Z1470 29),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z4909 u12 12) u14 14),(R Z7133 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7539 u40 40) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1532 93),Z3011,(R Z5000 u12 12)⟩,⟨Z502,Z1845,Z3300,(R Z5462 u32 32)⟩,⟨(R u84 Z1016 84),(R u109 Z2324 109),Z3725,(R Z5711 u32 32)⟩,⟨Z1316,(R u49 Z2589 49),(R Z4326 u32 32),Z6582⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7717 u64 64) u108 108),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1592 93),(R u124 Z3080 124),(R Z5041 u12 12)⟩,⟨Z548,(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),Z3395,Z5519⟩,⟨(R u93 Z1082 93),Z2475,Z3829,(R (R Z5745 u32 32) u48 48)⟩,⟨Z1396,(R u113 Z2714 113),(R (R Z4518 u32 32) u102 102),(R (R Z6841 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u8 Z250 8),(R (R Z7811 u40 40) u64 64),(R u8 Z250 8),(R u8 Z250 8)⟩,(R u49 (R u1 Z1679 1) 49),(R u109 (R u93 Z3141 93) 109),(R Z5101 u14 14)⟩,⟨Z714,Z2159,Z3530,Z5575⟩,⟨(R Z1169 u7 7),(R u113 Z2511 113),Z3881,Z5852⟩,⟨(R u124 Z1449 124),(R u56 (R u39 Z2795 39) 56),(R Z4615 u102 102),(R Z7012 u40 40)⟩⟩,⟨⟨(R u8 Z365 8),Z1811,(R (R Z3232 u47 47) u64 64),(R (R Z5159 u14 14) u102 102)⟩,⟨(R Z907 u20 20),(R Z2238 u108 108),Z3641,(R Z5624 u102 102)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R u49 Z2532 49),(R (R Z4103 u12 12) u48 48),(R Z6155 u7 7)⟩,⟨(R u93 Z1484 93),(R u113 Z2934 113),(R (R Z4914 u12 12) u14 14),(R (R Z7148 u7 7) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7157 u7 7) u64 64) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1493 93),(R Z2970 u60 60),(R Z4956 u12 12)⟩,⟨(R u65 Z434 65),Z1818,Z3254,(R (R Z5186 u14 14) u48 48)⟩,⟨Z934,(R (R (R Z2267 u12 12) u48 48) u60 60),Z3675,(R Z5653 u32 32)⟩,⟨(R u84 Z1238 84),(R u113 Z2553 113),(R Z4143 u14 14),(R Z6370 u40 40)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7544 u40 40),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1553,(R u124 Z3028 124),(R (R (R Z5007 u12 12) u32 32) u48 48)⟩,⟨Z510,(R (R Z1869 u68 68) u108 108),(R Z3314 u120 120),(R (R Z5476 u48 48) u102 102)⟩,⟨(R u84 Z1033 84),(R u45 Z2337 45),Z3739,(R (R Z5719 u32 32) u102 102)⟩,⟨Z1353,(R u113 Z2613 113),(R Z4402 u48 48),Z6682⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7740 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1647,(R u124 Z3089 124),(R (R Z5050 u12 12) u48 48)⟩,⟨(R Z563 u79 79),(R (R (R Z2081 u72 72) u103 103) u120 120),Z3462,(R Z5536 u32 32)⟩,⟨Z1118,(R (R Z2487 u80 80) u108 108),Z3861,(R Z5781 u48 48)⟩,⟨Z1410,(R u56 Z2750 56),(R (R Z4534 u32 32) u48 48),(R Z6850 u68 68)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z1723,(R Z3179 u64 64),(R (R Z5122 u14 14) u48 48)⟩,⟨Z722,(R Z2185 u108 108),Z3542,(R Z5587 u32 32)⟩,⟨Z1183,(R u113 Z2518 113),Z3886,(R Z5990 u68 68)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z2831,(R Z4702 u48 48),(R (R Z7099 u7 7) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7312 u40 40),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1507 29),(R u124 Z2984 124),(R Z4973 u12 12)⟩,⟨Z459,Z1826,Z3261,Z5430⟩,⟨(R u84 Z967 84),(R u109 Z2314 109),Z3684,(R (R Z5675 u48 48) u102 102)⟩,⟨(R u93 Z1281 93),(R u113 Z2557 113),(R Z4167 u14 14),Z6534⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7642 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 (R u15 Z1567 15) 29),(R u124 Z3032 124),(R Z5015 u12 12)⟩,⟨(R u15 Z530 15),Z1930,Z3335,(R Z5501 u48 48)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R u109 Z2361 109),Z3773,(R Z5732 u32 32)⟩,⟨Z1357,(R u113 Z2617 113),(R Z4451 u48 48),(R (R Z6745 u7 7) u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7749 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1655 u80 80),(R u124 (R Z3099 u108 108) 124),(R Z5090 u14 14)⟩,⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R u109 Z2121 109),Z3467,Z5545⟩,⟨Z1131,(R u49 Z2494 49),Z3874,(R Z5801 u102 102)⟩,⟨Z1442,(R (R Z2781 u102 102) u120 120),(R Z4547 u32 32),(R (R (R Z6862 u40 40) u64 64) u68 68)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z1761 u102 102),Z3183,(R (R (R Z5139 u14 14) u32 32) u102 102)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2199,Z3589,(R Z5598 u32 32)⟩,⟨Z1197,(R u49 Z2523 49),(R Z4066 u12 12),(R (R Z6002 u68 68) u108 108)⟩,⟨(R u124 Z1458 124),(R (R Z2837 u103 103) u120 120),Z4731,(R (R Z7117 u7 7) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7514 u40 40),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1529 93),(R u124 Z2988 124),(R Z4992 u12 12)⟩,⟨Z496,Z1833,Z3294,(R (R Z5455 u32 32) u102 102)⟩,⟨Z980,(R u109 Z2319 109),Z3710,(R Z5701 u48 48)⟩,⟨(R u93 Z1293 93),(R u49 Z2577 49),(R Z4183 u14 14),Z6550⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7684 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1581 93),Z3044,(R (R Z5023 u12 12) u102 102)⟩,⟨Z542,Z1949,Z3355,(R Z5512 u102 102)⟩,⟨(R u93 Z1070 93),(R u109 Z2411 109),Z3823,(R (R Z5738 u32 32) u48 48)⟩,⟨Z1369,(R u124 (R u84 Z2669 84) 124),Z4507,(R (R Z6838 u64 64) u68 68)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7776 u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 (R Z3104 u108 108) 124),(R Z5096 u14 14)⟩,⟨(R u109 (R u93 Z654 93) 109),Z2150,Z3506,(R Z5567 u48 48)⟩,⟨Z1143,(R u113 Z2507 113),Z3878,(R (R Z5810 u48 48) u102 102)⟩,⟨(R u124 Z1446 124),(R (R Z2786 u102 102) u120 120),(R Z4595 u102 102),(R Z6974 u40 40)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1789,Z3208,(R (R Z5146 u14 14) u32 32)⟩,⟨Z883,(R Z2215 u47 47),Z3613,(R Z5606 u32 32)⟩,⟨Z1201,(R u49 Z2527 49),(R (R Z4086 u12 12) u102 102),(R (R Z6139 u7 7) u40 40)⟩,⟨(R u29 Z1473 29),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R (R Z4910 u12 12) u14 14) u32 32),(R (R Z7136 u7 7) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7540 u40 40),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1533 93),Z3016,(R Z5001 u12 12)⟩,⟨Z504,Z1847,(R u124 Z3302 124),(R Z5463 u32 32)⟩,⟨(R u84 Z1019 84),(R u109 Z2328 109),Z3732,(R (R Z5712 u32 32) u48 48)⟩,⟨Z1322,(R u49 Z2590 49),(R Z4350 u48 48),(R Z6610 u40 40)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7731 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1594 93),(R u124 Z3082 124),(R (R Z5042 u12 12) u48 48)⟩,⟨(R Z559 u79 79),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),Z3401,Z5520⟩,⟨(R u93 Z1083 93),(R Z2482 u108 108),Z3830,(R (R Z5746 u32 32) u48 48)⟩,⟨Z1406,Z2731,(R (R Z4519 u32 32) u102 102),(R Z6842 u68 68)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z7816 u40 40) u64 64),(R u8 Z263 8),(R u8 Z263 8)⟩,(R u113 (R u65 Z1695 65) 113),(R u109 (R u93 Z3147 93) 109),(R (R Z5104 u14 14) u32 32)⟩,⟨(R Z718 u80 80),Z2161,Z3531,Z5576⟩,⟨(R Z1172 u7 7),(R u113 Z2512 113),Z3882,(R Z5855 u48 48)⟩,⟨(R u84 Z1450 84),(R u56 Z2796 56),(R Z4619 u102 102),(R (R Z7015 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z1813 u103 103),(R (R Z3234 u47 47) u64 64),(R (R (R Z5160 u14 14) u48 48) u102 102)⟩,⟨(R u84 Z920 84),(R Z2239 u108 108),Z3642,Z5637⟩,⟨(R u56 (R u8 Z1217 8) 56),(R u113 Z2549 113),(R Z4114 u12 12),(R Z6156 u7 7)⟩,⟨(R u93 Z1485 93),(R u113 Z2939 113),(R (R Z4915 u12 12) u14 14),(R (R Z7149 u7 7) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7166 u7 7) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1496 93),(R u124 Z2973 124),(R (R Z4961 u12 12) u48 48)⟩,⟨(R u65 Z440 65),Z1820,Z3258,(R Z5420 u32 32)⟩,⟨Z936,(R u45 Z2299 45),Z3677,(R (R Z5654 u32 32) u102 102)⟩,⟨(R (R Z1251 u72 72) u120 120),(R u113 Z2554 113),(R (R Z4146 u14 14) u32 32),(R Z6372 u40 40)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7545 u40 40) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1564 29),(R u124 Z3029 124),(R (R Z5010 u12 12) u32 32)⟩,⟨Z511,(R u45 (R u39 Z1873 39) 45),Z3325,(R Z5489 u48 48)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R u109 Z2356 109),Z3741,(R (R (R Z5720 u32 32) u48 48) u102 102)⟩,⟨Z1354,(R u113 Z2614 113),Z4418,(R (R Z6723 u40 40) u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7741 u40 40) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1650,(R u124 Z3091 124),(R Z5056 u12 12)⟩,⟨(R Z564 u79 79),(R (R (R Z2082 u72 72) u102 102) u120 120),Z3463,(R (R Z5537 u32 32) u48 48)⟩,⟨Z1119,(R u49 Z2490 49),Z3866,(R Z5782 u48 48)⟩,⟨Z1411,Z2754,(R (R Z4535 u32 32) u48 48),(R (R Z6855 u64 64) u68 68)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z1736,(R Z3180 u64 64),(R (R Z5127 u14 14) u32 32)⟩,⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z2189,Z3566,(R Z5593 u48 48)⟩,⟨Z1184,(R u113 Z2519 113),(R (R Z4050 u12 12) u14 14),(R Z5992 u68 68)⟩,⟨(R u124 Z1455 124),(R (R Z2834 u103 103) u120 120),(R Z4703 u48 48),(R (R Z7111 u7 7) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7376 u40 40) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1509 29),(R u124 Z2985 124),(R (R Z4974 u12 12) u48 48)⟩,⟨Z469,Z1827,Z3263,(R Z5432 u32 32)⟩,⟨(R u84 Z968 84),(R u109 Z2315 109),Z3688,(R Z5678 u102 102)⟩,⟨(R u93 Z1286 93),(R u113 Z2558 113),(R (R Z4170 u14 14) u48 48),Z6536⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7662 u40 40),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1568 29),(R u124 Z3033 124),(R (R Z5016 u12 12) u48 48)⟩,⟨(R u15 Z531 15),(R Z1945 u40 40),Z3341,(R Z5502 u48 48)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R u109 Z2362 109),Z3793,(R (R Z5733 u32 32) u48 48)⟩,⟨Z1359,Z2628,(R Z4479 u102 102),(R (R (R Z6747 u7 7) u64 64) u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7753 u64 64) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1656 u80 80),(R u124 (R Z3101 u108 108) 124),(R (R Z5091 u14 14) u32 32)⟩,⟨(R (R Z614 u80 80) u108 108),(R u109 Z2122 109),Z3489,(R Z5546 u48 48)⟩,⟨Z1135,(R u49 Z2496 49),Z3875,(R (R Z5802 u48 48) u102 102)⟩,⟨(R u124 Z1443 124),(R Z2782 u120 120),(R Z4550 u32 32),(R (R Z6863 u68 68) u108 108)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1762,Z3195,(R (R Z5141 u14 14) u32 32)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2205,Z3591,(R (R Z5599 u32 32) u102 102)⟩,⟨Z1198,(R u49 Z2524 49),(R Z4070 u12 12),(R (R Z6004 u68 68) u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z2838 u103 103) u120 120),(R (R Z4906 u12 12) u14 14),(R (R Z7120 u7 7) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7523 u40 40),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1530 93),Z2997,(R (R Z4993 u12 12) u102 102)⟩,⟨Z497,Z1834,(R u124 Z3296 124),(R Z5458 u32 32)⟩,⟨Z982,(R u109 Z2322 109),Z3716,(R (R Z5708 u32 32) u102 102)⟩,⟨Z1304,(R u49 Z2578 49),(R Z4186 u14 14),(R Z6574 u108 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7696 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1583 93),Z3051,(R (R (R Z5024 u12 12) u48 48) u102 102)⟩,⟨Z546,(R Z1950 u40 40),Z3357,Z5514⟩,⟨(R u93 Z1076 93),(R u109 Z2420 109),Z3826,(R Z5741 u32 32)⟩,⟨Z1370,(R u124 (R u84 Z2674 84) 124),(R Z4514 u32 32),(R Z6839 u68 68)⟩⟩,⟨⟨⟨Z244,(R (R Z7781 u64 64) u108 108),Z244,Z244⟩,(R u49 (R u1 Z1675 1) 49),(R u45 (R u29 Z3115 29) 45),(R (R Z5097 u14 14) u48 48)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2151,Z3527,Z5571⟩,⟨Z1145,(R u113 Z2508 113),Z3879,(R Z5816 u102 102)⟩,⟨(R u84 Z1447 84),Z2787,(R Z4599 u102 102),(R Z6991 u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1800,Z3209,(R (R Z5147 u14 14) u32 32)⟩,⟨Z900,Z2235,Z3620,(R Z5607 u32 32)⟩,⟨(R u8 Z1204 8),(R u49 Z2530 49),(R (R Z4087 u12 12) u102 102),(R Z6150 u7 7)⟩,⟨(R u29 Z1477 29),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z4911 u12 12) u14 14),(R (R (R Z7145 u7 7) u40 40) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7541 u40 40),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1534 93),Z3018,(R (R Z5002 u12 12) u32 32)⟩,⟨Z506,Z1850,(R u124 Z3303 124),(R Z5468 u48 48)⟩,⟨(R u84 Z1020 84),Z2329,Z3733,(R Z5715 u32 32)⟩,⟨Z1330,(R u49 Z2591 49),Z4366,(R Z6634 u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7733 u40 40),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1604 u79 79),(R u124 Z3083 124),(R Z5045 u12 12)⟩,⟨(R Z560 u79 79),(R (R (R Z2077 u102 102) u103 103) u120 120),Z3427,(R Z5527 u48 48)⟩,⟨(R u93 Z1088 93),(R (R Z2483 u80 80) u108 108),Z3843,(R Z5752 u32 32)⟩,⟨Z1407,Z2734,(R Z4526 u32 32),(R (R Z6847 u64 64) u68 68)⟩⟩,⟨⟨Z281,(R u113 (R u65 Z1701 65) 113),(R u109 (R u93 Z3150 93) 109),(R Z5109 u14 14)⟩,⟨(R Z719 u80 80),Z2182,Z3536,(R Z5579 u48 48)⟩,⟨Z1180,(R u113 Z2514 113),Z3883,(R Z5856 u48 48)⟩,⟨Z1451,(R u56 (R u39 Z2797 39) 56),(R Z4655 u48 48),(R Z7030 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z1814 u103 103),(R (R Z3235 u47 47) u64 64),(R (R Z5178 u14 14) u48 48)⟩,⟨(R u84 Z922 84),(R Z2240 u108 108),Z3649,(R Z5645 u48 48)⟩,⟨(R u84 Z1228 84),(R u113 Z2550 113),(R Z4115 u12 12),(R (R Z6166 u7 7) u64 64)⟩,⟨(R u93 Z1486 93),Z2942,(R (R (R Z4916 u12 12) u14 14) u48 48),(R (R Z7150 u7 7) u40 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13619 ok13619)
