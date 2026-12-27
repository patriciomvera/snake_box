import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 8707691942095406694412) (lf 57349)) (node (lf 90068884478223274941366282) (lf 107214598504502) (lf 129756868477016) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 9371729710346070769708) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004680) (lf 1130485978969063432) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13490004101) (lf 3440987) (lf 8560117993903508357140) (lf 13490004101)) (node (lf 132504104607917) (lf 139648916504660) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947140) (lf 864786791604420654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192090799) (lf 1130537656955863062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704491029) (lf 105564055535632) (lf 6789149506826970382372) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 95665565057040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1144013269855010868) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440377431) (lf 13288824902) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 319523) (lf 918841537910636588) (lf 7969885253729721565240) (lf 319523)) (node (lf 12684992669) (lf 8855211860285916020764) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 9298122889031309770816) (lf 1925349) (lf 1925349)) (node (lf 140204511772862) (lf 7231952413996934955016) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8560262104693537964044) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1080969471201927232) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852101) (lf 7527136367765052981292) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 1130538755527983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 3342697) (lf 1062930883168305172) (lf 42333143965709)) (node (lf 1482805) (lf 131954482544752) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 9298077843139431333934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 1130534359494672422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 450583) (lf 131948912074768) (lf 1107982276497424422) (lf 450583)) (node (lf 8120705081) (lf 963870381587218448) (lf 8120705081) (lf 8120705081)) (node (lf 5973401673) (lf 864791192066850870) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 14496784472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148056197) (lf 819750800632234030) (lf 135252279214136) (lf 12148056197)) (node (lf 17114341567) (lf 7896017197248293535772) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1144024264971288648) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1098975075632054286) (lf 11074117765)) (node (lf 61026049777679) (lf 1080973874818842696) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 918828890037256236) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 85221681266702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828892453707908) (lf 3277175) (lf 882802294054748182) (lf 918828892453707908)) (node (lf 134702322458773) (lf 783712100156669968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513254010118275088) (lf 9372080992216517935150) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986896979) (lf 1441947) (lf 7986896979) (lf 7986896979))) (node (node (lf 5973155863) (lf 810737553593761820) (lf 12349472824) (lf 5973155863)) (node (lf 1548467) (lf 109959216431120) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1135007169977679926) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 16846340214) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875364007) (lf 1144009971319988270) (lf 9003056050843736145988) (lf 127005875364007)) (node (lf 12953526449) (lf 7896107269240841109532) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 9298122895628379537484) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 792711609138135052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 8559964871516177481748) (lf 9597689991)) (node (lf 131403384938639) (lf 1080976073842098252) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 7379508373079091216430) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368016167084) (lf 1130534358286712852) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023080250851340) (lf 3359103) (lf 107762206408726) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 900814488306286608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 9371810779537410097204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306044981) (lf 107762542051396) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1279072875734867988) (lf 89620667629596) (lf 1044953872617767000) (lf 1279072875734867988)) (node (lf 4362575917) (lf 1135024762163740688) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 900825486644019264) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050138345532) (lf 6789077433839769534472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637880997) (lf 1144013272338382900) (lf 134153707094086) (lf 15637880997)) (node (lf 97926681115941660810297348) (lf 8855401011470265925660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 139646433427540) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 7305586270103599759372) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 7969876222341210996748) (lf 1204357)) (node (lf 11745452171) (lf 900825489529700416) (lf 135255500439656) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7896017206044386557996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 882790748243132424) (lf 16175145191) (lf 16175145191))) (node (node (lf 9814001136676590682123) (lf 3318163) (lf 7305793440084505690132) (lf 9814001136676590682123)) (node (lf 3691421747) (lf 1080981571400237142) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 9298023799943902789678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 16845553686) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801187861) (lf 109964249595920) (lf 972874287541846052) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 900818886352863248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9371909858729212428340) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511223) (lf 138004279394384) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368227) (lf 963864884029186092) (lf 972878680488017976) (lf 1368227)) (node (lf 4362592311) (lf 7084333436405832597532) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 9372026958916594040896) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 8560117987306438590472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 127552744914956) (lf 4630585349)) (node (lf 103915728511117) (lf 1135012670153392192) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 9298023798844391161900) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478797) (lf 1130504670935449612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217805837) (lf 3285391) (lf 9002983966861419020308) (lf 42334217805837)) (node (lf 64325255864341) (lf 1144046257687216240) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 95665565368366) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792527921232) (lf 16845684774) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782145171) (lf 13087211536) (lf 101166210285606) (lf 118209782145171)) (node (lf 12953526453) (lf 1144014369366392848) (lf 12953526453) (lf 12953526453)) (node (lf 8120901717) (lf 7896107283534492270646) (lf 8120901717) (lf 8120901717)) (node (lf 1144050111280234678) (lf 15570526312) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368103) (lf 918829992434565166) (lf 9076689904751377694788) (lf 1368103)) (node (lf 1144019871287656622) (lf 7379517370382741323804) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693637) (lf 9298239987019668127816) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 1044909887320621064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 101164599672846) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 109964249989192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147913) (lf 1080958476085788716) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 698140415546802196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3154255887) (lf 3449251) (lf 1098975076168925206) (lf 3154255887)) (node (lf 9002839869819446395028) (lf 900805692213133328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 7896026217641687826484) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 101165472284728) (lf 16443662515) (lf 16443662515))) (node (node (lf 5973155849) (lf 900805692213190684) (lf 1071964475265761348) (lf 5973155849)) (node (lf 1564851) (lf 963882476215304208) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 9298122883533751631926) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 630578719991365640) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11208532105) (lf 900818886352986164) (lf 134153572876356) (lf 11208532105)) (node (lf 614467) (lf 9371846795140289593372) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9372026965513663807564) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 8781289767206029213708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 9002749779680795328532) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 1135019267223158860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 8855247898978539700270) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 16845537300) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3422740499) (lf 3473791) (lf 1098960780235767830) (lf 3422740499)) (node (lf 101717107957927) (lf 1080958476085461008) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 900818889574252596) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434528969722038816768052) (lf 1130533261996294212) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12684861589) (lf 1135014318951071772) (lf 15570698344) (lf 12684861589)) (node (lf 4094074909) (lf 1144046255204073488) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 7896125303430559924288) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 8707538817509052563464) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15637815433) (lf 900819985864613942) (lf 1098997064119550032) (lf 15637815433)) (node (lf 125907840311429) (lf 1080949680529866780) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 9372026971011221946454) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 9076473701182937939980) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 7969885229540465754124) (lf 1204359)) (node (lf 24741897609229) (lf 918839882200670272) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 7084369473998944649260) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 137997836746760) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 3228003) (lf 9002893894868871446548) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1135024762163740707) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871693) (lf 8855337970971087274030) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 16845668388) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771907383428) (lf 10939432976) (lf 107763145932836) (lf 85771907383428)) (node (lf 3825655861) (lf 1080962874132037648) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 1135006070466347060) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826975031351) (lf 1269840) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528894341157) (lf 94568939716652) (lf 1107986671322398776) (lf 55528894341157)) (node (lf 4228309039) (lf 7895990175650529263644) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 918844280784126024) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 882780299124572168) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 792714907807285262) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 1144019866924638272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 7896107278036934131756) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 85221547048972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 3457393) (lf 127553281785876) (lf 95118293049477)) (node (lf 101716973740197) (lf 138546787582019) (lf 101716973740197) (lf 101716973740197)) (node (lf 15973564558) (lf 963865985822670894) (lf 15973564558) (lf 15973564558)) (node (lf 132507057856689) (lf 11812429904) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117659959222418) (lf 139648916504592) (lf 118758396592166) (lf 117659959222418)) (node (lf 499755) (lf 963875879145439248) (lf 499755) (lf 499755)) (node (lf 778333) (lf 9371846809433940754486) (lf 778333) (lf 778333)) (node (lf 66528440393833) (lf 15838961772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144907794593103878) (lf 963865988708352046) (lf 1062957271447371844) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 819740902141902876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 9372081006510169096264) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 118756383326216) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 9530114062) (lf 2617319431)) (node (lf 105015240155303) (lf 1144024264971190339) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906121) (lf 9298122878036193493036) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091597) (lf 1130494775867523092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222795) (lf 3219847) (lf 828744800177422358) (lf 11745222795)) (node (lf 31339772796967) (lf 1080949679992307728) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 9371765743541136310324) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1130533261190987832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933637640) (lf 918820090991370268) (lf 1044943977013116998) (lf 1261056277933637640)) (node (lf 1466539) (lf 1144026463994478608) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 9372026953419035902006) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 5534689829625983565832) (lf 2072827) (lf 2072827))) (node (node (lf 15637815463) (lf 107214463991860) (lf 1062958370958999622) (lf 15637815463)) (node (lf 1663171) (lf 918820093944234012) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1080981565829988436) (lf 7986864231) (lf 7986864231)) (node (lf 3440927) (lf 7305577262904345001996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 891809493175287828) (lf 13355901063)) (node (lf 11879702701) (lf 1144026463994478659) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162635) (lf 7379517380278345973806) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574823) (lf 1130511268676403222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 85766403489808) (lf 118757322850326) (lf 14161191059)) (node (lf 101717107859607) (lf 810743593928343568) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 7896125296833490157620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138554908754148) (lf 16845930564) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6375530511) (lf 810742501865848876) (lf 16376004724) (lf 6375530511)) (node (lf 8389107741) (lf 6420241642551826022428) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 9371864829330008408128) (lf 778327) (lf 778327)) (node (lf 2089087) (lf 828759097586679816) (lf 2089087) (lf 2089087))) (node (node (lf 1044931881714614408) (lf 100061195821110) (lf 15570108496) (lf 1044931881714614408)) (node (lf 1026930679425286276) (lf 1144000075715772444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 1135039055815180400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 828759097855115276) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1044912086343876620) (lf 1335435)) (node (lf 11068532865973856059428) (lf 963875884313002048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 8855256905078282829868) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1130531058946473992) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740152582155) (lf 3178857) (lf 8560181044298291658772) (lf 24740152582155)) (node (lf 12282388627) (lf 1144031964036055126) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464516) (lf 918829987132964910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017710) (lf 1130512369261789222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966516703364) (lf 117658683621392) (lf 828759099599945766) (lf 98966516703364)) (node (lf 8120639543) (lf 864791188308672528) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 7527136373262611120182) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 1130533263338471512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773348927598900822020) (lf 1135014320024813612) (lf 127555697705016) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 9371729701549977747484) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 963880277192114248) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 9076680864566774104072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 792724803412082702) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 109964249694280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527523827993837576) (lf 9371846803936382615596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68726792233005) (lf 10403020812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907278172292) (lf 3277173) (lf 792724803948953622) (lf 774704907278172292)) (node (lf 103916265447589) (lf 1144052854756982908) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 9298239972726016966702) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507124990128) (lf 138004548419692) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825393685) (lf 774704902311346204) (lf 101166881570872) (lf 3825393685)) (node (lf 1007679) (lf 1144019866924613648) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 9371864823832450269238) (lf 778315) (lf 778315)) (node (lf 66528440295481) (lf 16846274670) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15503581351) (lf 95665565229102) (lf 8560262135479863541828) (lf 15503581351)) (node (lf 12953575609) (lf 7896071240443822080028) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1135019264605585484) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 134149546344456) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 134149948997646) (lf 4764852231)) (node (lf 131403519221903) (lf 112163272949836) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262138234951729288) (lf 9372026947921477763116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 1130511268542185492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 3441021) (lf 9076626829067826954262) (lf 44531361898509)) (node (lf 30239992635415) (lf 783720896249823248) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 7896071253637961613364) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 12349300792) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269899) (lf 107212853379100) (lf 129754184122448) (lf 1269899)) (node (lf 2056347) (lf 138546787287056) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 7527172407557188288576) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 8707529810309797806088) (lf 2072701) (lf 2072701))) (node (node (lf 12416589989) (lf 98966986227764) (lf 9002983994349209714758) (lf 12416589989)) (node (lf 55531042086981) (lf 1080949679992766492) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 131949449314388) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 9002677717688710758412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1140924421) (lf 3490135) (lf 1098975076034707476) (lf 1140924421)) (node (lf 16174686383) (lf 8053751875) (lf 16174686383) (lf 16174686383)) (node (lf 44535388872717) (lf 9297978763947629002798) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573222) (lf 1044920335768289302) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7748434236364146507923) (lf 107213926793232) (lf 130851950936086) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 918829986595848208) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 963869282075836468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 1130533262130511942) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 157236471513102) (lf 900814488306286627) (lf 8560172056890246201400) (lf 157236471513102)) (node (lf 16980123837) (lf 7379472334386467536924) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1135012667535818816) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 972874285662797832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400875) (lf 1080963977066709046) (lf 16509747280) (lf 1400875)) (node (lf 12027736542807803314182) (lf 7895990184446622285868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642313) (lf 85222084272148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 1098975075497836556) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 101164465455116) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1135007172595253302) (lf 134154915053656) (lf 11745468587)) (node (lf 13490512007) (lf 7084360466799689891884) (lf 13490512007) (lf 13490512007)) (node (lf 13282196226605860044872) (lf 1130494775062216712) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 109960357789828) (lf 3473755) (lf 8707691946493453205524) (lf 109960357789828)) (node (lf 16174817457) (lf 139646433132611) (lf 16174817457) (lf 16174817457)) (node (lf 100344237589254090412032012) (lf 7896071250339426730030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735783) (lf 1130538756467507222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704425477) (lf 105557613084688) (lf 828759099465728036) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 1135002771930857488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 8855401024664405458996) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440377399) (lf 16845946950) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 352291) (lf 94568939421740) (lf 8560181064089500958776) (lf 352291)) (node (lf 16980091053) (lf 774704905868115996) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 9371909865326282195008) (lf 1990885) (lf 1990885)) (node (lf 140204511707326) (lf 7305739390291907379208) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8707836057283482812428) (lf 872488965)) (node (lf 130303739125901) (lf 105561169854499) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 10402988040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 3359083) (lf 1098959680724140052) (lf 42334217707533)) (node (lf 31339638579237) (lf 1135039058432458864) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062970472097415308) (lf 9371864819434403758126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 1130537658029604902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 712727) (lf 131954482479120) (lf 11812519974) (lf 712727)) (node (lf 106115288719541) (lf 1080963973643681808) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901719) (lf 9371810780636921724982) (lf 8120901719) (lf 8120901719)) (node (lf 135805189939383) (lf 16846094424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369412773) (lf 864786796906020910) (lf 891820483728162884) (lf 15369412773)) (node (lf 12819292335) (lf 8855247889082935050268) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 9298122893429356281928) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 9076689871766028861448) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 1107982274886811662) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 109959216431139) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 110514274869385) (lf 9298077842039919706156) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 137998239399950) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 3375481) (lf 96767090229270) (lf 1171471)) (node (lf 6936804533563976614036) (lf 810733698323546128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226405969936) (lf 7084369478396991160372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986896947) (lf 2056368) (lf 7986896947) (lf 7986896947))) (node (node (lf 3825377289) (lf 819744752848519196) (lf 891820490170613828) (lf 3825377289)) (node (lf 1548459) (lf 1135017065582231568) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1144014369366638646) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 5460866824533992112136) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 127556503011396) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 8855337961075482624028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 9371909871923351961676) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 7231763265011608305676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3293521) (lf 8707538824106122330132) (lf 10134560903)) (node (lf 131404458745999) (lf 112161125761100) (lf 131404458745999) (lf 131404458745999)) (node (lf 12175328511995280900106) (lf 7527082325669036064814) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8855504637150434525356) (lf 1130537656821645332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023080250851336) (lf 3383707) (lf 108861718052886) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 918828887084204048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 7527172400960118521908) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528305913909) (lf 138001863278660) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072875734867980) (lf 85769960579100) (lf 1062968271127281752) (lf 1279072875734867980)) (node (lf 4362575901) (lf 1144031961552699408) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 9298059838636526469184) (lf 1810637) (lf 1810637)) (node (lf 114852565098911132447113276) (lf 7305586267904576503816) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637717129) (lf 864791194952532022) (lf 135253218738246) (lf 15637717129)) (node (lf 125907840344261) (lf 963856090218020892) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1144052852273938516) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 675616915288408076) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8560172032700990390284) (lf 1335429)) (node (lf 15772016811) (lf 900825483422752832) (lf 134156257230956) (lf 15772016811)) (node (lf 1646665) (lf 8855247897879028072492) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1130511267736879112) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3514795) (lf 882786896194338836) (lf 9597722763)) (node (lf 3557187603) (lf 117658683899990) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114897932) (lf 9371810776238875213870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735727) (lf 1130504672546062372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626131) (lf 112161125400592) (lf 1098975077108449316) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 918833285130780688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1080962874669400116) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440279095) (lf 138004547862608) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1400995) (lf 1080958479508570156) (lf 1044936275599687736) (lf 1400995)) (node (lf 4362592303) (lf 7379481341585722294300) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1135012667536113728) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 8707691939896383438856) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 129751768203276) (lf 1409392645)) (node (lf 130304007577741) (lf 1135012667535679552) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 9371810775139363586092) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 882790748511567884) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049483) (lf 3375473) (lf 118757188632596) (lf 95118293049483)) (node (lf 64324987297813) (lf 1144046255204073539) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040648847) (lf 1135002771931168814) (lf 16040648847) (lf 16040648847)) (node (lf 132507192107241) (lf 138001058758712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 138549404860432) (lf 107763280150566) (lf 118209782145159)) (node (lf 105565532897460) (lf 900825483422728208) (lf 105565532897460) (lf 105565532897460)) (node (lf 8120901705) (lf 8855337975369133785142) (lf 8120901705) (lf 8120901705)) (node (lf 1112522164304265398) (lf 16846225512) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 56628540203047) (lf 95668451049518) (lf 108864805060676) (lf 56628540203047)) (node (lf 1581121) (lf 819740899725983772) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9372026963314640552008) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 1107960283043332104) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3490121) (lf 882783597659455502) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1135017065582231619) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 94566053740588) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091621) (lf 1130485979774369812) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154239499) (lf 3473785) (lf 1107982275423682582) (lf 3154239499)) (node (lf 9002857884217955877012) (lf 918820090991050768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 8855256909476329340980) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 138001057972280) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683465875464) (lf 900805692213452828) (lf 13154779204) (lf 1261038683465875464)) (node (lf 1564843) (lf 1080976068271767568) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9371909859828724056118) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 76974940848136) (lf 1024123) (lf 1024123))) (node (node (lf 15637733541) (lf 918833290969448500) (lf 135253084520516) (lf 15637733541)) (node (lf 680003) (lf 918820091528314908) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1135019264605880396) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 78074720927756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 792724803814735892) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 1135019264605519939) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 810743598491795502) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 3506559) (lf 1107967979624726550) (lf 5570224147)) (node (lf 105015777091751) (lf 94566053412880) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9298059832039456702516) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676543674628493180980) (lf 1130537660042870852) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12684861581) (lf 1144000075715338268) (lf 15839133804) (lf 12684861581)) (node (lf 8389107765) (lf 138546787581968) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 8855355995265201438784) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 82472499068936) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637880969) (lf 900827140072210486) (lf 14496235600) (lf 15637880969)) (node (lf 1026932878649893058) (lf 9298239962830412316700) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 1135024762164019286) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 82472767504396) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 9076689873965052117004) (lf 1335431)) (node (lf 59926403964965) (lf 105564055699520) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 7379517379178834346028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 972862740790706184) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 3260771) (lf 107762072190996) (lf 13624500363)) (node (lf 12282405043) (lf 1135024764781297750) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 900815591039369262) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 138000521805862) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966516703378) (lf 5637693456) (lf 11006509092) (lf 98966516703378)) (node (lf 66524279136309) (lf 98964099989520) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068054) (lf 1144013269855305780) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113038991888536552793096246) (lf 2056272) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 55528357404677) (lf 94566053601324) (lf 12348686392) (lf 55528357404677)) (node (lf 516151) (lf 8855220867485170778140) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 918844283200045128) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 792716007318929422) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 918844280247222339) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 8855337969871575646252) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 137998105182220) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093893) (lf 3482023) (lf 134150351650836) (lf 112710479093893)) (node (lf 101716973740181) (lf 138551552344184) (lf 101716973740181) (lf 101716973740181)) (node (lf 15973531790) (lf 9298122879135705120814) (lf 15973531790) (lf 15973531790)) (node (lf 132507124990184) (lf 16845766736) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870385950048390) (lf 139646432993296) (lf 134151559610406) (lf 963870385950048390)) (node (lf 1007677) (lf 1080969471201902608) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 7896125297933001785398) (lf 761939) (lf 761939)) (node (lf 66528440393817) (lf 16846258284) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10847144912192639614982) (lf 963865983540813870) (lf 1098986069003206724) (lf 10847144912192639614982)) (node (lf 175926223028284) (lf 9371765730346996776988) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 963882476215369804) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 8707908112678497615880) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 118756785979406) (lf 4764803079)) (node (lf 131403519221927) (lf 1144024269602144328) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044953874296258756) (lf 9371909854331165917228) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091565) (lf 96767426330644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222791) (lf 3375485) (lf 7969822184643240591382) (lf 11745222791)) (node (lf 31339772698647) (lf 85769960259600) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 7379562419573154644020) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1130534360702631992) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933621256) (lf 918841536836894748) (lf 13288996934) (lf 1261056277933621256)) (node (lf 1466523) (lf 117653516222480) (lf 1466523) (lf 1466523)) (node (lf 1126020867216195738) (lf 1135007169977974838) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2089211) (lf 6789068426640514777096) (lf 2089211) (lf 2089211))) (node (node (lf 12416508041) (lf 963869287243235380) (lf 1107994367903793222) (lf 12416508041)) (node (lf 1728707) (lf 9298077833243826683932) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 117655797940308) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 666609716033650700) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 96766956011540) (lf 13356032135)) (node (lf 106114751783085) (lf 117653516222531) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551710789) (lf 7896026214343152943150) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856897071) (lf 1130512368188047382) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 107212852920336) (lf 8707908120375079010326) (lf 12013723795)) (node (lf 135802102669479) (lf 819750793317302288) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 8855355988668131672116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 138001997496390) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 157234323701774) (lf 819749701120606252) (lf 16510222454) (lf 157234323701774)) (node (lf 12953559221) (lf 6641602571436743295004) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 963875879145603136) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529086) (lf 882802293115224072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1044936279761125512) (lf 963870386754863158) (lf 1099008059235991632) (lf 1044936279761125512)) (node (lf 1026932878448541828) (lf 9372080982320913285148) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1144046255204139120) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 882802293383659532) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 1062926485121794060) (lf 1597579)) (node (lf 11068532857727317475340) (lf 963875879145463872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745223) (lf 819749698234925100) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 1130533257969762312) (lf 15906726091) (lf 15906726091))) (node (node (lf 42332338626571) (lf 3211625) (lf 108861583835156) (lf 42332338626571)) (node (lf 16308953267) (lf 1144031961552699459) (lf 16308953267) (lf 16308953267)) (node (lf 990904631520952460) (lf 7896125293534955274286) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 137999850012710) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 117653516083216) (lf 882802295128490022) (lf 1237015)) (node (lf 4362543157) (lf 900819985864507408) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 864791189650931766) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805995245751) (lf 1130534362850115672) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148121765) (lf 1144008874291871788) (lf 129754720993336) (lf 12148121765)) (node (lf 1040447) (lf 7379508363183486566428) (lf 1040447) (lf 1040447)) (node (lf 8929278100447367282850) (lf 1080973869248577608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 107761266884616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 828759097989333006) (lf 11074084997)) (node (lf 1433647) (lf 963880277192015939) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877768) (lf 918828887621337132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 110016824881924623630630988) (lf 16845471756) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095354028164) (lf 3309941) (lf 7305658333195195957270) (lf 918820095354028164)) (node (lf 103916265447573) (lf 1144052852273938499) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418129) (lf 9372026949020989390894) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124957360) (lf 138004682637422) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5972877333) (lf 878296495806578716) (lf 972878686393663544) (lf 5972877333)) (node (lf 417835) (lf 918844280247222288) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 963870381587464246) (lf 1007711) (lf 1007711)) (node (lf 66528306077785) (lf 1130538762775740532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282290311) (lf 1135002774548742190) (lf 8707836088069808390212) (lf 12282290311)) (node (lf 12953575601) (lf 9371810766343270563868) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1144026463994544204) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 135249057988616) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3539277) (lf 6789077440436839301140) (lf 2617434119)) (node (lf 131403384971407) (lf 963882476215304259) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044953874296258696) (lf 1135001672419835948) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307497500845) (lf 1130512368053829652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 3473789) (lf 101165136543766) (lf 44531361898505)) (node (lf 65424633258007) (lf 810742494416699408) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 8855301945472603127860) (lf 64327135043605) (lf 64327135043605)) (node (lf 64329148440629) (lf 12349038648) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1286173) (lf 963856087935901724) (lf 130853695766608) (lf 1286173)) (node (lf 9224227824150015983770) (lf 139646433132560) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 900825484228100160) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347548) (lf 81372987424776) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11879620745) (lf 98964100112436) (lf 118760544075846) (lf 11879620745)) (node (lf 46734412128261) (lf 85769960718364) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1135039055815114836) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 81373255860236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899086345) (lf 3539287) (lf 11812372500) (lf 4899086345)) (node (lf 132504104607919) (lf 138549404860500) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928820162573) (lf 9371765740242601426990) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503521126143666995246) (lf 1130531059885998102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 95668450738192) (lf 134150485868566) (lf 1220629)) (node (lf 135801968418967) (lf 95663149137936) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 1080962874132299828) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908639412) (lf 1130534361642156102) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1581213) (lf 900814488306475052) (lf 8707746009480191049784) (lf 1581213)) (node (lf 12685058221) (lf 7527046286976412385308) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 1144019866924777536) (lf 876647) (lf 876647)) (node (lf 140204310388927) (lf 1044931879700856840) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3154485291) (lf 1080963973643788342) (lf 8707908156658962727000) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 8855220876281263800364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 698134917183275016) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 11812306956) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1106053) (lf 3326259) (lf 7305793435686459179020) (lf 1106053)) (node (lf 11611234443) (lf 1144014371850010678) (lf 135254426697816) (lf 11611234443)) (node (lf 15503909063) (lf 7379508371979579588652) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860028488) (lf 138000521560072) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1006739467) (lf 3490139) (lf 9002839851673342902292) (lf 1006739467)) (node (lf 1080969475564880044) (lf 1080981565829988387) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827885064449117683724) (lf 8855301942174068244526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194343) (lf 10403102742) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704687637) (lf 109955994902544) (lf 882802294994272292) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 1144009971319816208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 963869284357554228) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511271) (lf 118757658394704) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 417827) (lf 94563637682220) (lf 9076689898154307928120) (lf 417827)) (node (lf 16980091037) (lf 9297933718055750565916) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 1080969471739166784) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 828737103596027912) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 9076770938758344933388) (lf 1409359877)) (node (lf 97318390243469) (lf 105564055994432) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 8855301941074556616748) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 16845438984) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 3244397) (lf 9932767252) (lf 42333143932933)) (node (lf 31339638464533) (lf 1135039055815114819) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 963865983540953134) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792662171728) (lf 1130538757541249062) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5838921751) (lf 10939727888) (lf 828753596270444582) (lf 5838921751)) (node (lf 12416639157) (lf 100063611633680) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865737) (lf 7527172402059630149686) (lf 66526426865737) (lf 66526426865737)) (node (lf 1144050111280365782) (lf 1130533264412213352) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15369281669) (lf 864786790463569966) (lf 7969885260326791331908) (lf 15369281669)) (node (lf 17114325175) (lf 810733702887145500) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 9371909869724328706120) (lf 7047258149) (lf 7047258149)) (node (lf 3457291) (lf 108860778528776) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11812323342) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 109962102505544) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906183) (lf 9371864818334892130348) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639757) (lf 10403037198) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973579) (lf 3408249) (lf 972874286602321942) (lf 1140973579)) (node (lf 9002857885867424759972) (lf 819740897712504848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513271052884049936) (lf 7379517383576880857140) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577896691) (lf 1130511270958104632) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972860937) (lf 864780749122306076) (lf 107763951337540) (lf 5972860937)) (node (lf 1548443) (lf 1144024264971190288) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 8855401025763917086774) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 6124949611188743929864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11879637157) (lf 864790095440904244) (lf 129755526299716) (lf 11879637157)) (node (lf 565315) (lf 900805695434719260) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1080976068808933452) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 639588118269378572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 82473304375316) (lf 11208302727)) (node (lf 7010555477762724118670) (lf 112158239719491) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679563) (lf 810743596075876398) (lf 1679563) (lf 1679563)) (node (lf 9298240007368015970476) (lf 1130538756333289492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023080250834952) (lf 3408255) (lf 972859988790345750) (lf 1225023080250834952)) (node (lf 93696104703966975552176150) (lf 94563637493776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400518164) (lf 900818887158333492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329300533) (lf 1130522266879852612) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038557708) (lf 1134996726765027356) (lf 1071975470382039128) (lf 10478164998020038557708)) (node (lf 8389140541) (lf 131949449314320) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 9371846814931498893376) (lf 2072797) (lf 2072797)) (node (lf 139104664527037) (lf 675614716265152520) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416589961) (lf 900819985864507427) (lf 1044953867785797712) (lf 12416589961)) (node (lf 112713432342661) (lf 9298122869240100470812) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 1080981566367072342) (lf 16577847527) (lf 16577847527)) (node (lf 3211559) (lf 7969669056758351577100) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 107761535320076) (lf 1597573)) (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 135255768875116) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 810742498980167724) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145189) (lf 1130512367248523272) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476770955) (lf 3162467) (lf 7969876226739257507860) (lf 11476770955)) (node (lf 7717953587) (lf 117655797940291) (lf 7717953587) (lf 7717953587)) (node (lf 130305886871749) (lf 7527172397661583638574) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 1130537657895387172) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626117) (lf 112155286855696) (lf 11812503588) (lf 99516339626117)) (node (lf 1515577) (lf 98961684070416) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9298239976024551850036) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440148023) (lf 138004682096720) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1466531) (lf 1080958476085649452) (lf 1062950674377605176) (lf 1466531)) (node (lf 532543) (lf 7527055294175667142684) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1144019866925072448) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 101164197019656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 134149814779916) (lf 2483134469)) (node (lf 130303739076749) (lf 1135014321366990912) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 7527172396562072010796) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722662989) (lf 1130511268005314572) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112710479093899) (lf 3408241) (lf 8707908119275567382548) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 1144046259834699888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15973564614) (lf 1144009971320127534) (lf 15973564614) (lf 15973564614)) (node (lf 132507192107185) (lf 138001864065092) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100065692762246) (lf 138546787147792) (lf 108862791794726) (lf 100065692762246)) (node (lf 516157) (lf 918839882200645648) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 900819989085880374) (lf 14564384969) (lf 14564384969)) (node (lf 1144050110474928310) (lf 1130534364192292972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10846928735012479320070) (lf 95663149309998) (lf 972885277557784644) (lf 10846928735012479320070)) (node (lf 1441187619047702584) (lf 7896026204447548293148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1135017065582624840) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 9127460872) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3539273) (lf 891790796914212878) (lf 1006706695)) (node (lf 97318524510375) (lf 1135017070347386952) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 8855401020266358947884) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823949) (lf 738675560972320788) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154239495) (lf 3539321) (lf 11812388886) (lf 3154239495)) (node (lf 9002857885867424645268) (lf 85767544340496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 819754096281436212) (lf 5704933395) (lf 5704933395)) (node (lf 16577880243) (lf 1130522266074546232) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056275651919880) (lf 900827138327379996) (lf 108863462965318) (lf 1261056275651919880)) (node (lf 1564827) (lf 112158239719440) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1080963974181027894) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 792711608869699592) (lf 1040507) (lf 1040507))) (node (node (lf 12416589991) (lf 98966985932852) (lf 972886377069412422) (lf 12416589991)) (node (lf 1614019) (lf 7896125283639350624284) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1144026463994839116) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 792714907673067532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 8560036929110215540756) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 1135019269370642508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 9297969756748374245422) (lf 1663115) (lf 1663115)) (node (lf 69826572574827) (lf 138000521674774) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 3539327) (lf 10066984982) (lf 10134659219)) (node (lf 105015777091735) (lf 1135001672419213328) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 9371846808334429126708) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 1130538759554515012) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 1144021518205829148) (lf 15973351534) (lf 14832345229)) (node (lf 4094009373) (lf 139646433427472) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 918839885153534016) (lf 16980353181) (lf 16980353181)) (node (lf 1139548160517701820) (lf 7305658325498614562824) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 828759099600830600) (lf 918834390481076278) (lf 1062977062656868432) (lf 828759099600830600)) (node (lf 918844288368394372) (lf 9372026939125384740892) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 1144031961552978006) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 90169349013516) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 108861046964236) (lf 1597575)) (node (lf 59926403915789) (lf 105558753960000) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 7527091331768779194412) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 1130522262853320712) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 891794095449096212) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1135024762163740739) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 9298059828740921819182) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 1130504672680280102) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966046916740) (lf 13086916624) (lf 129753378816036) (lf 98966046916740)) (node (lf 4362543159) (lf 1135006070465789968) (lf 4362543159) (lf 4362543159)) (node (lf 1108004270018969750) (lf 9372080995515052818484) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113039213249465437307715638) (lf 1044953871208480856) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10773348927599370608674) (lf 1135001675037114412) (lf 9076770962947600744504) (lf 10773348927599370608674)) (node (lf 8523341879) (lf 783712105122873372) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 9298077857433082495048) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 6789077437138304417806) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485877828) (lf 900814491527741484) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429645) (lf 1130533258238197772) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552835717) (lf 3539313) (lf 135249863294996) (lf 112711552835717)) (node (lf 134702591025331) (lf 139648916504696) (lf 134702591025331) (lf 134702591025331)) (node (lf 130855441318030) (lf 9371909855430677545006) (lf 130855441318030) (lf 130855441318030)) (node (lf 1085498367919587504) (lf 138003206242392) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117659959222406) (lf 139651063988240) (lf 882806693846089784) (lf 117659959222406)) (node (lf 516147) (lf 105561169854480) (lf 516147) (lf 516147)) (node (lf 761931) (lf 8855355989767643299894) (lf 761931) (lf 761931)) (node (lf 66528440393785) (lf 1130537662861443182) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282355879) (lf 1080959579020197934) (lf 1107993268392165444) (lf 12282355879)) (node (lf 175926223028280) (lf 7379562406379015110684) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 1080976068271833164) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 127552476479496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3440973) (lf 127552879132686) (lf 1543626759)) (node (lf 105015240155279) (lf 112161125466188) (lf 105015240155279) (lf 105015240155279)) (node (lf 972888033719779464) (lf 1080958476622889004) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057627309) (lf 138000521658388) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95667109314694) (lf 3391869) (lf 8707691947592964833302) (lf 95667109314694)) (node (lf 65424767508519) (lf 1134992876326060048) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771729391762) (lf 7527136372163099492404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 1130537659237564472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1286299) (lf 89620667334684) (lf 118759067680848) (lf 1286299)) (node (lf 2056371) (lf 131948912214032) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1144014369366933558) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 666607517010395144) (lf 2056435) (lf 2056435))) (node (node (lf 15637880999) (lf 1080962874132037667) (lf 13288210502) (lf 15637880999)) (node (lf 1613893) (lf 9371864809538799108124) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1135024762163740756) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 7969660049559096819724) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3424599) (lf 972874286468104212) (lf 1122313)) (node (lf 132503030849709) (lf 131948912214083) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336231399437) (lf 8855256906177794457646) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 82471627128854) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 94568939094032) (lf 127553416003606) (lf 14161207443)) (node (lf 135802102669463) (lf 864786790262095888) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 918833288083767348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 138554908754100) (lf 1130522267014070342) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 157236471185422) (lf 864785697394393132) (lf 7305793459875714990136) (lf 157236471185422)) (node (lf 12953559213) (lf 6715389547731715719196) (lf 12953559213) (lf 12953559213)) (node (lf 1810649) (lf 1080969471202066496) (lf 1810649) (lf 1810649)) (node (lf 14093884496544902398014) (lf 891809492369981448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1044936280432230536) (lf 963870381587324982) (lf 15838576720) (lf 1044936280432230536)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 9372081028500401651824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 96766419140620) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1098955282677628940) (lf 1335443)) (node (lf 11068532865973856059404) (lf 1080969471201902627) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 9371765739143089799212) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 1130534357481406472) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626565) (lf 3228009) (lf 972858889278717972) (lf 42332338626565)) (node (lf 16308920467) (lf 131952335061104) (lf 16308920467) (lf 16308920467)) (node (lf 1062962225558880396) (lf 8855355985369596788782) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 1130522264866586662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 188435) (lf 117660831105040) (lf 96768163971110) (lf 188435)) (node (lf 66524816023605) (lf 918834384642424848) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 7896071254737473241142) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310323415) (lf 1130537661385048152) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11611185285) (lf 810743593928343587) (lf 130854232637496) (lf 11611185285)) (node (lf 12953575607) (lf 7527082315773431414812) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 109959216529480) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 891787498379329544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 882802293517877262) (lf 13221568645)) (node (lf 25841409253391) (lf 963880284506996808) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 7896125292435443646508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016382146554406048989228) (lf 96766553710606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 3211639) (lf 91269531746326) (lf 918828891447050372)) (node (lf 134702859493557) (lf 1144052856904466556) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843385361) (lf 1135002771931463726) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506990739632) (lf 138005085290612) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3825393673) (lf 783715955829489692) (lf 1098979475960266808) (lf 3825393673)) (node (lf 11585104751533025017898) (lf 109956800512016) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 1080963973643927606) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 16375832692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15503646887) (lf 1135002771931029550) (lf 9002983993249698086980) (lf 15503646887)) (node (lf 12953559225) (lf 7527172387765978988572) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 8855401037858544992332) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 6051171644292049518604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 675621313334919188) (lf 4764917767)) (node (lf 105015105872015) (lf 1080976071694614604) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296242312) (lf 1144008871808794668) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127393965) (lf 1130522263658627092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 3506557) (lf 7305793441184017317910) (lf 44531361882121)) (node (lf 65424633159703) (lf 819749693805658128) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 864790092555223092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 16845832248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279055281468375052) (lf 963856087936163868) (lf 134152230699088) (lf 1279055281468375052)) (node (lf 1548349) (lf 1080981565829988368) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 7896107289032050409536) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347516) (lf 6124994647185017716744) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15637815461) (lf 1135006073083625524) (lf 127556637229126) (lf 15637815461)) (node (lf 97926681115943860034904130) (lf 1134992876326518812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 1144046255204073556) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 792716007184711692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 828743700665794580) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 138546787287107) (lf 12953460909) (lf 12953460909)) (node (lf 51132458639373) (lf 7379562416274619760686) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203907735787) (lf 1130533258909286422) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465171) (lf 98966985670672) (lf 135249997512726) (lf 29139004465171)) (node (lf 135802505322663) (lf 963865983540641808) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 98964100251700) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1130537660177088582) (lf 2023543) (lf 2023543))) (node (node (lf 1573020) (lf 918828892922937388) (lf 107764488110136) (lf 1573020)) (node (lf 12685058205) (lf 774704903452196892) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 8855401031261475225664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204511772910) (lf 1098975075229401096) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 7181017131) (lf 100066497855542) (lf 9003056061838852423768) (lf 7181017131)) (node (lf 12027736550504384708614) (lf 783720901215895596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 698136016694919176) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 7231952416195958210572) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1138821) (lf 3375413) (lf 882782498147827724) (lf 1138821)) (node (lf 15772000427) (lf 1144021519950659638) (lf 134155988795496) (lf 15772000427)) (node (lf 14430036103) (lf 7527082324569524437036) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 1130504670667014152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3539291) (lf 101165002326036) (lf 2885804043)) (node (lf 1466419) (lf 1080981565829988419) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 864786794020339758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 10067337238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004465157) (lf 109955995164688) (lf 891809494249029668) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 864790088797028368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 9298122882434240004148) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 127553751547984) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351843) (lf 963864889196724268) (lf 108863999754296) (lf 1351843)) (node (lf 1564735) (lf 9371720694350722990108) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9298239982621621616704) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 7969822176946659196936) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 118756651761676) (lf 2483101701)) (node (lf 130304007577765) (lf 105561169879104) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 864785694508711980) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 698136016963354636) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217674757) (lf 3244399) (lf 8560262109091584475156) (lf 42334217674757)) (node (lf 64325255864357) (lf 1135039060579942512) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 1080959575597416494) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662138960) (lf 11141341222) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5838921751) (lf 8053612560) (lf 8707691956389057855526) (lf 5838921751)) (node (lf 12953526455) (lf 1135007169977434128) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 900819986669961270) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 1130538761970434152) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 8560181070686570725444) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 9297969746852769595420) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1080973869785677896) (lf 7852630117) (lf 7852630117)) (node (lf 3211535) (lf 972852292208951304) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 828740402130911246) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 109959216431171) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125705) (lf 963864884029325356) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639725) (lf 16845488142) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973575) (lf 3424633) (lf 1044931880640380950) (lf 1140973575)) (node (lf 9002857885867424759956) (lf 864776894657298448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716465226405969936) (lf 7527091336166825705524) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443662547) (lf 1130512370469748792) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155861) (lf 864776894858919964) (lf 1044942877501489220) (lf 5973155861)) (node (lf 2056381) (lf 112155823800336) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 963870383869182006) (lf 1810587) (lf 1810587)) (node (lf 13872496543862660726840) (lf 792710509358055432) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416508069) (lf 900818886352863267) (lf 130855037943876) (lf 12416508069)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 9298239989218691383372) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8559928838321111941132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 8560027921910960783380) (lf 13355786375)) (node (lf 8781505959783715651750) (lf 112163273244748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 7896017207143898185774) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 10403086356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 3441023) (lf 1062931982679932950) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 963864884028997648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 8855337974269622157364) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1130531062973005892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537312397) (lf 1134992876326379548) (lf 14496956504) (lf 10537312397)) (node (lf 4094074925) (lf 1135039055815114768) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 918839882737614912) (lf 1810589) (lf 1810589)) (node (lf 1139548161054703836) (lf 7969669054559328321544) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637881009) (lf 900819991971561526) (lf 1062968266563715152) (lf 15637881009)) (node (lf 125907571875973) (lf 9371909845535072895004) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 9298239994716249522262) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 9002686724887965515788) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 891789697402585100) (lf 1138823)) (node (lf 1417261) (lf 918839888039215168) (lf 135256305746036) (lf 1417261)) (node (lf 48933166964805) (lf 9297969755648862617644) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 85221278613512) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 3195235) (lf 8560172037099036901396) (lf 11476787339)) (node (lf 7717969971) (lf 117660831383638) (lf 7717969971) (lf 7717969971)) (node (lf 112713566560397) (lf 900815588623450158) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 11007123492) (lf 17114718443) (lf 17114718443))) (node (node (lf 810733704834072708) (lf 112163272884240) (lf 101166076067876) (lf 810733704834072708)) (node (lf 35737953558581) (lf 963869282075574288) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068102) (lf 9372026952319524274228) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69826975260759) (lf 138005084799056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 1080971124496269356) (lf 1098979471933440056) (lf 1351717)) (node (lf 8523358271) (lf 783712102706954268) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 9372081002112122585152) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 7305793433487435923464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 135249326424076) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 1144019869408149568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 900814489111822380) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 1130512367516958732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 3441009) (lf 9003056024455457079316) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 138549404860536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13557612686) (lf 8855401021365870575662) (lf 13557612686) (lf 13557612686)) (node (lf 132507192074417) (lf 138001998282822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117657878806662) (lf 138551552344080) (lf 11140726822) (lf 117657878806662)) (node (lf 499763) (lf 105558753935376) (lf 499763) (lf 499763)) (node (lf 14564376776) (lf 9298059833138968330294) (lf 14564376776) (lf 14564376776)) (node (lf 9372058511608756486326) (lf 1130537662727225452) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10847144912193109418018) (lf 963865983540641827) (lf 1044942872669454404) (lf 10847144912193109418018)) (node (lf 1441187619047702584) (lf 8855256896282189807644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1144024264971583560) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 8560262102494514708488) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1107963581578215438) (lf 1543577607)) (node (lf 131403519221931) (lf 1144024267454660680) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595131529) (lf 963864886311043116) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 1130493676355878932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 7305739397988488773654) (lf 9961448974183116652550)) (node (lf 1499191) (lf 963856087935844368) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9297978767246163886132) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 1130531062167699512) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933637652) (lf 918823944650850332) (lf 972886382975057990) (lf 1261056277933637652)) (node (lf 2056383) (lf 1135019264605519888) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 9298239977124063477814) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 78074452492296) (lf 1007723) (lf 1007723))) (node (node (lf 11879637129) (lf 98961684193332) (lf 1044943972181082182) (lf 11879637129)) (node (lf 1630403) (lf 8855355975473992138780) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 9372081008709192351820) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 7231790286609372577804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 882802293920530452) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1144026466477916236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 9371756733043346669614) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 1130504671606538262) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 89620666875920) (lf 9002983967960930648086) (lf 12013707411)) (node (lf 135802505339063) (lf 1144008871808172048) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 918833285667848244) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 13154607172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 783720904101576748) (lf 1108019660563857524) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 1144052852273938448) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9298077853035035983936) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 91268592222216) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1044936280432230564) (lf 100066497560630) (lf 1099005860212703312) (lf 1044936280432230564)) (node (lf 8412634141899923931268) (lf 1134992876326813724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 9372081014206750490710) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 91268860657676) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 972854491232206860) (lf 1204363)) (node (lf 11068316684945203691532) (lf 963875879145439267) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 7896026213243641315372) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 1044920334828765192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155085) (lf 3342691) (lf 7969885233938512265236) (lf 1155085)) (node (lf 16308936883) (lf 1135024766928781398) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 9371846805035894243374) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 1130511269750145062) (lf 17114718383) (lf 17114718383))) (node (node (lf 810733704834072708) (lf 117653515821072) (lf 134151425392676) (lf 810733704834072708)) (node (lf 66524816023607) (lf 1144013269854748688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108003719927611542) (lf 7379562420672666271798) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421719) (lf 1130531064315183192) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10773348923200854310916) (lf 1135001672419401772) (lf 118759604551736) (lf 10773348923200854310916)) (node (lf 516143) (lf 9297942725255005323292) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 9371864833728054919240) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 8707745983091911983112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 82472901722126) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 109956800512067) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 9298059827641410191404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 59930162339885) (lf 1130537656284774412) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112711552966797) (lf 3178869) (lf 90170020102166) (lf 112711552966797)) (node (lf 134702322573477) (lf 139646433427523) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 1080959576134516782) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587504) (lf 138004279984232) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1543675913) (lf 774708756574732316) (lf 891813893100847160) (lf 1543675913)) (node (lf 516139) (lf 1135012667535654928) (lf 516139) (lf 516139)) (node (lf 778323) (lf 918834387595395126) (lf 778323) (lf 778323)) (node (lf 66528440295513) (lf 1130538762373087342) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11745419399) (lf 95668451344430) (lf 13153992772) (lf 11745419399)) (node (lf 175926223011896) (lf 7527136358968959959068) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241477) (lf 112158239785036) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 129751499767816) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 129751902421006) (lf 2617368583)) (node (lf 131404458762415) (lf 112155823800387) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044945627757707400) (lf 9298239971626505338924) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590605) (lf 1130504671472320532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9346855575561) (lf 3416479) (lf 9002839852772854530070) (lf 9346855575561)) (node (lf 65424767508503) (lf 1144000075715018768) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 864790090139303988) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159669) (lf 1130538758749208632) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1269907) (lf 85767544659996) (lf 127555160834128) (lf 1269907)) (node (lf 2056363) (lf 8053751824) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9372080996614564446262) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 7969660047360073564168) (lf 2056427) (lf 2056427))) (node (node (lf 15637733513) (lf 1080962877555081268) (lf 8560262136579375169606) (lf 15637733513)) (node (lf 46734412161093) (lf 963856087936303132) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1144031961552699476) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 8559955859918876213260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1140924423) (lf 3473751) (lf 1044931880506163220) (lf 1140924423)) (node (lf 12953460911) (lf 10939727956) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162629) (lf 819750797746552878) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 137998776270870) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161436819) (lf 94562496643088) (lf 129752439291926) (lf 14161436819)) (node (lf 100617327796375) (lf 900815587817930768) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 9298077846437966217268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706416615604) (lf 1130531063107223622) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 157236471513110) (lf 864785690951942188) (lf 882806687403638840) (lf 157236471513110)) (node (lf 12953559197) (lf 7084324429206577840156) (lf 12953559197) (lf 12953559197)) (node (lf 1802456) (lf 105561170018368) (lf 1802456) (lf 1802456)) (node (lf 14093884496544365527102) (lf 96766150705160) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1044936280432214152) (lf 963877534855512118) (lf 16375513168) (lf 1044936280432214152)) (node (lf 12027736550504451858498) (lf 7527055302971760164908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66528037642341) (lf 1144052852273938552) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506477) (lf 972874285931233292) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 9395896332) (lf 1597587)) (node (lf 11068532865973856010252) (lf 1080969474624847936) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1130537656016338952) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3309929) (lf 1044916484390387732) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 131949449314371) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464460) (lf 918829989548884014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 1130533259983028262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 188423) (lf 131952334995472) (lf 972874287676063782) (lf 188423)) (node (lf 8120639541) (lf 100061195714576) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 8855301946572114755638) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 1130538760896692312) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369347237) (lf 810743601377476654) (lf 134152767569976) (lf 15369347237)) (node (lf 12953575599) (lf 810733700471226396) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1135017065582329928) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 7969885227341442498568) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 96766553358350) (lf 10000375941)) (node (lf 61026049810447) (lf 1080973869248479299) (lf 61026049810447) (lf 61026049810447)) (node (lf 119310502125765) (lf 8855355984270085161004) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091627) (lf 138000521609230) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828892453707914) (lf 3252619) (lf 828759098526203926) (lf 918828892453707914)) (node (lf 134702591025301) (lf 774704900767711248) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513271052884082760) (lf 1144009971320422446) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7986913395) (lf 138005219508342) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877321) (lf 783712101566103580) (lf 1107986675215024184) (lf 5972877321)) (node (lf 1564861) (lf 1080973869248479248) (lf 1564861) (lf 1564861)) (node (lf 12765696389844770111562) (lf 100063611879478) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66527500640313) (lf 16846323828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 100617059360903) (lf 1144009973803499566) (lf 118760409858116) (lf 100617059360903)) (node (lf 12953559217) (lf 900805693018800156) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 963882478497087564) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 6124958620587021942796) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 7969669061156398088212) (lf 4765048839)) (node (lf 131404458746023) (lf 1080976068271767619) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 9372080991117006307372) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 1130533258775068692) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 882787995705966614) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 864785690750451728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 9298023803242437673012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867061) (lf 1130512371275055172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279072873654419468) (lf 1080949679992627228) (lf 1441872) (lf 1279072873654419468)) (node (lf 4362575925) (lf 117655797940240) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 8855337980866691924032) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675216444) (lf 792716006916276232) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416491657) (lf 1135006070465912884) (lf 129755660517446) (lf 12416491657)) (node (lf 97926681079912863791333380) (lf 1144000075715477532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 138546787582036) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 7231799293808627335180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490004103) (lf 3391835) (lf 7969822183543728963604) (lf 13490004103)) (node (lf 16174686381) (lf 138551552344148) (lf 16174686381) (lf 16174686381)) (node (lf 59928551661581) (lf 7527136368864564609070) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 1130534358420930582) (lf 16175194347) (lf 16175194347))) (node (node (lf 3557007381) (lf 100066497314832) (lf 792724804888477732) (lf 3557007381)) (node (lf 135801968320663) (lf 1080959575597105168) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1135006070466052148) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511283) (lf 1130538759688732742) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 303139) (lf 918828887084392492) (lf 891813886658396216) (lf 303139)) (node (lf 16980091061) (lf 7895981168451274506268) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 963875881427320896) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678910) (lf 11812274184) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7181033515) (lf 100063611740214) (lf 127557845188696) (lf 7181033515)) (node (lf 14430052551) (lf 9297942734051098345516) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960349040712) (lf 1130484879457419272) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 828739302619283468) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p37331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc08a5393800a00449c1539191121fa29c7c5910d314e362cf8600a71713fc2a953898c024e1e1fc9385a5f222629c1c16702214e062c886f0a6ff0f142d684d707c14c261e7844326114df636285c10b354dee26c83e0a6f317049855377879a48da9bac03f02ce4ca29b9c2dd05994dc62eb84ef07f50c262f5806708110c1e183834906114dbe01b9334a5df05fc977536d8de20a5c33442cd83020b329b5c1330012020a9b4c18105aa06cc98a86028f5322fc3d453678a0610229b2c009000a04b29b1c005025d0b362e7805b03650b26166834105914d869108176a6bf0ffc287529f8d121df2607c3a7253d04d61b2835f06c2303a098c135002204c29aec465095d1bee076810e8deb1b9c36f8bda8cd31bec2c186f48ccb19a42c08664a6b71d2c2ae80a30eda18e410e935991b61fd645987f49af31b7c3718d78a6af12cc256809101a91fe641687f8a6ab1734300535383f609229a8c5c5034d4d3e17f82f503dd4d3630c8698a697022c05c53498d8a1bca9a3c5c10de54d161d18300a6871664010534181da04ba99fc57f0b021a62917c2490e9a48ba450c81f11414cf62de927e832f05fc0168215032d4cee0768114a673186433353378116035299ac08b01791cb636286f68e531ca42c5872c838717b40e1448b873e122a999c3cd0ac60fca998c8ed103b0cf4416881c902b232440a532f879a160c1f9532d8ea64992995c3cd0b8a0fca994c08b017508160c5820500411e7e029879ea64f0b540d953258026166a991c5db07f30f1c1fc5321878e017c1fd48b9915222e298fc29306b54c760238110a63706242f4859aa63303d427f84d4a62f4c5c58a86dd16194c5e36f86e316b11f6e03e87db0f4323443d05315a4662262431c88910c5233e97c885c8f3f0f1c1fc807d1076233c3cf48e191c2238c43253139daa0a94731531189ba4c3e46c8869919221a2986c69701aa12ba985c3cd089a4c2601e83f0a60f166c3aa86cb0aa54c162258612a6070c641908d16a6030cf441088e3102d4bfe1c583ae918f23643a187958f2a231a97ec3650eb90f7e1e283de87ef0f1c1fb52fb8fb24be6467883aa5ef05fc0cb475d8e961d7297ac06301051d6e3a5875aa5e31d5497852f3878a168c21183dea5e31b1c2a952ef854a16940188198a5db168c2138600a5d7080c04780d4818303b408840bf817e001c06052e98ea61c843c052e7872604840bb52e587164b223b6c36f0c721d8229ac75307421e042f283790aca1db430c81188917080c139826a890b121429a848a915b157431788aca5c71d4c1d08782a5c315c4091817525bf13cc96ec8750fa14b6e2b4876c82331d443b5876d0d8a16ec2cd41138226002408c4789808e0fb23c3c0030f121e1a3ddc8c90f754b661d3877ea5af16dc1f552d58b4a065a969c3a50efd4b462808408a59f159c0be52cd85360d6a965c29306054b1696280d4a5930d941d952c7808e0452962c017025d4b0e1bf8383034d4b064678898a51f055494752bf876e2f440518b82a57b03b409948bb8b7a124c1f9478f8f1e22ea95dc5090aa54ae62e2804907dd4ade4448836a56b04b400b80d4a56723443ed52b18d8a1caa077c0ef06b51f860768793808a0b0408a42518f261f8204ac15901290936128824d06b54a3e2a9834702dd1f3694787cca55f179c2f78266a55b158c955c46509354aa60ce8020a54f19ac13552a58312070a079c0f302594a8e076812ca5431644379529f8ea61a5c3c1529d831217bc0e1529b8ac6126a94cc3750785229645f88a4a52f15942b38bd2901f1b14378479b8f36203a94ac56506fe4a4e3a8876ca5232344418487191c621c23f8c8d70fe14a3e47188d290f3222c43c48758f2a21d2946c27707854a2e41b88890fbd4a261ba9262a50f202c46487c48eff1d4c3bf52859062234444d5283871e0e6463e52818dbe0dac3af527f8c321982936d26d0d4949f640588c911b149ee1018266a4f3177c30952778406196c0cf8230a4eb15fc39352738f922372938c0970c4a498a937c5e50e4d49b647088e3115522c635287978f2e22c2926c36d249949ae90f88d2a4bf0da492f5269865e0b8a933c30b06a209ba932c18b031a0d6a931c203046949862348552a4731d2c91c479d8f3a2044171525f8e96158436f875ea4770e2491d525d8f2e1ec4070525b90461f0e46b87c28f67490c1d747998f321eca92cc19b06f608ba92bc36506c230da92ac2ad1046202646b8808a4a70f441e98552a4a3132c279524f8c620872926c5610c621d82924c2932491492e1b28363178d235646a88d70f714926101837b06b5491e2b08160a48b1d2c18e86df075e1d74921d22b104549063ce887109e548fe1c5838918e148f6124833b05c548ee14482e2a47315843af52378b820fc291ac7d92467233c3f15231a4360ed2446c8ed075e20ae3cd882a8f0b1e14446857ca45f1ddc47487fd91661ff2916c24911561fee47187fa915b1a943b088ad2457235c46a5229871a0ecc913c179244b2084911c8e30f99488647587d591161f5290fc8e311c148761bd8230a43723844718820a4330d8c1d9809f1052058c3e4c7990f91485e04f816301c248563e188d70f590ede1db8c4101422baa1dbc09f01522d321dac3b7065a0ed2909c31507120ed2908c46b0959) (ReplayFast.packedGroup 6 0x199a37dc37706e61bea2fdd2850bf5510623b92f2a87f1814261543d88ca1262a1dc3a506b550e641283b4a86f15943b35435a49a15da9e2c05b27894eae2d193aaa70b0fe43509384a8672264a18d2f9264550be36584d4a85b167c35185fea857158c24c54298b421cf43005305805e4c12a13c39d07860d0418054258b5a0f82a11c123024234a23d3c12507f5033e3d380ce8007000c0675421807a507e2db83eea83b0a4c162541b807a50660338082a82f0b4c9ad47a98bbe4f4a001c7a9000550569cc83fa8c0b218441946038c0a15e430154138b7a5002471c73911c55046033924ea81f0a7407c540d88d20252933c3a324cd502e1a8830aa80f11e41ef53d1a7a20f7a9fbc06325ea002409753eda50a4dc29e6c82107614e769b885a30066226c94883e0a6fb488c0bb53718b4617fa9b5c5e708114da639885fca6b74c8c997d39127414cae2d98612a60b11e497952d58b7a0fba962c549095d4ad61d18302a50316dc9da52778bde1022927c5e1081149362a184aea477494c9f6521780d24daa471c5cf26d122b63a588ac91af0db490b48d1807e501a464c5cf27ed23062e9939c917f0dbc9ad48b380124cba454c0492655228e03492b4912f01a4962489586de493a449c3cd26f9224602f93709117017c9e6488982fe4b523b6c74b0ed914d629a92e2910f16dc98247638e961d8a0cac17f032906660bf819887bb0f141ee4885861e48ea0d6c18103590fee1e383fa836306040d841af830206ba3b9c74d0ee51de63a687788eeb1d343ba488384e249da436c74b249920b63a592808ebf1d2c3af43fd878e0ff23b0c74b0ec11dde3a687768faf20b43eb47cb905a1f2a3dfc82d0f7d1ed641687b49007222c4014859911621b2425c88b10b1207e445884a8f7b222c3de47a5903e1e923c8c81f0f21118e44484628f1b22243c6483f911220fa044c8b30111215e4598856909322cc42447b191661ec2423c8c9108d202e464880a9003235c40047ed91ae1fb2429c8d710a5185e4718616900b238c402481191c620423c5c8a90f15220645488c090c322fc430420191a2080230bc8a30c2d15f644b857c90ff22542be487d912615f2427c8910af914fe443853e9037220429f4819910614fa402c87d0a7d200e442853e900321fc29f4463909e118a19ec81b06791fb640c833c8523200c14847a5900a0a423c5c801052108063f6820081131e9404440038f16000a3c6c78d00051e463c88002a7eb164433053a180be4e829a8c18726a1065e2d58196a6330f4c98c529f8ea64a7a991c05f26454b6e3a892da8f130f343c452c3830e4b0a45dc3cd11754b5e1e692d6a52f158c94b40f982ae03e2368c7550da108360c5820c8efb1d4c3be47818ea61e023c1c7530f0505be0aa816e834f061c0d343ed879a0fb21f9c3cd07e5188e3ab86228ed71d443b547698ea21da23b3c7510ecd10261e78408853f063414f44d587a613523b7c7510edd48e61b8923887df0f341f743eb879a0faa9f0c5eb27c14ba61d292e8a53b01cc94e52b9879a4ae29bdc35106960c0a11cc42726f506ce2e7818127ea06ca119c233068608e2a04c68d0d75501e0b3810f280b005c05c53ab8b964fd49b94309888e0f3c2808308a583186432f47e38b9a1f8c9609354892b16f424a52498746492241dc2a102291fae40f87ea8fc706041e387e3107606cc9d583faa80700e497a42e985d20d6aa00c465093d4ffe0308082a7fb4c542ff53fb8c3248429fcc5e50c32166a9bdc03325da4a149bd53f78e724c9c9fad3150c014e169c285fea7e7152428b53f188ca12b2433c8d710cd4dee1e285a326f50fc61e683f0a7df496c1d653eda5e2154c07a84d4a7d7060412081b087c30f141f053e9830206ca9e2c1810b9e4f129dcc37f06b54e760c093b904824e720e1c06f03120bfc0e153e78b9a0fe29f2c0d1004122862e693868f471e8c45085fea5b31a5c96c53e38fd615f440f8896a6cf01c49b353e1879e01c4286840887e3011c1f853df82b64f761d5817ca7b711942a946e98b5a136c37448a7917e229a9ecc40b01054f5e01e8082902f238c40b833ca75f17849d753d586f60b2a9e9c6c50e494f462bc83f8a79f0dfc16153cd85a64e829e5c03901054e6e02f939a9083017c4209326a7930dd411753b5879a0fc2418c83111a2017c9da53c7806e020a9e2c2d303654f0e2a4850e892b0f3402184948577141417a813085670aec159835aa7374e6c9c89326a7831194258532783024c9a9dfc2bf02254ef60b380baa777059c0be53678bc20f3c2229366a6e30f1c16e937127424e469c8883e892b125c1f7448f892a123c2a953af8b6e4eba420c8410fd54b461e785df088a4b429dcc5d307f1223e0b3803f01750bf6364835a85f30be417e835a906f2344447857c8f1f1e3c41b53b7857e1bda9dac83d26454e7e2db939ea767060402893278bb24c9a9d8c6190cc54ebe2208612a75b0f1401483e0a757139c1678132a73f0f349cf5381a702197a9d4c7c30f9d4e9e105835a8f431e8441853a580524dfa9d1c1810bb20b740d9539f808e4e7a9d0c1810bb606ca9cfc44b07e14e7641f93910361210640f884126454e6e1e385d709d20fea91bc005002a48da114c00500220442110c22904420d6a9ccd29110794e5e0028011272b)) (q (ReplayFast.packedGroup 6 0x4a2c97b54658b625192ad3c10502022b0aa28c5bd00865142ad2c1050331568e2d183de8f1f05540ac95a28dd31e3c37455a3845602e249ec93d013e25baad0d23525ed1f6e3ed92f6ab3f15440ac80d504b212b2acec55102aa151c0ac80bf0172010c24c559b87825652accc57302f1565e2cf85fe9c8315841b887609c4f48941d84dfd8fea209a1dbc3b715a537ee6fe8dfb01ae03647074dfb9bf6036c7184dfd9bfa389c06e8e40ab2b05540be54af8ae652bc91092e6a8db1064a3655938bb60ff2ac8c3cf0959555e0829556ab1f2cec56480a915c156363468266ab1700f4a7d54cf8ae6533a950d2a10cc155ae022956aab1302a456c55878b22199aa43c053290d561602983faab07172c39b8600ab03055c0aa8110a687055c0ac8597268555fe2c48666aafb09442be557b8fd220fc1fe557995c22de40508c2caaef16d4309543fa87e0f7aabac47f08560f7a178c2f126c955ce0ac80d49dc30e341d84e2b9dc211ec23b8e2a9dc338c423f8ee091f3028447c5571824605d2ab7c0a902c51906320864d0b3555b61d888151049187e3ab861f0aa555ae160826caad308241355567879a0f4424c55658c9618fc2cd46ef8dda1bbc2cd55638b1615fc37b55618b8251f49da821f816605ba10dc21f0662086aaacc2792ab1557e90f9223073654cc0bc866b018612d29f9d3f3096955761b6809f02c5556e8d78fa90826473aaacc1b504d1200e3a58802aaaf15643738763261e553aaaad47f095d554e26584f0aaa30e143b5554f8996147c27055178ada545a9b6d36d058555361b0951884db170c0d3426984da0d2c134554b836a0c1aaa2c68b2a89200e4018760aa9306d49bdd37b04cd239e3ba88e729bf0c74a6f5547905614faaa2c3a70f05550e1d7921ba4361dd2aa0c6df0dc6367aa9fc565252554f60fd88beaa77134407c5539814640aaa9bc37925255436a8688d8aa6b19d4a99c39b0ae61ddaa98c2a3102d54be2368094aa5b0dbc1b68bc6a9b703eca6d552b8ed64a4ca4ac5bb292a198a9c7c58b271d54a62ae8760aa4f03c4a175525a8fe14baa91c105216554863a188e70ee94a9e06192a6aa3f1fdc12447ff8e9a1d2c6d847f78faa1ffa0b2c7f70f920592a8ec7fb0491546e2e185bf0edd54660fd821caa2f0e14949476d8aba1db23f9c3612a22208c1d78337066a0874156880b0fe554463f888092a215456373927caa270f5407d84deaa23087419d82aca76316ec9d8550f8a6e1382a86c86909c1542e3c6887e8c87193c321859aa9cb15bca725509871e1dd2a83c4bb0d49541646f94bcaa070dac373875e90f321e427948e18996147438384e111c21dd2a75c56507060e9494987810f06191ca7554ed870653b2a80c19b058553fe33a8776a9fb0a4c16354fb8b7a4ed2401c80311b91d1637e85f30e891e6e3cd886ea9f31bf408d8306a95f15cca5754a98ab21d0ca54875ea9ef18bc1d794f5a4861d82a79c5650ed553c64258480a4fb0dac93e875ea9df20543e854ed8aca5352a75c5e5023153a63e5886e919b20ac46654e7a4561d7aa72c7070ee9538e1b885610c4a1d82a70c19b0589537e3718742a9bb10142cd54db8da60b1aa4ec583293953660649032a9af1b7436f8ce4a9ab194c94954b98e1252bc36e85292971534e15f8668a4db49b43bb54d190a6121aa67c39b0eea53369108178a997179439254c9a5e21bdaa63c7090e223792a62c0ff02c149f693e82aca9870d2c11854c18ab21b743af54bf8a72121aa5ec6dd247152ee31c8beaa9731d0c473c79511cd52de43484dca96b0e7c13554b38e221dd2a58c12505c552be1ca87090ee952b61448816a8f351e424054a7a94e120aa55c10902c952a63ca88d8a94f215c3e3487990f223aa425c84b11b9529646c87950e91528e2de822f2943081c32f549f808e4b52a4ec5910cbd42ee08d86fd06093db60da82649ec71ec43e94f5da1763d8c02f805d1eb93d8e85d8f6d00b63d8a85dc04f00a2014c85d541188925042a4dc5db03614ee637b86f105264ee2a2ac62106b501ae0359454906312ec418542589b65092a4cc2a10331525e2e7873f25d952562c886f6906320c41ef483b8b6220eaa49c35b0d920a7aa48c04307d9523e21f93b4a91b10fc1f6548b8b820fcaa44c4cb0a7d521e2e6841f004e16943d146218c420832a42c3a50f01520e07884d48b0316442c086f6a903171402493b48f471e8c03e547f89f6154a9c2c5c9270951f60239376a8f7121ca3cc857103151de2538552a8eb059c9a55471854e51c2a39c5b107bd51c62d78198a8df104c1fc54078b62501aa36c5d3004603743cf546b85260c12a34c0432501519e1ef92850bfd519601982a50331518e02d82d327d15186a2b889aa8bb00d42d8945d054a517e41c82510331517626c83e0a8b70e0411854598076020a998c5b125ee4a2c1f04773a6621dcaa2bd2b3033120ee01a883b0331128e2e781b0893b12742a184a2a8ab0984a29c5e925494fb69f69304a7a3134c36680f8a56317b417f92b0906b220441a408d84461874046485d873a0f0a261c02f08f2130c42f885d25224be49e85451892e0fcaa27c29305855136105859aa897152425853bd88ca11b49de5449a59e15daa23c551095d4e262e685a327115116310808d811a0832a21c20b0406) (q (ReplayFast.packedGroup 6 0xecab1ad0c92c6748941d95631871a0c8471390c8a73b136c9ce562f819205cab16c4d50aa558ae1a88343058958a614b86d08dd31ba4a12562788d6188ab12c29500415476a8e87c085b3090c16c8172a9130194a44447d86de158423e95eeac1f15ac0b7559d8f76054238fc71f2c1d1e663cc882888d3119c234820c8a8f151c2a8959d093d5136932944d06b50b86143835105c206a41375623a4b60ed2b10d33724b1587e14b835aac3b03240bc561b8b0615fc39555ebabd60b2a3eec8a50fb956461e89590ac33389c9735235a46a0662b0bc6cb0b35585606c8ffaac27023c10642b185620d6ab08c5590c621d82b07c7190b35583634486b2ac1715c40bc5609871a05e2b03c66b0d4958161c080b70469580e0648fe6ac030d943b688bf11be0cdcaffc82b076557f64119330abf70c341da55f9824e15c40bb55f786f6066c13f904f059557d646f95f390564cc2a94c62f2a5157c60d181f6abdf1584aae46b584f21a0435a55ed90da1584939955cabd70d4411b55e984921fec41055e78cfe1a142cd468787fe1452340c6810d0e166aaf2c315075920c625e8830abc7103445044c3881a130a173c41105cd17ee21985faab5f105cad755978b9e565a9c2c41727094fb621193eca71310449c455618b825582a7fc39929fd504e2329412ab671684ad955b18b5e56c2a37c05328dd555e1b59556aae315c4ab854c586d25312a70c37b29c14ef601f93bca80f01a4097474f805a501a30bc74f0c2d0a460c282908f4b06143d2478b830a1e2a100c1830401118e1e48462abc30db4ab755d18ae65742a59c39529651d161b88744abbf158ca005473806a51caa4dc05f2935540e2ac9502a74b10a49d2542580665092aeec06326814ac628292b0abb7011ca47524586ca4912addc5bf2b7556e62e095b8aaa30de4a9f54218ada554293bc44f284101ce0399276a6a301249a853f987424b8c9fc8780abb30e6c911921f0ae657440bb86fd0236144aab7c55f2add575e2af83b124b655baaead2b9092a08baae9c8df10564b92ae8c39b0ee9536e1b885610f8648ac0b094db2471573e2ac810106e20582ae6c1b5268952ce2b794b2a43715bc1c7870724364cc2ae5c361075955861f5856b2ac157262ad955cab8f15cc911921f02ee0b5c3ba55c18abe5702a4fc5eb0a0e1022a09d413093552260308268a6630c841da523d87260c6409081730fa61f443fe881524794b7e2b18576a1d74b7c0bb50e982f23d8c07150df8962150c2bb50c98ae2048c0bb50c7818605e27b6c3a31ed9413e1a88341033608c2825c36529811d162b0816287ef412c1fb83a1074e31f459580c9074a345c1c3833f2526358c09081730f9e1f4c3e8922b0f621eec3ca85770a32356c6b0855926061b740a780fb02022ed40b780970e8a357c070875b0d461d223a2c689253e1d14359504d89760382825c3a1074e31f459580c9074a345c1c385550ace158c2b28bb51ab2358c050837102c61f049118fe7824205ca1fbc3a1165618948638d5907ee15542b38565176a358c05083711ceb058c23ec7cb11be1d8223ac55f014203843d587ad2446214ca5f817887ef0fdc1d090c71ab20e9c63e8b2b01920e9468b8387067e04840b987d30fa21ec43dd80e1012e02845da816f01f63584981814f0a52356a1fbc47507ee0e848638d5916560e9468b8a0d14120e9c25d8d5f253e15dc6b085010a0a1c5c38e9357096648442cd95651ab6001432785bb1ac6048460f93350dba028c7f344758742431c6ac83a718fa2cac06483a51a2e0e1c6ae8571024e05e43e8887508ea12ec6af929f0aee1bf428c84f30996356a23ac3a1218e0e1c1d38c7d165603246ae857102f21f4c3d887d7074a345c093833f026205f473a8d5901c603848618023012e028c0b78c1f293e089c86f911308ea11f4a44933087ef0e848638d59074e31f459580c9074a345c1c3834d067e1d4c335868f0d121dec3498d5f09760fdc6ae8571024e05e43e987d10f621ff43dd80e10496025c0508bb502de04c407d857721d6146416a814e87ef2cac6ac8d5f097631f40648d1709ce43242a984a50952413428b903f209e175c1fb8285044e4d9441e820f22264b5495995ab209543265068a090a92133c6ad859b0b761dac6b185772716358409086dd21d1431e1d083a718fa0e9468b8a0d14120e1c1a6875308ca158c2a995c729f64aacadf866b0d1e1a243bd86930aee57246ae84cf271605f42cd8d61024202dc2d985bb050a431c86487312195572659580c90ae205e43e987fd049207ec60f80b702f956feadf84b0ab8f158c23283a7069a1d4c003800501aa12c49ae936b2aaa15daae2c04729f5570e32e92daab8302840b155bfa66e01b4256468b874e1a2c3bf55bd86760e241d682d1048556ee020822d034d124e24684930aa50b9e2e680290b460b9c9aa85290a4650541f042e78052226c44c929125f20f8428f958485cb0b9c19a82e490330ccc40c44a380a2128a2fdc5a3274a1cec2fd483ba56620eaadcc04707e556de2db9308ab6b140439453818b764e02ad9c5cb0e621802ad8c2ab033156be02f9384a7fb4a44ad141b1a7fa06c2ad6c2d303651e3e7608f31007e1e3a945c5b1006a4a2a460c05f118156ae01a85b125ed56a632a80baa64b0054992528b87be) (ReplayFast.packedGroup 6 0x5e663469558ae9f5d3c3e2556d84b20a1212dc3892b95023e12d808e84db00ec136480daada5e523dec7bd10191e4607e81070f21207640e88df0eb94a862dd92a0af2f07ecb895271a4465662125c20324e223943e792a6848f092c19b8246aadb1f2c46f925e910b55b444257958ac25312bc9c3690ab604240b055158ac20424a8a579187120ec2938c3710ac21f0c9159270a54f0e6c953578fadd249cca9455f9872657e2938c74524e21d82bc6c6fd2a1153be093857105c653bc0bb56f984f65be2bc5c5b50de5237694382ac8f9323743e494c4ad9715841b896cb0e8948d600c800b0175128e91a84a2ae5f5cbc410578986c20862bc3c5a5033106860d081f0af0b0d8410e57838c3612d2bc0c12121995dfe007800501795df600d800d01715dee2b9839b02ed571e1cd95c6ab330e6cacc46078c0e100422b5779881651cabbbd36525e9212e242884b0ed95dd61d892252d295dce34693c0aee318c479944f38a6613cabb7c3ff2d215db633580c304d13d8e7b18172aed716442c4872aaed316ec3305767911a1ddabb2c2092a5d5d8e0c5818904cd55a62df8eb8a6b34f94ab4489586de18c444a93590eb95336a99839b0ae65332bb0c5bf0cc15d7e1b996f8a74f1d5c9d3575d8d221a542cd56c98b121982ab4c2692ad206fc01042db872a15ccae882db02ed587e3aa961e8c43108c9b8883b1135023e04786209e9b5b247a680d701b63fd210fc56b06fa087abadc6110d755d6636292750de152c638694b0aeaf13442a9566986fa0434b34575581f6054aba9c36107655d463e8974f8f76053aba6c6d301f6553aa6ec4b1096611aca6e48798ade1c44a59851f0996049443c50bb8ae60e6c911921f21755d2e16185c3058d5d2637e8516ae8f11ac333574580e204caba1c7a50af95d062e186f0ae1b1194258867f2e190cf619e961cae7f19ac97156db8ae2147cb6d573d83f65a161cb80c92d091d8e2ae862f0ec55a16b42961c867b1f5419e573b86de53023bcc8eb0ef15ce629383d709ba14f4240446988d20d6ab9bcf6301bd5cd60788110ae67005c0885731a9ca23ac3ea90c8ae5f487cae8572dac860872b95c1a906055ca62df927eae4f0e3c1d9557daafa0652b92c06902595c8ea0084992e43010c9a5571f8766496cb7d571da66e00149a5571b8ab6040429484e4aa1f1f043e2921f10d2543c3bb5719897a0392b8bc5f90d515afe08096beae2b17ac3935713872e1fecb568248ae2317b439356cb8f965b2ab87c3a12cc95c3625886850b3619042e08498ae171f041cc92232c395926055822b2c920082b84c86709c15c1e3299516ae0b1c34b81c4cb21d715c48755701840609c411856ef8d1e5bbab7dc55b2df55bfe99b800526515bf62ad83632df704040b048b19162209ab7cc39f0785530ea6183c2adef0404aa756f5873e09cc1e156f3801a007c08856f18f061e04347871eaddf1a4c37756598dfa046cb2c4475897611d2b76c0a102bd5bae2ac875aadd30dc4ae056e78cd654caaced59d0fa15b96384917288e711cc26e56e38e0e533a923c371248d5b8607d814aadbf100425956dd824240dab6dc4cb21d54d861cd857326c254cab6cc4111f395aa61cd96a8adaf0a4c1804f5f82423d7ab6ac07b0a560542afbc1672bed5b4e74481371cd15b467bf907b026e4332b67c13b219939d61b885611ce95b3609d8f5aad97237c3b155a9ab5208ba7e0d30f0eb53d367a68fc101ba40fab64cf4d1e8e03647bb477380c604b2168c2d10ee55b1e38494cead8b0ffc25656c38de20b2ab59c5612b9e0404b5956c18bbe1c9ab5fc371248e54163e59504ad7b001c06a56bb8bf21a9ab5cc745242a037ab5bc571073652cc0939360ad6b0e5cb5356b3a9d2553ab58c8110f811dce1c882d5047a1dcab57c8dd0f92573a45ac0e30d4e1ed445a56ad8cd61e0ab55c06925d55aa6101826524f6030c3359221a4425662a29c40b0c0101960329452ad4f19d4b0e9221a44254cab52c5b1006a20c2affd5ff11bd5a8e058822ea4a3147c92856a182420b8ab4fc66b04915a7634486baad3702dcb3a56998dfa046c1855687874a1c84b435697874a5992b4ac57325cd5a4e05b856b28015a469628510ad1f032407155e587125792b46c29501da0b0ab45c3650ebd5a26390877ead0f1a243bf56858cea547ab41c8210769597e335965ead03025c0ae567fa7de0572b3ec331075959ee0618172acf31bf43358778acef58ccb0e5675833609fc11956738c4a0872b2bc27f03361954119554daa9a0d843f89656ace316fc16556278416589ab37c0c9208959b61ff8454ac6f58dcae0566ba4a60462b34c1a10585599e37e92d8accb1a243c156638ca24b6ab30c3632b81597e06193c0acbb1a24adf565b87fe12cab2cd3612ba142eeae890bb02ed595e41183b2a54f54cc9539598acab11fc8bb565386920b0a16cd2230ff60b6440b561d8ae658723ccc79901c5583e05b960eaca30d44163564fac6e491a92ed25d0fa559361cb8178ac9748ac3b053e581a64f92b23c56106e2591c0b054a98dba14a4a54421f821a087ab24c1ef00ca07dab05c0c9072e582ab23d27324715916aa696438fea1f1ab20d337000a4cd2b1fc6f1058d54760fd951d2bdd58f63fd87c0ac77042c0868020ac7348940b95637a4b6)))) (q (q (ReplayFast.packedGroup 6 0xe2c1d9833104915e4618b9790b173048497383112ea162de0f490ccb16b0b3c9d058b1b16247548d5842123b50a9615282a7216562c6c5891bf081a47aac58c3f5082a62c2c59c2cf25454c862ed9320b16346dc20791d4ac9f0d94b2758af867e0d049f08073060162b662486391b69482ec56920ab0fb0dccc3e83c2a9870dd4a6158ada402135c8e258ab86f21da2c54c56702dd629e92393a902ed49c693883b4b14b5a2c39a83b0b1470d9431894f52ea562861bc9662b13f1a4c256589d87365392a86d5030dce5432be6c82b07695bb62af96ec85cf014c17355b1806256c2bb2c0d12ec9589e14e97cc8d231a44b13589b804e444a3f1c05f0fc554ae2b2952a90070d94401555f8ae6557a470c56f11c154461b3951091cf0e3c473588d86c66232be4c1572f9162162819884b1333e4c2118faeb12f0b14a3e82c2b12b0dbc3af589386da058ac48c33f0609623e2f5872eb11b4fbc0b1588ba4e61db2c44c38d2191621e3b68adeac9b0324b26588580e21022c41c00f000a02e2c40c5ef0b353e0e7c084111f05460e8bc8413230557aeaf583ecb0cf61947c998671f5d61fe2bf8408b0fb0d2419f82c4b0f7006405c5879802e002405e5869830e61a2c3bc56d0edd61d622b83cd07c6166ac39c8a908ad61c603d8150b0df10ac8d6586d80864ed2c35c36302c56196c3291b90826475a872cfa721ca04dc84e5869831608c2c33c4111f3d619620f842b23495c9e1b29726b0c716fc33355a3a6e24a14ad158618e121c446bf585f871e458a42cc859105161761ce839f253957ae02495eab0b71c245d655d786da575ac2cd6bf16b5615e6e69855ad7e36eac29c37f0dde1dba14bc56909310a5614a8296ab0f160cac3429786aa0a5cb1658518ad61262c27c187031207cac23c187308d55fe2bf957eb09b0e341d9584b800e001406a5655acaa4632c24c01d0259611e0c481ecb08b47348f2841f1f4d38ae7158f30b08716f41f5536d86f64db2913c47f18590ae61c6922685630ae4158543b8ea60a4ca1d58418b821bc2af5c37b0086011caf5583f803a002c0885683a4465a0ac1ec4090b161352b65c6dd2d9560ee0508b76b0730d841b28994b06f488c973583586fa0554b12d2652c4a0d6ac19c58b0afe1bc2c18c6552d2560be2a184acabff1b4c8b1c3652bfe5a2a3d9d04b06ca1eca884d22b0ed93fde8b18ff7042a4422c16c54909690b1e16386c52c7d60ae1b0836515d91e663cc83b4ac7f5d2cb1f582986322c6211ec3970479609eaf0925b2ea522361c7888d29c955be05486332add60961cb90c889e713cc41653b1a8424ec4a8b57f1829e1edc3dc88110f860b8c19796fa90275a8414497eb10255f56bea96a0afbf148ca7fc1232ea24322935c6e32fbd0e56a7f926b2a510b7e1ca97f0847b488c408881702e608f416f5823863e044c843582182aa6082370c3770dc160862b6966aafdf0e4cbf7581f8b6649fac0ec31902a1606e3129692b0330e843c058178b861bcac0ac32706520a7a992c6a7264a166ab5ec0612d7a020ac09c5bf034d604606b901ea8ab005c14c9454ad470674b51580f8d46457a442c3891109603601b9328b017005c00880d4ac2f494cb0b855288eb0e5c0648474a64b4c9400d80d4b01312ac22954ef872653baa55c3690ab652aac03c5bb0df1583e1c0960eaf3b0484bce40f380de03cac02c0c921d158761cc961c903b504c33042a3aac61daa108c36704220a9c151881cb007090489153e386be0ab2963c0f1258d06be0c093e3035d60061158284afff0d7c1d957fd86ca1d82bfdc4cf0aa55fe608282acafef5dfc9e357f589a203e41aa8552a60f17ac98357f389720392bf8d6950e125fbe3e888152d415fb62958152a4d31fc440a926904395fae0fd83670fd95fa632a9604ad430a2418896a08f7b1ef4156573187365cc2bf3c31105595f96232938aacb348aca9455cd874606d41cd85732b9a5964181572b8f9e1f4c3f687fd050e5cac12155c38706570abe9c19d2fa55f8e1c1835a910b0c3c44257e1845e18642df865eafbf0da446e97928d4f006400980d48ce719cc2fa86a6afbb119c2a957db8d2e5f3abecc31105c55f5e371954eafab204c3e194c4a50f4a1ca62578f86e25e3abe9c0b5045d092e139839f06ea092abbac39b2ee95f4613881b507465aa2be7c271036a0e8c93d5767871e5d9abe6c4d30da15f2e7bf8ffb01ba457abe4c755053a0d6abe3c017001202eabe2c01701754a9e911921f254d49f63738559020a49f2be1c35f2f5d5f061b183b2af7f0ffc22d563786c658dabdec36b2a515eeebc992732a055ee60c3818903dd237608488dcaf6f067405a8232af6b0dd4bd9c27d2f4d5ec601b80baa4e349c441057af871e0c741d857ad8ca21d9a0a5c0d702955ea6911921f2b3254cc06197a8af57184435e426d83de09b40fa57a98cd609bab44c3a52d115e9e1ce86e1864e0f0a36bc6d70dc215f2bd2c1090dc60ab2bd1c5e10b355c8e2b486512801590e2329722aadf5464b21956eaf431b14ab18726af3f06d4933579b9042572a9bdc3a3036a09dc193979b0faa23acae895330dfa19ac9bd579b864e09dc1cd85732b3205dc061811b2c975e6c7b65229a5ca48a441185312c955e761c9881124460b7c0b981a901860992bcdc3512b99) (ReplayFast.packedGroup 6 0x171402480ed07e61c3c7868f0f1182168439e8e4300d21f8a387c41f28622264a148f350d4251b4acb8e37092e3cba2f8c1810b3e3b742f88f408bfb50cca1445f1883e21022cfc3dd1c490606c6485c70b8a0f341ee85f303ea3b743ab854f06b20d3c2a2875306aa061c3d38e031c1a060498385e70606388470e873905aa3bdc2f88e150bfa28f475a8d5113f6386c2cf861513d6226c41b870f080a351251ec3dd04fe55ac0a38dfe8bfb38843a98e1f0b421afc6a689ff1aaa17f413c889b18ee19dc41b47a79e063b741ee85f303ea1e9c2e283cd0eae153c1ac834f0a8a0d540c393070606485c7548f4100a20b54471807b164923260a48e9c8f4f632434d8eb50f4e3a6477c80510b3e1a7477d85e51dfe3a4c46447a7b19217141e687570a9e0d642a28187260e179c3d38f370d3a48323d3d8c90bce0f543d38f2d1d42167c02888c9086638049cd81431cc11e9e34e81491e324e6c0a18e5e8be310fca4040238046037403e405d87ba1d541a7875306aa0c0402e81dd0be2381c74a8ecf1cde173c51e8ed71c5239dc7628e6b0f4e3b1c2f5813f0e5e14047664e6b8eaa1d4c9b8869b1d6a49bc7358ed08f4f173c028889924664be43d393a09cef63242f28ed3030e0f342a287570a9e0d642e293071d8e077476787550ea239ec76a8e770336605a73dc5a12b5e3b2a73bd351068e1d441aa956b058d38a6215841f1d8a3b1c2f598c8947b0f742f88e071d2a39bc02e81dd1d9e4dcc9198899147a38a4205842b29023b12714d5b31daa55ac09b8e56947b01740ee85f11d9e3a547379373246622642e783dd1c0e089c51e8ed1086250b251ec05d03ba17c47678e951cde4dcc3f2929107ba381c11382251da238a44488ec51d26167c74a8e6f26e648cc44c86fd0b9e28f42ff8e831cd71a7476948918046167caba45f180ba07742f888911cf601742f888911cee39ac73f8eb50e72172c44893b3246622644f58e7c9cff1ce4448869b1cfe180c205842b29023bc273fc89924664ecc7354e778be201744488ea91cfe01444718431027a39da73ec13d1cf939fe735869b1d6a1ce42e58051264e48cc44c813d1cfe39f49c686a30856107c7418e729d6b1d5c3a88eb49d07179cc648ee29c033bd47728f1b0bce6322448c1dd07ba38647018e010e723a0c78b8ef71c3a179c70696c111213c5e9b992331132016c39c85cf07ba238c2fe840b0b46525a77bc7570ea21a6c34e8e1b1d6b089cbb04e8387ba632470593ab0fd3108c70845f180ba07741aa834f06020f743aa87530be21fa4b8a8e208fd339ac74185eb0fd13a0e02883cf0eae1d543a981873192166c2ce85c31d6a39ec741872f0a023bda741ce831e761cf4ad64ef78eaa1d4c2a587270a2539ee09e8e7a9d6b1d543a98eb51e4e3b9c39784290a023c5a75ac7550ea610cc2158eed1dca140439745f186aa0d3c18083dd0be21d543a98eb50e4e388275ac13d0eaa1d4c3938e828be30f742f88e031cd704f473545f187ba17c42f28e210fd304f474145f187ba3d7402e81dd06aa0d3c18085f10fd20b4c74447e98b8e07741ee93e90fd220fc75a84e71dee39cc09e8e0c9def0f741fd840b2d82107ca408ef6ad83102c1ee8e190822525ea408e0a9d6b1d4c39449eb8b3e1a742fe405d86aa0d3c18083dd0a9607d440789eb0b8e18242ee85e10a2e3d047ae834f06aa0c047558eaf06ae0d3c133875300ba39ac75082d709de3ad46a586751a89017699387e9107e01747364eb598ee31cc3838c7a9c7f3bc42098e2493d7061c1aa834f06020f740fa85b9101e1d5c3aa98c90b36152c1e7851706aa0d3c1808eb513d6525c71f8e211dfe104c7764e3f8ea638fc16a82dd1cdd525e7018e9908263a5a75ac3cf06aa0d3c180840b147a3aa42a583cf0a2e1d4c7a082d51c7f281c4fb8707140128f674a8e6f1d8e224476b49eb8a960f3c28b8355069e0c043a989eb147a294c3888ed71d4a0b4c741480f8eaa1d4cb6043dd9c7e0f74205880f29023ad245cc8b90fcd4e6e2e295daa6470c546c252179dba3bce39c8f409d6b3ad420b84231dbd3ad677984111dc53a4e20594809c7f078c0ed8eb6901f019c1ee840b28b10f760ed81e31d6e203c0ef81db039248cc1a783551d263aac2e793c51cda4e6c44d929107ba0c0c75f82d5264e4e8402b8eaf1c7e3ad42238503242d3ad67558ebf0e723ad49918ead0b8a4c22991c001007608e49bf8e551d7a0b0499d43dda4663aac9cd889b25224be43ab854f06b215140c394971d6a4c8c75783cf0bd64c1cc6485bf0b863ab47598eb907ba3af2a4bd2f906124c8c757539ba78a39b43a9818727363afca4b8eb50612141475798b50e51203e0ef81db0392078c3a888991d6e3a4c75585cf28523af42e1939b101e3afaa4bc5cf28523af43ab94970e7e3ab430188930bca3aee75d86a11d654e6e2e794291d7a1ce430186010b463ab4c6493791d6a3acc9cd86a11d5e179c75d58c98eae1d540c383cd0b8a166a1eec5a709ae11dc1ee4ef79dee3b9c2098e18b18f11dc2d4943eb18b0de43b558c38b0613525a5d8c316ce18e45a558c38c6618c45a758c18bba17a40f843fd8b9e180202ec05d09de0ff2374c2a90dd118f634f8615042a18f20d8c5cf036162fe1c6835f05120eb411e8820b17b0404ba796fab177)) (q (ReplayFast.packedGroup 6 0x135c4a642a593020f34905911523360a944e849819302298431c898e930318bc31889809c4315942bb4e1f89de3f9270ed865083a10cc21491a69c37103c20d8f9492a7135c4a94a67884e3e8252cca590dba299a70cc5632acd3856383920c89af135c175c2eb079e0f441e98e0d0dd215d42068f011e06154a706c3cf079a62c2175c3cf079a62c41e6857505d5382e2098fac9c0f10acb6c4e05ad5e3902701c40d1f493806212841923551fa63f492469bff0a4c1bd9500947b622caf04a07914a5ba248ac015001a020a450c183030a1fb23edc56129e2390226bc7db09ae1ba62ba8f111e26494a26bc6e911421f6c0ad800d003602ec8f584d714b22454050901e94030f3c1e6861108a5230614497d891431f6c45048a58142529a450c3cd236d1f6e3ed88a111822294296851906e21584b5f8a8f09965bec08089fb8f8a21a426f48a1914227ec3748a5893f7228437496bf14cd27ae1c783b0914b165c3ac85850de21ba41e688c1114a24a448786dd11424722452c8c1001a056c00d86e90176165c3ac85850de20f344528a670dba472426b9202914b0f3445248c1801a056c00d86e901760f3448a8a59114b028480688a188f211dc73a47e9a4e639023f0c6d301f6591a3edc37102b6003400d86e9146a242405d80a12b821f2c46f8e41079a403423b901e8df31d4c92946e98ac60f441e69567093618ee31284d9812e39d226bc4d709b2591a175ceef1de2494a026c4310b4600a41ef87a100990ba617582e88bf7186430e826a8b1315fc2c486628be35ccc05c45c782ce01f6b99888e809b013406d843100f9170e02980270fb5167e2d285fe8af75144adc816e898700d41f043dd8aca63121acd37f250a228202cc05901b2130a179c54f095d0b0602c93e6838b1d543a985ed05e61c9a0d2cf2b0e623cfa0d1c92f0c5e243a02ec3dd00ba072c0d1863b0bde63240d281c51c32109478441c588561fa20d2ce0b11823b9a0d1c05d0346071475941a38b3e017416081870346170c2bc81c71d8e04f473981430fc2396a0d1c59f00ba071c0e281cb030e0d642bd863b0bde15e4c64859d034a068c2f88eb70d4617fc44d92910b8e3b1409e8e708be34cec2f886f90bf63b3c7628ed51cae1a8c9ce45fb9d6e3ab475f8ebd1caa1ce435f86e88be34cec2f88ecf1d8a3b5476686a30bf518ee160805d038a3aba2e3c029288115ee02e81c52ad20b0402e81c5030e3abc2bcc7570eaa0f3cc40435980ba072c0e281c70582167c2e398c907ba061c2bc82c100ba07143ab854f06b215140c3857b0b963abc75f8eb9079e16fc983457b80ba07140e58eb68af315e43518eb68af3153c2a286250932171c3ab87550af611dc2bc95f10b360f3c22b8a348af73b147738edf0b963bb409e8e710a1a28022bcc54f0a8a189424c85790af600a423b83df10664a44452889b0c763adc2e5860313f63bf476a8f3b13d61cfc2808f1c93f71b7436f8cee858301740e283dd1c0a01740e281cb1d6e01740e287570eaa107c16083cd0b8a632498d85ed13f61e9c7798ebb0c0527ee02e81c7038a3aaa160c05d038e071475589fb00a6017450382e705823c7409e8e8127121ce479d86f98a0a27aa160c05d0df20b041738053028604f472e8e4b2562399439c93888df3170c3aa87510df1281e4fd8eeb028604f472c87e11ce128063aa87530bda0bfc39749fb80ba071c20f85cd00a64e1c4fd49eb8eaa1d4c4f549fb8b9a50a476e49eb8bda1c92464c7550ea62322471c7550ea65c52464c5eb0a021c92450c73b25d91f8e2d1842b2759017602e81d91d8506063aa87530e4a1c9c27382cf108101760c08f2b1dba0f741a3834f06aa077402e85df0c160c0c3f183c311234c0c69683151ac11f8e0c385b90e1e520471f8f0280bb061c2dc870f03ba1f8c76e805d0eae1d54c64859b1d5e3bc420988911d7e0d541a783030ea63aa416a8a0714021c1c42048919de2104c3aa87530e4a1c9c2738505059e2324420d32f26411f8e0c083dd1c320774702470f8eae1d541e797a2830306042cf42258082089499a418183020f742f981f50fc61c3c0299389083e17343d388410c051e9e20f805311411c3e3f1818107ba17cc0fa8edd00ba061c3d38e9700a21c3c9d9923311322244460c4311dc522462e788e310834e3434d8eb51dd11c3e76f87550ea63bb4387850d0bd64f842ce872f08160b3c0d947a78fc60f742f981f50b4610ac3d392911136180c1fe869b1d6a3a7c3518e9a8f4f017476e87e31082230421588910f4e27ac75194251ca127ae21585a30eaa1d4c02881b3059e050c2f88e5b0a0a623a448c5a3005210ac1ef846f00ba3b743f1884111821d5c3a88187008a03b44f58051029206cc16781150222068c0cd866713f63be40b388911c5d27ee3ab854f06b215141e79745260e140c78f49eb81da01143ab854f06b215140c38e991d4a0f3c98381a30229230621585a3069e0d5437e85cb0606180444d8899252248cc9d98e991d4601c49d294251d3a394428192bc9083170c3aa87510de11f8e76e87550ea21cf4ba08f3e8f4f050c732470f8eae153c1ac85451dda3b7c2fec3cf260d17c60a481431cb90606754859f030263242e28edd00ba1d543a885f10bca1bc4c6485c70e1e107c2fe81431cc51c3e20f98c90b8e) (q (ReplayFast.packedGroup 6 0x3d0439788e31e051cbe75485db00963d0476e805d1d2204cc71280270eaa1d4c0a48f230e7e3cfca3887d92466526ca318e8900d21414723872f0482179479c473f8ea21d4cbac404b9d52012c76e805d1d2204cc712802705aa4c9c3f292b328e23cfc4fb80711e061cfc9ad49f79dba04cc712888b827a3a2239fd2371c7d04ce0998ec289431d543a884a08c03017474887550ea20a84153978b1e7d12862da86f087fb0174748875105420a9c3348f3e85cf17bcc42413387fa07a479582e702663c8c21393d71de104ce17381e91e56073c75483fd1dba0174748834f06aa4f2c73492ef0fb248cc9e28e8925ea002401e8ef108223c0c1848503060604ca173c1e91e56073c75483fd1dba0174748834706aa0044002806700c63c0c744841111163bc43f2923725660b1497782e687fb12841fe81e91e550ff676e805d1d2216942e783fd1e461cfc300889b11324acc91992ef278a39a4a018e8887fb173c02e8e910b4a3b743aa83470ea21d4c1aa89f71cd20b0c97787d9256648cc44d93c528520ff47448f3f242e14149a48a2d8afe1c924fbcedd00724f2c97a80671d12505c78144a1839e3aa21abcef11e66017474883570a9e0d1c2a28e3b046e128410a922692db5504a6b8cea92d30c6c73549538202057a49dd2e5126b4894b0e4929801a08d4118808b2551248e20293f2923b0d441a182c2922b19942de849a921f00249b1447f921e11fc80b8477201111fe23d847f2359243e8f3902308f246ea484c17f0b6200d4a8548f9871e5d4a479c3632f21217643488548df3208477046e986c627aa2cbc3a50f050bae1ce82ea8b270c8c9654585a08a600c8b643d1873e09cc93d43cd85065e9a19ec36d2df50bae191946a85930e6c86442a58e9a0e6c19e4111873e4a3200dc35713ed005620b84311f1d0036ac8800d02f6006c3ac800d0ace16142cb86f10029007e2ac84cb020a543200dc00d0df20a9417586e9145a2af45598a4d071e14b454b94e511d61f5472f401582220b22006c00d0ac6005470c8655079a0f44bbe849a801b1ba4006895314d9003647986e902fa0a9400a85930b0a00341e6801b0aea02ec42e86671c56494c00f80a911f1007e1e6801f1c6a11dc71648f38dd205f41528015001a006c2ba80bb11e6242442ec28110b924264b485930b0a0f34333893b1c5618e40518e3524a521767609253068e0d5c02e822e8dd30a942ba80150ea2494c1a28ec10d5a4a4a00fc2a51c6238cc00f458da36e382c8ea43cf86e62172131c0c329990056732801483470e34ba94015802a16342c986990b0a0f3c1e885631c3212bc131826104b23b0492987510cc239ecb54896c802b16342c98699054a16141e783d10b2e3a5432f84af04c6098412c8015121214b4392890f0dd224d449481a31c2a2472374c5850b2e1bc43748abd152e5cc455946e98dd212ec2ba8a590591243e5568aa12e622a22484c909121e298449184b91d2d243e2c985850cbe24544878929034612dc2fc91ec922b24547304909948228d448484bb0dd1398673084b9097a298200ac5850b1a184c296801493ef017411840159d8216342cb8725002a007e2ba9252802b007c00a812f06aa0c2c4fb8e6c9d2f0f3c1e691b723aa10448f84e958b1a164c34c83d1079e12bc3a882591d8215949294e9382025bb2741c36d2add3a0606490529cff09cc101925892db25b455e4e7d80ba0d5c1a38273046139ee1e883cd0ad602dc24d4e77a4ba05e2739c38d2f8139c60a1905e9cdf0d94a944e6bb112489477049f78242048c4fb4e65879e00541e8801b261a12b2730c3cf079a3984aad84111cc7107c7c84e61879e0f348d18e07239d397ec448a969cbb0e0c9494e5b8c22020a728c1053171392e07f814e9c870e5cc024e37a4465932717d653078538a632895169c1b156cbeb4aa787065352547d79329d2138253fc1530f7620941d849819302460c7c44a53b112048cba84a498ca654da51cd2431dc12806466874893a30e140b7485d864621724ccc3652c6126067c1841f085645d24acd04f29c1253692d8160925f0d94af244d785260c8c1e9c39d0601044600f800d079a0f4c9298155068a3bbc3b581111cce136c53f84d712b10f4e3a887530b1a165c1e9892f0e4a3d044a686dd157a1c1c54b494d8ea6165c2c687251e820f3c781801f002a2a3c277812f1d1124be1e982a50a5a1d444978a4d0dba29221e9c3cd1de216b41e9894d081624ba4a6c3cd1de20174748803528be130a497c3cf1e060f3400a800d010638fa1e9c05d1d22007c00682a105560b9e08a8e6885930f441e98f3d1e7e154a152c2c914020a92164c5771c1a2602152c2e70b2616141e7800d07a2165c1e6801b129a115425780c325be15dc2aa85650ace197c05d96f303d207ac0f186f104660a94553892f14da25a44cc84bb11ad0a9616482a492db135c4b6494d9c1a242452092df146a12ec2c98585001a006c2bb85650ace293432f894d01762742506c3612c61274631780a120351be60aa85670df1263e139928885cf0f3c1e684530aee38344c78a0d02f625340068015010624241e783cd0036158c51c96f3146a02ec08080a11fa23f547e78fd705ce3d0a4c7ce0d079e0f44ac884af0cd6030c9ee81550ace1be4529838d244126062b28567149a) (ReplayFast.packedGroup 6 0x1e0a70ac3630642382e9f796fa951f156c0848a8e957b0e5c559c1232db52ab643487d095431a4c347859a804710940114a97804e0144ad093e885af0b5c169912085ab432c16a90b89513567ca234a6da58a4d7a530c417097e233c9f34a598bca4a4c30c8118949b03fc18d962302b9290630c85e70b3528d606f921502c527de2b9888a91c71f0446988d18e8a390404b88c98c4a577a445c39b2446487cacc965f0eed222633593c090830d94a60883fa48624ba392c72b28761c9241dc04328a20fcc2e0876e801b0034c294839801a5892407c00d30691ea6006963a8f4f00349ac47a1801a5d723cfc00d2ddd1d3e006970c8e7f0034a6e472f801a579a38fc00d2c911c0600696f08ddf00349f246b5801a513234ec00d0e3d190e00686428d0300343404641801a1ad2315c00d27f1180600695648bdf003432045c7801a1bba2d0c00d29d5081600682048a6b003429a4119801a04622cdc00d0b35008600680208b3f0dcc717457984564cd22a2c035006e171c237928b07be083c41c88d104a25262250c0db0f3d0ff62e585a126d10d5e2ed805f1062578c2cf42e7807e51d2154c03d07d9094e3ab87510b66197a0e2c3152ee906ce02e81b31d163a341548e4e83674c4c15382ab1cad0696b5f8da080471d3c3d080228303020c01c816e809b4c041d7404b8eaa1d44c20403184a600c41738e248063012c02681c51d5200c4781805d1d22169420f81810bca3ce4ad78f12809b00c478182e71c4a107c02e8e91004e3d042e685a50be60f1c0bf87510ea6013475487a726aa06941ab82cf03664e844208f330fca1fac3838701256615f46d8862b11110d5e0188f03083e017474880270b9a16943a9835709421c341fe958525f64bda250c8410e0e34c21fec20f0be6069420f805d1d22009c2e685a5078e05fc3a8870d0e06561441e883f256620dc44f81990c56167c1508f330d364a821abc7510ea636c43848d2e83671d543a885bb0de10136250804a8063012c0d98f23009a00c47959367273e3a2473481eb026e3892018c04b00623c4c21883568267019c9e3403180ba3a442d2804d03663c8c0998f410a9e15141fe8e890af200c473495db0b7a1e2424f9393278e059c7128113004e52622bcc7d9256648cc44d93732b663aa479f81890b8215e2018c05d1d2200c43aa8751033256c415093471e7d0ff60d98f230473140c297404d9d863c4c1738e2504720ff471d82e71c4a08e402e8e911de216c401a81331e82012c0e681e71d523cac2ec85ef08de0134a338e470d4212ac79c45ef82663d0402581cd1d5217640f38f2b04723bc40d98f230eae1d442f784771e6608acabf8667310a16ec74481a5275517be02e8e910b6200d43a8928b1b2a519c107869b0c62199479943fd9e263bc42a78545012e037423c849b16750b9e173804a84733bc402582391e5610ac1abce2505cf079476142399de208e471284251e2508e60f5804a836704cc7a0834f06aa152c28c81b31de208e4744851309da01cc754830b05ba34a421384291e565044712423982663d040d9823904a7094c795423980ba3a44778803500961d543a885cb0e6e109c1ac823925da3cfc734889b057e03b441d803f300e0d5a0d9c51902663d0402e8e910a96094c79585a50366560c44c923305ce3a24289937300e63aa2173c13304a606cc025807105ce38941fe8ea90943073476143fd80ba3a447a08f2b0b4a560c44c92330b9601440a293e9316639a2173c07127ad06ce12981b31e55094e02581e71d8504ce46493e11d1204cc7958f23009607ac09f8e24826723247918133036710b47894133a7c23a2402581331c4a074c754805b00ba3a442d2825303660b3c471425380964f8474488c91e461d4439d8f3f0276534c7344133a7c23a24464813f1e45012e76e81331c4a012c39784a11e56094c1738f0327c2222a173c05d1d221694013841f26aa226c95983fc84a73d042508f2b00961cbc0998e251dba017474882e70c023c0c39f81890bde15e494e8f230b7607dc129827908663ccc79c869d1b4d1cfe02e81f28c031694013841f26aa34b418894608bdf062417384a11e56012c39781331c4a3b742f78579310a17047448ef105ae10ac69642e789423cac025872f1dba017474881331c4a0d1c1aa8f3f058a0a9c6748ccd083e10cc16b81f31e063c8c1738e8889433b740998e250942052479144a1809612844078f408943003476e860100961cbc099805d0eae1d541a3835509420b146748ccd13b20b5416b8ea91d12178cc42859b1e0616dc71f472f9dba1cbc4078f410e6a128479f472f9dba1d443a98f2b0e7a485cbac8f3e80971cbc0258f030bde04cc7128edd027a052474498851e45012e397804b1e560744761404b9dba04cc712804b11150ff61fe81988097173402e8e910b4a04cc712841f0e5e012c76e82ff242e4d540a188991cd24be4076958509ce04ba397c2cf1dba017474881331c4a009c1a7875306aa3aa4181830127c23c0c9d087e5256651c40a48f3f1e460ff428281990f521694795404b9dba017474881331c4a009c1a7875306aa012c167872f0e7e3aa4180812b00e23c0c9d087e5256651c479f87a907fa5e1c795473f8376012a397c34f06aa0c0c037830480973b740998e25009601bc445404b8096))))) (q (q (q (ReplayFast.packedGroup 6 0x641d180d5074a0e1c16781892c3a2784c4480c9133e38f481c811f2fd617649f486c30fce220438a49d9822a62a24e8c4c3064a0c344c889d914121bf41c695cb1042488c4e883a507462ad4b0e89b693a30e349119889151606240c6830b13a2046c55a81731d9a3b8a504ca09156a0e9477285870b321bcc1c695cb1042488cc448a8b0e4229dc8b74a09871e572c4e8882093b32764005801d003202e475f8961021e27e607f8fcc93a3488cb0e8ed1136d15161d3818903165632261d8472f720b540c4818b003a06344e88545144a282430884510892130c18f8319138a278c4fc86fd15463db49a280c3280e1c84a678a2e95470b5450f8ec112ea268c0fd8901031605f41be9685287628ba4fcc189002600641838f1d1e5e0354536454593a2611cbdc8189030e27e418a8321148a1844228844f0892249454e8aa326b643fc88d911f223a51742d884bb0a8a41aa551c187229e441c8a69143028e12ec2d890710a8b298c2a292ac93f32744c2397b90312002c00981870106130c308844f089224944fc8a9c8987611cbdc81890016004c0c3808308a2113c2249135226e440c88c913b0b62176c02f85290a46505426149f9a26a44dc88191192d4a44e24e8d8470016004c9ec49c38ada2742409d72f0dd10b5e77382d686ef25d418a897285af270c18d89e285ab204c194859906ee0e841ce858f0e4e27e40c48aa31cb60b5c16a90be85af0b7416b91189cb744fc16b90ca9547004cc2449f990260ddc1cf839d07420ca455189ef13fa611c00580130a52396c4d08a050b2a163c2c3869913f2184c33a845122c9204e409837707420e7c1ce8a05002600740968121133f26fc009801901aa5364498481386ee267c00e8377073a004c096839f003203541d083870b1e1664393881313fa270c47f80c9063e0ee481d48138312204c064903920860b7481948138e9a249447e88f50e12204a4cfc39d073e26844cf8013003a04b4090839d073e268418883b9217d0f4e08d83d29e8329dc75e43779d860dda79ec70914052a8e19497b886ef062c0c6837706f23cea49bc5870b321bda1bbcf41154626541bb893706e625c4bdd898295473cf47a04a699e862a8c3198a689e8718e43188a5c9e7b0ddc79e8f431ff6061c10a910c9f073fe410a910a9e87002cc3d4f418316063479d4a7794ee2abc4ee86e314f529de53b89cd0dba276279fc42328cd29de36f86e714ed1f262b087c91c813cf6760926522d63cf41de98469e7b0ef42ca85870cc2002c0098e5b2f713cee760835a93af275c54e86df15453ce6492892b0dbe23f279bc5950b0e062c0c392350cbe08da79ac3750016062c0c38019050256a4c344f2f802600740974f2da592271450f97bd141d3c9e32f98689e3f280c4b9960113d93c760c4818d2569262e4c5876d14b93c6e18783b49e33208c468c7c32456234278bc91f019226d2787c15b02f90f4e0c4818d07a5274e00e8013025e06240c688fd138a27744e989e106ca39ac49d96b7133e270c18693449e1b1b4c1564f098ae60e3418d835f0312062cbff97751d32208450189bb1dff0e8cbd44eeb871e3baa77ec38d1dd73baca814efb92aa03fc4e64941820204144a04ef980160064a7696630179253e49b80a3129d3bde26484de9deb002c00c80b92b8648d2779c11b2ef53bb676e92649dd7237c41597fe9dcf0c4418a89c49dcb05543a8838524c93b8e06489b69dbf2084298937c9daf01ecbf64ed58ae63a62769c99112e21b7c4ca4ed1874606240c597a89d9f5ea441042b985720ed24c3c1890316488cc4489871d9a5ea44cd4ecd8e424b62763c3a50746266c4b780c924e129564e586e714a93b1619f83009d7f258404f89908c4718fc3c1833f06964a4c2a186229d771a74969471d8e3a1df275cc1b525953ade05180a1170d2d2e5a58ae315d218bc5764eb59c363e3a007c00f000a02ea757c3ff26b93ab6ba792469d571474b824ea59c4e05da751c55f01426232750c65d2c093a7e3a5855910013a762af810112a60f5c3e387c510ae21a4241853d09bd3a6e1c598269d330e34b19964c9d2f2084bff4e958c72395a746d223243e5764acc95330a92030c745c66b096139ee2ab97389cdb0324734c11b02e515ee2bd8e2c9c330324b1c4d4fad2212cc69ec11b18eb19ac9b0457b9a9a39a46a78d3d070a2c8c2b3817b1a3e54fca1086d30b7639b41b08c192b8634d42bd8c751aa25cc46a2852d1a560f5c25c91b698eb155c4fc8a591c320e9c63a4e6d8da60c841c6851913f258c41d88d45104220942969223243e1eec3ca8d2b0e8601ec37e8153020a332c3768e6d1aa21e7c3be4e6dab3254cc061866b0e7d39a66a6817b1a3e0d9469e904b11be20ac1908ee09ccb1b8c2704e618e3a1c5c2cd4e5f8a8215da72bc36529ea0eca727c56d0cba02dca004aadaa9e2ab48644e3f87fe1442068c20301560344a974e358a520c84c5e494d86c625343744e33aea205da716c5670aed38664fc85351a3e0c84294838d01923864b2690c90a6e35147168d2b1c5f14b47104e2d87ae12e403d84dd01c61ed44374e1981920e343e992230ffa20841d695cb06623064124866b1c3138ae1bf876a9c3338641c3838313f21df437e85652526191c08c871d1566351270cc9f9070629662b2878114b2) (ReplayFast.packedGroup 6 0x24de4a78ee50c420eac1d48325126e2506a10894e8c43253c1c285652842545c4a08dfb1e3a1a6ca768ef92cc61ab4358897502de283cadc80a304f20624005801d030e268c35380c91f923ef47e38fbf1f863f142ea86209e3b37ec512894f1dca3c744a08dfb143e28944a7951728420e1477285650026268c14286a701925ad41158a2f02de0e944f192a30632048481a8f2f857e0caa6fdc17b129d25064a7817b129e0e146fd8ef90aca250278ec3a7074628bc50cd4af13c5250650f8013003a25044cf80b70aee14b45078a19025e12ec09190c29bf7253c1c2818b030e08bc4a0494f9dea4f746fd89451e3a3fec9ee8dfb128a3c744a78a1f1dea3cbcae18a0f0976407a797cef527ba253c6fd89451e3a3cbc51287510b2a161c33182851e820dfc3b289c5205a1b8c5094f419c72499412b825527813cbe2b285870b321d9c7a092929e3b027c05089752b86283a755c397134537ee0c5875106f2063477a8f1d07760d6c2a883dd129e15942bb8f2f04ee126c35393791bf5253e77a894f05063c724a7d4ed1dea3aac7a1894f27ba161c005801d0b32251451289c50dee045c50981090dc63f62755cef5031a061c1bf983f058605f41e08f1c929f3aac4a74f438aca161c2cc86510dee1d9a7a0c37f0ded3cf61c7838b137d3bfe00580130106298e22384b2949b0d8c5264a5d871a58da4e5c1890316272c5078a6f14ba298c1af97af071a5a9c4108eff13513cbe2ca85872aa209f43314f1d8316061c1bc822f05a93bee554857b0e122a72773c9a31202287cb538a2e9dc7032492e4ed181920ae2763c3630abe058275fc67526c13a9e9ee89c48dcb06241ba83bb1d523a9c93246d98dca1b642be4eb9831a061c1bd82c295270c845494a7b957229ecae84eab813e02844be4e6d935203244854e5b831a061c9ea4e3d89962a3a705c3251d712abe0c6818715470b143f082c295270c544fe4a8b951652cc4fe4a7b9e7a2aba522c8212446487c2614a3986ca0c7451c882c93f3433416e917293df1844b4e49838b0e166419286f292cb148c386874292c30484755491986c6382a261d5992eda54ca176cfb121e204dc85542bd85aa05f40a584c312c20c9447f88f505aa240417686d3057a24ac49788211046488c91598950a624b9a15ec2d5029624042618961064a23fc1c4892505da0af415f88f506c20c342b6891102de14a41d68821244623fc009801d025a0484afc90c5123214b477c899e92c324dc176495593ee20822b4c5692f590bb60a582ed1249250e4ee810514f50bb64aa82ed0296130c186838d12221ecca10892a8fcf048415946f18a46294a176c14b05aa2402159c5293179096e120911c8297130c18682d505da1f9c4a086f1057e052c0be825b12e6260c42094211329096e16a817d061a052c15f80fb1d82062c4a1838904b6208441292230f7625943a982b3074e2584b0189aa92cb163c2cc87272dca2a044b0c5290242053a4a1c9ef071a1ecca108a0282bb027c0ae414b81f626444fe836104b60e244108823104a488c3e187bb1286059c4fe8013003a04b40908fdd029605ca4a1cebf02ba2582378c94109860bb418689650de226444fe825b1042209491187bb13fa004c00e812d024257e48629871151614b452246f19d821bc43a887e706fe49941c3894109860bb4186800b002600644fc897313de572c410882324461f0cb7e89430ada05bc05e988913e611944fb8a05074e388406a955493f33b0437887e706fe06340c382cb0da625944a084c305da0c34005801912aa15b40b780bd119a1c34384856d0ea24994009801d0b32006409689f9074e545cb3180d50922267c2a98a099d5e13524fcca99024243142969663133d23363a188cd0769255616a817c8de3250426187e705da0c342c38599031a061c37882cb06fa25544c88973132a21044c14955ac4625524b2c94109861f9c176830d0b0e16640c681870a3227e41da88230f86388437882cb06fa25564aa95c9128625844b283890f6525564aa95ef14f527e64c885291305274628c8e20939b11540f58452933f163c2c381890016004c0c380830c2607c24c3c37d3151250626187e705da0b54512898705aa3b044f1894101f60c340c583930242053c3db92232d2a05cc51780c90ea6268c1d382b292830b544f18a250b0e004c00e8599031a061c0be812d06fa048416586f11dca2504a578a2e92830b540098019074e268c06a94d88fcf0bb426182d506550bb6261832505da25043f349878a52284a4a0c2d5002600644a083a301aa59bc4d1494185aa271451285870b323b9451486f30dbe45c23f3c2d5138a25d4005801d003202e44a2810f013e27e2176c4c3064a0bb44e842ef92823bea176c2d502fa0c342c380130b3200641768ee5026a1bcc1c683ad10420bbc769898701aa25bc2ecc0c920810bbe16a817d1dca04d476085870b321bcc1c683ad1042488c177816b1e824992177c38d05de27743d989cc85df0e340c4818d030e0bbcc448f0915262ae43908ecd061639b44dd42ef8dbe3e0c92242ed861a004c00c838705da0bbc1d283a31d8e572c06a88211046488c90f85d920860324ae889be8bb3004c00c83a301aa0e9400585d9137e486ca9989b10cd64f049f980bd13520ffc0518083134e01ec7a345d98026)) (q (ReplayFast.packedGroup 6 0x2c00c81fb049219ac9e08667017a09524a7c0c1050a20e62cc85870b2a163c99280130eba199c41c425584aa28a455c98391da90956a9e82551276500453748898b32161c2ca858f264a002c00c80b927ba24044ba89a3128a032404f8fca90731a2486f9357253e4b44359475d8d124f02353c93b12dd188636f91628427084c1c3833f01821d74353892b11ea240447d89310e960d940fd83b30c420e9441088fd295a23fa3aec0c104f20e9c1d18a2f15722aa44cd8a0502423b7a353c38701820a14353875d30720ecc41087fb107226fc55c899b2c0207ec0648a6f1112092241cd839070e0ecc411922b10421a9c1a783a50d124f0478f8839137626540fd8e99019214ec16c4839907225bcb0089a8907360e40aa894f12fa157441c8ed32d15253e3a5960103f639b416c475d945225d451789a30d1254f412ad3c1141d084e10980c1145225d41b7875d04f2095412b8a1f129e5a549e087cf2cb2283a3aec975018228a4480828513461a9ca9e8a0f0ad64f042c386ad0d5e50f43ae984e8427084c0609839070e0ecc4108771031204241d4475da6124d72084d21f244615cc084817684270304c1c83870766208490f92230e9a16542c38189030e09e41d186610eba265450185732b8e05dcae882db05ba205c8808213224d1d7612b825504f20304c1c83870766208c915833f2782262c3ae95290c6225f2772c3bb077e3bb241cc00b0316004c0c6818700320df441c82c5070e57fa726c37b287537e63dd94389363046cba44621831a061c1628aaf0da623bc0aa89110ab21884c2f8387265a24c2310c3650766208c915904b1249045e0c58187070208da084d4f92ba103060a580c1077624044928321067e0624005801d076a2084911921f0aca05f408483a5126227ccae8977b123e1bf408d94211df226c4183410981820eec0a58901124a0c841da882102fa15949118387067e0624009801d11fe04b4b4a8121126205cca1083a72526436c85e88fb0656090415f90f913861ab4c0040c181820f04772817c818303040a58ee511de04241df837f120223f41da88230f865e4c48841098ea2499476c80c182963b944778751061a0304480827706f209f447d926511ea0e5c0fd836d0c4223f4477800b003a061c48881172f2604246fc87c12a623932310c00b2b021882060c30d1dca052c0c4800b031a0eac7ee862101822494180831711fd3f76480831b11f93f660cf970080ab1aec30c86bc807707d401d81ee8007015404280029fab0a64a9d4fd18b22198a250c41909413f3e2ad810909c13f2692688a30a21212e31c884a9f8f09d49314fc59f8a107c20c91f09f8b477421891d49f870e14c3b47dd8b6a16cc3b3463d88f616ac0cb87dd0c793b7e1c697531dbe628a7c3d07f026e3e1a3d3c3a30f4d25861c9896092d30d7c4b449538ab6254a706c1091c19386e20e8e1a9c0f108c7034fbf81863d327dec6ab303d3e0e1ba96f48b270e742c942c1882e0b025d7c57b175d006e1a3801a9d2301747484211842a0842168c24105a11c7e058871e85b30e4416c4f478ea259aa7a1c75130410b861a482e09e830cbcade4f1d86f254aa78bc15728a91e9ebb187a69dcf0e2caa64353b08657aa14ac353052922161af88849d570c64a5842b180ba0ac2370c39d0dc137ee1c996a08e030e943804a9d9cc21e0254cc29b0da12a4e10197e893cf0e0c4f34a8b831606343a983a106b529b63a897e2949f025c05b8e751289284ebdd8a12948b0e9c1ad475d831a061c3ae97fd0da615741628a549433291477049fd864a28624f9c321295e23fc1d188fb13db48c4a9a49e78ca661a24e8ceab1dcd269e2a484a50a1d26461b08e9892e7156c084831d1299253e1c389e307460e94773493786d25702310c18d030e4f3a0a5c565129e3b941c2893729da3be40b794212a2e18841d1899102961a9c35889731dfe15da4b9c189001600740c389a68c43253c1c289372cc61594a76951728423be40b786211dca0624005801d030e25ccaa286a71322052c3588e211dfe269e9ca81f293231ab40a54973803a004c09683ab075225cc502899b14de048405182791fb925ce549899113da25cc05182791ff52646a57977506c2264249bc621129e3b9449b83a7074626842bd8a9d295e2aa24d0c01d00260e8c0968599074e163c3938a93070e0ed441088252446487c3dd89a1134e1a1c1da88271092208490f92232a6649c4b4a866b018627f44f393f3097a17e4295807b08770fd421d49a795165cc4a5789f28d0f14b434349a18b32163c3938ab5140a0484afc81731532030cb6a8a4f0a5a25061ff8a6c926f0074009894f1dca24dc1d2812d0d4e25042bd81211e2e40da4a0c94f126e545c31286211dca0e9454986a7075625041c28565076a208441392230f2e268433586a5097612f44d380c9001600748229049300226c69ca816e934f26a44d398891d5e26c24d0c01d002604b454986a7075606244e8832b057e05bcc0090cd0b0a26824e8c1892252467482490db0482268609089a0926f18844a086d3129e3b941c389b7064224dc37e89d1119924de31083ab129e3b941c389b706420ea40c489371bf60c1a779caa90ae63c5c15c4dfb82360ed441092231bf658bc4df4dfb876a20849118ef2936f2a7455a96a7136d) (q (ReplayFast.packedGroup 6 0x1cba16ac00b0e3d0b460058700857b002c377425580161a72109c00b1e8d06ce00586428363002c340418d801619020c5c00b0c5506260058600830f002c2f7414b8016171a08cc00b0b41043e00588928183002c29a405b80160462010c00b0b35007600580208033016c9d1401385fa1daa005c0c1057a062c009801d031a061c005814b13ce0e0c1178ec114da00644808925123e27cc4988839025a5e0447f401982f63bd2005c0c1057a0624005817b1e69002e2c3859900321bcc06082bd0b2a163c0d88a25145227142d5831f1d7a44f4195800b05a224041d189a3264a1762005c0c100160074109810f01fe41e20d8c0190312030415e93dd07020954c3486250a8a06cc0d88ab883670b5492181b285ab5ff497e855d14a906c64958f0913b900660c480c1057a062c0c68187243a0dec312865503620c3419282d505961b4c00c82ef076a2084411921f24564bf453d42ef865228944fe8a2e8033030415e8189030e062c90e865524b2006400580bb03620ca42a242d581820af40c59259001600749c141b18316030415e92590032223c75c418981820af4107858f0b0e06240c381b10dca0bbc0f8861308160b540c4818701820bbc0f682bd03621b949ee83d285df030415e81b10dca4f7435382ef07a70ca41e946e5818216542c38381016e3c9a177c0c10362267c20582bd041e0b56005801901764f7423783d306ea61a424b82ee8363030415e818b030e0b5492c822f070206c2353c0c1057a163c2c381890316061c0f78613089e112435382d5045e0e040be46a78b1e161c0608189030e07bc309840b057a16540c586a70dca48d432f945a8dcb030415e820f08de02dc17746a78b1e161c0608187057a16540c58599243a3ae432f816727ba0f4cbaf932526b915163728a25018215144d18753057a062c0c381550702159c1688901045e20e42bb83870192059c4f185190d4e048418c80752b3a05ca372c0c10a8a0af42ca858f0b0e062c2cc818727ba05541c08567264a08bc2bb81670d4e1a2477f46a7907203042c381890b3206340c381ed2d860caa1ccc399245d16ae51286df13890f4e480814b128a16ac50f8901029628a44a280c10316061c1e9978f24b248745078625149d16ae5148a1313890bbe2c385990de6002c00e810f030e0bbc53b90692516424216ac0c10316061c9e482d486ef4b9c912921285af0d343c1421581525914af04213a7ba2512108c1151385045e2ae8e568183030413c811683670ed4b93831b13c106c69ee8a29128a284c75340c18182303c08b40c1818208440d88a2f15720e341b283b3104648ac54094c1156906c608b82710182084408b823b0b2a161c0c48661036607940f3821300623a447548f331c4a3cac20585ab00a206c43518f1284270c341e9821307460cac10a89fd144908562b983a3070e60e41d98821243e1dd477d81c5134223fa109c3d302aa161c2ca86610b1e002c0c580130b32063400c86b5101e0d740b582130312062cbd4839b1042234cba98a292bbe3cb2109c189031625d4bd486f88367030410883d302aa161c2ca8661022e163c005818b002616640c681870032084c0d986b5101e05a40b586f305ae421c8cf910f2006466c155821512e10b5e0c695cd05ad06ce1a385870b2a19847998e911dba00c42a783d30ace06340c3837714d2085471d85770932059c296804b058606cc4e94377831a57341bb43d3a7ba25144ba8a1f120257b4514421184ee045e108827d01820f4c37286a70422045c4e846e58d4e0f4c10880c1022e23d437288ef134523d6353821104fa278a477c0c104220f4c35381170dca240406486a70b32161c2ca858f264a004c00e812d2db91b96009801d07820efc54586e5025a3b641698e84822f0e3408b892b1376280c0648889a4260484b1c4117871a0d9408b85310ab2244474c89aa822f0d941d9882324564f7472b91630c4a1b4c08b8167016e396c4eb952914a91a9e1678211041e03040c481870d4e07944c1832503ce29dc8998fb9240e445c2d285cf152d20e63a983a524c91a9e0c48013003a063435383a506020c0c390812e8d4f16642c385950b1e4c941e9821101821a64353817b13a23cf49e0865f022e059c75c8839136e272c1908ef32336421c3178942907324ac47d891f12163ce41b295d30ec51a9e2ca858f07a61a642cc8587264a084406093dd13a20efc9e08f3687a709fc10842d182aa0e049324255816e195408b4211818216542c7858703121664992825507820eec1df86a7107224ac47a88fb0e960dbc1cb821115163b9493289311d520b4412088ff07a64d82108c74b11ea002c0c3801902aa3a3c76c80b911de38e4557821111f920e612a83bf077603040058019107222249328155017224f471c488992de26ec2ca858705061984bb889b4907316642c385950b1e4c9412a83bb077e0324353ce451c8e499212ac2850b32161c2ca858f264a030412a892b11ea240447d92e51042208c915876d12161d744fb893084ab030412a8975132a1a9c4a7899a84ab0a14060897d1072268c06483971112159c2cc85870b2a163c9928a2f2b321fdc12a497d818222242b39839129e0e341d9882124461fec4be80c9137626fcb0089f7135125f62cc85870b2a163c99282552b3226fa12ac5950b0e) (ReplayFast.packedGroup 6 0x4dc21c48ff88de0ce41e285570aba28dc53e9517308646dc25c891290070ce42b9874d08de0f141e583c91006208491188052d2a155c2ae89f114f229f4190951730862146192917c90070e3c24088030aae157453a8a7914fa0c84a7683b106c22612401c573071e1d3424083cb0792201439f853f11a62394ae8880314ea29e419088ff076229f41b094ed1309200e1e483cb100a2194428837d0ace146419c83c509ba137c36980fb0272261c40180970ed624b424184b91495200e1e583c90aba551c4c14481937e0e342b984810aae0ce45018a37122601ecb5a90e9135a030c40188212446487cbbd96952a66574408d89f113d319ac37e979e90074cc453c4481878a26fc3a683c9079615cc4028851141e12043128821100627a42b2838d07660d74949480387960f2440149e98672292c25b83c5236e24b419c8a4b00f60f1c8ea941b1f5926fe50789bf143e27a41e283c7156217e4514c3210a5610d4be6884c943f283c50f93dc944b14ac21a4a1f870a0ce41e294212ac246da509c48110bb217426e49e9941e26fc9ee833914a2292c19c83850ace4a4c31288ef13d20f141e48a130902155c51b4a1390b620ac1da8317148d26fe1e283c9137d283e19c8a02912715c444992dd311128162938956940712dc25d89069053041453f481f903e20a23edc3c507921f6a4cdc625133527f61a683450b8d27ce53e852713c5279e1d385c693c7259c4e98a7c937f0d942ae89be93c3079c0f2845c93bb274c53c49d78dc62a3a4e9c3c50796272a4e8c3c50796244c4e5c55b020227ecb7e49c590464b924dfc62f29e254a24ddc3170f6526de2b0855b14f926d639f887309e126ae2b083c5079604044fd95ce935353a4b7d49a3878a0f2c49449a192060304499499f870a171a452c3c5079259842af88a4932727dc41081a31ce64cc44b18e4f1325262e2b9839b2192147c4c5499b90a612024cac6d32e35253e19086e88673253c2b283390aed25f61e583c90abe0284a3d494f929e0ce44ca83c5079638b44be8a7312ba156408095cf0f8a21a426f8529151925f63a5897512ae15844be8a7892eb15c41e583c90a3e3a7c4ba494f867226543a585770a8215541ff85110236253c1cd85730a7d253e19c894f15060ce42bb83ff249a030c2a085110236159c2aa8995078e266c4b1852923b5266e1e283cb0202573c3e087c5244621a40b984df072e14a44dc8c0f156d206e3a583cb079220143e095cf12c614a440d453f87960f2429f87d702ed265619c85770ac6159c53e8a6b12ce24b40808555078a0f2cb7687c510d2137c2948ab0925724ac0618179299e1f5437e88eb2dce0ffc4c8d3c32d89262e3e888751125260e1b28ee092fb0f2c1e485710a4620044bac873112525c619087b292df0c849e6493f91e25934607893e929f0ffc2bb8c0f25d215047e448038aba18bc401494587960f2429f87d70f9605e406c8162928715842ae8950927b18bc72047db8c5e1f6a498c3c507961b742ac9311209524ae1ff8d4e923f1c341c9812721d523fe1b2838d314923ee2ac881a867314b428c83c5079623ec43388c10ae2224c43d87d731120ce447f8911123e030449289470ab624a608084de924b15c4449887b0fae0e142e383872191247e1e28ab714620f74369971b02f625aa488c571112621ec3eb82c8921705ec4a898a112bd23fe19c852d11f6219c46085190ae2224c43d87d73112048c50a80c12ef62a0a19cc52d11f6219c46085190ae2224c43d87d731120ce447f8a7d142a1584480c17b12ad23fe1e583c91d3e156c515817b12cd0ce62b8889310f61f5c39f83392191230628c83c5079629cc54688c1152a23f636e855909b9230646085310aae156c52d895d070a05ec50d8321123623f454d85c72b860e9c4c48991136523f61c695c313122554ae548fb8a5a1464411887311f614c44498a73151a156c4ae817b2662286a47dc7cf0a5a14641e283cb11f615cc2b88a9b14e62a3447e8a950dba137443488d92096286ca5e817b12b923f646080c110de303c50d87cb13665bf41c6895d070a171c48d83a501923f9c4fa48fb90e61f3c28c83cb0792224c5398a8d10362a54460886510de20143e5874d1536030450d96fd25ce25744fa88f5870a23be1d285c6918314641e283cb09ba137c36981012842257240dc3c507960f243a586dd296e206a449c3cb078e048c278488f8da60f72272c373263d138e271853309c901361c7874d03f60d84026483984060d0414c82311f8e010400e480f874606d41338a1906a20c34ae647a997aa615c6e747a181423b8cb26479fabee59d23a7d4c52d62230239fc3c907962002397c88b10411c7e1fa935c8e1f0e8caa4470186be03fcb3f46f98c8a0082379c311062a3372377c06d249d113e01e844f250101f601f807c8dcb09c47b646a786ca1d2c1c6831505b24f3234ec55f11ad1a0627684e9219d045e31781168c87433c86c84e921a5190632080ff020a2efa320cb9b02023392315c6192f05002e0058a9c8c03002c75d45fd801629022f7c00b154117660058e608b8f002c52c45ab801624a22d0c00b0e1d0036005800c8b37002cc3a45998016585a2cac00b0f51163e0058f428b0f002c2fe454580161e8229ac00b0f3d0f4e005874e85fb002c39f42ef8016)))) (q (q (ReplayFast.packedGroup 6 0x25da3edc43906721f6c50547bf886a10e448184390672282c25c84bd14220a5c51044359032001421c8481142a289c19c8a0b0a320f143df8a2b086a251ca1083851206558403d8f9110874f1c9e589c2903310e42408a15144e0ce45058519078a0f1c3df8a2b086a251ca8b890329f601ec8d18f910fff101c041443588720ce450583c507960f1c2ad810109be21ac43788490f9610d419e85f912ee53b451047bf88720ce450583c50796156436e87ff09b914fe064904c890310e4240853f0f7e28c440c8a14903f0e4409089f2903310e419c8a0b120601ec2938437181e21344d287b52d1d1ffe4358849086e240a29fc481087214fc96f8a108fb712f4481453f890210e419c853f14151efe21c83390902282c96f8a110a7e120421c8903090210e496f8a110e9a0ce450583cb079215cc3df8437108620142ab8a148f7f10e419c8a0b0a4e285229fc4b9120512060bd8993067212043ed88930f7e0f2c1e4855f0ffe1d2c4e489330ae60e6c402853f0f82250c8f547ff8abe0f2c1e487ff126624b4490874d2aa253b42b98625103e23da3ffc55f078a0f2c1e480a10906216c42b87cb2b822064710857315751f6e240899306721ffc2af87db120e215452580c12aa22944312897c920f11bc1e283cb079224b449895510e9a15cc312947890ab157c1e283cb07920284241885510b6215c42387cb2b8220642b989071562030455b4907878a0f1c2fc8a248fff0ce43dfc94b11e201ec50287be8903264c19c8a030902157c48384b9147e5c3c2bb85650ffd241e4c9855f0672280c1e283cb120e24842bb970f0a82244c49981010a4e576443284de8fff12e45258a510ffe15cc1cd837112891206240894a92fb1d342b9897c91270ce444989d32e1e24824e9c4b92e1e28fa449c0c108de224cb878aa51242257c4e4c3c50792281a4dac1f3078207c24c9c33925be28cc486807b149e1efa4a1c13b248d24c621c8339121a23c44d08a030fb624b2449c94312ce157c535485987960f1c4da47af90b2138a39fc6e309c510e649889c911260ce421c8a330e7e146450f95c30d360eac1e287af13a6264c52847af91260ce428c87ae93a70e14a1089e72ac20a148a549c9867210e44498a330ac61cfc51f89310a320f2c51b8a1f0ca24b6c3b3951706fe1b4c4a58a8f139124c6449833908724b7c51948938872224c52b843911261cfc19c83c50a4a24c4535832113a62544486951700f6610c8a5917d03ca3e6a449c8930756283c0be815525be11942b18339078a0f1c018947f0aa655549f891ab099e1a3417796bd0b6e3f147d24a0f867223fe29792de918311942b18c0f0eba5974c2592ad28264ed2449c4650ac6283c1c683ab06720f1c01892df0a3223fcae1898d2ea6208441189f710ce2aac60789fd050a154c44988c109f6454a514c9f711c5283e39f84390d3617e450789dd097a29044864a0f8e7e28a42958e21141d291e4aa81a294531cfc2fc83c5078e12f45144a4194820f141e393f123ba46ac2ee8886948311942ba8339078a2904a1e91c30b6617843094a418aea0ce401893af1e5254924eec3c5078e47548db93af23e126e654a85211495249e96e84f08e7f10e4532873f0ac6278c28c833914822774493815508ca0a5c55889b927e200c4a3f49b98d121a3455b893b137129064f1851911262a3214bc4650ac61944b9182970ece010c9bb473f924e1cfc21c833925be290239fc339148e249c28c8a9f097a01ec21b873f109a211c04b87b5115e038c0618a552bbe4f04312960694ab10e45324a4194662904527c52714ad290621c8339146601ec3dfc3c5078e1efa3d7c7af146d28be018855293ff4dac9ae49f381923d8c07144398872278e2bb856727b926b628f8a3a9337149c2908a72914b1e24a4898a8903f02a4a3d47bf9f6246fca0d91da890312e4478443988720ce42974437878a0f1c03d8436887310e428c8339078a0f1c1e4848114a22adc541893300f612e42ab89d3126210dc4b58abb108a266ca8b44818902146419c87bf135a277440f88a513a624e625c8a36903f0ce44ab894b126212e44f1873f29da028c49c47bf89024ba428c8339078a0f1c40d8a0f0f7e291c55889ff00f612e41b28389062a10dc40f83ac8f7f146423784811036283c4f992e907560ce41e283c70642287c03d84b9086e21343df8ed701f6261cc54832b067e45fc2808780943f292c4988a36941f249c4898931125927ce19c94910d12159c0aa95450ea60ce41e283c70efa141428084fd21ba154c9de84b321125af409b8f8e90375084a8b85bb0c7e176494f44818a32120419c83c507960f1c51f8a7511fe248440d807b0aae508425c86d3086e1374433884493bb27744b1481b9036257a4f8c5731009276e1f683eb000a61fa4e8c07b14fd273e1f59843137f17043b349ad93a223c247fca9f14ea24c4552481b93a629d2401c339147e292ca76897a8f5f274c4a5473f80f60f141e380e5086e211c3d744398ae61d3428c83cb079210e439f855f13ba2014410894e8e7f15cc1c7874d09020ce41e583c912be252c4ab89630aae206c190880513e62084a7683b106c224e221cc3390ae60e3c3a68519078a0f2c1e383c9100623fc402873f0a7e2084421886511ca5ffcae889cf13b6272426e84df0e62) (q (ReplayFast.packedGroup 6 0x224ebca888f82f62b3a42ec32905260e74b6b82eb29c206f49e9484d82422c82397c293064a573207ec20307464924b54961f003607040d9408796c61cbc07e884d166221740438b6090d7080c1388ea0810f0e142b68751161e05544358aa716ba0c6c043486baa2e50842dd857307362c3c1af83b31042487c3bb866b0eea488cacc80c310d627dc43bc66308d612c2437c40900221352435cb5f0e125564590485d961e2cc41cd835f07662084411922b13ee2d242ae882d16bd21663b68855a7822d223c8cb21020f04c4bc040fd82c21cbc587823b16c60e6c48b8acf06d2213459883b31042208c91187c32ef656644fb8b490abe3b1cc3580fd020e000a36cc16106d20ecc41187c30ac2458c72b8745248e185404287910db121363978b6316be2c3c16f937b164120eebc98b528e5f2d8c2b9839b0e5e05541be856710762d843a88b5f295e2c841d1829324924e9c1ad8ae703f208240bd8b3126620c841b08821104649c4bb38ea5243e1fc4061866b02361dd437e9267038206fc006814b0b2a1894165818f2f1120ee1cd817b16625c9c1b281c510422c841d1829321760c3441d8b5e8e5f2d8c2b9839b159e2134573836d10aa2cc4c1397530e5e2d2242acb5f16a652bcb7d8b210f860802426c16104760e6c48b884d16620d8c1d988211046488c3e1977b2b3221544fb8b491d8e0294073800290ab61ac2ad8b52909b09ccbaf80cf86462d7ca578b20810f27b457e82030ae61d341c6820f24e20ddc1da8b21104249241d19223243e2c3c1ad977b0eee0d7c143811f0cda205c04380ce908b0e044228b6111de279ca108b2115fa545c0988121062a3a1c86d98bf219a2c3c11582bf315121165af838d064220ee3d98b5284031f3c47295d12ef61bf408d82ea819f080406748198706570c1f598430ed317043b448038b820faa005c68f00151c661d287190efd1f6e267962884271d4c3c182d7067e084c2a9861b25251efe144831324d5188e33e86228f5f0e2cb1b473f81f6270a2b7c56f2ecd13e6ba984838212208221bc3ff0eee1dd433586fd13210f2e1c284372ac20f2c4e140ad815a02cc00e44818b6a16cc7e1443983f60e6221bc04728fa53ec7e14435837a00821e5d4511f850f26a3b8516878f0d7c37187af076104260da8108878b3d041714339870a15b441d89c3008e56e41f985bd1f850cce1af8105063629fa0bac1050e7d0586199817502c205ec21a8339078a25744c5896a867305d41998339133626b21e2c3c702ea156c21b83c507960f243a6880510ca24a21e3c437086a0ccc54d8123078d10de21a83330ae615c454d443582c205ec24043c782ea156c0b083c507960f1c278885910e61d2c4338abb111e13720b0c175066610e450d83391416146c1e283cb086a251c2ad810109be219443792230f96058419690c8886b05d4199843914360ce4505851b131625d45188925145505d621c8a15086a0ccc19c83cb078e05ec2408a9b14a224cc2b881230a4213c443b887b10921f5c21b81752c1612e425e80c3138229c4bb98aaa8903606437e80c106660ce41e58481152a26e409190eb072e303c4de4481a5c60ccc19c84811476257448d856100f65c3c34b8a87136612f4064881f1392235cb5c89f514b6262404b82d10cb6577a240d8190dfa15c43a583cb078e0f2409184f910e621ec40087d70ac224fa21ac333067229cc51b899b12210cce24187bf0abe10d4240851908720f141e583c91226040426f886510de1f2cae796fb125a0ccc4f889a08f7f120c21a84810a320f141e5890d1226156c08084df10de1f2cae7833d125a570c47b4483886a1f6c4784435886a120428c87bf100621742418a57086e211443388551125120e42e8803086a120428c8819086e21144298901078a0f24050855f0905206640184350902146440c88fb10d605ec42a8967109a258a47dc85d1006120428c8849086d217640187bf086a120428c8339146628dc40c88fd149520662ab8435090214641e283cb079255441ee86250da6284a401c7bf0672200c40c8a33140628fa40cc4b9097a297a401c3390f7e206421a869b11f6200c25c8a6b02f653b44a8897f10aa53a419e48038f7e10d4240851906720f141e583c91466292c40185572aa20f7405186250da6217424448fb867212043df8819086a146447d88fd935605ec4a548fb867212043df8819086a146425c89ab112705ec4a848199272295a3dfc43506721efc51b8819097a29d40bd970f3142255c5418a2914f9206619c87bf146e29e440c8a750bf2277240cc4810a320ce43df8a37086e21143e18435314229f40bd8957136e1d14aae8097130a1954aef47bf8902146440c89ab1032215443787cb10d62124240851906721efc5258437097a5e4c19e8953154a277c4cb80972cad1efe43787cb10d6212440c84350902146419c98a12b860cf44bd87bf086d21562ad84810a32268a40cc7db08de10d424085190672258c4a58819086e21144238867115e21344b3955112161894b8b484d878a0f2c47e481986721f6c4a5848112c610d428c84bd12be5c3cc50896b12ce15cc47d47db82f610d23dfc98d097a25ea21ac4810a3210e419c83c50796282c5138a15086a1efc51585590dba137443488d90fb6288448184b9135628444a39831312a) (ReplayFast.packedGroup 6 0x4a9c469952906d62e84194975e91e34b8c607866b1722236e06488ad8c5e12ec45686a506620cb491648bdaa8a320c064839702e60484b3283a51a3922d605084b90a4e3a72402c465287a154c1ea8ef68f2301ecbf9475d87260484360c101314d137603b817c899b01ecb8c447180f617e445a407782f601da081d25d2b3101de26e807708e22164611836f2a8a360cbb980c32b321f3c91581031afd11c626e847100ed1226c2594fa88e360c4611836f0ace05546bf80fd1b0627dc4698103a98235ca07ec4650ea64a7c3ae85530d960226c0584d480ef137403b8161010e55146c185731ad215743a5868d0112308c3b686390146234c46d9223243e1fd442b977b2b3254ccae8811d023e030c06285d10962117c2448805043622fc36081fd12110226aa28d831ad215740aa838104ea080c3c88d7f11a620b4a578cd901fa347203bc4dd1ad205846bf8087190654f461180c90aba285c3a588bd1b0615ccb0e94af299e1f3c3e987d51a3a1bfc3828867245623ac41695330cee23c447d875f0eb60cc431a847108ee11ec43f8801011201dc6b981610a52138c26681030f1901de3d880c900ee037a47dc6dd1ae523c60b08cd9052654f4611855d142e0c940cd94e122261b4c3ad86352af922f63448783074a04c468e812121da12e46ae827f13dd137626e88bd1afa23ec6078d8313ee234c47848fb8c4a18c4b498c2291e335cc2ac95030ec233641b7821f184602dcb07969301a24ab42ca94fb01a623a6201935c917b35fc6be8d690c5e021c25d8d73112b1b748fa938123ed223e03d84bd103d13766be888f1ad2021c64196b51b061d4c2b3815508ca154c2648d7f1ae6156429486dd117a308c0fd9895112a236404b8869255a0f5426e48bd8ab2583cb4980fb0c4a3f04270488f810e320c6bf855d097618bc4478d729127032407087ab0f5a488c42994bf2c99223e1cb80c90a521b743ad88d311b2236c91188690f6259340b980e30a6e217609b84e090b309d45494855871632d2426d67d049121161c581fb2bd2572a41dcde52d7e374241cd61f0e4920766f696bf1bad18ee31d943c8c6f18dc5f147ed84fa530a3d2c3152c311e4691192a72d2a0e8c68e478b996a3a646c146d998a62fe449d8c228c6f20b45d044d7864623c216dd61d2d2a31ca16cc1312f023522148ccb32d6a379a122c1211a8d08669bd8218847f0e6c3a6961d019207eca6786fd2e5508666f594af1a91085e29486dd294a52f20c9c319297106460d9883882e30e0c2e340e98c720852067d7ef25cd033600484d48197041473240a786f6066c1498aa2810f033406580a7010e03044228b30819b029c0658383010e2b3c06088ef16622c845af88f310461f0cb7e8b528197029c04380cb019a2b3a065c0cb16c1033642280cc81972d7cb5f8b52814f021c57380a7019e2cc41c6836101962d841c280e90a7623bc4f394212a2e2c8457e862503f63b9cba980971042270c40b82d9051205c40988b0f062a0afc86d40e9814e032c5b08385019e2cc404388ef06ee2c82065cae7019e2cc41b0838d010e1d2c065853131462d7434495450f062bf41d281fb25ca2c8472b882105b218e4061875d1691032e57380cf16620e340658b5d314615645a940cb819e2cc457380872a8a2bf497280cb104644245a440cf82f6029e0be80a70182021a053cacf15ce021c5b08561147a2d240538b31071a628c5ae954511a2271457e40cb871a021c97288212446431c3ae40a7959e2b9c5b08a3d1692021c2b192e32e1e1a3c5ae86311cea025c40e95de810f2d8c0438afd01962d74a9a88ed1056029c0bd8b3126622d7a053cb63010e2bf40658b5d2a6a23b4415839b159e029cbe08b30814f2b3c5b1808715fa032c5ae953511ca1f0c053883b161d029e5b1808715fa032c5ae867526c2046c053827d10ba1e42066c17b1661032e05380cb29da2d82065c161014e2d8c0438afd0ae60e6c3a6891701962cc4b9395d306ca20844119223243e5decacc87750eee03342e8823f0cee0b6c3f680e90d86033c567983116921574bfe968b0b4e20dc2be88bd0f4a20b438940cf82c248e472086d90b4e5d0a065c88f010e2bf45b1857307360dc40679223243e56643bb823f01960b6c59040cf814e0a041ba8b630f82234c3a29247112648e4720809701f62c3c3698625019e594411a40cb96be032c4068b0e8197033c47840a782c22d8c0438afd0ae60e6c3a6891715ce07ec1228b3106c25d4c41088232446487c40b82db0fe25decacc87750eee54d407480c3019a032c2e886c30cd619dc5ae84d7109a2d842b6838503264f049498b490c4a3b9c10c80a70322542a0c9c161122e0a443c5878d10fa064c10c82170c6e025cb918b48909b5d4c411922b10b1135e5678e9b10a909160438afd15ce07ec5b1839b11f62d74a9a867511ca23a49b087fd023609140d4884d15fa2d8c573874d073a135c58797eb050e0c9c18048fb82f623ea47bc817050e23da47dc8fb16c262845a4808715fa2b9c0fd8b6307361d3456780bf06da02a4af08ffb0f820f041dd881705b60a1c85d8b2091f72b9c47d888e85b70e6c3a69223243e0b6c40b48fb86de021c57e81fb16c60e6c3a68a3d1692238c911921f102e0b6c1438b21073a23de19390ba91e30dcc14994db0401))) (q (ReplayFast.packedGroup 6 0x11c491e8da31a92158c1688dd528260f8c04b943d12a6196c3e0979718a11a9e1e281730ce71bf43e992230efa1ff4410866b10990f161c68315024205cc3e987d124461ff440a88210789091e0cd859e82bf09cc34689070d75026e03b815f1b020e340438dc10136303c6f7857306ee35241238c512ea62084911921f2b3221fcbbd4637823627a2123c0770ae60ddcbe88d48813732cc064809b1bde49c41908dea8137032416c8d49071a0e946f58321076a20849118173023e0474b328de71a9237ac19083b5104e1e5c3d888210ff60e9454884bb209a19cc04e809b0d4e1f949f496ad048d0b661c6888882bf01dc6e086371bde021c3c3839f02f62f94050815f1bce09ec7608ec31ff602fc1ba82031f065aa417482d882bf01dc6e080870c6e37bc3c3817b17ca157c050869b0976057c62880bf0cca18cc815415f8206030c1cf820304e6122c953866b0f561f049b080e5026e057a3c3ccb32c3a1f3c3e1817b17ca02844a98dd48c6f01dc04383a102f62f9431b8c0f196518de05080c90c6e413433dd6651bcd18de06484c38f561eb4b8987c3066257020b0c573071a045c2ae83651cae458c1d986350c52208490f95092a66174435f867a80ef01dc0b084c30f0e303c31b838d2ea6208c915882106ca2324a608880919327dc6f6488193ee375a31bcc532e4e18dc410484f8ab25ff23c3c08700ee130c0b08c0f0f0e213c1c783650766208491188810d1a566406195588cf719ec453883691030e3c1b280870766208c9158821243e488c42789132a5230f476f959910ff54ccae8887d8236030c4f4484f86ca213cb0081c51a65213e0e28c168f0f370cb008c528c430c8418d8d04898701dc0b084c3181e18849ee471387c650f235bc755259918861c68365076620844119223243e48acb4986210c4a19acbfe85310ab21ddc6eb4621ad264f0431280c32ffa14c40bc44c380ee058460783ab0c4205f46078275071a080c1b283b31042130c6e181c5254e0e8c69944c38d1a0e341b283b31042487c911838104ea080c2ae8e5722c6189411886b71236072c261462186ca1c4c1c683650766208c915952912221882389cdc3038a5f44699462186ca0ecc411922b1042487c2ae95291cae458c5428de90c5218d4a9995d1038a174435f871311021e1a0b0c0770c42213c43e8161071a158c1b283b31042208c4fb88d1196a21fc5c841619192158c97288210c6e07ec04392e510421fec232838b02c256fc33580c9049105861c58365280218940b08e569193158c1d5817d10ff055407e487d909e188403b838d10fa32bc5fc98a30ab2329243ec08710fa021c97288210ff6488c232838d189a07ec064964d049214c43358e572b7e232243ec38d10fa313c19087b3188d21f63188916819b03349da484f80ee213c1c68928909f188403b8087075605f4972882324560d94b4986252ffa05862988e988007058400141af82c206ba36bc1610dad20de0b0884e8f3f058443f478d82c220da2bec1610af91e1e0b0887c8f0b05843c246d982c21e32353c1610f0d188603b890d0c42021c36c8c9b187a07ec49d80c90d4e1e7c6e146d98db258045fc46d9871a0eac4849601182e5a5c36c462187563c3c1c68621125332c419087b3194918861c6808725ca18844109223127603240b98dc302421e7eb3283a51a6518862ae80871cae24a4310893b17cd188649d855d1cae18948b186d31bda18843cf8d0892531894344892584fe1ae2490c321062a351a48dcded0dba375a486c90d00ed245e1b280c92451244e6de9601189924361c6890d1bca244619087b31ba124361c683650766208c91595291b7e53046d9490b90461f0cb7e8db292134b940908e1889bb025caef42db8142224a03bc07705b6137240ec68d25be4fc422286ba8c775014097463793ee314a16dc63705b6207416d86370ac64b8cc0c86930d1e18ec4844901996224046a3463b8ea6119448582d128260f8c31d490bac3604c42cc8e850242351cb5f8d3a921323fc16d481d91c627dc40e48fdabbe53ec956483bb10627fa16dc63710760b6c13d9545121223f46df4909907618dc16d80872dd21f2c46f827b0d1a538c35c49079f0607541e842db810e0b6c64d89070e8a1f04911961d2e1e370a483cdbf013e30f4140970f11fb370ca57880d1a660f3c67842db810e5ba43e092232e1e28f447e82db12070dd414097a685b70b6c6a58cb512030e4cb0148fd97f2587462948f18a523f3a41dc637107636fcb5f8db29077021cbc7883a8913577c24492ac8c6f23c431b970f25be2f9c47e827b0d1a5dcc35d93f1088a1bba47ec573073611942b18087172258743ea88eb0eee23ee33593c127e256fcc2592ad2826523a31bc08711e22f34b878be70aba23ec5c8839f04f61a3435d86b90b662f8ca578bad079e18dc4699443254d23eeb878be70ae60e6c2ae961d2a7a1f3c3ea8b7f245623ac14087770cd61ae4312876106d62e841e78bad295e2f8a478cbe111e2021c47d8be717c65ad45c894af26f62eb247dc0870ac64b8cc0c8c0f0cd61a3c37e8b9101922f8c238923d17822eb412a8bd728260f8c36e943d0b76416432d971c88e312f423848f197c2021c5e6862f11fa23ec4788be691fb2f340438b7f0cca02fca9c48fbad6a2e441cf82730406) (q (ReplayFast.packedGroup 6 0x6be08380770aca15dc0438d691afe53b461180a3035e360c28c8d7f1ad2308c05194210da6545c31f864b0c4a0e146b983390a5e0a2c66c9563063e0b7c082858f1a3a54443dc87cf029e5664b0e811b0186320c346979e85171bb40a582ef0c0e5b7c200936f00c212b44e181d988da16520d7d4ed1846545c31283852a8a599447788bd253e320c1c38d1d0f9e1f4437e81fb063204849344107820e07641c681af00ee0a2c6f489f7104218b4be08be08c5b393c41a428b851605f2251c321078b588cb7e41d983b205f216dc3632e3d0a36371874883b3041c03b81af0516393c16d81d904af255499841d9835e041c03b8e4f05160b6c1908c53034620943ca87bb104e1ec4411886710121fc441087fb06c20e34232838502aa021c23785650ea2375c294828d1a12087c14a83c5094618b404b825706b64e9c0fc97850c4a076212bc3a30262352c16c8121018605449e080db04ae430a316c21f13865d940858595057a23a2251cda511fa11c604b84cc878b01dc7278c5302aa15943a884650aa613240438cb50f16032429893530cd656fc4e1951325590b6e62781a311922082145c46502aa1594a108e212a2e4bc432b8645004214bc200989e83b30034200869527e1041e0be81af00ee021c0838d831afa35fc7278c231ae627dc43288070fde119429481d919b20d9c0ba8105063e1b8c1ea82ad255a614419d80972ce50766a578d1d2d6a1cbc641410780ee0e140d789e711de570c68e8285020d073693381c10d6906be0d782db051637941908c0f1bd20ed4410921f2ba221341908c0f1bd249c406183b50c6e20820d7c07705b6303c1458087035e07345e683631b860e3c23841cd810e01dc14582db035e07341c7963712b619c45f141cd981e2f9c6f696610f8657f20d7c38513ce06bc3538dc2835f508436995170c4a0e144f3823b0aca12ec2bb851906720f1419088cd22be46dc1da9193104e1e5c31686a90d4a17d40ec86ff0e1219b40d781cd225d076611d8dd707b609c40e681e503b252548978fad22260a8425143c59bda0f1433d46a79b7e15cca57832126620ae46998821018618de911921f2ef654cc31b95d08cf718841da8821243e488c938977b2d2a54ccae880c3023627a46a343c58ae60ddc3978d4685b70a2c03b808705b636f4657838b078a58dc5f043c59bca0c841e28de506420e144778d450b9703241c581210d4d0f161da89351bd10b6e14582db078a2f341b18c9b071611c648583b2878b0b6c64d8087051601dc1c285cb11de032416c8d3285b7021c14580770aca12ec16d867b071e21fc238963707062e4494986750c4a0f1233dc08705160e34b1b8be705160e34043807708e258dc08c8b91175a19ce06482d888e30a1423842db810e0a2c16d838f0e490f16458933085b701dc2b283850516021c3b586d309760b6c33d8cb51bda032419082b90f320ed429885371042208c2bb922310ce14646eb885d02e50b6e1e283850aca12ec94986250ed61b4c19083b5104e1e5c352866b0efa1bf416d88cc878b0e341c288ef196203246a38901124219cc1e24725ad6a26bc65886718ae612ec190933124e2208441380c7018a488c90f87b10f2e5dec3bb95d10c5a0474338866d0dfe1e7c36c8079013a0392145c28b010e35f46b484bb00ee1c9461180a30c6621dc5dc855f2bc2235c3e380c310ae1e5c243845f1d161a9243bcd691afa021c03b828b0e4a308c31980a309760e144f38d83073615cc08180c324da19aca8b94210b7621da40fc61b09611c961c189e71b0635fca5797d11a390b6e28c85768517021c6be8d69097601dc2b28c8305162ee42af8e8305b6308c3128e5c851735f414596b51b050a2e6be8d69070a23bc25d828b19b234746bf831302620cac09090d085170e144778d1d0b8e0d2ca1081551ad212ec29a86ed06721df4392888f103e177c2f58d5d00ea115a026c28b00990f1e18d8529020a0f1a1e9c46525e20f4a41ad753076a0c84627471586423b42058c0b10039172e6e196b519350a3618d852911021b8c08294df02ea0a3414482af0e923b5c2e59473106a1c52065c529019509be137820b0cc523ce05186330439222e36580f509a9222632c864700412206371810527c521fe6588dbf0f5e2f8a316c5f70c5a1aa242ad72f11e521366f494c71a8921162c193f48f5b154c36784d48f0f25541d94719862e4bfa231c7190dbe118a38cccf90dba341233dc38f10a911f6312847c88e3021c05f80891ff5118e3738dd28523118c3cf42198db21e7a07ecbe330b62f9a04dd70b2dd1022604480a301422dfa044cc3d013e2f3203bc07701fa3604044809b071a08646f7857306ee352444588212ea65f446284219981e022207ec0770112303c10c8dee8113022403b8cb3010e11c41d5809b02fa03f46f785731d3260c41b08c5081fb11c41d5809b02fa0554044856301f9022603b808708e20eac148817d1bde37ac190807708e232cc04380c9076a20843fd82d91a921d4c04d84650ac605542a980771966021c0648471071602243358845049231440fc80b72c1e393496392ac81134f0438c808888e301dc6c080771966026c2b1808708e237bcb0e87d511d6119496f88fb2a6511c603b817b17ca0e8497198190cd61bf433d80771966021c064809b1bd6) (ReplayFast.packedGroup 6 0x29de064866b115924de050904d242a24da261c4c3209929d62988e768c5b0e2c74a460182aa0e044864007aa2e192cb83856d0c460e140aa8753074a18043168006841b0834a624a6d94da5312539c5332481180631183db0afe1802538d8792efe04ba341c683173a04145e5468381fe040467746018d061802535ca6b0f8129be312951894db03fc18f974e94d721c4928420d81fe5d3a003c6010d063c5c0c486b7288a001c1064a6986060a6409741a789aa005c0089879034d29961a183c285cb0c54172470f8cd61c3a52fc3252dad18b6311862d0c964a4a52dc32529f92966583831f1669295e2f288388413082451b4a5585260c940cd82c32e9a5382528c9ff17f9293e3b68ad4949761843838d208f4b0e343d24a3f8c6628fa522c36106be2b6a520c14b059528fe1b09827066e286a2e0c5bd0b8262aa088c329022128eec438b36946f0e8c98f4a33836a502c7b641918ada545c2c483da80bb01740c84a31abc23152515c32313e9289ea52882c944b18cca5d4a218c7237d250fc121063238ca50dd5e101525cb250bc7c306792856b5f8c3a942757b45e84a11ad7e2d1a507c6dd16f9282e1ff89b092cf0dc44b345c38b4a107c2e1425ba2b6096c81f4a07863e392a4d8d21f2446557cbbd95d10a9226c2502ca050142028c5b84a05ab122b024c4ceb715ae02a45774205808e262204ac205012926be0ab97f491030c8444048f18dc623c2380c31b0e01266e9c789ae929709fc4cd400b80164b8a272c369129505d6294817485ef0e74272401f8a3e007a079c2f701e5280e221941a8dcb080c37249ff8746382a4fac2732ebd0c3e18798be93e7168c79f49f1871a3a9216ac22d05a9259618c896486b3109c1ac458f870a163a4a0cbbd1c2a364230fd65b0c3e17944a049e9a5d235324efc09304190f6e1bf814b0ed50f661ed83d904312776073800293a70c5437449c98b2218749dc49c581522b7a4e0c38b2ea526f61b092fe937331643178c5e936f19d457c49b3807250620d3c595138501160d380450082270a01cc037007126be99f85fc935b07bca2c81f48323080c0c849ab8e122b124d2cb010e122bca4d1c03d07e5187e1ff94470c3d261695c95d50461120624086128c3f0ffcb2d8985258a187a4d0d3912935265e3a895170ada265a4cdc6552f55265e00988889327183401049918c3217743558698931f429487681371f59002e1d0800a911f223c82246d9818e031436c4191837e064479d492984e6080c1ba892883230a6c0e08190931b160c93a498b8e460c1a4c4d2d528fa1dba4bfc4cf12fd26161ff924c825302c40b381291fa925fe38d8a9892fb07c4c6092a492ef4d94007897692f7228c71f4929931e24a41184977af8a04b24bac7550c92006a4b5c03d291517b62f690da92cf0dac5d140ef82ae03ba4b1c19b2c5649624afc00f278d187e30f869892bb4cdc03484070a29256e09e90ec92af602cc258114846b08d42df822e92a3153cb628030812b007405880948fff38fc3ff851092970a2407f97e6928f10cc2138f90928b5cd424746938d261c724a1c453007a116a49fc91b057924e694f86890a024fc249ac2ef080a4fc21a9c3eb0b820d4a499c5d90ef924c618f97f88a830e0c2a084cf0ed61ad4949492da2be411406d8f7e9253010499446f3a62e1bcc5ab44a5894a51fa490cac9167a5e4c584491b82ae5d5a48bc6f70d8e143a3c5c465095a504c2f740af8f1602bc00e4913ab4e2b3407f8b0c9223116c22a85b707e524363a9820314892406480960e92170c84c1449098272465a480c56b016e119443f48e99202196c4748d209203196c4804907825604a400e490186420c6c66648fb862a354a474c31f198522f645e8cdd1b161b9c6bb48bd9af2337c36e8cd691632cbc59b9503160d1bce5b586e71625196e18c86f286170a4c18546498cb61924010478b8f160072447d61522bd21fe24d95c5093d21de8b396cf20f5217636e84e0909b42948768139232520d6aad8e071cc6468a403c4cf0a251fce945910e8f3f3eb4c0890508f170814a064237840609c43c540398072270a055c115003a02ac4e14207840e08da3c9c3211a21084626786d0800f001c108478b87025a8a058c0ab01611c961c0815504060e8c35b94212a2e1ad632c86f68d4f5ad4640468b9ade359ca818cd48cf7080c13a822e8afb08bc11985b329410946128857c8ce3160c7e8463787720ca4a49462d84aa1a2a310c011000a04522f6c137210d17ae09c90f0835f05ec083c0770aca041ca7681af0ca238a43b3854728020f4cb90943c835f06bc0be4357a03a401c26d8fd285730c743f9428b806a16c41ab41af835e041c03b94ed2842545c325863f0aca15dc14585eb0a32021ca1095170c96055437b92f108be5084a8b864b0dee18841c686d30c4a0e140aa82b92b962084411882524461eec2f6961d2b325a543168637012e035cbaa89c28c6f1fc43a897852a2207e40828013194a0e8c69d462da44656640618c672f3233222f6cdc31bae18b468442b9871a314c61e8c471812313c2b98557020a0d7cbe182b914fe208c06b80db29a10a2e19c828b0a5d17aea8b863f0c9650841c294ed2a8a1a2494f858f0bd617b436285df09664d5cb20980b00c2270c3c993b703e518b605181052a21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c442d5c3150b950a66685817b19b634341c683210f6633ea118cfad232606760f2915e825315cc495407180e2018c22b405d80ba5f3c13882311bde0e04327405d84e21b94045819d02aa0e0409485ab1fb20172094d7db074606741c0820302aa1adc37297cf036a0b3c09486e100d204bc14c84ab0a8a0d6c7ec85bd1e263c0c7788ea9081a4d6a370c1b50746297c138819d0dc204a403b8cc312d21b9406197d11b1e36246b897bd0f9a55c2661ccc32fa234544cc8d129bfb265c59c4129833a1b940698128833b0674327c37502f908c634697ce833b1b940458271040606742d58231008202ea2d5c64f1d8201720cec2712f9e1b940da82030116003cbe393292f6216ac0ce92c10b6607c26f7c2032fc2498a46ec31f11b937b65598aad0e6a5f7a6f5c529143d1de63ea85730ef1379e2d992c09bab0fb4a48803d1e9137063aa875700412a8e0338408894f129ca3f4a7d8ab215424a3caa3128e370453e842523713706218986e9b673dc489c80dd1fe1360e7b89135084a44e26c0cd110e0e34526becd912c0230ba6bcc559314535ce1c68ecf076535a61c794e49a9f028c319821a89f30e3c27c485d8a3a4c3c42e4ab9b15a18c43178c3a8ce319c426a454f8a9e2ae26a4c38b1c4e582a66cc6c709a92cc60aa868d1661265eb988b3484eb080c4cb41c184ee0c9cb2541b1870205540e0405d84060e8c35b81b100b90706068868d00bb09d410183a30d6e33640e0805d036608c26a3d6b716312cc69e080d327e215ac2328951123610142a980ad099e2cc2148c5a70521351623289512ff62d2268ec123020d3426568880d16c93416c1d8c2081fb1c4407e4cf9b1064f1a55ccab916d933c6031812e99b309d493d4cd78e9a1d2c6fb4b538c1a2d4a66ac4a90aa5176632b86450bb133261a098909497292c6c6870d1a451c463888bf10e1a2eca661ccdd2e623382659c36529ed32c6ba582d0851b0c7c146485d8ab22172525c4e71495265e1c089968f4312ec3d04c838ab65bda4a3c519128d311e1c68c468c6f0de4b7c429f81ee0a7a1dec3bd0c6d265e0aa89968427084c3be40138eaa004a2e0d8a10b820faa374c2790dd11e8e21587a298e71b9c3718dca98cf20840d14c538c62373a628c4652991311e1cd83971915308ea25899b25890aae7e982ab20390ede95f83b6956f26245a8462781520a2418986268f370a24189879a918f162499547118e222ada2a8c8c7312911a62a8846889273b04249456d8ada545c31f83da937326e46224c1785260b1c4ff4c098e5e2c92185d2d90d2e0b8637e82e08413056410441bf874606fc1854be583820c2a25ac465057a10142a284b497c748940d14bd786da5cb4c494027804e06625e6c36d31792ee67d284ef1f7529ee5ab973116b524fe232893e94cf619c53d8e1d1c36299a5d0c41923ad2e7e90491dd09de43d2567c5ed159d039e08080e6973b182c307802096c70f048b34b6196aa0cf4568411186e604425afce711ecd2d763a993da949f57845274b538c9a1af25a4c46527e256fc2028b31830e5002590c08b00392c3e064935295fb1f4c91187fd104262ea579c723037a164a14fc6cf053d2b9e36e8b9e935b07d403189ac8bdb17b40a1813d20c900ee0f7803b30252b3e7b58f8d02723d6a535ca6b2df52aee59a973b165d2ae63868b28956f1c1c5d8454f8e0e1c4459244698a9e11a255ac10119552ac690291970e7247fa557c37f2cc52aae01b934a918b1954b4d44f38dbe1d0c46188c510e248ac2794aa9863e0ab2553c84509a92a8e5518947954e251c53e4aa7884210b42178f94954b3ea4c22841b1f392a8ec4c8fa6954301c40974a9f826e428245bc5e50041039e07387c48f0b0e6c3838ab28dd71e1445b86ea953b0afc4e14a9b86823b12539c1fb14370db450d410f893a043c3c046e98736488c90f95992ef6030c08d95592cf21ba246ec0ff029e237410648b991721baa146c5290519237653987b6819f4b9c06798b90f9e1ccc46e4a9982464d823cec32f0f392a4e09083190565237640484e48f3738343cd88dc8fb71bb43ed47f78fee4d4a4dfc9bf28790956322865704a91bc619086f08a77208429d983694670c6c92a97fe929b0d8454948a1864227b20c8d3a703211ba61d18a32808b0e142b6951b0089039e43484e2814b0d8c1c7874d0dd2208c450857306c6157c1c786e9311a27c44a68821014a039c911800302f123761b497a48c4f0da4a5586e311b9185ea5594e91c19118634785350bde17643ed41ff88c219bc31381ff0c2d049e2b88317024e1c34a77832f13e1275e265851d13ad060e0c18185102d2176265885c952f028c4254a939526546254ac5dd09012a4e6fe89bc8b8f0dfc2e34959864a25624b1c6ef0961247632786bc8fc3066c92c89630fc22472548c25529092a3e3768188951b610c96b86bc951715941ed462d8aba18b2543c4b1096611b42018594950b0f74aa885bb06f215943a8839f04e6080c7608013111215140dc83d0903f1dac94985bb0cc6186440f41d98dda042c0aa875103b213542358552950714b4b3648558e122152540c0f709a91dbe1c186590b6a1dba53ed1af23ca10a47d441d982aa1d440a586ed0216100430584d508ae154c03f81d894f7619c70e8eb494f345f480184792325) (ReplayFast.packedGroup 6 0x39c5c08b8305f22e1c971866b011e2de42fc852b157e12f40c588cb0f2e5aea0c5c0c1170a606437e8a0f0e81023e5c1818b011e14a45be408f97064f745bb82f9170e023c5bf92e916ea0c645b19196811f2e0c9ee8b7705f22e1c97198190bca0e8427381230a4643c4790813105ea465c18f8b7306e620e41e7808f002e3a0455f418b97064f745bb82f9170e03045c298190dfa14b45bf8b7d0ae2048c928887324565304196818a825314b409442f997064f745bb80e7170252bc5ba8abf2d6a0be2184c573073656740bb42f9a6f62dc20c9c1211e3614ec187418b9566258437e948516e9059618d810514a5039e0738b8302ca062a073c17d17062dfc5be80e70f0a2e1a0c5c193170a062cb878b86831715cc141818a83272dc45be83dd01825544c5085650da62e1c3128b7b0f0a2dfc55f961d0f9e214c43385770a5a2de425c8e7a82cb064c0b28b82832755145c3857304f6064c5c2818b1705064e5be827b16f6159431b8abf0aee14b45468b7900f60f5c25c8f9103d650220c5cb7d0eb21b740c9818a82cb2df4c508b850dba05945b8827b2a8a2e1ca57818b96ea0f3c5b981130cd2548a0b2c563157e08ec064970f170e533433593c116924fc46a2806d30964d0a073d8190dfa551455e8b7081730db40b2821c802f2e340c5847d04fa0a0c13b80e705f2005c0bd84cc802f05ec2b184650612577c6348547287a56fc9ae8043267e4e3c2f380b91b82005c2a98a0927690c266608b03172e266c06195990f9e1f0cae48caa85f309dc0c580e7171a11f413e82830ea64b8c1d0878102f617945cb84cd0ac61a3c96f848f2ec219841df86251f7a504cb8e9883011a4d741848501136a01dc95282f90386048c3c78ab51c91123e2b1827d04ee4b7c1df848e899b302c5818ca10cca02fc25d86332035039e5c6827d050609dc1bc83dd018255442b284cd01ce207c0608277099a2c1423e828304fa2e341ee955101ce328c25d80c302f61a745cc40e7960a1b4c96f899b02f61464b8e8b99255a0f5465680e72b911336aa880c1171a11f413e828304ee2fec96f817b1582266c061984b2e3a23f429684cd172a5cc45c844cdab321f3c3e192230a321334aae95c90a5a14cc6548ca50e0e4b824cdc4651335133604f87ab0f821334ae48c8e958305ec5608afb067a30064fb87c097ff219c6414bfb84fa55441ee85bb0506198c2b283790ea209dc40f846b0b22602c9fd857700da55cc2a9947f09a92e360c5847d04fa0a0c13b8bff15b20304aa88565171a2fdc25d8c0106f205ec5028bf98206030c40f4b8d980215cc1cd92df08ca2e345fa84bd00f643a4061899ba6ba266c2584b8d8a5a2ff4b988bf8831711f413e828304ee1d645c68ad902f62dc465c8c010ea64b8c1d0878118a6158c96f83bf091e21140c58bfb2825314e56c875918a6199405f8bf70976281480d4cb994525e3c5fb4c698ac6590a5c6c17b08fa18c413e828304ee2e342b192df08ca0efc1dd8c691e62577c799943d0aa656fcb8e9883258a555421f936a98d34b7c3ac8bfb255a4cf49f893c1087e12225fdc759142e119496f95bf288a5c74c418fbd2e524d349ae87530f0214041848077136a048c95282f903863a125c6c6310eb2199405f902b140a2be4af68b8c942f15fcb64447d84ee0a0c13e847d142e32e49718cbb15fe05ec6618b929503158ca1e4a1795fe2fec9718cbb2aa218941ee86d302f62e4c65380eb196d11f613b828304fa05ec50b8cbb018232e45fd8aff1726027c65b847d0ac631a4b658ca688fb0a0c13b827d02f62e4c50b8cbb018232e41d087810ea62fec57f83bf19b64b7c23e848f88ca577c24c8547288a5c74247835b2aaa1b2c5404cdb99722fec57f8b93013e02fc6348ccb8cca40aa50bc28304ee2e4c3b8933f15fe09f45fd8cc31972554430c899b0cc64d7406195990f9e285c6534cc397f6027caf78e750f8227dc634cc5317f618e464e4c538c6218bc5fb4c0b96062e5c04f8bfe8fef0e5c06487f72c152f965f2906321aa050c7b44be597ca420c09b8f8a97cb04f409c8f58974742c487a8b5f827246620a4cba316be05240a38f5097473d84869814520b52c4603a8e010b1928864c4809f17a926e64dc8a210c66314a510ca211b912aa65bd863117a528965c08a25179d277613b8ec093ab14c4a734967a94a1d6a495c0510045210e2db87cd8b7a1af23c8c62f0fd105e61b8893d0fd239d4469802b2446060c0bb89dd02f11b8621298c68db30e8c3918be481d70e6c3a6852906da156c080833d0f821f1c3e2922303061fd440588692b325decb8d84e101d6027c1b68bd704360cec2d880350db21f7c55481988d8315c409186c08533172c14c817c8b972c4414c8ba30b96343c06092e31a1a19ac2b08c0f18d21cfc3708c0a8e7f03241cb955d2c7a4d4a370c5cb1a1e0a640608d0d12ce0e845d1837504fa5e9c1e18d0b19960c3409082b319f5172e14c8ba30b96040467d45cb8ae60a645d185cb0f82488cb4a964d19964dec63445cba48e5bb46868cf32b86302c0aec36d02b90a662e58d0b16220a64687857313aa0c8476897311a060ed44108827104a27dc50587b10f7633cc673879102c23b5c04b873f1a19193e25980611085172e0bd8cda853305ec66d8299070a279c4778c691996)) (q (ReplayFast.packedGroup 6 0x7e4bce45c78b8e1afc34e871d1f3d294e09081231a6529465f786e317b928b62c18a2c948b57446f94a218dbe1b8c6ed4a139b02341a108c2112c4e04ba507c56327b528261078a21156d242e107890b2b1e027c5de49d5805e11e421280dd287d274659e8d5b1afa367a4a0cd93128235624dac5d527d5264e3ce8d05013e2eda4c0cac7165e5afc59b493592da42ca485c79d2b1d0b0e19482c292132f6c5d5870917bd1636588858d1c063e6a473cc411426372a46ec6091325232e334811312261bcc85948c3a1e2242485545eb918617ac0a0814720c917ae2f590aa9187465c843813b21b521ce4858b35062a2c9241cc9130f3a1a0a35ac76b2526004c35a42a38aca0a8a41ac52730e11f9e33490b28f47193449a81868f3b0284051808e8df3195c37c4395864a37fa0bcc371072a05e2052c9ed01491e3e1c69683219105e62b9874d02f11dde87a8fb5026e42c238ec6bf082e3eba35fc5c70d3a10b420a8fa08d3b10c42178ba08d0318bc70245c7954a6114219841d239d094635f825088fb1a048c2401588fa20d470380148a67101c201852e872b15cc1ca448fa2f6463423c9000890751fcc1e447d906a11f4212840d1f4111f67ca8419234d081e1c18647040d03ae1578dc901d6123c69a40eb80f235ac0758dc70a660abc6e484d708f903ae03c8d6b0a660abc6e4856507ba54dc6e2817b0da618946da839b0ae606ec5e785290202287c69a80eb090514ce03c8d6b0a66046c0908d35073a171c6e3856507ba54dc2dd86f70d8a1b2418245c79b8a01e46b5829902f620345e7453385320abc6e480791ad605ec5e7977b06d21f3c3e196fb1b69133618f97de855f01e46b5817b179e606437e80c11b8e133414c97950f8220446fd8d3525d236f46e2857102460aba266c1bb099a303c64e44cd9b8a032403c8d6b30321bf4971866b099a48f469a44cd80f235ac0bd8bcf0182371c2b092e30cd61cfc241cc3f032309f41e74079837601e46de8191193a0e2c6e2832124363724c448d490fa20cbc1b08365102a3aac61f8dc7023234d20c8c1911b9201e46de89692d6e0a643978d34832337149ef8bcf074e267c6e3836500f258c46de4079a7be2f3c0aa81bb1b6a371419084831a6a13346e4838f0f66371c3a883850ae63b4464e83a300f20a641499249032101e61c78529064204141af97c30dc6239c1e389d114fe209438280790f2a568c3a444cd89064ba469a44839b8a36d49ef8bcf037621046e38385091e37244f38482891f52bc6e244838b56327223ec17b179d0efe1bd8a5485bf0e3caa142af8a4623720ddc2df166606ec1578b6702f6342216fc5c7055f0b7c0be82af16c907361d181cc855f0e140dd82df16662d541468b6913ce23bc57f819316450a3629481050dc60c6c1c6835f0ae65f0c4738e33104620941e38a7f0e0a047c404879500520abc14685b10f450b7e2998b65037603045b482df16462d541ce831f06d20f742b28379054249ac15985812ac60a1c08d805b060b0c9c18241bb83762c8c1df8b69295e2d920ddc1bb16660a641b9847d2f662ba223ec299077e2da40dd8b3304021f0c0bd8b6083770efc5b4839b16ca06ec5688e1516a906ee5b283bf16d20a64a578b23064a0a645b283bf16d252bc59184cd023611f436982932e62021c190856702aa0e6c2b9966902522cfc018852b2a421bf418381bb037a2d549bb80830f662d9c0a5848108d62604a3f919688fb0a641be856709061dac5b344718d2622221dfc3bf0da62d9414c848f15a2159c0bd837d16660c8423e869d16ce279ca8b86ed11de2bfc5aa8b230a52258423880870fa2488c3dd8821029e05444de80fb00ea2ba40b7822b045a2224c60871c8d3b0d944c189f113aa208a23ec321071a048459188ef08fa2d9a247cb65091e2c8c18c93df166603045b383710fce2d52247c48f05310efe14c869d077e2cca34ec2990a76171e5b38483871a120c5b2453b8aca38aa299c17b15a113365b2848f16d25dec91188212661123e1d28b650b8e2d9c1df8b33071a120e190847d8f662d521dfc17b15a203045b38373181e2bfc1cb83bf16464ba41498323010e15c409198a701f632c2238c3bf166657e40438393062a04840b980c308e22d9c5aa87b316c911c62b394210d2614d4109877d0a0e60b21dfc0c102f62d9c5688b6506e2048418c82b316a90c3e8b5980f22d1093e1b18e3482f318bc0bc4109871e0e8c39781b502122b6c1278c050186533c93880d302521bf41868a692a9504262b983bf08e211f4047810906ca5c9c1878821061a487c93889f12ece21f4a84447d8ae60e341b183b31042488c90f977b2b32542443e877688e315cc1c6807b0e5e2b6c522831b2ffe10eebb3927113e2208433580c308f90efe11d83be82130424998843b104212f425b89f715c504260848aeb08e2120a21dd3310a5617e441088271362212421d4483871a316c4e1872f01f630341af831b14fe149c625424fad6a0efc127838d0251093e1d18573071a1cbc0da8c0506be0c6cbff8d7313e22864410824f08fb046c90f978d2f3d0efe2b983ab020e486c16489690faa23aca8486fd14a23032084c38f0f561ec408488272bf50c3e1c684832e4d059628f816485f30c84446418b871e25c2073d4a90f3a230a047d3dd16ee) (q (ReplayFast.packedGroup 6 0xba41d5838d2c6e0a0419083b51042488c41287bb1046214c25d95170c4a035c09080c522be464c11881e530020c944e189570f3d035e0bb81730a7214c4243809701ae5b844e14231aa2e18942b3915f232608c40f282bf02ee05cc29c853101ae121a15fd4212a2e16ec1c28155024204dc06290a50746059c15f9397276e1e7ca4a92eb00251a96607850785d2297428382808c570c843d98d9a8a0f0e342b383210ce6324408b84bb076a32544108827070a545c911879711de189486486a5018a06bc33582d90d261df4061858f0426141c3154673875613ce76886ff0ae2041a174c4f30ce6369c6c9838d022e36b4b1b8281070a23bc6d796b519260e8c0aa80312a2e50842dd87430cc630d430e836109f20ba46b94743870a23bcbe88dae8ce719ccb4b8dae8ce7364c2b986731b5a53b461a836103463a6441086e9192519ce52185f592760582279c0c509e6324c40b8c0f1b5d13ce33980c487b32fd4a768c9485ef03040be4281978a0bdc5e48281178652bc062817d15925ad49bd8b8a85030f64062817d05022f1c1bc83cc87b30bdca578bc885ef0a045e380c1176a0c841c682f717360d7cbff896910422f0440892e9018a0cac14481211bf63b6c37e823d25b22e2a17bc281178e03045da83210a761b4c5df8529119a1bf429a877c85030f645da828117820bdc06296b71792606437e839315662efa17bcbc505022f041ec8bb505ee2f24c0c86fd0bea2e6c2b881230a460c7c27945f587b22ed4971866b05022f041e78ac90bea55c43e987fd04fa005c047839726a517d60648c0f17150bde140973117810a061ec8bb5178a2efc2ac86dd05022ef42b182f7018a4ba45e485f529821d6c416835d0c4a2e6c1498323287a5204c4b42f785ee2efc5e2851907b22ed4a57839302422f2407386fd303119b61fb966485030bdc5df8bc50a320f645da82811792606497486fd018a0e4c09080e786321b74073874285032f145df855907b22ed4a5780c5050217d441683cf173517d65e294af018a0f645da83270be90a061ec8bb505020f042fa4281978a2efc36e855907b22ed43b6875b16f218bc1408bc28beb0f645da8bc5295e03141ce8bbf11a648ac85d8201050e2e6c18f927c85ef1d643368bc305ee023c31885f5017e1994485902a8beb19b45e182f7011e18c43ac952d0bea2f244fb88d30ec215645df42f78bea2f243368bc325be2b24b5a8b8b07b22ed41cf827304064a9c4698031177a3b04bde8b9b05ee0314a578bc48cdb0f645da92df177a17d45e4866d011e1db474688d28cdb2b24140815f17160324a6694cf0cd61bf486f895d2d7a5f2a2fad2df07b22ed41d092e30cd659945e18ac9177a303c46d8b8a87b30f642fa8bc90cda0e2440cd2e901891bfe97484dc8cdb2f144b88bbe8beb2b2449d89492e4e058441089f7177913762d580c487b30eac08380c7871a0d94b1a40c5818a345c58d80c71a5e030469883d91752137460985f51a56628469280bf2bc21f04911961d2b3231c4061827b0d1a3efc35d81d704d117d61ec8ba909ba304c1b68b1b018a345c0638d2f018234c42fa866d2e7a31c2336d2df0a32554432280c11a6215cc1cd83dd0aca1d4433693c127e2030c4ee83f528ee129cacc84c91a52508c493466da5be14645d486d30cd61a545458d270c82156ca8796fa8beb031468b8b1b09ba304c1ec8ba9018e34bc34d955107ba16ec69286630abe12ec74186190c3a235c63880c3002e52d226ec0c51a2e031c69780c11a6215cc1ec8ba9163653b4ae18d2b1a4a2a143d08c7087b303140bd8d16818f031468b80c702f62ea214bc7c30caa13743a240c7852e34b2062c38d018a34bc0638d2c852f5afc69340c792e2349a062cd2d07564c0c58d8297182653b469595c31a4a12ec2b283830ed61b4c949862513ca0ed4410882724461e5c35486a50bea19ac69388190a52233437e877d1a6249c4bbd866d0dfe46dc06280c7023a0f6214bcb1b052e2ea404f8a55149a331252ac09f0aca0dfc9498d270c4a156c90c833717ad0a5e10783ab26060ed441187f1070a2c6c52a8d31076a20842b2829724e2030c4fb881e94ab545c312942106c20e142b289e718e2546404b80a331523494a3e92aa852f34b42b285771a4e0a5c69294ed18260d841c783ab0a5e4c0c70a83b1175220844119517284226c43f888091636189431f84050146052cbc28cc50676220249ecd17295e358245acb350a522cba436c031141d20160ad8641248e33aa372cb470a522d32360d2231d2d118e58986e51a22118c45e886d174a1b046898c0f2d2e31ac2d58ccc8d830d940e2893b199a31ac0d88c0d2e4e580441089f719e9118e67e817b2e1e2e9468983712df60e6c51487c10d8233d423188b5141633a2372cd1119fa156414c8b130dca2e941b8811302025bec3e288692f1e1fa467a86250ac628a468987531cce4b7c28c88048dcb05ec45e838d1a220a6467e85590dca628c60681171cae606c67a46e58dca2e92436cd1119fa22f41c681012c9d1b9667e88bd2dfa1f2c46f87c310461f04911810106c6344414c92e5127a21b43f495e518d633d46068625199a09c437297b7003624fcc448462927f158c49f4a21853228846f886e71bb1205e2b983768e3b024c1ad46bfa50e139234ec393102e) (ReplayFast.packedGroup 6 0x3bf46d041618056080c018810906f64f7c1408155146e031408f8db11b4221040b1411f8056570ca76811e821300ac6078b4480f3303c61c402b80f20ae4015893b03060e3c5fa96012ea62554646407980560ae449d818300f225e4b938161104227dc616407980560ae42b982570306495c084838f2c025d4c41089f700f2071437480c48573095c0c19257071e0ecc410921f2ba2095c0848da9057232540b1838f0306495c1d988210e12031417cc5730dd10ae61c782571686060c92b967683070ae40158257030633ac2b982f90502492c74c8c9502c621544ae42f98306095c15c8ceb0062055417c8c952492205c06242f98ae600ac38a816283070be41408183016e0ec410f88fc87630be4140818306ca0ae4015810919ce21642b98e9918c1060e1b282b90056060c4e38ce30ae63a640b0418386ca2284b93882105f20a040aa8031005649241b2838f0e9a15cc74c818302c2323217cc2f9018a274c0158f1912810be601582f906f60a4c0b1894f10461f0c9158745248e390491c809701f6189436982cb1282520424e42f986ca0ae412b838f0766208c3e18804814f0c9405342b9a7be0a041af802b04ae042415c8da90ae63a643d28c950362031215cd3df05023bf41af802b021215cc74c87a5191e03140d88d9a8057095c5a1802b1dfa2cf2015cb0904ae2d0c48281630e6e0c84015828084af042412b8361057206eca768ae08573095c1b1828102aa0d7c1b08751021215cc27c81630e2a031415c94ed180a1cbc5fa42b998660a649248c9084af04241c7816304ae2cfc2b984f91d320314648832108760ec212bc1630756095c17c810684af095c0b184f9018a235c2b98e990aca53b43a8838f075620ec0be856d064205541c294212a2e16041d889f12ece1b4c312818900b6208408d866b0d8e1b244d883c9136624b41268c6117ea323405182b9191d0936126926691af15942bb816302120eac59e817d0a5e0a3441d856d161120ee1c78405136225ba15cc1050571095e12b8162848f31a4a00883b27810426123838f11ae570c48596b5148e2fd44fb881710420314bff81089217570c5238ae091af242c46b8b4292170e3c46b88172d6a031464a89f72fa22084ba98c3691af2554b9348a1838a0312123c16309f2031412388a101af2bdc06b8c8c848f5f4412344f9a95e058a123c573071e0e8c39781b509f2091c4109223243e5ea40bb95d106a25a6227cc30d063a13e460247378eb20e3c1b28321076220843d98737295e031239bd22302aa00c41d59599167a032464789f7249227422fdcb430ce632522e5c5fb240e172c90745fb8bf61cc439d92048bf7482439991fe8b971cdc90142e9a16642d439890b0852f27e489142479dc25f0c1b08c0483833014a7685ca834718cca8341639682068c6d781631ac20e3c0e0828106c658dc1d989551b2507060d18daf02c6358417489f71042240447c8c3482c7091c0e08dad11ae369c5a081a31b5e058c61a815f1926587404d87cf052e364a0b1cb41013e07046d683710ac2235c6d381a31b5e17ec6c981630f82488cacc961d01865dcc64945fb88de235c6d3820f038236b42b08b41034636bcaae809b0f82324c911839f04f61a34acc86bb0d72030c2d985fb0ccd07060bd8281034636bc5a0856511ae369c5248c353142364c0e095e091af2d040d18daf121636b40bd828111ae570c61a809f13ca07063e092232c3a070464949e592a636720e0c1a31b5e5664bbd96950186046c0e080c491af05ec14081a31b5e2d044858dad0ae655441ee85bb0d36364c25d855f0f42324c1cf8a85186a198c46b86190c3a030c00b826a9217068c6d78b412d6a324c485824b048d242e5a08c352bda091a0d1ca430502068c4858d6113ca5c3c6d34a43834605ec4858d6093cb068c6c98b41121602846b080c11b5a5ba43e387b10a7e290a0d1c1a3018205ec6078b411b5a0a04649837110321f3c3e196fb1b39206606483972c1605cc03b81211031068e6b085631e1e0a040aa890116ba30d40d188212446622408384cf1b3a27946d69517149b1a4c37c4a43981e324a4f2ca471b5e0e342ac98a31b4e24e649c92de8f0f0d843c3495d818a00c4924894982aa4f724a0c38f06c6056c1d988230f860a04b3083ab1281242e1748b4091b711d46cb487d99c65e4c6c84813810a2d1216dc38f05b51c160bd86408de309fc35d424782f60a0210ccdaf04320a041238d650dab128c6d0424784320a046d28daf0a46091c67680ff06d20c7c09197df140e3ab419a87b91b6220242d3cf0d07b9091e5a282190502369409185710222325cb0587cf0f86091c6d883dd0da62ffc6d042478222325c1cb83292bde629c61c80fb04fa091a10cc21902f6359210ccda5043236c44cc8dae843336bc6d2838d06421bc4c4480fb244620845a295cb187253b4b07811f9b56021606b8d9680570d941c783b11042487ca998573244658244f8882324561f0c9238e4124721d142d386d50056204c08f811d010a1c1430a82188e8702fc1188fda8d4b1e745e5809f187514e65978e3d160d08561408b2b15c22cec10a8af6857f02fc7e6426d80ca09b2118c90b2af1035e34d86a505d20e3419083b51042487c911811701ae36c42b996952d6a5664bbd95092a66031443e8c9481af)))) (q (q (ReplayFast.packedGroup 6 0x1c14084e50da61b7c1ee8d9e81af0a8497480d70f82488c087811f037658749bd8c90823f001c089870502c6047c3348934823f487ca99839d2aa20f74ab185bb0dee184c14d90b121761a841e0915e821f058c3e588df0f8a21a43e09223000e0a046d08b4524be23c46d8853706f2593400b97a681af035c15080070e0a044c08781630cd20c7c4b683272109043e150800702261c14a7698a10e85035e06b80c50512001c140836905421f14405816306261efc38285a71b3d035e0038281018a0a2418895152e1e1f0491196951b4101e6a578078800f05ec003402b829e14dcb8487b8800f001c595802b0ad6055496f80d71aca303c1fb8b5d120231f43c18781183e19ac27e87f7035d035e015815510da001c01592df08ca15ac0aa854b01ae19ac54c8d5d04c6555206bc54b099215cc28c84650ad605549f884b107ea51fc06181af2b32048c493408588ca1a5c96c93f10962034ca4f402b82f6001c0158d5f021e35940b180852e6206ba042c17b010a001c0158d5f021e35949418b2b18fa35642b380d71ac60e14a76929329e6307c312864b014607ecb0e80c90f9e1f4c3f887b10ffa546410d80df26a6090c1b3818f00ea19ac0d48cd30ada1bb430482fd03e6590454e410f800e19b206bc00702f635642ae81630056357c595808518fa54f460f961d01921f3ca668d5b245619ac36e875b0c4a2492042c17b0056001c6af80850d1a55146b28d590ace15cc1cd80d7070a4a4ca7981630aee192c6ad85190a5e043c06288910242394450f830919a603ec03a856d0dda270c0dc82fd266a09e430481a0821f001c6ad83852526192c31f81630ea20e6c2b9868d02aa043c66995630dee0c7c082805b099e38cc08d83c92ab1043e2b6872313fd035e00395451aca15cc0428c1f1ac61db449e86e911a5021600395451aca06c406b407984020312015c00702f6356401586250c5e545c6b1402b800e05ec03c802b1aca021406bc4f901890216003817b165601e40158d65010a1a6c1d180d72b32030c08793b10d2a09d2087d517284216ec1d181b52f9e09ba06bc00702f601e459594210056021406b866b1aca545c34d872f2f9e525206bc7d511d6001c0bd802b2a663592042c0071aca5ad463e402b800e00aa03cc17b000e2cac6ac84bb0d36001c6b18163112a356a015c3f7133d001e015807901ae325c1c58007010a36c497281171046365c4688281120236846bc8c38810b058c01580d7168a001c0428321076a208c3f885650056035c232810f09320f2c36a8280821f189401580d7168a01e464b865d18720d84a8c8097013e4ab41e5828081af058c190810f01ae0e2c03c8673057217ea087c00700f21a6c1d58565023e083c1c181192b864a4ca7980c527ba0c540879801044e270c1028f2f22fa29e43f9411f875605f400380790d360eac142810f933e388428c810f0ef645cc1d280c52a2e50842dd83ab02c64c0c3869141020e1184195410fa8421b4c4cf83a507561df40b186fd26062332084d517284216ec4cf83a50aca198c2c493b104261df427e976a81af001c03c80d70ac60eac0848c9513fa05f4a10951708ca4b7c9788a4d0a5d042603c838d191e25c40b1400780f2058c003810f021232447148321192a0e340b041098212001c4608163023e0e2c315411f821e042408f8b3f1b52267c1d284dc823f0eac0878109000e058c7148b43064213ca087c10902c60eac140810f023e08541c5825725d2060c6cf4257842a0e2c0b1862b023e042449c8006842b047c140810902c601e41d592e9191e48fc0c1d3031231043e087811f91fe001a087c16302124ba4062831700f248fc1408363075a208c3e1810f167e001cae18c330f8657246cd410f82120a041b180072cc62abc32885690c460cfc32095632d02043a084c00700f200ac64b8dab168a0e2c0848281023e53b461c8aaf013e1c04676411f8306058a084c007005636ac0b18e290305001e003816307560854140832100f200ac1c682570212086408389993112488c41095cb07b262243e987fd071a03242d58d49018a0cc4b4f85968213058c190807900560abc64b8d97021236c408f8c3906c2028c4de88270fea29bca8b42af80f2206c97486ff018a32544208c8e84af001c03c802b1b56141c157400787560854140802b168a06ec0b1831d1686206c0038b3d020e2584062421584ae08545a1831d80f22bdc0b1838b057325c459e421580f2095c57b838b03762cec0ad816307561594a768ae1042a575c312831d25260dfc584425784ae031403c82b907621ebcb4b8c90876301e401587af192d0ae612b80c50056365cb4b82ae84af095c0b18317071201e47518c8c84af00ac1b1838902c60c5c1d688230f8659842d58d96830701e40158c971b6236841c5897082c31ecc6474079981e00ac0b08079102636aa03cc02b021236c40b18219064205846cb8da10ea20e3403c836107562d140be80a32b9605541c294212a2e208441185bb0c4a488c3f88809043a07e419d868d110233b451b86ed018a0bf4090967a82c300ac6d08b45021236c42b2875104320e3403c9753104611943e1891b2b920a040aa83cb0aa650f495684cf0cae02cc25a86f88213058c015838d12e2368203cc02b00f2303c084802b02c233b4015811f1b62) (q (ReplayFast.packedGroup 6 0x1aac6f3400d8aca00321edc5350a750f66285888a83b315940ec43d786be28ca1e4c52d086d0ef619383bc878337042cc43b1867e53ca1bdc107018201da185c421000d08362938006838b36141068df1038a0d9418a8121072624bc3d28e6b1042208c41285311bca488c408922b0f7605ccbfe83b117d20c2c14c81931bf6599c65b430b818604846ec830b18aa18e40758eaf16ca20d4003430b82aa030c1c9837b16ca032465b830b12190ec648c8dd8838b36141068df106ca0712106cd8507620f041bf8d85041a06ea1e0cd8505320f046f98c0f032632da1e0c2990726361436096948763205c6f9420d93ce16ac65b41c5838a37ca067c0ff072604841068531019d083618f86bf041a1ccc3a74367820e54dc03b432384060dd41cf835a862f18cca9c407b80f6001a024c5c500924ccca40843f0aed09d6269854484831f6c37c4149862e09d40a4416d82da02fa08eca09188903e62ba84a68157005425586ba809b1784022c4a70811000e2b287dd0ea205eca8b94210c4a1b4c19c80ab088a17844d9852f06ce184c32986b1103615b40228003012e059c253892d088a001c28c85f30626013407c8b07165a2cbc1eb8105212503e607c811d129a2b6c1d68aee823b2c141d68af081f32c044a68aea809b4d9c13481d5159d000e222852f000e4d9c28c85f3094e3d341898003009a07546c1404d862609a4191804d0782090408e90c0809b2c045898b6d009a2baa001cf4d0626111400393670a3217cc07c8d8303aa0c8c1d883c116ae2d341eb800287830eb42c28af087630904001d10500063fca1d6ca012f8509065a883d716b5000e016817f229240f4860911b0482000a191c58515e90c4e52c824386360c8458941a7969a0c8459640f9888a1784309800704d255640ea88e91b0502aea1095170aca1f7428c8751064614b422886110c1602ac33194950b22186c0d38552815705ec08395170c4a50841c285650c8e22241ed858f0d8e1b2412189e704e2080c11b86b507460cac4748131075a36cc0b3831301f206dc05543ad8a9e4682121c5652a2e191c1ed817b020e0e141d698a93002090c47789910966225cb6843ad8aca545c32383db02f603ec4ab84b30d3204640b888e9070e53fa191d51706ce193c19143678d562a52191c0070672163218ec05f2af5086601e8218862f05247c3813b027e3d4a171d0e505c604ec0a28f64862707b41168be485c7427482e813f1ea90ae64a3845d000d0abe0d88d7e855b51dc2538cd8853712dc003428798461514a2542819bb204045f442758272050409e8f5684df0a6418f831b1b09098e23d965484af140c00a4243865608c60988ace84334b543b483ee842b16f49854001897e298442f800127f908160f98de10dce344a0f9c6dd0dbe34020e0c84307e506c6291851f1aed06a62a78086834b19340c38dc12ff5068622d85c7000d064642193b4831f123c7fe84771ffd005622b8015000d060e533800682c70f5c0034161907e39ba08fc4f70a6e13d2073c52901cd0316412921280f30cac0f7400b8dba5aca003c00b000e05f2005c0c5001601e4003892081af0db404f955d2a3214c471b87ee818b03140058079000e0a0438296ed02ba21f4ae18c2f2f263012062c00b00f2001c140880500f2001c14097952f26367a005c079000e0a0400580c1018a2d146d08101067a5bb461c95c31b2d03161cd857302c60f74376955100f2001c14080d702020cf44a987851bd6031408f95c30df22bcc618411f879e001c13e823081af01e40038281167a035c6c895e1185e53b45428d9b2d6a323a06bc16307ba1bb4aa886f9295e5cc40628af31b31002e003828100f2035c92380fb06e6002c06282930646135c16398192b9e3682005c163295e0e4c0b18007050201e406b8745012e491c07d83732b9e048418c8da1167a6064b7486fd1b22002c97387d1102a0b8c1438329058d002e2b1857100ee504c00540d780f2001c1408b431b3e5bec080833d12a60cb4b768c37012e365408f8db130324b8c37e85e51566368c38b80d6823f01e400382812df60cf461b81010322031419685731bd6058a06bc6492bbd01e608f80c101ae1f0490f922300f2058467695992ef65744a9996950186046c37e866b2f3e03120b0c11100f3047caa8862501821f0c0038281030653b4c508163031e058403c8c9714e6365a0c7c11f0306628434d95510c4a035c003828118c207045398ce28307047c06080d70f82488c0c18b0919da58746304183823e058caa8862501821f0c0038281030601e46d58c9711b62d120c1c11f2aa2189406087c70fea001c14095c302c20db46008c97168a027ca8c4161823e058c06087c300f230e208fc11f02c22cf43e092231032303c6474161800e0a040b0950502c5058606b87c1244633ac5a18111192a587440c8db0823f058c06b87c3000e0a0408f81612d7e01e4672416182c6035c3e1807919d5047e0038281034a36c2087c27d033661f206bc0d70f8a202c3dd80070502058c08f810f07ba1b4c0b084e50189058606b87c50f76058c08f810f018208641ee86d307360e743a6800705020da440587c101fe0c7c156833b11ed047e3e588df000e497c140410f800e0a046d185230246281a06bc00705021f1440580d7018a058c3df8163018a) (ReplayFast.packedGroup 6 0x36481d42678066226c94892b32b4a0f820d6c5a30fbe4acc95b889b25e612ec205419783d2075c133405788b61264075405180f6390a00cc4610b6647d42d985b7150216d4a1b85b908c2444c02b860f0b3a182c764918f22ee104c89c803503d207442148f85224a4d9c02890d1026e41f40cb87d9246600648c892d10a0201b4516961b208e0b3c1d298af060206b41a884c50cfb032437941979d923b2c0cb92f71ffe083c01f80bf2efe4cd405e8567249e11b4aaa460b88c2457c0f484610b6e183c7d6860304aa4d9c4ad45c78c5e36da214d177231210a47c24413a27245dc8bf81e90825095612a91b68827104c7c2458580be564a20eca9f0c15098e13191ad1f2210748d1426384c610a420991cc84c73e742078fa680af079c0f584610b6e183c8a285851d624554759867d0aea1b240f384610b6e07ac307858522aa3ac48a2867d0b7244342da915d0b3a16cc0ea911d0aea3acc36085c7207e4564131825b22b609a402b8699193d1b26252852e8d8316dc0f381eb0c1e161423091550b6615d4a1e46998d3216cc2da94368d33183c306846103d6079c34c807b1eed1a660dd81630b662d6431791588cfb3ddc209914c8ce71174336c6df144d1186230860d0c1e19b432ec0eb093206ea0b7c16f18411186339860f0536116c2db85b30be619b45a6865d02f62b2c5a384610dba52f446988d9243e1e543a48741061a1bf4c0c8b510e122c74a9a9533002e1c3c57c465d8536116c32e8b47169a118436e904b11b21e540d387488ce7183c14d845b0b6616d43369437169d19b62db85b3150119765408b2c8ca7058c8db464f895600521d8c437076a20943ca87470e921bf436983b10f01193678284311e29190e3268643084a108c7c4464da2ee3e14215918a8c873e0421891788c833e348be842523250d8e1908363111918ee6078c868c73361461386331ad918ae315840d08323e6a315cfa5084a46aa313ca51174d123e38e855284c7444cc4d80351f2105be0b78c40831f123c131818e8c470c94334461b944a023c3198aa8898b13143c0436386c60d84047461797ba03fc30accff02022e9a305d1e723a262148734605a3fe10c48f546038c0646fc8f584251f61180e30191b7085e3e6a301c30b08523eb22ffc45d041a2d5a2fdd44f067e075c96545f981f60e5226cc07b02a10b4626c87e084f7044c3f342559f5a104c8ea40d38ac6521412a89bf05a101362b1815f2ee61a3413d8577103a034c4ee8c690d764fc432685a10099176629692de8bab16f44d140f581ea1dca13ac2bd141e09d49f845c7894e1bba2e2c90102f916ae8039019084e405a2d3cf99081a3e8a2ccd1b523a6104c7d5458d951e14ea2c4ca910cfa165a2c2c585085e0c2c7b945859eee10a48a2405782fe175402b86150fca1fac36b945687f74cbc1fd458190c212e22a7c54f07f115ae3518a60863b176c18e45699cbe14422a7c8cf096914e697985378c0a10f2126c8cf097105be57193311042488c0b78c45311230f460792e917ee16ac60a416f98760e3c57183211c2a14a43d9808f252e310c0aa838506721d4429c8537180e4cc441088252446487c3dd8d6902a2054c61e811b01f605bcc3c8573295e3b44acc95d12a6630545fb80c30dfa19ac1d182930db209343d393a70082290229ccae300ea01ec29c95f311d914e66b48a83187914de1af88288a6b048468f447d8c8611f48c084ef232911f6275847c8a63158c634943d087e4d72295c6b10d5e31a49e042fdb0960bf2293caeb15ca1e145774525921e620c31d4489ae3a1222290c52d07fe50d228dc0c901be28d43d585311c6d004e97889df0025142e1938d528483090438d86f889f30a6c27c450790ba530227cc4370d5113de1b8836f011d13d6356933c89e74cbc1fc44ed8d8a22da272c5710246488c438957109e2030c38f43a7874e0dec27283a706f6147426e838506fe14e456344e589961474477891f16310e9e272856525d22c647878ac71036545c4cf8873037616ec1d388b5024213b4596869309e61b143bd888904260a1427e850b218913ce34992e913fa15943be85ef07b64bc419589a70a5a55dc21b829b231513b6a8b85bb13fa15942ec877d07b63142272c5650ece14eca10876b160e2b1c19f83830f022b7c272810725d2176458c8627165913962b2876b07062b7c19f878128422b1c29d8b070ece185c3cd80a91632095459644dd8da61b8c36e8b070a762cda26bc45d041a35da263c7dd24f1026e0758cb71be62fa404d8df0898b295c3c144c18aba32ca25fc4ed1fc112f68e0830b23f9102e20585fe8973102c26044b78816131a25ac40b09890f8620583e087bf102c1ef43fb88160fea1fcc40b07f112762058602887b102c25f4007887a001a214c429000d10ae2158006884f109c00344998972001a230c525000d1176295800688b712f40034425884a001a211c423000d10be217800688af1484003443b8a36001a20fc41f000d107620e80068837106c00344198832001a20bc417000d105620a80068827104c00344118822001a207c40f000d10362068006886710cc00344318862001a216c42d000d10de2fc8006823b262408e4001882e0002145c4170515043e194810e85870dcc161442180521b821fbca891d81015e02b89b487df))) (q (ReplayFast.packedGroup 6 0x38b201cc2ed00725b347b54039828a04fc8324011802211640bd8381040609c4474832b0072583c0a1832b0a5a08c201cc45902f60cac4748271002200e40c1852d020e08b49dd8db2845b19a409886f30246435a0c1c45902f60cac474827100220e041018567030602dcb02887f091a19020c1c2030287261432040119c5a11640bd8271002214b40838131065623a40c1401184e208dc01c845902f60e049ff808325ea09a403380112c1e08b4195960f1746050c16ac41710990a8e47484f28023004411b8114845b078c1f797008293514445497008073052422c886b045a05ec1958e2d00720e040aa852d0106004431098a900060b54a8b422d82f60cac474810704e207b60988183824642fa0a4c86b054605240aa8339000600520a4c2a308b205ec19588e910d60e044f3856708fa060c3b7823704e207b40a48381267662a41168fc32f42245a0a4c699022a052223ec10702621ca423e41838672060a151c5670aee0a8c22c817b065611142ca42a388b205ec19588e910d653b419c82a30902190a151c3810545165613881f488b31c9435b405780ae1654006418388b2060a370d31528a51ade0aa820307460e0435b805d2f9e220c2a241a7886e069a309c6a122d909460bf85af04a251c22c0c5811065182e00c861286230dc43a583110512182cbca46d98c1a247236bc46503491b567db91f50832477a21cc0c90cd610e2362c07b08b6039235ac61128111a9e1cb8e6887f308dc0db801c849b09341fc40918122022c94d41d98aca2cbca768d7502fa07646bd86a7040605541c187511aee52bc68d83a324921ad20eccb2f29da35d40be8e4f1ace12ec19c83830aca04640b889e72842346c1c38d771902048418c80c902e61f4c3d8853f01c6025c03d89c3085207647978957208d0bf6b9b9598819b577c5ae8465255a23f44228915010a4cf417e80cc8d8301ec874469d8996147c4e5469989a21442339c55917b519760058a4f001919361c194f32526222436288068b2b0a6c32e4527886610b47bb447f9ef6455c2179160878b05641d8c15700390eb68f791b3084e47a219ecff708fe05ba12ac42f082a0c2c7c7424f803249e2120c241049e3c1c2198e0e849f10bc2168e168483193470941cd8c560952054c1cd03760034317815b015209041278912848307340dd8791001902a60dd800d0c5e056c00580bf0cca02a481541cd837e07341b8970f16522a4c5ad41cd837e5c3c5b641bf837e15cc0e68b250eba2d5a0e6d4af2d7e2c7a0dfc17903760a0c0ad83cf1195069e18f867282f300341cd8178801b003459681a716a205ec56580c1169e28445a641a7969a0904585800d165a05ec5658b47295e2c741e782010f860cf413e8ae2801b0eac0d383ad169a0904585815506420ec45a894af163a0f145a78751001a2084770836115c653b492481bb13da2be2006c24116160c841d88b51078a2d3c3a894af163a0a4cb9880870ae60df40aa9223243e5decacc95092a66046c06186fd0cd61f6c2938209146e06fc10586d9039a16540a596710019149e1d88b51243e54cc33585732a121bf4911959901865dec08d824116160c841e28b4f2e62021c57c89ed124615b40dd43c5871a0f121d8c24116160c841be838d07622c7447783c5169d09065a38b4d0a4e1a745658b2d071a1b8c0b280870d322d4409482408d330ec434c469d8a4e2cb45a68b4712e6275c3df8b51010e1a669748b1c8a4f05ec5658527169e03045a8869903760e6c1ee86d301fe0a845a386e51e3a156cbc98a85136e543a34ccb4d02f62b2c2938b4f06f2033c1e68b1c8a4f5eec5a343b187622d3c1c483ab059e2d3443983c58f662d1a1d8d4210da60c541d88087103606ec5a683b505b2209406187950a421b9421b8748876315c41bb43ad95960f145a34177871a2f8c0bb4143a30e0eb47d2814321361e2431591d4875b461c1d8909b0272438c97a803d07590ec63c483ada3560eb48ee81e922a50eb621191d485a308a49e5424f84fa0ca4168400b95ca2bac0938adf049e2bb4c15800b010e530446f882b064252a437e83ad13d62bba1d6d2e90f022b741c389ba849f049c56f800b010e2bac1d6808f15ca093cb7e87c31046253c57792e902422b721d6caeb024e2b7c19083850016021c5728529075a149c577881b13ce06ec14291670a5a0ec2293c56508522b941909421070a5584a578add0a4e06ec7148ae302c62142293c9ed0e5e2b621d6cae52842545c2dd812715be002c0438aeb15b61bdc26794210da605542b285770a5a0904577881b16ba0422120c52906420eb421b828c824f05ec00580870a4e2bb457586990d3a0de409383c3050606ec0608aef295e2b74aa886250aca0a4c579824121762b8c455842909f11a760478ae50202608c56d46998a4e2bb457580c115de52bc1938adc8a4f2b94575817b2d7e023a093c39d15ba0e84a578aee80172bac0938adf15ca149c0bd80c1011e002c576412795d6049c4cc8aec824f1a6456d8aeb06fe049c56e88ef24362bba093c12715d51a661af963115d5183e1c98fe68c171a743e045b9969e2b540548aec8b6b048422e981c89e746648be8411230d131602f84f288c34ec433244298a5a15da0c0d3c70301104e26d800687c301b400a435188f603aa180cff12272) (q (ReplayFast.packedGroup 6 0x16262b3928e862728c407542c194961a7438841c98aea129202cc52d08a21134223817d11d20c4c0e4869b23ba40a48e1805920aa45a413c81cf12ae225c54d98a88393196c34d81c90582127439c873d0b12173c2e6912d039e454a2c4d3ed0816472c8e4859d0e590b0644d8899252248cc98291ab22964e840e7912a8393405432d88e90d36173480685a30816226c44c92b324664be49d082c11fde3f2c0da81c912ae3fb4a328fda86270c4c32d8447089a11448f8901f23aa46dc2e6869b0b4600bc205889b11324a44959923307be4e8405195ab2226076c0e4911c85af5c3c16b8587a59e10a216bc70513de1ab43be859705ae09fc303970f2ed6586c0be858f0b0e16222c7d4212ac6163a2c4c5892b0e55fc99c872b0ef9181e344929f05ae1c3c29686d52d2e5dac2c3970f0e0a5514bad827f0cce181c0be45878ac6161a303c58d06721004b6f860700c24d5a2c3c4650b0e4fc2387d70f28910916091824481d32f6c6bb8ddf189636dc0748ca88e0b1844b0646ff8fee321a379c79f01b2036c7a546efaef63452374c39b0ef20b222d5c55d0aae2d62275c9c5158d12fe27584bf1c3e404225fc4e9097d13ae7f4902509d6404a1fcc7b316b50eb61fc83ad082a0c2c80241cb8b56072c216830b20151b9624c901e8dab28b4b4b961a8c87190c39a91f88da3478c8fc84191f7516362c692948907002400284828d9b132c08089530ab627ea26dc4db13b51ade7cd843123851a6620f930b08f919ee232896327e1190e8e491e1081a47da310d7dd00410346033936b01a24f0223ec47d0821185e9e392ac8c2b43b421190f485470a8c87145af8c2a0a8408286168b2b16545b6443ba83e10ea110c3bb0441169e14186bc89f71234c21447d89f6103421191dc882346dc20891f084bf11f412f4599b142292405f459595a606fc5b5457f95a61c1c56b45498d1a612a213c2830d75107e20f84270a9210647da441fa3e2475420f8fac8a93105c21344fba36e46ac20b91c289e710342119150882310448ea44bd80ce12949b5441d8ea633542cb413f827e1b520f6c47903d904fe7db813f084a47d209fcf31083a12f427d84f32bbe2a040218513250204fa289ca8108ca158ca3f84da89f73c9477485b70b4113ce8e289db097a107420284f3310a1e2496b90ad026e43ca279d2d7027f04fc8f644bd883a3e5c7d985b707d616dcc3695de883b3edc21884bd0a2610744ed8f3109e51076218843307ea3cc427d841d1e16283a20ec78907d615fc20e451388664802286c4fb141d13ce78584dbabbe283c02193b50b0615fc43744bd886246c2240c44d05510a9e01e948c832b280c03393c720e63954729907720de3f34a08830b08f24ab483a800d01b203e4818402d87ea00b48399077082a116400c930b20e900b61fa81e9039e076c0f29067213e41b4840841508fa176c8539379007a4bd485793ff20c216bc15394630fca4acca388195005a083c7eb935d2fed11f623e84170846422223ed099081a423a22cd06f081a41c221dc5990b4e109420c91a884c7098c8ab4427a3ba10c47d2441b85923632207c12117590fe680b9009081a40421d8c6d715010eb6807840f200d0cf68ff91bf084647aa02dc56500b50bb62ee860a8547438420690ec85370a6c329429f80ea263c2188776853b45148a384172285097e12f909e84e33f7c7f1840d1fc109a657a8b0315f60e344b84263a29a10448a2404580da011212fd0950822422a0e5d009084640820a1c1cb028509761188037046209569ff935c8463098c12a826304623e4c2068f9e846f10ec8d2909709b64762118c263083210948d2422d84660cf20f6c0d90019072e0f6842d039507b60f684150616469a0f6c1ed235d06ce0d983b127b507b620791ce8397050c20d8427234506ce2b1815924c106361d684bd085a108c8de4183a29611e47fd41499ff2457406e8f7c828b011c45d4143828646b48d284172371050e0a191cd082247920a1c40d0846475a09fc42f23f503be26985ee81a34ffc01b8a03255902c62b186570e2501269ae825927e100460088381040605540da80492a8a03bcb8887550d9a0d6c12f825d016256d425940b1802206dc0da804901a203bcaa29711016208dc08a8011036e06d402480d101de55141c0971101624a8c2678859046e05ec45987ff27760ae40e5867a81630e0410198a901624f44be4850d04be097425940ef809253b400881b7046e0e0409f86692c4e02c44ec40d180920044138838101a219ec0e5940881a3004402480d1036e0e0405894ed01de04fe0dc81b32e02072c7ec818c81df134c14e86690da10346aa281b50e5102561ff8452809300440db8271036a08dc0bd838104060554474832b01a201242a4854b06b6097404a84d1027d01260bd8271181e00440da832b037206dc11b80490e52263471695b50a5a4ed430582a280930cac474838101de04c495198a92c1e051428781430092280c9d781f682870ffc0a141458a5a4bd428194910c160052077c56702aa04fc289852d010600c4305855303ee1194454864281a3303c00881b502f60cac47481b9036e0e04101834906aa0a7c079814501de03441fc414584e208dc1c098a92c1e02c414e8727027e144c29681490287020c3058642827f07b408340118022) (ReplayFast.packedGroup 6 0x8ac2bc80bd08da12ba02fd0e30b9a1a6c35186a121ee433487c93fb03b6073c85b90bd0516017c2629389010e0b3c38690fd0bca1cac39482192c3652743bd817080a700948708f6b00a6111487a81d10d361a8c35090f7219a43e4255903701b6003423c8feb0456089623080be83a3168c7b589d51fd6115c83290cd0b4627547f581d101b640dc255822521f242dc2e48267081507462d18421096a06ec87b88630d5a227c87c85c90815014e7b5802521c6005401190cd00a640dc25980db0d5e06ea029c02300a6074485e85db0a9e03747f5937503ce17b2011c69b219a015c01190f7044e0094222845121c2438c7b584770b5200a4006883103a242f2113c22721c2093693b85b707e6011c01c42278d36433401190f70d3e43e41ea8477001a07a47b5806d01b612ac81b402380ae008c2bb85430aca0fbc33284ad0456089c0e8844108923fac85b90bd21c224ac7b540238b66015c012844508a2074487093fb1ed63d74331822b044e3fac01190b6804b11347b5843f21c6014c876844b21ea0094237824d01ba3faca28856b21ed0936012843f089a112c2378f6b21c6014c1264025889a3dac2799065004a15d421f90e300a6112c87a85cd21da14b47428e89115242dc2d284a1270a40dc87c84a90aa6146c27694870b8600241f3869b0d46083c26a8fd121ed146e7b580dd1fd65b44021825907e6602cc6144f3a1da10fc871844b21ea011c27984ed01ba036c7f59375206d13ce02390ed1d0a3a2427980dd1fd6059c4a244f388de10fc87180530896093687a85cd049a43b2276c8a907e642dc2de94870d4643da22bc03f1d0a3a240b3859d00f908b62b39489045a0cfc0c04343819218ea183d2e91cbe4b7c183897b0a410c1e32d805723c90a7656280a9164d02e618c831f1aae2ca4668955102f604443128bb31a8631ec080855b01723074ae184751a7102e60fd809f017109c607d963e84d726a464141d783ae078c2fd9403060d098e96b94690dae5002116c567291209ac1a18180843318642764143853a13cc131408987ea146c2aa8143035e041c03b808712be0a0ca76837901120864bd3813104e21b9452941438aaa146c1fa84570afa14bc0a181e303d250d403093c70aee60bc3558197045915f62aa82a90a35155628d83f526ba01849ff803d0c2d146e1fa851b0aaa158c9f884650d56127ca348a808aab15541fa81cc8aab4b5c28d4527820e0f7403b451b87ea14bc0d0431d863a4e8226cc01102f911fe08398a100ed00ce01983de88c72ce45978b35166e1b743838a7c88ab16f42fe42f18042192434842e78a4e11fa156c01b02f9094e956843f11f908c66e083e30061088e22e84d884431e4c66f40bb9a0e02ec66f815f86421e3a05dcd070246148c05d82832e1e345450986ef07361ba43e890eb0cd61eec43a84c90d72109c08f85b307ea3b0430486111b8201ec2da8ccf141e12b44819746817705ec08985af0cd242cc14c85af174e2c546888cff0ab602ec33e83972d6a37b468a8d0725c66064974866b0dfa48f466740f78f0a06ba05dcc6d0176333c607937b1a2902ee6368463295e303c68a408b861a142c6ef8c5b197a0a24bc9839f04065e743e0404d8a0604c200dc08b02f6006c05f97c7301a02ec9ba96ff02be2a1413980431252527402683d11f060bc407b8e251d1204dc72a40f793ba146a026c3ef0c9d006e0bd801b009a03dc0308aab266e1a542aa40f7809a12ac00d849702f600542ee86ab0c16094c13e82592e3901b622a8230809b006c232856302f64fc4adf804d13ba01b49a58009044216cc2d0947701ee397a110c5630036125c9f8817b08ca56fc02689dd00da2aac9a5800905ce0ae407b895102f61494b698e2481ef03e4a3b82ad07ba2a9a036c39f00da088c11592af0aa9006e232817b150231a402180f72b7e05ec6348a81008603dc99b806900c2006c11093931c463a1409b8e66803709f400d422182f631a4540804301ee283c2d3857d0d9e1b2c1109819271e094c35e45a78086397c29784fd28d2169c9da9819267d15f6507817b18d22a0402180f73016158c21484d481ef277473e82bd064603dc5074555873e0dd405a92eb0c925f2415e425384a6158c96f846508961114a1593fb095a16cc5ce86ab0bba3b043aa92f10782154c1ee98190d9e1984191899084a705ec05f97c72dfe057c7608a8512523e0c129949d0a3760541914233a94608ca22cc52d0ad10fb604f836d0a361fdc39f807b00ee1554214426186ea15f20e3d8730b7e071cc2e9299267101ae2549587007601ac13097a7301660241a385750a5a58b20cbc28303d6065a12fc17b0506044c341907304be17cc0ca845884bf0a0c8398ec1084e097c0ca842d084639640e4908c832f0d2cb5e839f0d1a065a0afc17b017e057cb7f4257a5d24d941f692f504ad1bd613e83752f6a0f0c69b8329072604843a78cf482e350dc0b886628d3b0c6499140278b4a009a293c5271ef210c48aa44ed8b7613b2309d15f0c2645a2039c07326ba09849f846678aca273a32dc24f05da1df2313c5e10c15181e31386f515ce2e920a7c14f066a1ef2078c0f12e6a4c7401f92ac8b73549c507459dae6a283a1a5c34b14c9165e2dc85970f3a027c5e945978b721e74621436386c604722c7c4cf0a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x108c70b402f8ea2159425e402d9c5a00a42248443008a00bc01a91bf23d617ac0169131039e459a016d1ff0b46465c7908f230052000401693c515621f942dc929100fa4c148134035805e00040a091410052110c0178001028245f48c98449233217ac02281db039e443c89485cf024606bc01a85a30246044c04382a1035a0662017c0290892000401b8029088627848af81d30052110c4f080470892452c02f912303063fec01785cf00020d648b892f313e620bc18786132466086414b82cc80bf074c014844313c2448c0ef802908862784023910d0b9e00d41ac887722e2059c9df40478052110c4f09166808b0ffc0144037a3fe05040239198805b173c16986e1059900a60168029006e07a402293cb00ce457c8a5840d22a50116014803703d600b40008045109a230c02f80bd0272426c2069092817b461c206917c80bf07ac0f485f30062019ca0893c71d824ab407c888f032a003409c8a78806f00a4016847d00ce4f2c01b819d109900de0168001005211f403393cb006e04e402f842322fa07948a5405f805a00a423e806727962e8c023c1e522d100de01b9092808b04ec849830b214900de21190b080671a746a683211a3d00b60148a03005a07940f5915322d2105c8af402d8052280c0008033089e00dc16a8b5f005900de84d8139230d00ce3c48029007a280c12a4029804600c401485f3083e00cc7d68e2308463e6c01b85750a5e610c25286b300ad00de71185f3008a107a019c5f3006210ac21891b71e2200cc01b4045806200ce286852e805300040148fb50066008c29780291f6a182c02286b11efd01160148fb5008a3eb401180471f4a388c01881c9004600a47da804500a63eb430580471f4a388c35c805f09624ef40f38ace80bf00c407c40539f5a011c7d292d71f36388c0188f4b03da03e47a7404787ea4b5c315404580523ed40118e231f5a00c4022862b0b6e00e2022c02300523ed43058e230062011402940338bc617842ef8f6f1f4a1b4416e84ef063900a6011802923e200cc9cf898e808b158c2f08047008a4f02019c001027a19040f3915e8053008c0008029006607342f08627084a3bbc0188137027a424c32081e10aea444402286c90962471c02f813f0c7a4ef4806405f8d62452a029c5e10ac62a0423286ab0dae258a019c419004600c400085b725ae00cc7808039a7e2283c176858f05dd00ce96b81370c4e158c9cf80311cce011c01986b10071011e31385630d5600e6a3494008053109435b8029006f1e2414f4029804614bc794841f00621432011c603004600a401b91f1085e3ed201bc433085a3eb2014c603004618147d840238aee158c96b4001a1da0004870802300be00a401c800121c2009472f80370a22068487190f1004638844d180770daa13a487e4039800243840148025006e250c0d090f5004615dca1a85d50ace4ca40234037805200048708443004a43d401c80290002438401280370aee008c22b8145008f3fac87b86a306a100de014800121c2110c7b5802521e2008c34d8039008e56e422b90fb1fd61cec06e849d113a218425b857708f622ec87b402980460004870802921ea10c420b842d1ed6438c15390f08053008c000805f21c1008e00090e1004600a42db803721c6105420c90f126163daa01bc029004600048708e851d121784adb8f6b085e43c444380370d56144a01bc0290bc2000487080231d123a14adb8f6b085e43c444390f900661ac40ee813f28d242dc31e8fea8067158c35c94fb091a120c24940298046000487090f50862105c7b5941b21c5008e00090e1004a4b7a000c0290046158c00083d51d0a10941518f6b0bc203441d8860a8053008c2b1846f00020f547428e8900663dac0148037088a438c02990f90bba2a042328a0f0b664fec01083c10d8e43f487d85d70b5a51bc9cc83de80a7008c23780010ba651bc41e90cd25220774bbc90b6806f4b7c01140338046000422892de8047000405e803308a2112401b80230aee03ac2b2982f08ee0fbc87b403780021844019c0bd0616014c8784001a1ea00cc8668037206e07b47f580010d361a8c87b86a10456089487c4037806602f430a8037088e43d41ea98090aee43e42b386a1301a3fac23c8537260900de019861507aa00dc229403387aa4ab4019861521ea000434d86a30d4243dc86690f904564b7c06d935d003655b206dc4ab088e40dc06d8f6a807f00fc2f8403382da00cc000416d87aa4ab20a3c06107c100ce87a90cd0d4243e435190f70d36168c30a8e851d1208ac112846f028e283c25c80f110be41949488032828f43d435190f70d361a8487c90cd0456089430a846f028e5ca485b85812ef1051e87a86a321ee1a6c35090f9219a08ac11284911d0a3a24a1086570ac6283c0bd92f12ada17bc14340018c2a43d40a3846f00023dac01485388003051c96f814708de43d430a84470002438a0a3c037017a43c486681e521b6051c832816700f902f67b580bd1fd605b406d903726ea00dc01c416d806e3dac2bb800d08ee43dc05e8feb02da08ac86640bd81ba11e4006405f849a00de01b805f1ed610c421290f525ae438202fc03700a7014c15390e1316e1852029d0e30546105c93b90f4806f14b401290e100a6114422390f521c6017c000847708f243dc7f58037219a) (ReplayFast.packedGroup 6 0x5ec094825704d30e6c1c68b3884af04a40bd9545072e09a2094c28d05aa0b7c12b81290461095e2b38577005214bc28182572d0e4b5c9b282e3a5ea073216fc17b0ace2ce42bb80290a5e141494f42d5851a05ec16a88c116710b5614682d511822dba16ac28d02f60b5416f904b11822d6a16fc8c116d90b5646988df244620ac8648983020e21cc190968716d90a360bd857305aa00342d5828d04d20b7c5ab8b3516d63bac1b295d30c5a5ff4b458b130f4a002c31286d3164a09fc4ac42df801a1174a579731020e0b74410886511a64cc459b8b2f16321b740b184e3116217e451d42dd9d1a01144d8428d85be52bc1468b1905ba0174005428da95e1a6c19082e316b22c9c146872f16290b8e13c83650f6628640da8b1e85bf15cc5ab8b3516d63bac1b282e285ab15cc0bd82d504d2216400582df16ae2cd45b58eeb30560b8e58987a518110b7e13c85730ee252bc16e982b0642286416f81b503ce1ecc59342dd966e2cbc58c836f29820be446942d582f660c44fb800b104227044698abb166d09a61348b00857f0734a0f841e84430eac18d8220814f37dc6f080a72f76344a155cb6d15ae128c5ad428996da2ce4190838d046109ee24c8a0f1acd09ae08097f0847b039c19694a884632db41fc8b6e841f264c275800c82e35c3c0be4159abea39ba0a7c31f099a148c091832d029d022e15081130cd208c42d7808b0c0e42ca045c23d054208c42d7866902265e4c3e387b102b21b8c6398a21054216bc05081130a7e005c15f8017197a083c0458f8282b35e4c3e2886906d209ac03b81711be20564075417186d209ac03b97930f8a1e543dd87c7109209ec6e58529063e05c429690a884f712ec851423d854208c42d786690226377c6dc8ddb17ba0c7c2af823d0d7e42141938d40847b0a842d78db917ba044c49b823d0cfa005a11ec4bb20e508c6118823d01fe1f24b2382a10dbe171c510423d84620a843348bdb0c0e0c7c11e8327233d08f61188bd917962f6c150860706d61d8c4698811063e1d2c5d58289024237ec11e8909181e2e3a118c6e7020a0a8413d41598a5205d4854852d02c504a61908b6c81f301c49a040f782b2123a070c1bd1315011e6b38f0f176e0e6c023812901ee35b2023cf0f176e159c02380b38a5e15da023c0311e1e2edc0068d6d295e3464149872f064a59a463f80c9299a19ac014856702aa04ac483935708da4aea004c3b70cca189405f85190a5a011c25d8009011e313c625855f0d9a132c4a983d50f8a21a405940098c4a1994296804709760edc05f823100122f6c2ab84bb076e1894243885b0f6a1fe40708d4f01860edc3328565017e207c1bf876502260aac5d240098a5a0edc33285650ea202fc22f8ff51c6203e42a9800909a65cd498c8fd31fc604dc09c8f4903ca3ffa118c4bb0a5a157caf08a1b0f821f1c3e283372446215c4348485090e0f5429e80b32192374a059c51902021384369853b02260d5a023c3b718822f446df8db706da09ac2ad86d317ae14ec1ee833719ea1c046b640259c4608c447f80b3002a0f8c0d08563004a37041718a0f0b224fec16a9319059e0d9a012c0b30342005411888ff27e2119425786950bca17a444b8f5d004a3e947b78fbb059e0b7402342e3846223fc059801507c6068423284af0ac6166c1e0813b25e2501c29382cf97720092059c23111fe4fc423284af0ac6177496f844b28564ab49fd86ab0b66388c5ce83c11b82283c97882cf01661e0419f82ad29e6583c93f40b388ca12bc00d93f10bba16cc6e082e3016605f2171d3f108ca12bc4c88e2304e908c61718e2310da119425785630a5a5efc54183e51c7e143c2ef8069046206ca171c2e325be0c1600284cf0a5a23f41699469083d0b4e29682d327e10b8e26784d127e20b8c296830505a700542ee82d2860b134426782e30a5a152c2b184650a9a12bc0ce94130072107a171d3f108ca12bc2b181a100da17742db819d00424fec24f42d5a85e1b2c23284af27e2532c607980a85a71194a1580150f46182a167c16701e10b369ae84650ac63abc203807b08b60a9c9e38e0f1c225554517891b0a1202b407882e2854f4f049ae85e708ca158c24f849b282617f45018dc11c46133c9ed42a38e520a2c0bd829f081e021c0908d4b299e574447287c31a7647e406c8952853f048c145429784d60cb4470428b82620002126c9a3038222a4002897c8457266c9ae843f1501089e0988225839e021a10cc121164901f60508101203e01f485241ed8ace055451683c083c30784379879f01ba3d3a0f0c6f31f95077e00581df03c22f340f3cb1f0e122d6a0f0c9ab15ad077e5698bcd16ad07769b6866883b735c46e68a0d1889074e0e7807683a3041c0e7c1230001018e296976e807b00f40418063005107260048005307906b65838b39165e15cc1068e50833b010c5904199869e0d1c1e1407f869a0d141e1401d810201fc00e41838a5a38b20b8c52900f6116c21b815308261d220b6c155079638a4001847c828b4b645c441418ae2048c29181010ab637b4196826b317a1cd4535413f873604a209ed29d30ba0c1209dc75509a6283a077c56301de2d7207cc6650ea219c42a940db824605da068c9a10b09017e861814122a9011e2ed83fa808b140c01440379d82069201ace091c1e)) (q (ReplayFast.packedGroup 6 0x140128039032e4ffc2a486ba8073001400197ca800b004c011817b000a2d6456681bf026a2d6a012c003111d004e01198a1000a53b40bd80390d4a004c304858d022617cc0018ec106f25e9c710852f0aca16642e08751004a01342538f4d03d6097c0ca8301093204e47f14039802618242c6802300060de4bd38005314203040bd800d159a2d5c5ad8b1f161a157c0f3839b2fa9009600180232aa23b041ee85650c7e004c46e92f108da388429784cf06f2182402d86ab09ce5e9c28c98a1018205ec2cc94ed000a145c259811b26ca065c03480d5087608ec31b830d03aa077c03d80250d4a03447a240138006008caa88ec106f25e9c31f8e210a5e192c1ee85c129da1d442b286bb094a0bbc34680150dda004c1dc826c804b01ec7ba402382fa095c094807b026a008c2f9800500720e340128de108ba0c8401e8d012ffe20943ca87490da60814a108de2807b00146f0832108ba0e3430485f306fa15b46f18365130629fc41280fb0f761e542da87491a861b4c52d40258046009401880050ace5654a2480290a3214bc08d85032716141418484fb061a0c6c1908315039a33f40eb8d3e8073008c01880050ace56546bb84d71af65cc4a5781071a360094a2480290236140c9c584ff0a0a0c240b684fb04f60c3432181cd03ae19a2012c003005234f435c40238ace15dc001852f01321f3401e4003800601ec0114003804a0a0c0be80030251008e01282830072512401181e9055200f6014850308f9008e11c80230506512401c802500a5008e012827f2fee008a01cc283259e02ca012c283259e02cc141817d1c5204a403d92cf2b2a09e42328051034a2a04a00803d02ce00942039449015a140c4d74037850609fc1db8363041d008e011841f28d20732002c047000a0a0c0be4005806e00140e68039006e0114306804705a207ac0f1806709660bbc355806d2aa2167c334897f2eee00a2036c04702f9019e0228047032e05f201cc037000a011430680470a5e022471092df00da01dc16881eb03c6257c11b9435075a077409a8197031500de0228609006e2a8c0114037808a00dc0f48022806f0834014850322cd00160228609008e4b5c94094690ac600140b88039081214ac2328037280100e602292d70c1218346e0806705064b7c760803880cf011496b85630c12565413188fe808b08e401e847d031a0114033418d841a08e401e833c8317165c08e83b70316083a033c239007a011c2978e2108fa04cc0338aa3255a072c9b598330de2165c1db86dd031908e620f8023804608e40144047808e095e71480039c425084a8b80030b7602620b6c16d1c41026629780290a061a62023c135008d01462b3858b0d0a2d22023c09900a2095c094817b02aa159c0238271051a5cec46992230ff6432403b89f716623514645866b161d0a36138804701320144094817b02aa159c6c785730f0a01dc5988d4508723222138c04700a205ec1389831185109c604c8051025201ec106817b04e20e041be8209180509c62ac80990dba011c0188051025201ec106817b02aa24045078c2b099252bc3c2820913ee304403b8c0310ca133c149832504e21382023c04700a204a40bd8d711b1e058c146849907022a5c615404781320144094817b0f0a01dc16e88d305220a94a60835d051a011c34542a5825205ec6b78c2907020a32148c09900a204a403d817b2e7635bc0518163051a12646ea816b200d0266028812902f6362c66b8559069e309c04c8d6d0146058c24c884a813300c403d80990ace2cc4059409988de0dbc0bd8d8d0ae6288c0aa8c8713ee283c0fd80c92c3a0a9446984c907320bf4a6787cf0ec21d7c40086770ba202643618290869f05ec1c0828d306235b2131c61104c5099e2d8826684eb09d49ae41b5874606d20d9c563036507261f281c881df055c077402f888e00ba001c15500050d36ae18338812b14b404a43458ac62d7219ac52d26bd0cce0d78b90861706bc5f342f9835e2eb216fc1af17c104ee0ab813a85ab159472e422d8d8e520a0b8c65504fe5eda09ac689253e5c3ca2482d702e214bc28084b32cca0cfc46088a524221c5c46e9545028e4d5a06fc565299101461068257025201ec06f8051306204d419983b31042208c4fb922b1a26412c68a40518252014406480c301be01ec12b820d06660b7c13c868d045a3dfa028c0df025201ec12b820d06660b6402882df04f20044346915f026a126416a880f198d0b7e637899d18da17d4631405180f60834199805109320b5449d8cf680a301ec02887990ae60c8468940df86fa04a403d856702f60a3406f82df02de229413f914b22be10347bf915300ce060216fc0df0252095c462821f05be01ec47e809713ee0bf441080c301924cc4bb98bfc85bf31744b88c5e81bf04a41be828d0062095c0bd81552ea6208441392230f62432408382dd05aa087c50788fd099e037c3d18a8085ab373c4b88dcc81bf01ec2b38155012e125c06f80c326ba144c2bb428d88de058c24c88a5236d08262ac831f020a20b446a8152836b06d41be8a5f064a0a4c1049669120d095e0bd839b071a0e4c6918c47036a35ec6c78335065a0e1c6c686dd298223643dd880b04ae046c52f893119c1095e0bd8d8d1af60834094807b02a20534186831f01f633841be8c168253) (q (ReplayFast.packedGroup 6 0x558a020c17b008900ee043817b15ae00de0a08b5a805b00b401b803b00822ca418c8025072604842ec845d02f62b5c5ad98bd04d60dc40ef95c316dd0116c2c8ad6808301042ec82268083000c0dd981925c617942b184370cb6119496f868f0082021cb0d8131024639e41e04041b0321414014403d824209aa01dcb6d02f62b4c0608b6b0ac2606437e8b2504320e4c3a78b1300060dcc0bd8ad301822dac2b092e3074206ec6078b0106520f0c13e800b0c6207ec5eb80972bbe13d49564037966a00dc0438b1912c22cba01cc319047900de2ec8003005a2ce44398b35037610dc22e8b2f074e137459b8559042e259c563863112022b7a016c003005a119401b80310ac600e4083891b16321dc40dd81ad02424d8475f866b15ea05f4258821f057900e60168d46806f00b458c85d9165e21e4043402d8ee200940098023a6ca008c1ff84070a1200c40d94023a6ca4fc49ae88a32e4a24fc268813b006249bc19a401d88ca158c3a8891b00264b7cb92804d095d004e2ec8028801f05ec232856312360af44ee8a0f28fe133c9f8854528260fa405a8cf905a500161be941c8007000c13c80448007003c00980030ace10a4002861129da38a419c838514e200da009c005001e000c2b38429121e04c43088013003a5774076934102d20454550807105260c94c39948b05890076007802d004605ec00185670852041c002811b130e62a41ae803918ea007201cc997048639aa01bc0f9315100b60098005001e000c2b38429121e04c40bd8611277629c413f83952f561aec0e086692b7601c49a7812f2c4e00b2011c013000a003c0018567085204c444b817b0c220b5c1448023277629c413f83952f5624b433495bb19e24d3cb1386bb005b09fc36c82ee8047003c2b3857702f6000c16b8289002610a40838005112e223c00e81e104fe1ab4aee81e5089a076c0c7898700b1004e0028003001e159c2148897002615da00ec003000a003c2b38429112e15dc01c81e0802705542b3800305ae11949e0935d07a6100433f81ed154210fcb1381871501003e0be800305065eac007852d08520ffc011400f80060a0cbd58611084e00740028131121e0c9c1e797b52f4e1bec334803b0a4a0d0417f806f0bd208440c3800f0026001409897b5064e000c30882832f560f3c01d82ff2f4e007433484270bd201bc1a08211030e149444b82d7111e165200ec005000638bc0be828306f25e9c098400f800618441db883905d10016001802d2f56003c00e86110d761a14002858d0312044c269940e801f003c00ec17b0079003e01b800f064e05f2007c17d006e010402380bf0006013c00e8051001e120401697ab1d82184435d97a7079e0de40354051805a05f4193834b2a5d013e01b80410006184401686bb2f5605f419397a7284e07dc1bc81c6808f00dcbda803c806f00dca768005800a074a01bc053008200b400197ab1d82184402a86bb001e15d4002803730c64ce4ac385bd09aa011c0f8801d08da3b0c2a9404780061844023403780a601040018611005a1aecbd5864b049a00dc023d29d00ca005201bc00300a60b5c01b83a9000600b4bd586110d760ee401d86850b1900de001802d2f56192c3a880531d82184435d800f0aea001416b8037008e05ec012859907ba0de47a683c3003a0ef419480932991011e3a88ec1000618440be9421070a011c01d81ef03ea1bb415b801d09aa03da023c38528421d4419582b51e5e0d6ca2289c2806f01040018611005a1aec02997ab0c9609343a88ec100aa003c2ba80052c2612a4055803701020d6c961837f06f201e2022c6b500050106028804107ea001423f802d16a611bc0018ec10c22015435d800f0aea1a6c9ae804700b611341678001173e013c277804480b7000c308801501220072028c02d16a6000c30886bb02760bba020c02d16a6000c30886bb2f5601442fe813b005a000c02886b5005a2d4c00186110d760014255800f087e111cbd5865108fe252c760866b00aa15d428c82d7008e119429992ad006e0234056805b03e207d4186804130260ac41948387125a002c23183610ade08c202dc13d02f9014e001802d0d6901460018611005a2d4c76080550d76003c2ba804723c6000c30891dd23aa00b45a9846f1d821aec00785750d361194177843d25e2218c8f0889f07f9011e2f284650781011653091f8807b00140e8403994c6000a01bc3550f5900b6002828303a1004e0018611205e40a439c87312006188c816400f800a000c30882d725be38842bb80770ace004c0078729007209fc1418279006e02fc25f802d0aee159c00192df017e388430882d707aa61042e580e90a3e0b0481240398006004c2bb86112f561aec0118455005b00b415c400f802615dc2b380050006184416b800f0d76532c0be83cd064e3322011c0030c22114c4a188ba8027003c0098e2100064b7cbd595872f6a5122009c58300064b7c308800f0d761a3412682b9005a114a007c2832891001600183ff08b1000e0018023002600142b192df16a6003c01c83cd064e0e741e78ec106820d1c334897f007a2a6c66481bd09fa188201ec5630a0a4e2c1818467086900e6007800525be000c014850326ca0644171400f91fe0016011817b000a02fcbda97c7001e04b4014402583520a8a002c0230006) (ReplayFast.packedGroup 6 0xb405f83b70cc638e44e4406580a20164015973100b704fc0434059800600ac2b9839b005a00340dd802902365dec75f87cf0faa1f0c47595e10eea049c54297b5134901460018037005a00ac00681bb15aa2b4caa897310c4a021c02888ab027e13e2028c02b009f15cc1cd9223243e5dec3ba811b007b1bf43438028806f000c016802b0ee200340dd875902f215742ca839b2e6215cc0438037158620b4469921f0792069a01bc003037600ac01687710eb216540bc94af158a00342ae862f040248ac3ad86dd159900ae01e8b5b000600b4027800d007a05ec56b855f00562c5ca6287c510d20da45b6831f00a22dbc01b808707ba1b4c2b282b32e363c74ab1811b02c614b4326402b8006013c01e817b15ae00b4006802b03760f3cbda80171d06049a015c003007a013c0288b6f07ba1b4c5b6802d001a06ec59480b9072604840bd8ad70abe2d6c2948101005638ca028c03d009e2d6c0bd803d16da5afc56b403d809e00f460797b5000600b40279819007a1c84043817b018200340938b4b0cca02fc028876d2056234c502922330490146001802d017e19945a58597205500f60278c0f00b200b4060817b053a606437e803d0242014201ec31915aa2d645818529072200f202cc003005a013c0608b6b02f62b4c00681bb0d022d5a028d8190dfa05ec060802d053a02a401c8acc809f002c59c804f00162cd41d38b2e809f002c59b8b35009e2b1cb5f8b2e809f013c001800b005a003433281bb166e18bc6078003050a45aa027c00b166a013c0838b2f116a13749748003001600b40068b370aba06ec3178b35163221cc1c9812101ce259c37e85f3086e14b419a868701ea5efa027c00b02aa2cbc001802d001a002c59b855d037618bc3a984dd2aae25843ad8b071632234c9249223304a2bd2022c11b0051002e0228b57009e002c0228b6d0aca01442148087181e2c041c5816515662c4c37e83db0ef90146001804f001601145b6802d001a058c3338c0f16020e2c1d585ff237e14bc9748693164a21cc48c8ad32a2e0424323819315162c4a005c00303760144005804f008a00b40068a3f15a60ce447c88212446014c0c19889010d0146001804f075600b400680590672016c028810680b7000c02c804503760554027875110f205940918b2516263afc9248b0080b3011416d8ad2809f01641c6804e80b301145b5404f800600b4006811703750116001802d001a06ec02d800300ca00b419081bb075600343ac805916b60e3c027800b0c6628fc50695cb159a041c0228826809f000c032875900b22d6c01683210376003402780a51599013e00180650eb201645ad804f163e1d4419081bb02aa27b457d8067a4920042032c0650006013c01681bb001a1d6402c8b1f023223bc0058385147e2b32032c003005a06ec006805b82b20192027c00300ce1d6402c83ab00b6041c1c4802d064206ec006806b001628fcae5804f159901ae03383830eb201641d5805b020e52bc5ad89e715f60b540c986590c8e2c341ed893280cf000c01681bb001a0584032c05916b1016e02d8003071206ec032806700b21c340168125110a148c190800d1d560b941978185051e06ac38c8821104a07fc3ca89650e8e17dc3754067800600b419081bb09820032032c003005a04943868389064206ec00688850982000c02c81250e1a148c1c48321037601941d78821104a204443887951d560b9408f89650e8e0a3ca4d85f7117101961c4832f1d56016e40a80c480b3000c0dd802d001a0c849ee838d00b60ed4413879700b2015c0b184f9078e2d2c58a8353236d016619083b51042488c9ee85670756016202dc02d0ace0ce4029832107560ed4410922300b3622402ac429020d014e001802d001a0a6c0dd4051827e015c329404f904e18cc022c797030613e2010c13b01de008420093f080830104022958b255a04cc12e4045800601149f882ed034101160018e210ac6189c15c8241092a53ec1a281c9099e101432480cc8083000c3a98a812bbe51a40218041048206841a284db010a1344203819d015e0a141734041abbe04ccaef8a8100860952016c02d25bd00fe0e681eb017a464a016c041007e00b42968a7b010d00b601683ab007e09a40208b5b16ae171419089f72f362b9201fc02d0ea6252401f80468083010401683ab00620114aca80478a5e11942b1834528fe555426780850f165af41829336808b0104297803108ca158c0228155271600a2022c02d075601042e2800b04d21e1c15540418a5a021c01f8571005a0eac13484cb0a322acc09180db3112139400587d10faa1f0443a88eb2dfa13c42bf83f51c9e4fc4b738288807f14b401683ab2b2a0d14112803b82620f64a42402d805a00ec0208087007e37f2020c5d90ac615dc016803b0062158caca97e5005100fe01692e9005a00ec597802d00762cd40698b37010e147426584dd003e139401f8b0711a603ec1ca973b001500fe2ac8507065a2ab201dc03b02f64b8cc0c80c10ea60e7419397b511960dcc1498111058e3c5c234931d007e4a6a01dc00300762db40dd817b15a64dec5148b0116d619d4aa894cd0186266a01dc041010e5cc401d4041a5be14b401880290256140c27f83f7141d00ee001803b0bb2158c0208b6f2aa20f7432b92df0132131c30585e30b26)))) (q (q (ReplayFast.packedGroup 6 0xc00480eb006e00b45f4804f1be600f465b961d0f9e1f0c7498dd8807b002c0018037001200b45f480eb009e016c1ee95510b760de46f980a1073e2a1418980bf0cc61f0471c820b274e488c90f97a905922914079803d1bc9016e0058003001200dc6f980eb005a2fa46f8809b147a092c62a404f8016000c0608c0f1be232dcb7480c9072e1f0491190c90c1e27a403b403782fa00b6001800902f6361200fd223009e0b240834017914a194a006c13103a10026001800b001205ec0168d6d0976005c0068c270c72028c607800b190e007c064839714e90036005800902f600b46b684bb002e159c00681191a420d0c090860f00021f4c09887b1085200da006c00b001205ec0168d6d0976005c6c5800d00f6303c64380c91c8622b407185710cd61eac08396892446183c690400d801600240bd802d1ada362c317855d0976005c0068097181e007e0058893190d0036004817b005a362c1c080173152003429683ff003e042c086891100b61a5c15e8a8680b7002c004817b005a35b46439435019222b402cc0610cd64d5a00fc01112ae50d2006c381315203ec0bd8d6d020e00340058107024615c4317855d097635dc15784cb003e49442788cdd0dfa175c96c8c8701920e5c44988ad29fe2ab404e866f04a2066c889402d802e00240bd8155005a02dcb0795c301f6362c1a28901255a13242ec83d51aee0abc083855909be1394432402d8006002c004817b184e005c0aa8345005a116c042807b190e0a140648f772d7a40fa016c5d9001205ec083801702aa0d142648d77055e139401688d3070e0cb44cf96111b1500b62b890c925ba002c6bb812303622acc27886fd07ea4b649f8866b0dfd005e004817b1b1a15cc00b8d6d005a041c09182c926c21f44335887527e20fd415795531aed00b60058573073604fc22d86c101860b3200bc00b000600240bd8d8d2d6a321c23784bb005a18e431780171b1500b600584bb001205ec6c696b5190e00b402c803100f600a4028936525ea3eb202cc17b1b1a0e6c09f8f13020e35dc0288a4b156500b60058003005a12ec237866523e900b6001800b097611bc004817b1b1a5ad46438567070a005c61380a317f1005e3a8817b00a23484b5b8107027e0d343298d768013002c0be8009002e0304ae18a8500aa00b45f896b517290156005805b1b9900b600595510c4a2a140608023197e00b4b7687c124465ed4b4a8c76805b0404654402388ea002a00bc00b001205f400b802300aa5e3c02c8dcd005a016eb5a8c9e80b3002c00b80550ac25e3c1d098190dfa1bd202ac00b17a201545f88c0f25c629dc5ca405580162f44b5a8b95073e080c13992a711a65ef45d28053865227d2011c00b02fa00241ba802304fa014c5f896b5172a0e7c44196a903723b044ba82f1141e1b3c191405384fa0dd41d0981925be0f0cbda82bb00a62ec2011c0171452008c02a839f04e6303c02c8d55062204446894059981e029a02ac375197e09f41d0981925be0f0cbda82bb00a631da011c00b11c6488c06483972c1605cc03b811b0025005e005837517de005c13e8023197a5ad46fb83a130324b7c1e182bb0a16014e09080008047002c13e8375073e080c60797d31bee0164b5497d100f601cc0db8d530046020c7af40179b96002c05080171bee303c1d08cbd0192130a00bc00b014212ecb5a8103197a030c1cf820304e6122c953866b0f561f049b080e5026e5bb2004c00b02fa002402a801711ce5e3c62d863300a501660058df72d6a04fc65e807726f65adc6a94017802e016c312805880b7002c96f95df18d214c467c892c802f002c96f84650ac6005cb5a839700ca57b4471805b18ba488c3128753219231a42a3955506f501960058c5b1bee5cfc1f6405b801657b43f48101189501560058bef011e13dc318805300b20eec00b96b5019207ec5f8971300a90166005800325be3b048af916b1d86116c4228a0f0a5a4c640e9405591a619cc3b0405380060edc05f8cca8013002c060800917e25ad45ca8053076e02fc13b8ffa80a703045f8937b003a03f41514009801603040048c5d2d6a2ff402a805306d2044460640558006030462e85732aa20f742dd87c10f86488c4fb92e7076e02fc3318c1b1c7211ac10080de80a75bec62540098016554431280c10aca0db404f80092df6057406b80ff19fa044465440098016000c31287c10f8e488c3d887f50d8a08742bb852d066e002486488c880a30554033403780f6038a016c00b17a2372c473824b1b9900ae00585670aca58dc08b8bee804b344462d8dcb076a155c1df88fa801b002c43d87d72c1662246438c0f0835002e012800b165e002c0128b35006e26042b2805100aa00940058037158e04040158b35130200b4006855713ae2c1c29d86d3052d01460058025166a00dc4c0802d00b100de001802d0016009459a802b0376265c083813f086e014ca4892d710061e243339207130e4c5a012c02d02f600ac3b880250b2a5cc4043813f00561dc4016817b004a1654028803708ba011400181bb005600b43b88595295e2c9c006855f2ef63afc53687cf16062c543e1922b1456197202cc66700a50096028802b0ee2016402d813f0049016e001805100b20f74aa88751005606ec1ce806500d62a145808ebf0246016a035c0030b76) (q (ReplayFast.packedGroup 6 0x1d440aa8a0f08ca158ca1080111c42545c2dd92f10a5e191401084d4803f00241d58025000a158c23292df003e02dcb079693255a504caed83f1042a12bc2968121020e012444b81ce803f00240138c5b1bee007c633402780120e34002802d06ca613441089f718ba35e46f0402580120eac0028011020e1d4c0aa8a0f0ae200941bb80db12d21e3c6a98c5b1a220c347268395033608b4b154025818e0022008c75302aa17640238040800b002401280051a6e0b6440b80c91b9a303c64f400580120eac0be8009071a009c0168117004a00146a988fb18b60b6440b9213018603246fb8821197a4b6434b881105c21802002c009071a009c0128385000a306c16c8817019231744f38bfc800b0044015800528421bb42389294805700940274005870a00b40688025000a34fc0c88d54800b001401680d1004a002416c88170186378400b852d15060ffc03180950ee6078c4e6968c802300241c6802d0056034401283ab11d200441da878f00be209c083879700aa32fc6aa81931a250156a1095170a82558c31296070425013e122828a804b00241c68059004e00b408b80d100aa0a841d5959502fa00141be804f18b6022c3d5882110ca017465e80c91bbe035400b802500ea2a0c083408b80120e341d592230ff66224083801f1bee3b34b44943b011632f202cc009071a01541d580591b960d94c26882124461fecc4481072b2a05f41be801f1b9a3b34b44943b193e022e33581f90192092202cc055005a0dfc477808a80ab00241d5805909b2002401680e119ea0d7cc2688232456016402a81191b96540c6db40e180120e3402c802d07560344084811701ea34445f78005002232f44b4831b0192038408340f580120eac0be8059023200b40688009075600140088177020e017c6898cbf06360324070c0f500ea2a0c03d405f80120e3401680e318d65ffc00f882080b300241d5805902de00241c697531042488c1d59889003e041c9748dcc80b300241c6802d0212045c013808f181a316c1af83b31042016447a8c5c80b3007c0044027805a034400483612ea618cc0518823104e1fc442987b10f2e086c08a848501660564354817f067607f42d1842b0b92514c44d826725224acc3c687e3004e1b6c1eb404f80be0a4c00483ab02ee041c1c288ef0ea20c940da914100b2013c08d94e103360e540b3820701c2052a02fc02d01a200241d58177020e0e144778751036a016408d8195005a03440028de1002e2a0c04a852d03d2017a02cc02d01a200241c68005032e378465f8017019214b40b9812515fa0ffc02c8a82832f00b4068819581c632a40c8c13f002d05de1c288ef0ea2048c0ca8191001262243e78867024615c40bb819d1bc2065c62e419d801262243e78867005a048c2b881770e5e038c5fe8ca9032f155c1df4191805a022e6e6872f00a9001619c80090756022c0838005018e372a002c00907560644045890f0262041c01688a9071a1e3c08b830d0442522c0024195805a00244b485711a2605dc0718c0d00a231aa045c009005a0eac04585870271022e045852d00f60aa47d6419180120eaca248029000214b468e408b93c60022005c1550ace1d5cbee40038006022c005418f800608aa03ec07d001506360f0800a8317000c18340bb8176002a0c4c00304c1061e0018232830b088c0054033800600ca0bcc0030cb505c6001862682db000c17641498292002a0b4c0030c15059617e800a80af000c02b4163800614d20b0c00304dd057600188c682b3068c005413d80060a1a09dc317001504e622d800a80f701ec00541378006093a09ac0030c3504ce0018a16825f000c4cd412d9c86002a094c0031371049e001881e824b000c30f4121af96002a08fc00310890456479800a822708fc005410d8f42002a085c00329290426b1b800a8207593400540fd800615ea07cc003267903de0018ab881eb1e6400540efa09a002a076d78f001503ae001976081d3000cbb440e7add2002a072d6ed0015038eb5a800a81bf587400540dd800649fa06cd5ed0015035e45f800a81ab038c005409f813e002a064c0c90015028e051800a8143028400540d381b2002a068c4bb001503360018d50818b000c6c440c1800637d205ec003197502e60018ddc816b000c50e40b381ca002a057c0030cc502ae001865e8153000c33240a781ba002a052c003175d02760018d1e8137000c6ba409980063122049c0031bb502460018ca6811b000c5ec408980063742043c003189902160018cae8107000c6f4407980060b7a039c003190901c6001829880df000c612406d80063062035c00318ad019e0018c5880cb000c5c9406180062faa02dc00317d9013e0018284807b000c07540378006361a016c003001200b45f48003006e37cc1d581c50af60e944cf8df106ca0e341d98821244662249748106806f000c1c6801f104200dcba98c54806f000c00f88d3006e393cb498df10c4a213c6ec401f8756007a01bc003001603ac1d581c50af60e3441088652ffe0a641928293072a538407d95b90da637642ab954f020e04fc24c8652805b4f7c004c00b00060024016803717d200f40278df301824b8c6078df10cd632dc47180c9072e54749118c550c1e5ed46a6404f8016000c5f48a2913ee37c43e095c318aa0a040ae403d8016) (ReplayFast.packedGroup 6 0x18d431494c1065a0cc405a80fd02c652bc01c80c50dfa1c2c38192d9106e01cc45380c90cf2547c307400f800a00344cc9731018a1d4cafc9571304a027406180730d2e01449e0806f0eda00f2006c00513325cc4062875311a6488cafc90c92ae2609404e8337018601cc34b8051278201bc06b803c800f00340bd80070306041a006c17b000a01ec22e800f064200346fc8152801b001403d845d001e0c841c680fb001a01c4bff88250f7601140a8400d800a261c04b807b001e0c840038107076a209c41287b10f7602cc0068056801f00140038107006e003c06294af027e027403d83850ace009c0148057025606047d6400f8ace008421486670136015c329803c800f00142739731001203140038036801b00142ec8043002500260af8004800f0e14477800c8007000c0ad800902fa007c0ad80070ea6606496f88ff001e14049ae4007800a007c0ad8007003a00ac21b8139002a158c123807b026605a480c8cf91f5100ae002815b003e00740038563002a01dc12397310c4a39d40604015a5be00740188563001e4f04015802d01f20052007c00f0911007601884650ac64b7c01488ff003a4e2c281812b07ed001e002801f02b6025c04f80070272034c05380672dc65b1c043806d054e4dec2444007800a00d422e8006806b007c04b92ad013e019c03d8a2900d60f7496f93791f59001e002801f012e4ab41ea8437006a01ec00340358ac6025ca008625108e22bc354401f800a056c05f80571e1e01ec00f8025023a028404f8573295e3054096937b17ed009602b901e803f056c05f800500ae007c21b803d0142407a00fc17923e100260ad80030012007c7878023817e1d442b2955107ba0de471785770b76042c09380af08d64fec30e82950806111c09083bb06b62774ab9401f82b60024787801baaa24b7c71783dd0162119417b8565003e006c9ae93c1025e17f413b8ec125e1006e1ee955100364ab41f2802302ae3b04ac0959b280e2b3a011c4650aca4bc4012401fa6f2111c04092ad26964d72004cf0f0012007caef92ad01f24fc421f92de803f00240ad85d900ee14940e740098012028400f8c0f303200bc37e8077006a013c07b8e74803f0024050815b017e02a4026801e801300f402680091b9e03646224009800a00f4607804701b22852001c005008200240118f0f06ea000c02496bf101a014c0268055303200bc03b8c9919de048cc1280010f9e04c417d82f529b50136002813f00990156002800330aa0122029c009000601240ad8c0f04961ea2024c0050012000c0ad8047181e01246e7804dae6201da023c03d19420e5c0718dcf303200bc37e8077156636e2001c0050012056c0508003009a013c03b852d07fe00bc023943501a204fcb7f90170a52378a027c0050ae20504049810d1955013600280030abe00240ad804900ee048c2918a6d00a602ea024c2731d820e7c101837507fe0124031826505e603cc1ad404984e6080c1ba892900364fec11a80aa808f04fc06040038012056c07380ed0f82488c90f8047181e012403b8a0b009a28ac0018070809b303c0ad80cd009e183c73f80c312ee018a024c005313a57e402e80cc808f0014911804700ee0504c128090808f488c2968a0b07fe50d4061802f017a0e5c0b9811b08b100be29683ff286a4ba445185688047010478783750012056c01192b9008e257c13e8186804701ec02b80091f5a001422e805702b6257c13e8049005e5ed40119154809309f40f18188805f015c2084023809a00a2004c15b0aca002402b8f0f2aa20f7454286470aee200c02396bd00465ed413e802d02863b040178405253a0b44545825b20e6040407f8c64808f01ec02b8fac80474fdc01440098aca4f7c0ad82f70aee14b40239551150a18940248055001232d46e18023010500260808009007a021407293a901bd00260ad80e30012326a02acdd7194a038c0444049800a050402487d30f62015406480591b7602e405080ee80b35cc40024055800a5cc46564049859260946564047800a07640a0810680830104ae1856302b64b7c607817d008e60640bc80290576070c13e89ac808f10a403b97b5053d01060208005008e056c0be804906525afc4068d00809f001403880cf0199012600292df02fa3e0c1ba95c304fa06641e1807f141e0d24078804903e619a4027819f00aa4ab4985814880ab0ab4add935d031e144a027c17d04fa0d2c7c183750fda08bc156812e8093066c1614047800a056c0be95c32f6a09f46ab80cf1a2a066c08883290fda167c1a5812f04525882020c15b02fa01040028f83061a570cb98807713ee04fc00987b70087046c0c2404180820014ae194af14525ed463c40418ae6040c3e788d10ae6040c3e788670f86038cae1804112a6024a020c0052b86025c02094c500e24ab41ea8093132a043a020d5c30ac2156c0494035824615c4559832d14d5005623285630a5a4ab40208cf9002a51fc03d803480834ab423285631236055405681472aa900b60b8816d096500ae2328a8128024d74aaa80430a660f1200fc12920550026068807c800b00241d5817d000a007c00483ab0042009a012c0b10ea2283c09e80250df1009e3a88155141e11942b194212a2e4b7c2dd92f10dee04f437c9319043e00a400980258802135413a980a8043))) (q (ReplayFast.packedGroup 5 0x4e232923b0ea21d5c02580e915010046002800f09ce00440e7813102f60024b9881550ace004c00a83a5133e19a445e803b083a303c8fb905901a2032463f4015800a35ec67081050dc6053a009c4e70262261c1ca8a708023003c0bd84e7039e4d04aee806927760632007c567085206ba006c007001a05c40b693f1001e139c014890f27ee0afa007c007001a05c40b693f1003204e4001800f035d000e00380030022004c006816d0cf60054083807706f60c2caa8802901c6057409897d106650056002800d02d2178c09b816d00f604e42b89731001204b400b92e3002a047405f8024802f05145dd4015a5c60f445cc401382fa004c02680770246005400b856300024b7c48785250a62094ca0980dd27e1005e00b808f026a02a405f800123ea04ec8158bd501a6303c44b9056802f05f400ac0012f6a04c2009c17d0026048c0008131002a5ed40114015ab86006a009c00505ee05f418594af01c60be49bd83328023001c0018011027e004c717801517be001404a852d2f7e2fcc36e85d917aa25ac2ea80d10c5e47ca009c005027e004c2948bdf002b303c01740138be614b48f580d100264b7c5ea4013981e062a008c007027200340b8816d00324fc4007c3eb000a05a42f1817109ce4754897803f06320c72006c005027210dc8f84007800a000c003817d001a003c02d813f00f652bc052937b00ca032400880612f6a0074047803d01460592008c005295e02941ce807b08ba0324a6786fd0022046c175808d041201c2008c00501be1f443dd94af014a01ec22e8309029a0c3418f80fb00e20e5404784f70225003e002800d02fa303cc0c92e9005e019422e8029019214144519052801b00140be80790a46048cb98805b181e606403286fd072e5c0c0464007800a05ec003800d0642260c41287bb001e01140c2400f800a0c844c18823245620849118999020e0e344b8875902aa01341ff852d0172004401e855d0eda28e404c8071001e03f430780c32869003e00b8e4c801b00140bd80070136156429486dd001e234c46c800d0f7621a43ca810700260e041be806f00e205842a8810502ea032c33681530dfa132419a842a8027488c04d8013018a04fc4fb80150079004e002809b0a52004401e80150a5a004c019816302a21d2403a85f32f7d004e766872100e61a1c06486a6801f0014003817b01361b7429485590eb20554b9d94c12a065bac037835d00e21894b49803d0026005402680c51c9a005c0d78571001e132c3e78e9f10ce11ca00bc3ff0a5a1c8428792c52d56145200ac057002d004e002817b000e026c36e96eb2e7601bc3129693007a) (q (ReplayFast.packedGroup 2 0x119400780092e62048c29185672c1e00044e198a9130e504c95695df0b120cfc00a88bd0cd203749f8877f087e0f648774001800a0044b07817b001e0024b98812309ce05542b3816b25be00040099421002e047c98c800b141e0d1407583550596005200bd2df08ca2a0421f844b095e12b41878259112d) (ReplayFast.packedGroup 1 0xe000c006801108ca003c2738001039e4d042018069095d0006002817b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37331 : (runProg 6 (evenMask 217) (s37331,get4 s37331 0) p37331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h104 h106 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z6987,(R u1 Z3 1)⟩,⟨Z1065,(R Z4504 u124 124),(R (R Z7826 u64 64) u128 128),Z1065⟩,⟨(R u103 Z1797 103),Z5430,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2652 u20 20),Z5968,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3737,Z7242,(R u84 Z183 84)⟩,⟨Z1242,(R Z4670 u106 106),Z1242,Z1242⟩,⟨Z1945,(R Z5535 u106 106),Z1945,Z1945⟩,⟨Z2817,Z6284,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z472 12),(R Z4006 u72 72),Z7490,(R u12 Z472 12)⟩,⟨Z1407,(R (R Z4823 u72 72) u124 124),Z1407,Z1407⟩,⟨Z2223,(R Z5637 u106 106),Z2223,Z2223⟩,⟨Z3002,(R (R Z6598 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,Z7698,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5098,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z5741,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6829,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7016,(R u65 Z34 65)⟩,⟨Z1124,Z4539,Z1124,Z1124⟩,⟨Z1829,Z5455,Z1829,Z1829⟩,⟨(R u113 Z2720 113),Z6024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z262,Z3800,(R Z7267 u104 104),Z262⟩,⟨Z1307,(R Z4712 u124 124),Z1307,Z1307⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨Z2846,Z6436,Z2846,Z2846⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4035 u72 72),(R Z7576 u24 24),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1432 12),(R Z4843 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2251 12),(R Z5660 u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3044,(R (R Z6650 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z923 84),Z4374,(R (R Z7732 u64 64) u128 128),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),Z5121,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),(R Z5773 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7115 u24 24),(R u65 Z67 65)⟩,⟨Z1167,Z4576,Z1167,Z1167⟩,⟨Z1847,(R Z5478 u124 124),Z1847,Z1847⟩,⟨Z2763,(R Z6138 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R Z299 u72 72),Z3855,(R Z7333 u24 24),(R Z299 u72 72)⟩,⟨Z1353,(R Z4754 u72 72),Z1353,Z1353⟩,⟨(R (R Z2052 u39 39) u48 48),Z5586,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u49 Z2907 49),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z575 12),Z4138,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u12 Z575 12)⟩,⟨(R u93 Z1485 93),(R (R Z4865 u72 72) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z5691 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z980,Z4419,Z7756,Z980⟩,⟨(R u80 Z1649 80),Z5151,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),Z5805,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,(R Z6889 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,Z7182,(R u65 Z115 65)⟩,⟨Z1193,Z4608,Z1193,Z1193⟩,⟨(R u45 Z1879 45),Z5511,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2782,Z6220,Z2782,Z2782⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3880,(R (R Z7361 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1382,(R Z4803 u72 72),Z1382,Z1382⟩,⟨Z2159,Z5607,Z2159,Z2159⟩,⟨Z2961,(R Z6538 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4178 u124 124),(R Z7667 u24 24),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R Z4892 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z5714 u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3182 u64 64),Z6768,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4466,(R (R Z7795 u64 64) u128 128),(R u84 Z1030 84)⟩,⟨Z1736,Z5179,Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R (R Z5851 u106 106) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,Z6923,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z6994,(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z4514,(R (R Z7842 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1815,Z5437,Z1815,Z1815⟩,⟨(R u84 Z2661 84),Z5990,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z218 u13 13),Z3756,Z7248,(R Z218 u13 13)⟩,⟨(R u29 Z1255 29),Z4680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,Z5540,Z1949,Z1949⟩,⟨(R u103 Z2821 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z478,(R Z4012 u72 72),(R Z7505 u24 24),Z478⟩,⟨Z1411,(R Z4828 u72 72),Z1411,Z1411⟩,⟨Z2230,Z5642,Z2230,Z2230⟩,⟨Z3006,(R Z6608 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4347,(R Z7705 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5104,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z5749,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6833,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R Z7026 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1135,Z4546,Z1135,Z1135⟩,⟨Z1833,Z5462,Z1833,Z1833⟩,⟨Z2742,Z6060,Z2742,Z2742⟩⟩,⟨⟨Z267,Z3823,Z7275,Z267⟩,⟨Z1323,Z4718,Z1323,Z1323⟩,⟨(R u103 Z2019 103),(R (R Z5569 u106 106) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4040 u72 72) u124 124),(R (R Z7587 u64 64) u128 128),Z554⟩,⟨(R u84 Z1450 84),(R Z4848 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2258 12),Z5666,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3048 u124 124),(R (R Z6670 u64 64) u128 128),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z936,Z4386,Z7739,Z936⟩,⟨(R Z1604 u79 79),Z5128,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2528 49),Z5784,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,(R Z6857 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R (R Z7127 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R Z4580 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1854,(R Z5490 u106 106),Z1854,Z1854⟩,⟨Z2770,Z6170,Z2770,Z2770⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z7340 u24 24),(R u15 Z308 15)⟩,⟨Z1357,(R Z4758 u72 72),Z1357,Z1357⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z6502 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z585 12),Z4149,(R Z7648 u24 24),(R u12 Z585 12)⟩,⟨(R u93 Z1489 93),(R Z4870 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z5696,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R Z6723 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4431,(R (R Z7767 u64 64) u128 128),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z5813,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,Z7212,(R u65 Z125 65)⟩,⟨Z1197,Z4614,Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z5517,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,(R (R Z6232 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R Z7374 u104 104),(R u1 Z420 1)⟩,⟨Z1388,(R Z4809 u72 72),Z1388,Z1388⟩,⟨Z2197,(R Z5614 u124 124),Z2197,Z2197⟩,⟨Z2970,Z6552,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z709 80),Z4184,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),(R Z4900 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z5719,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),Z6774,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1034 84),Z4475,(R Z7800 u104 104),(R u84 Z1034 84)⟩,⟨Z1757,(R Z5187 u124 124),Z1757,Z1757⟩,⟨(R u113 Z2614 113),Z5859,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,Z6930,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7002,(R u65 Z25 65)⟩,⟨Z1101,Z4519,Z1101,Z1101⟩,⟨Z1821,Z5443,Z1821,Z1821⟩,⟨(R u84 Z2673 84),(R Z6000 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,Z7254,(R u65 Z233 65)⟩,⟨Z1278,Z4685,Z1278,Z1278⟩,⟨Z1960,Z5547,Z1960,Z1960⟩,⟨(R u103 Z2829 103),(R (R Z6400 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4022 u72 72) u106 106),(R (R Z7530 u64 64) u128 128),(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1416 12),(R Z4834 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2237 u111 111),(R Z5650 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3018,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z901,(R Z4358 u124 124),(R Z7710 u104 104),Z901⟩,⟨(R u29 Z1564 29),Z5109,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z5754 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R Z6840 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7041 u24 24),(R u1 Z43 1)⟩,⟨Z1143,Z4551,Z1143,Z1143⟩,⟨Z1837,Z5467,Z1837,Z1837⟩,⟨Z2749,(R Z6070 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z290,Z3829,(R (R Z7282 u64 64) u128 128),Z290⟩,⟨Z1335,(R Z4723 u124 124),Z1335,Z1335⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5574 u124 124),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2879,(R (R Z6462 u24 24) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4046 u72 72),(R (R Z7617 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),(R Z4853 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z5671,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3054,(R (R Z6686 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z959 u20 20),Z4398,(R Z7743 u104 104),(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5135 u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z5788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,(R (R Z6868 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R (R (R Z7151 u64 64) u104 104) u128 128),(R u1 Z91 1)⟩,⟨Z1179,Z4587,Z1179,Z1179⟩,⟨Z1864,Z5497,Z1864,Z1864⟩,⟨Z2774,Z6184,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z342 103),Z3868,(R Z7345 u104 104),(R u103 Z342 103)⟩,⟨Z1362,(R Z4764 u72 72),Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z5597,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z6516,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4155,(R Z7654 u24 24),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1493 93),(R Z4875 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z5704,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4444 u106 106),(R Z7771 u104 104),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5162 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z5839 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3463,Z6908,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7229 u24 24),(R u65 Z129 65)⟩,⟨(R u84 Z1228 84),Z4619,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1927,Z5522,Z1927,Z1927⟩,⟨Z2792,Z6256,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),(R Z3979 u72 72),(R (R Z7382 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1394,(R Z4813 u72 72),Z1394,Z1394⟩,⟨Z2211,Z5619,Z2211,Z2211⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6568 u64 64) u128 128),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z742 15),Z4318,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u15 Z742 15)⟩,⟨(R u29 Z1510 29),Z5088,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5724,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3211,(R Z6818 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4487 u106 106),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u84 Z1038 84)⟩,⟨(R Z1762 u106 106),(R Z5191 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,(R Z5869 u124 124),Z2626,Z2626⟩,⟨Z3528,(R Z6971 u24 24),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7010 u104 104),(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),Z4530,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1825,Z5450,Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6008,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z250,Z3793,Z7259,Z250⟩,⟨(R u93 Z1292 93),Z4690,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1971 u104 104),(R Z5552 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2835,Z6416,Z2835,Z2835⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4026 u72 72),(R Z7567 u24 24),(R (R Z511 u76 76) u106 106)⟩,⟨(R u12 Z1423 12),(R Z4838 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨Z3038,Z6636,Z3038,Z3038⟩⟩,⟨⟨(R Z907 u20 20),Z4364,(R (R Z7722 u64 64) u128 128),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),Z5114,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R Z5768 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,Z6846,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7095 u24 24),(R u65 Z63 65)⟩,⟨Z1147,(R Z4564 u106 106),Z1147,Z1147⟩,⟨Z1842,Z5472,Z1842,Z1842⟩,⟨Z2754,(R (R Z6098 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z294 u72 72),Z3847,(R Z7320 u24 24),(R Z294 u72 72)⟩,⟨Z1344,Z4730,Z1344,Z1344⟩,⟨Z2043,Z5582,Z2043,Z2043⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z6476 u24 24),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),Z4131,(R (R Z7635 u24 24) u104 104),(R u12 Z568 12)⟩,⟨(R u29 Z1476 29),(R Z4858 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),Z5679,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3061,(R (R Z6700 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u84 Z969 84),(R Z4411 u124 124),Z7748,(R u84 Z969 84)⟩,⟨(R u80 Z1638 80),Z5142,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),(R Z5800 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,(R (R Z6882 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R (R Z7171 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1184,(R Z4596 u106 106),Z1184,Z1184⟩,⟨Z1868,Z5505,Z1868,Z1868⟩,⟨Z2778,Z6196,Z2778,Z2778⟩⟩,⟨⟨Z357,Z3876,Z7351,Z357⟩,⟨Z1374,(R Z4799 u72 72),Z1374,Z1374⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨Z2953,(R (R Z6530 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4164 u106 106),(R (R Z7662 u24 24) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z4887 u72 72) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5708,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,Z6759,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4458 u124 124),Z7779,(R u84 Z1026 84)⟩,⟨Z1729,(R Z5174 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2590 49),(R (R Z5847 u106 106) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,Z6914,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3722,(R Z7235 u24 24),(R u12 Z152 12)⟩,⟨(R u84 Z1234 84),(R (R Z4663 u106 106) u124 124),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R Z2808 u39 39),Z6270,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z455,(R Z3992 u72 72),(R (R Z7394 u64 64) u128 128),Z455⟩,⟨Z1401,(R Z4817 u72 72),Z1401,Z1401⟩,⟨Z2215,(R Z5632 u106 106),Z2215,Z2215⟩,⟨(R Z2997 u106 106),Z6584,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4329,Z7691,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1530 93),Z5092,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z5736 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R Z6822 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z1042,Z4498,(R (R (R Z7817 u64 64) u104 104) u128 128),Z1042⟩,⟨(R Z1788 u39 39),Z5425,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2645,Z5887,Z2645,Z2645⟩,⟨Z3534,(R Z6979 u24 24),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R (R Z6991 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4506,(R (R Z7831 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z5432,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2653 u20 20),Z5980,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3738,Z7243,(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1245 84),(R Z4671 u106 106),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1946,Z5536,Z1946,Z1946⟩,⟨Z2818,Z6288,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z474 12),(R Z4007 u72 72),(R Z7501 u24 24),(R u12 Z474 12)⟩,⟨Z1408,(R Z4824 u72 72),Z1408,Z1408⟩,⟨Z2224,Z5639,Z2224,Z2224⟩,⟨Z3003,(R (R Z6600 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4342 u106 106),Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5099 u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z5742,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6830,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7017,(R u1 Z36 1)⟩,⟨Z1131,(R Z4541 u124 124),Z1131,Z1131⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨Z2731,(R (R Z6026 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z263,Z3801,(R Z7269 u104 104),Z263⟩,⟨Z1309,Z4714,Z1309,Z1309⟩,⟨(R Z1976 u104 104),Z5558,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2852,Z6440,Z2852,Z2852⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4036 u72 72),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1440,(R Z4845 u72 72),Z1440,Z1440⟩,⟨(R u12 Z2252 12),Z5662,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3045,(R (R Z6652 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z924 84),Z4378,(R Z7733 u104 104),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z5123,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z5777,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R Z7116 u24 24),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),(R Z4577 u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨Z2764,(R Z6140 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3858,(R (R Z7335 u24 24) u104 104),Z300⟩,⟨Z1354,(R Z4755 u72 72),Z1354,Z1354⟩,⟨(R Z2053 u39 39),Z5587,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u49 Z2908 49),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4142,(R Z7643 u24 24),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),(R Z4866 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z5692 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),Z6714,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z988,Z4422,(R (R Z7758 u64 64) u128 128),Z988⟩,⟨(R Z1654 u128 128),Z5153,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z5806,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,Z6891,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,Z7183,(R u65 Z116 65)⟩,⟨Z1194,(R Z4610 u124 124),Z1194,Z1194⟩,⟨(R Z1894 u39 39),Z5512,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2783,Z6224,Z2783,Z2783⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3881,(R (R Z7369 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R Z4804 u72 72),Z1383,Z1383⟩,⟨Z2160,Z5608,Z2160,Z2160⟩,⟨Z2962,(R Z6540 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4179 u124 124),(R Z7668 u24 24),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R Z4893 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z5715,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3183,Z6770,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1031 84),Z4470,(R (R Z7796 u64 64) u128 128),(R u84 Z1031 84)⟩,⟨Z1750,(R Z5180 u124 124),Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R Z5852 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,(R Z6924 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z6995,(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z4515,(R (R Z7847 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1818,Z5439,Z1818,Z1818⟩,⟨(R u84 Z2664 84),Z5992,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7249 u104 104),(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),(R Z4682 u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1950,Z5541,Z1950,Z1950⟩,⟨Z2822,Z6360,Z2822,Z2822⟩⟩,⟨⟨Z491,(R Z4014 u72 72),(R Z7509 u24 24),Z491⟩,⟨Z1412,(R Z4829 u72 72),Z1412,Z1412⟩,⟨Z2231,(R Z5647 u124 124),Z2231,Z2231⟩,⟨Z3008,(R Z6612 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4354,(R Z7706 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5105,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z5750 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z6834,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R Z7030 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1137,Z4547,Z1137,Z1137⟩,⟨Z1834,Z5463,Z1834,Z1834⟩,⟨Z2743,Z6062,Z2743,Z2743⟩⟩,⟨⟨Z281,Z3826,(R (R Z7277 u64 64) u128 128),Z281⟩,⟨Z1327,Z4719,Z1327,Z1327⟩,⟨(R u103 Z2022 103),(R Z5570 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2867,(R Z6452 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z558,(R Z4042 u72 72),(R (R Z7596 u64 64) u128 128),Z558⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4849 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2262 12),Z5668,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3049 u124 124),(R (R Z6672 u64 64) u128 128),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z954,(R Z4394 u106 106),(R (R Z7740 u64 64) u128 128),Z954⟩,⟨Z1606,(R Z5131 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z5785,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3392,(R Z6861 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3658,(R Z7129 u104 104),Z88⟩,⟨(R Z1173 u24 24),Z4583,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,(R (R Z5491 u106 106) u124 124),Z1858,Z1858⟩,⟨Z2771,Z6172,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z314 15),Z3862,(R Z7341 u24 24),(R u15 Z314 15)⟩,⟨Z1358,(R Z4759 u72 72),Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z5594,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z6504 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4151,(R (R (R Z7651 u24 24) u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z4872 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z5697,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6730 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1019 84),Z4434,(R (R Z7768 u64 64) u128 128),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5814 u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3458,(R (R Z6900 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7215 u24 24),(R u65 Z126 65)⟩,⟨Z1198,Z4615,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5518 u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,Z6244,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z421 1),Z3885,(R Z7375 u104 104),(R u1 Z421 1)⟩,⟨Z1391,(R (R Z4810 u72 72) u124 124),Z1391,Z1391⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨Z2971,Z6560,Z2971,Z2971⟩⟩,⟨⟨(R u80 Z711 80),Z4187,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),(R (R Z4901 u72 72) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z5721,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3207 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1035 84),Z4476,(R (R (R Z7802 u64 64) u104 104) u128 128),(R u84 Z1035 84)⟩,⟨(R Z1759 u106 106),Z5188,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),(R Z5860 u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R (R Z6931 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7007,(R u65 Z26 65)⟩,⟨Z1102,(R Z4526 u106 106),Z1102,Z1102⟩,⟨Z1822,Z5444,Z1822,Z1822⟩,⟨(R Z2675 u124 124),Z6002,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R (R Z7256 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z4686,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,(R Z5548 u124 124),Z1967,Z1967⟩,⟨(R u103 Z2830 103),(R Z6404 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4023 u72 72) u106 106),(R (R (R Z7545 u64 64) u104 104) u128 128),(R (R Z508 u76 76) u106 106)⟩,⟨Z1417,(R (R Z4835 u72 72) u124 124),Z1417,Z1417⟩,⟨(R Z2238 u111 111),(R Z5651 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3023,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z902,(R Z4359 u124 124),(R (R (R Z7711 u64 64) u104 104) u128 128),Z902⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5111,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2516 113),(R Z5758 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,Z6841,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7056 u24 24),(R u1 Z44 1)⟩,⟨Z1144,Z4555,Z1144,Z1144⟩,⟨Z1838,Z5469,Z1838,Z1838⟩,⟨Z2750,(R Z6072 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z291,Z3830,(R (R Z7291 u64 64) u128 128),Z291⟩,⟨Z1336,(R Z4724 u124 124),Z1336,Z1336⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5575,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6464 u24 24) u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4047 u72 72),(R (R Z7631 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),(R Z4855 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z5674,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3055,(R (R Z6688 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R Z960 u20 20),Z4399,(R Z7745 u104 104),(R Z960 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5137,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z5796 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3397,Z6869,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R Z7157 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1181,Z4588,Z1181,Z1181⟩,⟨(R Z1865 u104 104),Z5498,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2775,(R Z6186 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z345 103),Z3873,Z7346,(R u103 Z345 103)⟩,⟨Z1368,(R (R Z4765 u72 72) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5598,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z6520,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4156,(R (R (R Z7659 u24 24) u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5705 u124 124),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6753,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1023 84),Z4446,(R Z7774 u104 104),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z5840 u106 106) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3464,(R Z6909 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R (R Z7230 u24 24) u104 104),(R u65 Z130 65)⟩,⟨Z1229,(R Z4651 u106 106),Z1229,Z1229⟩,⟨Z1930,Z5526,Z1930,Z1930⟩,⟨Z2794,Z6260,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u72 72),Z7383,(R u65 Z446 65)⟩,⟨Z1395,(R Z4814 u72 72),Z1395,Z1395⟩,⟨Z2212,Z5621,Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R Z6572 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4322,(R (R (R Z7687 u24 24) u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1527 93),Z5089,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5732 u106 106),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3233 u64 64),(R Z6819 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1039 84),Z4490,(R Z7809 u104 104),(R u84 Z1039 84)⟩,⟨(R Z1763 u106 106),Z5192,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z5870 u124 124),Z2628,Z2628⟩,⟨Z3530,(R Z6972 u24 24),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7011 u104 104),(R u65 Z30 65)⟩,⟨(R Z1118 u24 24),Z4531,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1826,(R Z5451 u124 124),Z1826,Z1826⟩,⟨(R u113 Z2713 113),Z6012,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z251,Z3794,(R (R Z7264 u64 64) u128 128),Z251⟩,⟨(R u93 Z1293 93),Z4691,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1972 u104 104),Z5553,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,(R Z6420 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z512,(R Z4027 u72 72),(R Z7568 u24 24),Z512⟩,⟨(R u12 Z1425 12),(R Z4839 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2244,(R Z5656 u106 106),Z2244,Z2244⟩,⟨Z3041,Z6640,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z920 84),Z4366,(R (R Z7726 u64 64) u128 128),(R u84 Z920 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5117,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2521 113),(R Z5770 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R (R Z6847 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R Z7107 u24 24),(R u65 Z64 65)⟩,⟨Z1148,Z4567,Z1148,Z1148⟩,⟨Z1843,(R Z5474 u106 106),Z1843,Z1843⟩,⟨Z2755,(R (R Z6100 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R Z295 u72 72),Z3848,Z7323,(R Z295 u72 72)⟩,⟨Z1345,Z4731,Z1345,Z1345⟩,⟨Z2046,Z5583,Z2046,Z2046⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z6480 u24 24),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4132,(R Z7636 u24 24),(R u12 Z569 12)⟩,⟨(R u29 Z1477 29),(R Z4859 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R Z5687 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3066,Z6704,Z3066,Z3066⟩⟩,⟨⟨(R u84 Z970 84),Z4414,Z7749,(R u84 Z970 84)⟩,⟨(R u80 Z1640 80),Z5147,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),(R Z5801 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,(R (R Z6883 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3679,Z7177,(R u1 Z102 1)⟩,⟨Z1190,Z4599,Z1190,Z1190⟩,⟨(R Z1869 u104 104),(R Z5506 u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2779,Z6200,Z2779,Z2779⟩⟩,⟨⟨Z360,Z3877,(R (R Z7352 u64 64) u128 128),Z360⟩,⟨Z1376,(R Z4800 u72 72),Z1376,Z1376⟩,⟨Z2156,Z5604,Z2156,Z2156⟩,⟨Z2956,(R (R Z6531 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z671,Z4165,(R (R Z7663 u24 24) u104 104),Z671⟩,⟨(R u93 Z1499 93),(R (R Z4888 u72 72) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z5710 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3179 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4459 u124 124),(R (R Z7781 u64 64) u128 128),(R u84 Z1027 84)⟩,⟨Z1730,(R (R Z5175 u106 106) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2591 49),(R Z5848 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R (R Z6916 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3724,(R (R (R Z7237 u24 24) u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1236,(R Z4666 u106 106),Z1236,Z1236⟩,⟨Z1940,Z5531,Z1940,Z1940⟩,⟨(R Z2810 u39 39),Z6272,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,(R Z3994 u72 72),(R (R Z7396 u64 64) u128 128),Z459⟩,⟨Z1402,(R (R Z4819 u72 72) u106 106),Z1402,Z1402⟩,⟨Z2217,(R Z5634 u106 106),Z2217,Z2217⟩,⟨(R (R Z2998 u106 106) u124 124),Z6588,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4331,Z7692,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1531 93),Z5093,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R Z5737 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3255,(R Z6823 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R u29 Z1044 29),Z4499,Z7818,(R u29 Z1044 29)⟩,⟨Z1789,Z5427,Z1789,Z1789⟩,⟨Z2649,Z5954,Z2649,Z2649⟩,⟨Z3536,(R (R (R Z6981 u24 24) u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z6992,(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z4510,(R (R Z7832 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),Z5433,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2654 u20 20),(R Z5984 u24 24),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,Z7245,(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),Z4677,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1947,Z5538,Z1947,Z1947⟩,⟨(R u103 Z2819 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4009 u72 72),(R Z7502 u24 24),(R u12 Z475 12)⟩,⟨Z1409,(R Z4825 u72 72),Z1409,Z1409⟩,⟨Z2225,(R Z5640 u124 124),Z2225,Z2225⟩,⟨Z3004,(R Z6602 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4343 u106 106),Z7703,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),Z5100,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R Z5747 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R Z6831 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7020,(R u1 Z37 1)⟩,⟨Z1133,(R Z4542 u124 124),Z1133,Z1133⟩,⟨Z1831,Z5460,Z1831,Z1831⟩,⟨Z2734,(R (R Z6028 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z265,Z3813,(R (R (R Z7271 u64 64) u104 104) u128 128),Z265⟩,⟨Z1321,Z4715,Z1321,Z1321⟩,⟨(R u103 Z2015 103),(R Z5566 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6444,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4038 u72 72) u124 124),(R Z7580 u104 104),(R u12 Z522 12)⟩,⟨(R u84 Z1441 84),(R (R Z4846 u72 72) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2256,Z5663,Z2256,Z2256⟩,⟨(R Z3046 u124 124),Z6656,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z925 84),Z4379,Z7734,(R u84 Z925 84)⟩,⟨(R u93 Z1592 93),(R Z5124 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z5778,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3366,(R (R Z6855 u64 64) u128 128),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),(R Z4578 u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1852,Z5480,Z1852,Z1852⟩,⟨Z2768,(R (R Z6166 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z302 15),Z3859,(R Z7336 u24 24),(R u15 Z302 15)⟩,⟨Z1355,(R Z4756 u72 72),Z1355,Z1355⟩,⟨(R (R Z2055 u39 39) u48 48),Z5588,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u113 Z2921 113),Z6496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4146,(R (R Z7644 u24 24) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1487 93),(R Z4867 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z5694,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,Z6718,Z3076,Z3076⟩⟩,⟨⟨(R u84 Z1016 84),Z4426,(R (R Z7762 u64 64) u128 128),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5154 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5811 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,(R Z6893 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R (R Z7187 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1195,(R Z4611 u124 124),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5514 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2784,Z6228,Z2784,Z2784⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3882,(R Z7370 u104 104),(R (R Z379 u16 16) u24 24)⟩,⟨Z1384,(R (R Z4806 u72 72) u106 106),Z1384,Z1384⟩,⟨Z2162,(R Z5610 u106 106),Z2162,Z2162⟩,⟨Z2964,Z6544,Z2964,Z2964⟩⟩,⟨⟨(R Z696 u13 13),Z4182,(R Z7669 u24 24),(R Z696 u13 13)⟩,⟨(R u29 Z1504 29),(R (R Z4898 u72 72) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5716,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3202,(R Z6771 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1032 84),Z4473,(R Z7797 u104 104),(R u84 Z1032 84)⟩,⟨Z1751,Z5181,Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R Z5857 u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3500,Z6925,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R (R Z7000 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1091,Z4516,(R (R Z7848 u64 64) u128 128),Z1091⟩,⟨Z1819,(R Z5440 u124 124),Z1819,Z1819⟩,⟨(R u84 Z2667 84),Z5996,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7250,(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),(R Z4683 u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1956,Z5542,Z1956,Z1956⟩,⟨(R u103 Z2823 103),Z6392,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z502,(R Z4015 u72 72),(R (R (R Z7511 u24 24) u64 64) u128 128),Z502⟩,⟨Z1413,(R (R Z4831 u72 72) u106 106),Z1413,Z1413⟩,⟨Z2235,Z5648,Z2235,Z2235⟩,⟨Z3009,(R Z6616 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4355,(R Z7707 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5106,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2513 113),(R Z5751 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R Z6838 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R (R Z7035 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1140,Z4548,Z1140,Z1140⟩,⟨Z1835,Z5464,Z1835,Z1835⟩,⟨Z2746,Z6064,Z2746,Z2746⟩⟩,⟨⟨Z282,Z3827,Z7278,Z282⟩,⟨Z1330,Z4720,Z1330,Z1330⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5571 u106 106),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2870,(R Z6456 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4043 u72 72),(R (R Z7604 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1468 29),(R Z4850 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u112 Z2273 112),(R Z5669 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3050 u124 124),Z6676,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4395 u106 106),(R Z7741 u104 104),(R Z957 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5132,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2530 49),(R Z5786 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3393,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R Z7137 u104 104),(R u1 Z89 1)⟩,⟨Z1175,Z4584,Z1175,Z1175⟩,⟨Z1859,Z5495,Z1859,Z1859⟩,⟨Z2772,Z6178,Z2772,Z2772⟩⟩,⟨⟨(R u15 Z317 15),Z3864,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u15 Z317 15)⟩,⟨Z1359,(R (R Z4761 u72 72) u106 106),Z1359,Z1359⟩,⟨(R u45 Z2090 45),(R Z5595 u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4152,(R (R Z7652 u24 24) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4873 u72 72) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z5702 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6736 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4442 u106 106),(R Z7769 u104 104),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z5815 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,(R Z6905 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7221,(R u65 Z127 65)⟩,⟨Z1199,Z4616,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5519,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2789,(R Z6248 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z434 65)⟩,⟨Z1392,(R Z4811 u72 72),Z1392,Z1392⟩,⟨Z2199,Z5616,Z2199,Z2199⟩,⟨Z2979,Z6564,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z712 80),Z4188,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),(R (R Z4902 u72 72) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R Z5722 u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3208 u128 128),Z6809,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1036 84),Z4478,(R Z7803 u104 104),(R u84 Z1036 84)⟩,⟨(R Z1760 u106 106),Z5189,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),(R Z5861 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3519,(R (R Z6958 u64 64) u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R (R Z7008 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1114,(R Z4527 u106 106),Z1114,Z1114⟩,⟨Z1823,Z5445,Z1823,Z1823⟩,⟨(R u49 Z2682 49),Z6004,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3773,(R Z7257 u104 104),Z244⟩,⟨(R u93 Z1286 93),Z4687,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z5549,Z1968,Z1968⟩,⟨(R u103 Z2832 103),Z6408,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4024 u72 72) u106 106),(R (R Z7560 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),(R Z4836 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2240 u111 111),Z5652,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3025,Z6630,Z3025,Z3025⟩⟩,⟨⟨(R Z905 u20 20),Z4362,Z7716,(R Z905 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5112 u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z5759,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,Z6842,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7057,(R u1 Z45 1)⟩,⟨Z1145,Z4556,Z1145,Z1145⟩,⟨Z1839,(R Z5470 u124 124),Z1839,Z1839⟩,⟨Z2751,Z6084,Z2751,Z2751⟩⟩,⟨⟨Z292,Z3832,(R (R Z7292 u64 64) u128 128),Z292⟩,⟨Z1337,(R Z4726 u124 124),Z1337,Z1337⟩,⟨(R (R u103 Z2029 103) u111 111),Z5576,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2888 u128 128),(R Z6468 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4048 u72 72),(R Z7633 u24 24),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z4856 u72 72) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z5676,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3056,Z6692,Z3056,Z3056⟩⟩,⟨⟨(R u84 Z967 84),Z4406,(R Z7746 u104 104),(R u84 Z967 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5138,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R Z5798 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,(R (R Z6873 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,(R (R Z7162 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1182,(R Z4594 u106 106),Z1182,Z1182⟩,⟨(R Z1866 u104 104),(R Z5503 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2776,(R Z6188 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3874,Z7348,(R (R Z347 u72 72) u79 79)⟩,⟨Z1369,(R Z4766 u72 72),Z1369,Z1369⟩,⟨(R Z2133 u106 106),Z5599,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2947,Z6524,Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4162 u106 106),(R (R Z7660 u24 24) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z4885 u72 72) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R Z5706 u124 124),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6756 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1024 84),Z4453,(R (R (R Z7775 u64 64) u104 104) u128 128),(R u84 Z1024 84)⟩,⟨Z1712,Z5164,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z5841 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,Z6910,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7231 u24 24),Z141⟩,⟨Z1231,(R Z4659 u106 106),Z1231,Z1231⟩,⟨Z1931,Z5528,Z1931,Z1931⟩,⟨Z2796,(R Z6263 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),(R Z3990 u72 72),(R (R Z7387 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1396,(R Z4815 u72 72),Z1396,Z1396⟩,⟨Z2213,(R Z5622 u124 124),Z2213,Z2213⟩,⟨(R (R Z2995 u106 106) u124 124),Z6576,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4326,Z7688,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1528 93),Z5090,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u112 (R u80 Z2474 80) 112),(R Z5734 u106 106),(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,⟨(R Z3234 u64 64),(R Z6820 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1040 84),Z4491,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u84 Z1040 84)⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨Z2633,Z5871,Z2633,Z2633⟩,⟨Z3531,(R (R Z6974 u24 24) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7013 u104 104),(R u65 Z31 65)⟩,⟨(R Z1119 u24 24),Z4537,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1827,Z5453,Z1827,Z1827⟩,⟨(R u113 Z2714 113),Z6016,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z260,Z3795,(R Z7265 u104 104),Z260⟩,⟨(R u93 Z1299 93),(R Z4710 u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1973 u104 104),Z5555,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6424,Z2841,Z2841⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4028 u72 72),(R (R Z7570 u24 24) u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1426,(R Z4840 u72 72),Z1426,Z1426⟩,⟨Z2245,Z5657,Z2245,Z2245⟩,⟨Z3042,Z6644,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z921 84),Z4369,(R (R Z7729 u64 64) u128 128),(R u84 Z921 84)⟩,⟨(R u93 Z1580 93),Z5118,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z5771 u106 106) u124 124),Z2522,Z2522⟩,⟨Z3341,(R Z6848 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R Z7108 u24 24),(R u65 Z65 65)⟩,⟨Z1160,Z4568,Z1160,Z1160⟩,⟨Z1844,Z5475,Z1844,Z1844⟩,⟨Z2757,(R Z6123 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R Z296 u72 72),Z3852,(R (R Z7331 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1346,Z4732,Z1346,Z1346⟩,⟨Z2049,(R Z5584 u124 124),Z2049,Z2049⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z6484 u24 24),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4134,(R Z7640 u24 24),(R u12 Z573 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4861 u72 72) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),(R Z5689 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,(R (R Z6706 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z971 84),Z4415,Z7751,(R u84 Z971 84)⟩,⟨(R u80 Z1644 80),Z5148,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),Z5803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,Z6887,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R Z7180 u104 104),(R u1 Z103 1)⟩,⟨Z1191,Z4606,Z1191,Z1191⟩,⟨(R Z1870 u104 104),(R Z5507 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2780,Z6208,Z2780,Z2780⟩⟩,⟨⟨Z366,Z3878,Z7353,Z366⟩,⟨Z1380,(R Z4801 u72 72),Z1380,Z1380⟩,⟨Z2157,(R Z5605 u124 124),Z2157,Z2157⟩,⟨Z2958,(R (R Z6532 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4167,(R (R Z7664 u24 24) u104 104),(R (R Z692 u13 13) u16 16)⟩,⟨Z1500,(R Z4890 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5711,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3180 u64 64),Z6766,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1028 84),Z4462,(R (R Z7786 u64 64) u128 128),(R u84 Z1028 84)⟩,⟨Z1733,(R Z5176 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2602 113),(R Z5849 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,(R Z6920 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,(R Z7240 u104 104),(R Z164 u20 20)⟩,⟨(R u84 Z1238 84),(R Z4667 u106 106),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1942,Z5532,Z1942,Z1942⟩,⟨Z2815,Z6276,Z2815,Z2815⟩⟩,⟨⟨Z465,(R Z3998 u72 72),(R (R Z7397 u64 64) u128 128),Z465⟩,⟨Z1404,(R Z4820 u72 72),Z1404,Z1404⟩,⟨Z2218,(R (R Z5635 u106 106) u124 124),Z2218,Z2218⟩,⟨Z2999,Z6592,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4334,(R (R Z7696 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),(R Z5095 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z5739,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6826 u24 24),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4502 u124 124),Z7820,(R u29 Z1051 29)⟩,⟨(R Z1791 u39 39),(R Z5428 u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2650 u20 20),Z5958,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3540,Z6982,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z6993 u104 104),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z4512,(R (R Z7841 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z5434,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,Z5988,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R (R Z7247 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1254,Z4679,Z1254,Z1254⟩,⟨Z1948,(R Z5539 u124 124),Z1948,Z1948⟩,⟨Z2820,(R (R Z6291 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z476,(R Z4011 u72 72),(R Z7503 u24 24),Z476⟩,⟨Z1410,(R Z4827 u72 72),Z1410,Z1410⟩,⟨Z2229,Z5641,Z2229,Z2229⟩,⟨Z3005,(R Z6606 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4346,(R (R Z7704 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5101,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z5748,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6832,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7021 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1134,(R Z4543 u124 124),Z1134,Z1134⟩,⟨Z1832,(R Z5461 u124 124),Z1832,Z1832⟩,⟨Z2737,Z6030,Z2737,Z2737⟩⟩,⟨⟨Z266,Z3821,Z7272,Z266⟩,⟨Z1322,Z4716,Z1322,Z1322⟩,⟨(R u103 Z2016 103),(R Z5568 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4039 u72 72) u124 124),Z7583,(R u15 Z531 15)⟩,⟨(R u84 Z1444 84),(R Z4847 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u12 Z2257 12),(R Z5665 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3047 u124 124),Z6668,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z934,Z4382,Z7735,Z934⟩,⟨(R u93 Z1594 93),Z5125,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R Z5783 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3384,(R Z6856 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7120 u104 104),(R u65 Z70 65)⟩,⟨(R Z1171 u24 24),(R Z4579 u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1853,(R Z5488 u106 106),Z1853,Z1853⟩,⟨Z2769,(R (R Z6168 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7337 u24 24),(R u15 Z305 15)⟩,⟨Z1356,(R Z4757 u72 72),Z1356,Z1356⟩,⟨(R Z2056 u48 48),Z5589,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u113 Z2927 113),Z6500,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4147,(R Z7646 u24 24),(R u12 Z581 12)⟩,⟨(R u93 Z1488 93),(R (R Z4869 u72 72) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z5695 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3077 u64 64),(R Z6719 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4429,(R (R Z7765 u64 64) u128 128),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z5812,Z2575,Z2575⟩,⟨Z3455,Z6895,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7209,(R u65 Z118 65)⟩,⟨Z1196,(R Z4612 u124 124),Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z5515,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R (R Z6230 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R Z7372 u104 104),(R u1 Z408 1)⟩,⟨Z1385,(R Z4807 u72 72),Z1385,Z1385⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨Z2965,Z6548,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z708 80),Z4183,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),(R Z4899 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R u109 Z2359 109) 112),(R Z5718 u106 106),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨(R Z3205 u128 128),Z6772,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1033 84),Z4474,(R Z7798 u104 104),(R u84 Z1033 84)⟩,⟨Z1754,Z5182,Z1754,Z1754⟩,⟨(R u113 Z2613 113),Z5858,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3503,Z6929,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7001 u104 104),(R u65 Z24 65)⟩,⟨Z1095,Z4518,(R (R Z7852 u64 64) u128 128),Z1095⟩,⟨Z1820,Z5441,Z1820,Z1820⟩,⟨(R u84 Z2670 84),(R Z5998 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7251,(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),(R Z4684 u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1957,(R Z5544 u106 106),Z1957,Z1957⟩,⟨(R u103 Z2827 103),(R (R Z6398 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4016 u72 72),(R (R Z7521 u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1414,(R Z4832 u72 72),Z1414,Z1414⟩,⟨(R Z2236 u111 111),Z5649,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3011,(R Z6620 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z883,Z4356,(R Z7709 u104 104),Z883⟩,⟨(R u29 Z1557 29),(R Z5108 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z5752,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,Z6839,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z7036 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1142,Z4550,Z1142,Z1142⟩,⟨Z1836,(R Z5466 u106 106),Z1836,Z1836⟩,⟨Z2748,Z6068,Z2748,Z2748⟩⟩,⟨⟨Z283,Z3828,Z7280,Z283⟩,⟨Z1333,(R Z4722 u124 124),Z1333,Z1333⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5573,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2873,(R Z6460 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4044 u72 72),(R (R (R Z7611 u64 64) u104 104) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1469 29),(R (R Z4852 u72 72) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5670,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3051,Z6680,Z3051,Z3051⟩⟩,⟨⟨(R Z958 u20 20),Z4397,(R Z7742 u104 104),(R Z958 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5134,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z5787 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3394,Z6863,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R Z7150 u104 104),(R u1 Z90 1)⟩,⟨Z1178,Z4586,Z1178,Z1178⟩,⟨Z1860,(R Z5496 u124 124),Z1860,Z1860⟩,⟨Z2773,Z6180,Z2773,Z2773⟩⟩,⟨⟨(R Z323 u39 39),Z3866,Z7344,(R Z323 u39 39)⟩,⟨Z1360,(R Z4762 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z6512,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4154,(R Z7653 u24 24),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z4874 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z5703,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6747 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4443 u106 106),(R Z7770 u104 104),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5161,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z5816,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,Z6907,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7228 u24 24),(R u65 Z128 65)⟩,⟨Z1200,Z4618,Z1200,Z1200⟩,⟨Z1924,Z5520,Z1924,Z1924⟩,⟨Z2791,Z6252,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z440 65),(R Z3978 u72 72),Z7380,(R u65 Z440 65)⟩,⟨Z1393,(R Z4812 u72 72),Z1393,Z1393⟩,⟨Z2209,(R Z5618 u106 106),Z2209,Z2209⟩,⟨Z2990,(R (R Z6566 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z722,Z4314,(R Z7685 u24 24),Z722⟩,⟨(R u29 Z1509 29),(R Z4903 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z5723,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,(R (R Z6817 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4486 u106 106),(R Z7805 u104 104),(R u84 Z1037 84)⟩,⟨Z1761,(R Z5190 u124 124),Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3527,(R (R Z6970 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7009 u104 104),(R u65 Z28 65)⟩,⟨(R Z1116 u24 24),Z4529,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1824,Z5448,Z1824,Z1824⟩,⟨Z2705,Z6006,Z2705,Z2705⟩⟩,⟨⟨Z247,Z3774,Z7258,Z247⟩,⟨(R u93 Z1287 93),Z4688,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5550,Z1969,Z1969⟩,⟨(R u103 Z2833 103),Z6412,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4025 u72 72),(R (R Z7565 u64 64) u128 128),(R Z510 u106 106)⟩,⟨Z1420,(R Z4837 u72 72),Z1420,Z1420⟩,⟨(R Z2241 u111 111),Z5653,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3037,Z6632,Z3037,Z3037⟩⟩,⟨⟨(R Z906 u20 20),Z4363,(R (R Z7717 u64 64) u128 128),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5113,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2518 113),Z5760,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,Z6843,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R (R Z7067 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1146,(R Z4563 u106 106),Z1146,Z1146⟩,⟨Z1840,Z5471,Z1840,Z1840⟩,⟨Z2753,Z6092,Z2753,Z2753⟩⟩,⟨⟨Z293,Z3842,(R (R Z7319 u64 64) u128 128),Z293⟩,⟨Z1342,(R Z4727 u124 124),Z1342,Z1342⟩,⟨Z2042,(R Z5581 u124 124),Z2042,Z2042⟩,⟨(R Z2889 u104 104),(R Z6472 u24 24),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u12 Z567 12),Z4130,(R Z7634 u24 24),(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),(R Z4857 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R Z5677 u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3060,Z6696,Z3060,Z3060⟩⟩,⟨⟨(R u84 Z968 84),(R Z4410 u124 124),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u84 Z968 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5139,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z5799 u106 106) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3432,(R (R Z6877 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R (R Z7166 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1183,(R Z4595 u106 106),Z1183,Z1183⟩,⟨(R Z1867 u104 104),Z5504,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2777,Z6192,Z2777,Z2777⟩⟩,⟨⟨Z354,Z3875,Z7350,Z354⟩,⟨Z1370,(R Z4767 u72 72),Z1370,Z1370⟩,⟨Z2150,(R Z5601 u106 106),Z2150,Z2150⟩,⟨Z2950,Z6528,Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4163 u106 106),(R (R Z7661 u24 24) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z4886 u72 72) u106 106) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5707,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6757,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1025 84),Z4454,Z7776,(R u84 Z1025 84)⟩,⟨Z1723,(R Z5172 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R Z5842 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3467,Z6911,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3721,(R Z7232 u24 24),(R u12 Z146 12)⟩,⟨(R u84 Z1232 84),(R (R Z4662 u106 106) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1936,(R Z5529 u124 124),Z1936,Z1936⟩,⟨Z2802,(R Z6264 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z452 65),(R Z3991 u72 72),(R (R Z7391 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1400,(R Z4816 u72 72),Z1400,Z1400⟩,⟨Z2214,Z5623,Z2214,Z2214⟩,⟨(R (R Z2996 u106 106) u124 124),Z6580,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4327,(R Z7689 u104 104),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1529 93),Z5091,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R Z5735 u106 106) u124 124),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,⟨(R Z3235 u64 64),(R (R Z6821 u24 24) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1041 84),Z4492,(R (R (R Z7816 u64 64) u104 104) u128 128),(R u84 Z1041 84)⟩,⟨(R Z1786 u39 39),Z5422,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2639,(R Z5872 u124 124),Z2639,Z2639⟩,⟨Z3533,(R Z6975 u24 24),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R (R (R Z7015 u64 64) u104 104) u128 128),(R u65 Z32 65)⟩,⟨(R Z1121 u24 24),Z4538,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6020,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z261,Z3799,(R Z7266 u104 104),Z261⟩,⟨Z1304,(R Z4711 u124 124),Z1304,Z1304⟩,⟨(R Z1974 u104 104),(R Z5556 u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,Z6432,Z2843,Z2843⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4034 u72 72),(R Z7571 u24 24),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1429 12),(R (R Z4842 u72 72) u106 106),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u12 Z2246 12),Z5659,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3043,Z6648,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z922 84),Z4370,(R (R Z7731 u64 64) u128 128),(R u84 Z922 84)⟩,⟨(R u93 Z1581 93),(R Z5120 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z5772 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R Z7110 u24 24) u104 104),(R u65 Z66 65)⟩,⟨Z1164,Z4575,Z1164,Z1164⟩,⟨Z1846,Z5477,Z1846,Z1846⟩,⟨Z2762,(R Z6124 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R Z297 u72 72),Z3854,(R Z7332 u24 24),(R Z297 u72 72)⟩,⟨Z1349,(R Z4753 u72 72),Z1349,Z1349⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z5585 u124 124),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u49 Z2895 49),(R Z6488 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4135,(R Z7641 u24 24),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),(R Z4864 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5690 u106 106) u124 124),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3072,(R (R Z6708 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z979,Z4418,(R (R Z7753 u64 64) u128 128),Z979⟩,⟨(R u80 Z1646 80),(R Z5150 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),(R Z5804 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z6888,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,Z7181,(R u1 Z104 1)⟩,⟨Z1192,Z4607,Z1192,Z1192⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨Z2781,Z6216,Z2781,Z2781⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3879,(R Z7354 u104 104),(R (R Z374 u16 16) u24 24)⟩,⟨Z1381,(R Z4802 u72 72),Z1381,Z1381⟩,⟨Z2158,Z5606,Z2158,Z2158⟩,⟨Z2959,Z6536,Z2959,Z2959⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4175,(R (R (R (R Z7666 u24 24) u64 64) u104 104) u128 128),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4891 u72 72) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z5713,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3181 u64 64),(R Z6767 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),Z4463,(R (R Z7790 u64 64) u128 128),(R u84 Z1029 84)⟩,⟨Z1735,(R Z5177 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,Z6922,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3735,Z7241,(R u84 Z177 84)⟩,⟨(R u84 Z1240 84),(R Z4668 u106 106),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨(R u103 Z2816 103),Z6280,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4002 u72 72),(R Z7489 u24 24),(R u12 Z471 12)⟩,⟨Z1406,(R Z4822 u72 72),Z1406,Z1406⟩,⟨Z2219,(R Z5636 u106 106),Z2219,Z2219⟩,⟨Z3000,Z6596,Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4335,(R Z7697 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5096,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z5740 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3259 u128 128),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4503 u124 124),(R (R Z7822 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨(R u103 Z1796 103),Z5429,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2651 u20 20),Z5964,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3542,(R Z6984 u104 104),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37331 ok37331)
