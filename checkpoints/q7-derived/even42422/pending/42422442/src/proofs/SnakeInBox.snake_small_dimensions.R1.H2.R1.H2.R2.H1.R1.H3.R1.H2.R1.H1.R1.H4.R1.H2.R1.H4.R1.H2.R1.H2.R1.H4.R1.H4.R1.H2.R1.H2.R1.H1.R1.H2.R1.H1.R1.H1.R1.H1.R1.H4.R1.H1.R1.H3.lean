import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698305577123856) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 116560312827956) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 936849887965347896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484325) (lf 8560181070686570725444) (lf 16980484325) (lf 16980484325))) (node (node (lf 79790579942186610048679940) (lf 7896161310237346398232) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125901) (lf 9298122900026426048596) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 76974940848136) (lf 44535523123217) (lf 44535523123217)) (lf 958569)) (node (node (lf 1140957193) (lf 100066161770526) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025331) (lf 1130533258238197772) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 127552879132686) (lf 1810643) (lf 1810643)) (lf 3227941)) (node (node (lf 118207768879239) (lf 1135030259721961512) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 1130534358420930582) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 135252279214136) (lf 1876069) (lf 1876069)) (lf 3424633))) (node (node (node (lf 872488965) (lf 105562780467216) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 123157516910646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1130531062973005892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946257) (lf 8781713156148537688168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 10469310492) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 698136016694919176) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433477) (lf 108860778528776) (lf 7852433477) (lf 7852433477)) (lf 9445872513900345000124)) (node (node (lf 12013707411) (lf 783720896249823272) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1130494775464869902) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 1153052356020912142) (lf 6510321693) (lf 6510321693)) (lf 3506485)) (node (node (lf 31337759301641) (lf 864785691287486508) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 15838961772) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 135253889826896) (lf 15906676901) (lf 15906676901)) (lf 94568939094056))) (node (node (node (lf 13221601413) (lf 7084252369413516525592) (lf 13221601413) (lf 13221601413)) (node (lf 3825541159) (lf 8265096213702441074752) (lf 3825541159) (lf 3825541159)) (node (lf 57729259970569) (lf 1071965573368102982) (lf 57729259970569) (lf 57729259970569)) (lf 9224480056519836713138)) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461201) (lf 936833943771676680) (lf 4362461201) (lf 4362461201)) (node (lf 7986667591) (lf 8560172030501967134728) (lf 7986667591) (lf 7986667591)) (lf 3350935)) (node (node (lf 117110136283283) (lf 95665028186152) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 698140415546802196) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 114359276273686) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 101165338624136) (lf 11543642156) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091037) (lf 1130512369127571492) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 9002758795676143108132) (lf 15638257863) (lf 15638257863)) (lf 589891))) (node (node (node (lf 9597689991) (lf 783709902878392344) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 1135023662652096584) (lf 1400875) (lf 1400875)) (node (lf 15906611397) (lf 1062977065811017832) (lf 15906611397) (lf 15906611397)) (lf 1135041812513849524)) (node (node (lf 87420906365063) (lf 774706000279437342) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 10403020812) (lf 3691421747) (lf 3691421747)) (node (lf 794711) (lf 9076870015751124008968) (lf 794711) (lf 794711)) (lf 3244303)) (node (node (lf 1237015) (lf 12885426216) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 1130534358286712852) (lf 3825639465) (lf 3825639465)) (node (lf 876645) (lf 127554355527716) (lf 876645) (lf 876645)) (lf 3162467)) (node (node (lf 8117414155484147122316) (lf 963865983540903982) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744825) (lf 1130517866820010022) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638249700) (lf 1153052357631524902) (lf 15638249700) (lf 15638249700)) (lf 711647910793822224)))) (node (node (node (node (lf 1106053) (lf 7084333429808762830864) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 12080513076) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 1130533261190987832) (lf 14295801989) (lf 14295801989)) (node (lf 1135037413930598572) (lf 8560226107782356140102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79791760605869320014209028) (lf 1008889886931681304) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 1135023662652325972) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 6051171642093026263048) (lf 53331750363153) (lf 53331750363153)) (lf 1693418338862825528)) (node (node (lf 10035389073414974177288) (lf 105563719991326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 1130537656284774412) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 6125057700878335901710) (lf 1827027) (lf 1827027)) (lf 3211559)) (node (node (lf 100615985488007) (lf 16912449576) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 11007123492) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 127556503011396) (lf 7047258149) (lf 7047258149)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 9664266256) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 105558351347776) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1130534361507938372) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211025) (lf 9076897090125446414440) (lf 7584211025) (lf 7584211025))) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 10402988040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 134149546344456) (lf 134704470319301) (lf 134704470319301)) (lf 17249042656)) (node (node (lf 7748434236364146507923) (lf 94563234840616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1130512367651176462) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 108861583835156) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 1677893641) (lf 11543314476) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 16846323828) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 135255500439656) (lf 1892455) (lf 1892455)) (lf 13086818344))) (node (node (node (lf 7231862348606289805445) (lf 86871619387416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 8265105220901695832128) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028745) (lf 1107994370387132486) (lf 7047028745) (lf 7047028745)) (lf 8389566517)) (node (node (lf 11610988677) (lf 85769423798300) (lf 11610988677) (lf 11610988677)) (node (lf 3020234769) (lf 1130533257969762312) (lf 3020234769) (lf 3020234769)) (node (lf 135804116164807) (lf 7674737322161552801800) (lf 135804116164807) (lf 135804116164807)) (lf 3547567)) (node (node (lf 99516071190661) (lf 1008905279020367912) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 747682760227078164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321375) (lf 135249997512726) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 1302683) (lf 819750794927980590) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1130533259848810532) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 8560172045895129923620) (lf 16040911015) (lf 16040911015)) (lf 14362001475))) (node (node (node (lf 10134610055) (lf 7084369463003828371480) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 14362001480) (lf 15772000427) (lf 15772000427)) (node (lf 1062963874826322060) (lf 1099005862830047336) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 7986667575)) (node (node (lf 96217938911367) (lf 86866653413406) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 747682759690207244) (lf 12282388627) (lf 12282388627)) (node (lf 712729) (lf 114358605185036) (lf 712729) (lf 712729)) (lf 3375389)) (node (node (lf 30238650327059) (lf 123151745351720) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 738675561106538518) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 101166210285606) (lf 1925349) (lf 1925349)) (lf 3309929)) (node (node (lf 10551960982613777399822) (lf 117659421818926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 1130533259983028262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908964) (lf 9076680890955053170744) (lf 1908964) (lf 1908964)) (lf 774698303698042896)))) (node (node (node (node (lf 1597573) (lf 95667175669776) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 9298023804341949300790) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1130537659237564472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 1153049061244076102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 684626317392527492) (lf 8264852999531353325596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 1135024762163953750) (lf 1433647) (lf 1433647)) (node (lf 15034097808) (lf 82472499068936) (lf 15034097808) (lf 15034097808)) (lf 2056427)) (node (node (lf 114908697043081) (lf 10603839518) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 698139315632504846) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 9002839848374808018958) (lf 1728715) (lf 1728715)) (lf 3326247)) (node (node (lf 7895918115861830975622) (lf 8264925065921484406828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 12349300792) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 17181474884) (lf 7852564517) (lf 7852564517)) (lf 3473789))) (node (node (node (lf 4630683653) (lf 8265096187314162008080) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 105560633049152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028807) (lf 1130538759554515012) (lf 7047028807) (lf 7047028807)) (lf 7584161873)) (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 747682759421771784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 8707601867903835865096) (lf 134704470204565) (lf 134704470204565)) (lf 17248813248)) (node (node (lf 46731190542357) (lf 1135001672419213352) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 1130531059349127182) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810645) (lf 7231952420594004721684) (lf 1810645) (lf 1810645)) (lf 3506497)) (node (node (lf 101715094462613) (lf 116559775957036) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 16846340214) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 17181818990) (lf 7047274535) (lf 7047274535)) (lf 94568939323436))) (node (node (node (lf 2617319431) (lf 954846689523728408) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 123158187999296) (lf 7046766629) (lf 7046766629)) (node (lf 14027415749) (lf 1130531063778312272) (lf 14027415749) (lf 14027415749)) (lf 139104664576181)) (node (node (lf 25840603766799) (lf 116558702215196) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583670289) (lf 1130537656016338952) (lf 7583670289) (lf 7583670289)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 117110136348821) (lf 954863182198259752) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 882790749048438804) (lf 1515577) (lf 1515577)) (node (lf 141302345490641) (lf 8560181045397803286550) (lf 141302345490641) (lf 141302345490641)) (lf 3244369)) (node (node (lf 10478164998020038606868) (lf 864786791201767470) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 1107975678689460260) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 9003056033251550101540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 6420151563962208682000))) (node (node (node (lf 13355901063) (lf 864774698855563288) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 917576) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 1130534364192292972) (lf 61028331806791) (lf 61028331806791)) (lf 135805928259766)) (node (node (lf 783713206245908618) (lf 86868935114782) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 882790748511567884) (lf 1482805) (lf 1482805)) (node (lf 696393) (lf 8560036924712169029644) (lf 696393) (lf 696393)) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 116553870327848) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 882790749182656534) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 130853024677926) (lf 1925351) (lf 1925351)) (lf 3309933)) (node (node (lf 999903581552459926) (lf 138550143057966) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 1130537658029604902) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 8781587028970692018232) (lf 16040943787) (lf 16040943787)) (lf 79169669365776)))) (node (node (node (node (lf 1597575) (lf 819734302253563920) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 12214403126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126458200121538) (lf 1130512371275055172) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040935598) (lf 9003056057440805912656) (lf 16040935598) (lf 16040935598))) (node (node (lf 83572548509828) (lf 85766739132444) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449468943) (lf 138553498501216) (lf 7449468943) (lf 7449468943)) (node (lf 16309215443) (lf 90169080578056) (lf 16309215443) (lf 16309215443)) (lf 14020088513050138345532)) (node (node (lf 114358941221000) (lf 117658348077086) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 16845488142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 8560226076996030562318) (lf 1663131) (lf 1663131)) (lf 3309873)) (node (node (lf 7896026205551422750854) (lf 8264961094718503436332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 16845946950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241477) (lf 135253218738246) (lf 15638241477) (lf 15638241477)) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 963875879145553984) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 1044943975603830854) (lf 57729796874309) (lf 57729796874309)) (lf 16443662515)) (node (node (lf 11610988683) (lf 7822284264148849655836) (lf 11610988683) (lf 11610988683)) (node (lf 7583686701) (lf 882790748243132424) (lf 7583686701) (lf 7583686701)) (node (lf 1098995421161226388) (lf 8707610875103090622472) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195139)) (node (node (lf 86321931657363) (lf 95662343831592) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 1130534357884059662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 1153055654958497812) (lf 1810589) (lf 1810589)) (lf 3195205)) (node (node (lf 84122707067016) (lf 1008900882047959084) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 1130494776941264932) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 6789149506826970382372) (lf 7986798631) (lf 7986798631)) (lf 12885450816))) (node (node (node (lf 4764852231) (lf 10200875032) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 7516831816) (lf 3825541129) (lf 3825541129)) (node (lf 14832771269) (lf 1098992668690514000) (lf 14832771269) (lf 14832771269)) (lf 139104664330421)) (node (node (lf 81604190059559036492267526) (lf 123155772080156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583834129) (lf 698136016963354636) (lf 7583834129) (lf 7583834129)) (node (lf 1108003719927611542) (lf 9076842994153359736840) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 12214255656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543159) (lf 1044920335634071572) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564942032) (lf 91270471270436) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408225)) (node (node (lf 846763051944411276) (lf 95662746697774) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1130511269750145062) (lf 12819292319) (lf 12819292319)) (node (lf 62129453998121) (lf 8707908129171172032550) (lf 62129453998121) (lf 62129453998121)) (lf 684626315713904656))) (node (node (node (lf 22541666230281) (lf 10201137176) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315234853) (lf 14362001486) (lf 7315234853) (lf 7315234853)) (node (lf 100948774286038799349235726) (lf 1108016360619688046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 974965)) (node (node (lf 9346855575561) (lf 783713201413275678) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 936833944040112140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794649) (lf 91268994875406) (lf 794649) (lf 794649)) (lf 3473695)) (node (node (lf 87421443301511) (lf 14227767336) (lf 87421443301511) (lf 87421443301511)) (node (lf 94905178124558540946620442) (lf 1130517865746268182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990891) (lf 108863999754296) (lf 1990891) (lf 1990891)) (lf 3309935)) (node (node (lf 319523) (lf 954862082686779444) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 882806692436803640) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 9076843020541638803512) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1134986279256391696))))) (node (node (node (node (node (lf 90117) (lf 774698308261478416) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 1008905280094470196) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1130517868027969592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 1153030369411907652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79791760605864921497911300) (lf 116558433779736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 117661971955796) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 6124949611188743929864) (lf 62128917192783) (lf 62128917192783)) (lf 7852597305)) (node (node (lf 44531361882121) (lf 7822284265248361283614) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 1071941932861472780) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 3309861)) (node (node (lf 118209782161559) (lf 15033172008) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 1098963531296833558) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 17181376568) (lf 7315726437) (lf 7315726437)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 79170072281104) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1135007169977909302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1062957274601717828) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211053) (lf 9003074085033454960744) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 7895981168451274506268) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 1130481580922486792) (lf 131404458746023) (lf 131404458746023)) (node (lf 5704818709) (lf 114358336749576) (lf 5704818709) (lf 5704818709)) (lf 9445872513899808129212)) (node (node (lf 14161191059) (lf 819749693805658152) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 882790748645785614) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 9076897040647423164430) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 1677910025) (lf 864785693971841068) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 15973179502) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 17181573200) (lf 16443547845) (lf 16443547845)) (lf 95668450738216))) (node (node (node (lf 11074183301) (lf 702645112269930520) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 954868681635692608) (lf 2751782921) (lf 2751782921)) (node (lf 7047094345) (lf 1130534361642156102) (lf 7047094345) (lf 7047094345)) (lf 2007157)) (node (node (lf 10537279629) (lf 85767142047772) (lf 10537279629) (lf 10537279629)) (node (lf 7583834159) (lf 1130517864806744072) (lf 7583834159) (lf 7583834159)) (node (lf 5839052823) (lf 8707745983091911983112) (lf 5839052823) (lf 5839052823)) (lf 3449251)) (node (node (lf 86321931657349) (lf 11677319208) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 16845537300) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 127553416003606) (lf 6376054815) (lf 6376054815)) (lf 3162439)) (node (node (lf 237595) (lf 138550008840236) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 1044925283906158628) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 8560118002699601379364) (lf 15638257831) (lf 15638257831)) (lf 1597512))) (node (node (node (lf 10134560903) (lf 783709903281045528) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 14227767368) (lf 3154485291) (lf 3154485291)) (node (lf 15906414733) (lf 1130533264412213352) (lf 15906414733) (lf 15906414733)) (lf 1103514964915290292)) (node (node (lf 96216999387271) (lf 783713199668396062) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 16845471756) (lf 12282405043) (lf 12282405043)) (node (lf 6510272537) (lf 1153052355618258952) (lf 6510272537) (lf 6510272537)) (lf 3457297)) (node (node (lf 30238650343447) (lf 5235081256) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543145) (lf 1130537656821645332) (lf 4362543145) (lf 4362543145)) (node (lf 843843) (lf 129753378816036) (lf 843843) (lf 843843)) (lf 3178857)) (node (node (lf 1302559) (lf 95665028448302) (lf 1302559) (lf 1302559)) (node (lf 141300197728441) (lf 1044926383417786406) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638249700) (lf 7305793459875714990136) (lf 15638249700) (lf 15638249700)) (lf 711647911196475408)))) (node (node (node (node (lf 1138821) (lf 783705504831881232) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 138550545711156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 1071957876786708536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 14227996756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 6124958618387998687240) (lf 62128917192721) (lf 62128917192721)) (lf 1024123)) (node (node (lf 79724190736521) (lf 963857187447832606) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 1107970729880502284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 8560036925811680657422) (lf 1827019) (lf 1827019)) (lf 3227943)) (node (node (lf 118208171532423) (lf 7084333445201925619756) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 16845668388) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 954842291477528592) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 954868679756546112) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 1098986071620747332) (lf 5436416071) (lf 5436416071)) (node (lf 62129722695761) (lf 1153056760107286632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 783712101901647900) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 16845438984) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 117112149942421) (lf 135249057988616) (lf 117112149942421) (lf 117112149942421)) (lf 17249042624)) (node (node (lf 1220629) (lf 963864884028997672) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 936833944174329870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843421) (lf 127553281785876) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 3825410069) (lf 963864884029276204) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 16509747227) (lf 8389107757) (lf 8389107757)) (node (lf 7449944167) (lf 17181769832) (lf 7449944167) (lf 7449944167)) (lf 13087146024))) (node (node (node (lf 1105927) (lf 810731499300388888) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 963875880890449984) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214667) (lf 1130538759688732742) (lf 5302214667) (lf 5302214667)) (lf 7852433461)) (node (node (lf 11611119757) (lf 10469621788) (lf 11611119757) (lf 11611119757)) (node (lf 7583670313) (lf 1071941932593037320) (lf 7583670313) (lf 7583670313)) (node (lf 118211661586583) (lf 8560181037701221892104) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 117108257235077) (lf 1135006070465789992) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 1130494775867523092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038111) (lf 17181098006) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 1269907) (lf 7896026214343152943150) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 8560181053094384680996) (lf 16577781959) (lf 16577781959)) (lf 15033172035))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 123152819290184) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298791052) (lf 1130537662458789992) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 135805995245751)) (node (node (lf 6420178585566483398790) (lf 954849988058611742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 1130494775330652172) (lf 16308953267) (lf 16308953267)) (node (lf 6510256201) (lf 129751768203276) (lf 6510256201) (lf 6510256201)) (lf 3391773)) (node (node (lf 47830836371475) (lf 7516782632) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719513) (lf 1130493676490096662) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 108862791794726) (lf 1990885) (lf 1990885)) (lf 3342697)) (node (node (lf 86441664369572064459407374) (lf 1008901981559586862) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922748) (lf 1071947981182058534) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449976939) (lf 7674737348549831868472) (lf 7449976939) (lf 7449976939)) (lf 783705503087001616)))) (node (node (node (node (lf 1138823) (lf 7822230214356251344912) (lf 1138823) (lf 1138823)) (node (lf 810742502000967812) (lf 105565330604086) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 1130538758749208632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040935654) (lf 1153051260267364422) (lf 16040935654) (lf 16040935654))) (node (node (lf 79174032212100) (lf 86871887822876) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 14362214486) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 7231799291609604079624) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 79724123619464) (lf 954849989938020382) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 698140415144149006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 9076626824669780443150) (lf 2056403) (lf 2056403)) (lf 3178801)) (node (node (lf 7896026205551489900690) (lf 783720900679024684) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 13154607172) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 114362497499206) (lf 6778560549) (lf 6778560549)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 9298113855443775946768) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1135012667535720512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 140750642962500) (lf 4899528713) (lf 4899528713)) (lf 13577312605488510992464)) (node (node (lf 95117487743115) (lf 7084369465202851627036) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485289) (lf 1130494775062216712) (lf 3154485289) (lf 3154485289)) (node (lf 1098999269653364932) (lf 9002749773083725561864) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304157438144)) (node (node (lf 46732801155093) (lf 11543085096) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 1062934733740933134) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353237) (lf 7305739396888977145876) (lf 16980353237) (lf 16980353237)) (lf 3522881)) (node (node (lf 101715094462601) (lf 963864885774172204) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 2097307) (lf 12953559197) (lf 12953559197)) (node (lf 7449927751) (lf 135256305746036) (lf 7449927751) (lf 7449927751)) (lf 94565516541987))) (node (node (node (lf 4764803079) (lf 1008889885857480728) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 12885819456) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906513099) (lf 1130533262801600592) (lf 15906513099) (lf 15906513099)) (lf 134706483601589)) (node (node (lf 43432789811215) (lf 963856089681149980) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362412049) (lf 1107970729612066824) (lf 4362412049) (lf 4362412049)) (node (lf 1108007568553951430) (lf 8707800026287440527368) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326217)) (node (node (lf 117110136283269) (lf 963870381587218472) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 1130511268542185492) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474257) (lf 8707908120375079010326) (lf 141302345474257) (lf 141302345474257)) (lf 3211609)) (node (node (lf 10478164998020038606860) (lf 8265006131814288850990) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 140748495478820) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 9076843009546522525732) (lf 1908841) (lf 1908841)) (lf 684626313029550096))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 16912449608) (lf 3020251173) (lf 3020251173)) (node (lf 44535523106831) (lf 1130537662727225452) (lf 44535523106831) (lf 44535523106831)) (lf 135805928128694)) (node (node (lf 783713206245908614) (lf 10603528222) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 1130511268005314572) (lf 31339638464533) (lf 31339638464533)) (node (lf 696345) (lf 1153049057351761932) (lf 696345) (lf 696345)) (lf 3359007)) (node (node (lf 87421443301523) (lf 7516831784) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717040857240) (lf 891797948437413910) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990887) (lf 134151559610406) (lf 1990887) (lf 1990887)) (lf 3162479)) (node (node (lf 999903581552459918) (lf 7822284277342989189172) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 1107976778201088038) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 9076734934150581715000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 79170072018960)))) (node (node (node (node (lf 1204363) (lf 100065222246416) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 12214452278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661100425350) (lf 936856485035114564) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040902830) (lf 9076843033735778336848) (lf 16040902830) (lf 16040902830))) (node (node (lf 1006739467) (lf 954848888546983964) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 16912449648) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 91268592222216) (lf 14430134419) (lf 14430134419)) (lf 114852565098911132447113276)) (node (node (lf 1204243) (lf 123155906297886) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 738675560569667598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1153035863346249742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375413)) (node (node (lf 1253401) (lf 819749697698054188) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 13959913552) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 17181491270) (lf 15638241445) (lf 15638241445)) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 9664593936) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 105560633098304) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 1130531063107223622) (lf 44535120437257) (lf 44535120437257)) (lf 16577880275)) (node (node (lf 86321394720901) (lf 7896071240443822080028) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461225) (lf 1130511267736879112) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 9002758780282980319240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3219847)) (node (node (lf 99516071190675) (lf 95662746484776) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 1098963530759962638) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 90170020102166) (lf 16980353181) (lf 16980353181)) (lf 3227973)) (node (node (lf 101165338640532) (lf 9298167914032467279916) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091061) (lf 828752501791981604) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 8560036937906308562980) (lf 6912794663) (lf 6912794663)) (lf 10939383880))) (node (node (node (lf 2617434119) (lf 7822194189957278826520) (lf 2617434119) (lf 2617434119)) (node (lf 7046897705) (lf 639048) (lf 7046897705) (lf 7046897705)) (node (lf 15906513093) (lf 1130537660848177232) (lf 15906513093) (lf 15906513093)) (lf 134705544077493)) (node (node (lf 81605370723237347941498886) (lf 1134992876326748188) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124835161132335144) (lf 698139315498287116) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1108007568553853078) (lf 1153049057083326472) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 963875879145439272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655849) (lf 1130531059751780372) (lf 3825655849) (lf 3825655849)) (node (lf 140752589668560) (lf 101166076067876) (lf 140752589668560) (lf 140752589668560)) (lf 3490145)) (node (node (lf 990878240020267148) (lf 963865983540854830) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 891803996086911014) (lf 12819226783) (lf 12819226783)) (node (lf 7047028777) (lf 9003056034351061729318) (lf 7047028777) (lf 7047028777)) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 954846689524039704) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234829) (lf 15033172046) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 1130538762373087342) (lf 1712209) (lf 1712209)) (lf 974953)) (node (node (lf 1140973581) (lf 783713201815928862) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1044920335097200652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 598041) (lf 101164599672846) (lf 598041) (lf 598041)) (lf 3522847)) (node (node (lf 100615985504407) (lf 117655261069352) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 1044920335768289302) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 114361557975096) (lf 1925315) (lf 1925315)) (lf 3457393)) (node (node (lf 352291) (lf 12080185396) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1130511270958104632) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 1153049060304551992) (lf 16980484331) (lf 16980484331)) (lf 9664004112))))) (node (node (node (node (node (lf 90119) (lf 94567664025616) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 9298167918430513791028) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 1044936279022436408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676909) (lf 8560226106682844512324) (lf 15906676909) (lf 15906676909))) (node (node (lf 79791760605869319544422404) (lf 963853890657894424) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 9298167936022699835476) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 8559919828922833928200) (lf 53331750412305) (lf 53331750412305)) (lf 958521)) (node (node (lf 5435957261) (lf 7896071241543333707806) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 1130534357749841932) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 134149948997646) (lf 2056413) (lf 2056413)) (lf 3326245)) (node (node (lf 118208171532435) (lf 138546787516456) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 1130537656955863062) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 108864805060676) (lf 7852597349) (lf 7852597349)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 954842291477479440) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 12214730806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1130533261996294212) (lf 4899528773) (lf 4899528773)) (node (lf 62129856913489) (lf 9076870068527682142312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624500363) (lf 774704905331245084) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 698139315229851656) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 127552476479496) (lf 7852433429) (lf 7852433429)) (lf 9335178535360133824700)) (node (node (lf 12013723795) (lf 864785690750451752) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1130511268139532302) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 101165002326036) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 3825410071) (lf 105564659515436) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 16846274670) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813)) (lf 100059182333987))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 9298113881832055013440) (lf 7046766631) (lf 7046766631)) (node (lf 5436416009) (lf 1098987171132375110) (lf 5436416009) (lf 5436416009)) (lf 8389566579)) (node (node (lf 11611021453) (lf 85769423749148) (lf 11611021453) (lf 11611021453)) (node (lf 7583686673) (lf 1044920334828765192) (lf 7583686673) (lf 7583686673)) (node (lf 7986667543) (lf 9076680864566774104072) (lf 7986667543) (lf 7986667543)) (lf 3482023)) (node (node (lf 99516339658901) (lf 98960878764072) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 738675560972320788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6375989279) (lf 129752439291926) (lf 6375989279) (lf 6375989279)) (lf 3211591)) (node (node (lf 253979) (lf 98967723868206) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 1130531060825522212) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 9002839860469435924516) (lf 16577847527) (lf 16577847527)) (lf 639043))) (node (node (node (lf 11208302727) (lf 95667712540696) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 117655261069384) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472298791108) (lf 1071984265065775208) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1135041811574325428)) (node (node (lf 96217938927759) (lf 819741997224230942) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 738675560435449868) (lf 12148170899) (lf 12148170899)) (node (lf 712777) (lf 78074720927756) (lf 712777) (lf 712777)) (lf 3277077)) (node (node (lf 47830836387863) (lf 116553870278696) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 10403102742) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 135250937036836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625)) (node (node (lf 10551960965571011592206) (lf 11677581358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304824) (lf 1130531060959739942) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638249700) (lf 7674728341350577111096) (lf 15638249700) (lf 15638249700)) (lf 711647913478176784)))) (node (node (node (node (lf 1204357) (lf 783705505234534416) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 864791189248278582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1130534360702631992) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 8781695123058330501190) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84122371432581) (lf 10201464856) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763674252) (lf 138552693194836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716465226540187664) (lf 8559928836122088685576) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2072827)) (node (node (lf 114908697059469) (lf 10603790366) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025301) (lf 1130538755796418572) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 1153012773601722382) (lf 2056415) (lf 2056415)) (lf 3260711)) (node (node (lf 118209782210711) (lf 783720897994670124) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 11141341222) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 134153572876356) (lf 7315693605) (lf 7315693605)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 79172354031632) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 963875879145504832) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 1130537660042870852) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194665) (lf 9076897093423981297774) (lf 7584194665) (lf 7584194665))) (node (node (lf 80999653353768227677749252) (lf 7822203199355556839452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 738675560167014408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 17180983304) (lf 134705007206597) (lf 134705007206597)) (lf 141304157438144)) (node (node (lf 15944596496403) (lf 1008900880973791272) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 1130517865209397262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 134150351650836) (lf 16980386013) (lf 16980386013)) (lf 3375425)) (node (node (lf 3825410057) (lf 1008900880974069804) (lf 3825410057) (lf 3825410057)) (node (lf 8389107741) (lf 16510050422) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 135255768875116) (lf 7986815079) (lf 7986815079)) (lf 1335336))) (node (node (node (lf 1006706695) (lf 864774695634141208) (lf 1006706695) (lf 1006706695)) (node (lf 3825541157) (lf 117660629778496) (lf 3825541157) (lf 3825541157)) (node (lf 1925323) (lf 140750777180230) (lf 1925323) (lf 1925323)) (lf 68727329169461)) (node (node (lf 6346382602072256233604) (lf 7896161312436369653788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362444817) (lf 1130534357481406472) (lf 4362444817) (lf 4362444817)) (node (lf 135804116164759) (lf 9076689871766028861448) (lf 135804116164759) (lf 135804116164759)) (lf 3211529)) (node (node (lf 117110136316053) (lf 12080021544) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 828747553519894548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 8560027923010472411158) (lf 1843297) (lf 1843297)) (lf 3408207)) (node (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1130534359360454692) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 8707908128071660404772) (lf 16577781927) (lf 16577781927)) (lf 16912449603))) (node (node (node (lf 13355835527) (lf 864774696573861912) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 15033172040) (lf 15772016811) (lf 15772016811)) (node (lf 1062970471896088716) (lf 1108013062084804712) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 135805189939383)) (node (node (lf 711647915559436422) (lf 963857187447570462) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 828747552983023628) (lf 16308920467) (lf 16308920467)) (node (lf 794709) (lf 134149814779916) (lf 794709) (lf 794709)) (lf 3440925)) (node (node (lf 47832446984211) (lf 138546787188776) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 747682760361295894) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876163) (lf 114360350015526) (lf 1876163) (lf 1876163)) (lf 3195245)) (node (node (lf 855771350710796430) (lf 123156980039726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 1130534359494672422) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 8560181064089500958776) (lf 16040960235) (lf 16040960235)) (lf 819734300642836496)))) (node (node (node (node (lf 1204359) (lf 9297969740255699828752) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 963870381587365942) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 140749837656120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407344877742) (lf 8707908152260916215888) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83572078723204) (lf 774704900767809564) (lf 83572078723204) (lf 83572078723204)) (node (lf 3154436111) (lf 138552827412566) (lf 3154436111) (lf 3154436111)) (node (lf 16309199059) (lf 8559964864919107715080) (lf 16309199059) (lf 16309199059)) (lf 14020088513050675347548)) (node (node (lf 114358941237388) (lf 116558836432926) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 1130485979371716622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 7674737325460087685134) (lf 1728667) (lf 1728667)) (lf 3211569)) (node (node (lf 7896026202252887867526) (lf 8264952087519248678956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 16845930564) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 127556637229126) (lf 15906709733) (lf 15906709733)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 12885491776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 936857584546742342) (lf 57729259986953) (lf 57729259986953)) (lf 7986913395)) (node (node (lf 9731940491) (lf 9297978754052024352796) (lf 9731940491) (lf 9731940491)) (node (lf 4362461229) (lf 828747552714588168) (lf 4362461229) (lf 4362461229)) (node (lf 990909030104334484) (lf 7674593206973476683784) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162371)) (node (node (lf 46732801187861) (lf 819750793317302312) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 1130533258372415502) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 8560117993903508357140) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 101715094446217) (lf 9298122878036193493036) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 2097403) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 17181868148) (lf 7449927719) (lf 7449927719)) (lf 95668450951214))) (node (node (node (lf 1543626759) (lf 83570400231448) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 138551351017536) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027415693) (lf 1071971070926241872) (lf 14027415693) (lf 14027415693)) (lf 139104664461525)) (node (node (lf 43433863553039) (lf 117658213859356) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583834153) (lf 1130538755527983112) (lf 7583834153) (lf 7583834153)) (node (lf 999917328870719638) (lf 8707908112678497615880) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457291)) (node (node (lf 6641530511650192507012) (lf 1008906378532012072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655861) (lf 891797948303196180) (lf 3825655861) (lf 3825655861)) (node (lf 123709958095056) (lf 9076843001849941131286) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)) (node (node (lf 85837127663780156267462668) (lf 864786793483468846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 1130504672680280102) (lf 12953575583) (lf 12953575583)) (node (lf 7584161865) (lf 8560118003799113007142) (lf 7584161865) (lf 7584161865)) (lf 684626313432203280))) (node (node (node (lf 7305658333200028598407) (lf 963853888912949272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009381) (lf 116555749425230) (lf 4094009381) (lf 4094009381)) (node (lf 61028331806735) (lf 1099009161364930670) (lf 61028331806735) (lf 61028331806735)) (lf 135805122822326)) (node (node (lf 783713206178758790) (lf 8264916051025648255006) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 891797947766325260) (lf 64325255864357) (lf 64325255864357)) (node (lf 794697) (lf 81373390077966) (lf 794697) (lf 794697)) (lf 3408159)) (node (node (lf 100615582834835) (lf 639016) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897432) (lf 1130512368188047382) (lf 105565532897432) (lf 105565532897432)) (node (lf 1892547) (lf 135251071254566) (lf 1892547) (lf 1892547)) (lf 3244399)) (node (node (lf 8191210140077751713934) (lf 9298023803242437673012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 1130538757541249062) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 8781695115361749106744) (lf 1941613) (lf 1941613)) (lf 954842291477217296)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822284257551779889168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 1130517868833275972) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407344877742) (lf 8781713142954398154832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 80396297311661228071944203) (lf 1008892084880736284) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 698134917183275016) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 101164197019656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224719085)) (node (node (lf 1543675923) (lf 10604118046) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1130493675953225742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321749) (lf 1153049057485979662) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 13745439023113) (lf 9297978762848117375020) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 15570526312) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 127557308317776) (lf 16443613413) (lf 16443613413)) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1135012667535769664) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 1062958374113345606) (lf 7047028805) (lf 7047028805)) (lf 16577880243)) (node (node (lf 95117487743109) (lf 864776897878818844) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154452497) (lf 891797947497889800) (lf 3154452497) (lf 3154452497)) (node (lf 1098999269653250196) (lf 7305793433487435923464) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260675)) (node (node (lf 117108257235091) (lf 963865983540641832) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 1107970730014720014) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 91269531746326) (lf 6510338135) (lf 6510338135)) (lf 3260741)) (node (node (lf 828746454143238280) (lf 123156845821996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 882795697320525860) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 8707610890496253411364) (lf 16040927463) (lf 16040927463)) (lf 13086867528))) (node (node (node (lf 4764917767) (lf 8264916047727113371672) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 963886874261880904) (lf 7046766601) (lf 7046766601)) (node (lf 14027366541) (lf 1107999867945271376) (lf 14027366541) (lf 14027366541)) (lf 1135041812513980628)) (node (node (lf 87420906365067) (lf 10469900316) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124825265393434640) (lf 1130484879725854732) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9076798001593970114710) (lf 9003074032256896827400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 1008911876090232872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 1130533258775068692) (lf 4362543157) (lf 4362543157)) (node (lf 140752589652176) (lf 108862657576996) (lf 140752589652176) (lf 140752589652176)) (lf 3514795)) (node (node (lf 990895282651873428) (lf 11677532206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1130512369261789222) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 9076843010646034153510) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 702640709391581200))) (node (node (node (lf 40134926016521) (lf 83570400542744) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403915789) (lf 917582) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 140753461534830) (lf 53331750412361) (lf 53331750412361)) (lf 7986815033)) (node (node (lf 1140973577) (lf 95668115193886) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740197) (lf 1130531059214909452) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792315561036808216) (lf 107761669537806) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3178789)) (node (node (lf 118208171548823) (lf 14362001448) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 1130531059885998102) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 127555697705016) (lf 1925283) (lf 1925283)) (lf 3482023)) (node (node (lf 417827) (lf 12080234548) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 891813891691561016) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 9076870042139403075640) (lf 139104127639725) (lf 139104127639725)) (lf 6420241635954756255760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715398548333900709904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 1130531062167699512) (lf 15369674949) (lf 15369674949)) (node (lf 16980484269) (lf 1153052359644790852) (lf 16980484269) (lf 16980484269))) (node (node (lf 79791760605869320014209030) (lf 117657945423896) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846771849111306380) (lf 123159530176596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 78074452492296) (lf 62128917192777) (lf 62128917192777)) (lf 860217)) (node (node (lf 5435957257) (lf 9298023791147809767454) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447573) (lf 1098963530625744908) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 3162407)) (node (node (lf 118209782145171) (lf 917544) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 1107970730551590934) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 114362363281476) (lf 7047258181) (lf 7047258181)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 79172353982480) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 138550679928886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1071964473856475204) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211049) (lf 1153052362060709992) (lf 7584211049) (lf 7584211049))) (node (node (lf 7453250302387237781643) (lf 9297933718055750565916) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 1130485978969063432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 130851011411976) (lf 64327135043605) (lf 64327135043605)) (lf 141304224555201)) (node (node (lf 14161436819) (lf 94562832187432) (lf 14161436819) (lf 14161436819)) (node (lf 34638307581975) (lf 891797947900542990) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369885) (lf 107762072190996) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 31337759285257) (lf 94565516771372) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107765) (lf 16375832692) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 134155988795496) (lf 15369543845) (lf 15369543845)) (lf 10939334696))) (node (node (node (lf 13221798021) (lf 711652309242986520) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 116561118134336) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 1130537660177088582) (lf 57729796874249) (lf 57729796874249)) (lf 8389566549)) (node (node (lf 10537246853) (lf 10469572636) (lf 10537246853) (lf 10537246853)) (node (lf 4362444841) (lf 1130531058946473992) (lf 4362444841) (lf 4362444841)) (node (lf 65426780905495) (lf 1153029265873731592) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 117108525703317) (lf 954862082686615592) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 1130493676355878932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321431) (lf 130851950936086) (lf 15101321431) (lf 15101321431)) (lf 3227975)) (node (node (lf 1286299) (lf 819750794525327406) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 1062939682415673380) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 7305793448880598712356) (lf 16040911047) (lf 16040911047)) (lf 14227767363))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 1135024762163740744) (lf 11611234443) (lf 11611234443)) (node (lf 990906280788394124) (lf 1130534363923857512) (lf 990906280788394124) (lf 990906280788394124)) (lf 2023543)) (node (node (lf 96217938911371) (lf 86866250760222) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 1130493675819008012) (lf 16308936883) (lf 16308936883)) (node (lf 5839069209) (lf 90169349013516) (lf 5839069209) (lf 5839069209)) (lf 3277079)) (node (node (lf 47832447000599) (lf 117653516124200) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 16845553686) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 17181212708) (lf 1892581) (lf 1892581)) (lf 3228009)) (node (node (lf 10551960982613777399830) (lf 116559910174766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 1062940781927301158) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908966) (lf 8560172056890246201400) (lf 1908966) (lf 1908966)) (lf 86871082516496)))) (node (node (node (node (lf 1335429) (lf 7822203192758487072784) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 864791191529979958) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1098979474550980664) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076637231) (lf 9076843028238220197958) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 684626317392527492) (lf 138548666662936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763625100) (lf 123159664394326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206673) (lf 8707529810309797806088) (lf 15101206673) (lf 15101206673)) (lf 2056435)) (node (node (lf 114908697059465) (lf 86868935426078) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460757) (lf 140747891376140) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 8781478919489890746382) (lf 1826971) (lf 1826971)) (lf 3309863)) (node (node (lf 6715326495144419672198) (lf 7822203208151649861676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 16845684774) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 135253084520516) (lf 7852564549) (lf 7852564549)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 9664315408) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 1008911876090298432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1107993270875504708) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194641) (lf 1153056760912593012) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 783712104586002460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 1130493675550572552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 8560027915313891016712) (lf 121510330671253) (lf 121510330671253)) (lf 141304157438144)) (node (node (lf 29139004497941) (lf 94565516541992) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 1044920335231418382) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 135249863294996) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 84122774184073) (lf 8265096202707324796972) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 16509788278) (lf 12953559221) (lf 12953559221)) (node (lf 7047274567) (lf 135255903092846) (lf 7047274567) (lf 7047274567)) (lf 783720904101576748))) (node (node (node (lf 1543577607) (lf 83567715876888) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 1008911877164236864) (lf 2751766537) (lf 2751766537)) (node (lf 1663115) (lf 1044949473161969744) (lf 1663115) (lf 1663115)) (lf 139104664576213)) (node (node (lf 1171471) (lf 954848890426392604) (lf 1171471) (lf 1171471)) (node (lf 7583834157) (lf 1098963530357309448) (lf 7583834157) (lf 7583834157)) (node (lf 135804653068487) (lf 1153030365385375752) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 99516339626117) (lf 100060793061416) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1130504671472320532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 8560036930209727168534) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457359)) (node (node (lf 1286173) (lf 864786790799114286) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1098968479434702884) (lf 4228243487) (lf 4228243487)) (node (lf 15503777959) (lf 8781695104366632828964) (lf 15503777959) (lf 15503777959)) (lf 5829855753602429288464))) (node (node (node (lf 11208417415) (lf 7822284261949826400280) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 138546787516488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298741900) (lf 1130538761970434152) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 135805928259798)) (node (node (lf 783705509597364358) (lf 1008893184392364062) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 1130504670935449612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510256153) (lf 135249326424076) (lf 6510256153) (lf 6510256153)) (lf 3490077)) (node (node (lf 47832447049751) (lf 589864) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 1130494776001740822) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 127554489745446) (lf 1876131) (lf 1876131)) (lf 3244397)) (node (node (lf 999886538786652302) (lf 11677859886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906360) (lf 1098969578946330662) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906726091) (lf 8560226100085774745656) (lf 15906726091) (lf 15906726091)) (lf 864770297587630096)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 100063074910262) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 891820488761327684) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407344877742) (lf 8781695128555888640080) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83572548509830) (lf 810733698323644444) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449468967) (lf 15033303136) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 8707538817509052563464) (lf 14295916691) (lf 14295916691)) (lf 14020088513050675216444)) (node (node (lf 114358941237384) (lf 963857189192777758) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 10403037198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 8560181040999756775438) (lf 2056395) (lf 2056395)) (lf 3244337)) (node (node (lf 7896026205551489900678) (lf 98967589650476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056347) (lf 13288824902) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 130855172161606) (lf 16443580645) (lf 16443580645)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 954868679756595264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1130517868967493702) (lf 5436416069) (lf 5436416069)) (lf 16577896691)) (node (node (lf 10537246859) (lf 864776895597117468) (lf 10537246859) (lf 10537246859)) (node (lf 3154485265) (lf 1130504670667014152) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269653364884) (lf 8560036922513145774088) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 864786790262095912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 1071941932995690510) (lf 101717107859607) (lf 101717107859607)) (node (lf 2072797) (lf 8707908119275567382548) (lf 2072797) (lf 2072797)) (lf 3178821)) (node (node (lf 828746454143238280) (lf 117659287601196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 747687708499165220) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 17181884534) (lf 7986798663) (lf 7986798663)) (lf 95665028186147))) (node (node (node (lf 2617368583) (lf 1134990677302902808) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 117653516173384) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906463941) (lf 1130534362313244752) (lf 15906463941) (lf 15906463941)) (lf 139104664461493)) (node (node (lf 43433863667727) (lf 1008892085954936860) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583637521) (lf 140747891343368) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553951382) (lf 9003056017858387312648) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 100063074762792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558569) (lf 1130512368053829652) (lf 35737953558569) (lf 35737953558569)) (node (lf 140752589668572) (lf 1153052356557783062) (lf 140752589668572) (lf 140752589668572)) (lf 3375457)) (node (node (lf 103914386137229) (lf 105564793733166) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 882796796832153638) (lf 12819292335) (lf 12819292335)) (node (lf 7584161833) (lf 8560226090190170095654) (lf 7584161833) (lf 7584161833)) (lf 7822104113566684741648))) (node (node (node (lf 1122313) (lf 83570400493592) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 14227767374) (lf 3020201997) (lf 3020201997)) (node (lf 61028197523471) (lf 1130537662861443182) (lf 61028197523471) (lf 61028197523471)) (lf 7986913385)) (node (node (lf 1187857) (lf 6715398556030482104350) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1130512367516958732) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510157849) (lf 90169483231246) (lf 6510157849) (lf 6510157849)) (lf 3440927)) (node (node (lf 118207768879251) (lf 1135023662652096552) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 936833944711200790) (lf 516147) (lf 516147)) (node (lf 1892515) (lf 17181229094) (lf 1892515) (lf 1892515)) (lf 3285391)) (node (node (lf 303139) (lf 105565196386356) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 140748629696550) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 9003056044246666379320) (lf 68727060930605) (lf 68727060930605)) (lf 79172353720336)))) (node (node (node (node (lf 1089541) (lf 864770300809052176) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1044942876092203076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946281) (lf 9003074071839315427408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 85769423487004) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1130480481410842632) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 107761266884616) (lf 1744981) (lf 1744981)) (lf 141304224719037)) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 747682759824424974) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 9003083042754686468110) (lf 8389402717) (lf 8389402717)) (lf 3424565)) (node (node (lf 1677910037) (lf 100067101294636) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 16846225512) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 130855843250256) (lf 15906676933) (lf 15906676933)) (lf 10603749406))) (node (node (node (lf 11074117765) (lf 702645107438092312) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 12885540928) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 1130533262130511942) (lf 4899512329) (lf 4899512329)) (lf 16309182643)) (node (node (lf 9731940485) (lf 9298023790048298139676) (lf 9731940485) (lf 9731940485)) (node (lf 7583686697) (lf 1130512367248523272) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 99516339626131) (lf 1008901980485435432) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 1130538755930636302) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338127) (lf 108861718052886) (lf 6510338127) (lf 6510338127)) (lf 3293509)) (node (node (lf 101165338640520) (lf 1135001672419770412) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980091053) (lf 891802896575283236) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 8781397866791225835556) (lf 16577798375) (lf 16577798375)) (lf 10939662408))) (node (node (node (lf 4765048839) (lf 94568200896536) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 116555749425224) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906513037) (lf 1130538760359821392) (lf 15906513037) (lf 15906513037)) (lf 1135041812513980596)) (node (node (lf 96216999387275) (lf 138548935098396) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124835161132302352) (lf 698140415009931276) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 712789) (lf 1153051256106614792) (lf 712789) (lf 712789)) (lf 3211535)) (node (node (lf 7822230220957885309060) (lf 105560632983592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 1071941933398343700) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 114360215797796) (lf 843877) (lf 843877)) (lf 3539297)) (node (node (lf 990895282651873420) (lf 954858784151945262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 936839992360697894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638249700) (lf 9076870032243798425638) (lf 15638249700) (lf 15638249700)) (lf 85771570872336))) (node (node (node (lf 40134926082057) (lf 10201186328) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 8265105231896812109908) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 1130538762775740532) (lf 62127843434569) (lf 62127843434569)) (lf 974905)) (node (node (lf 5435957263) (lf 819741998432305182) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1062934733606715404) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 114358739402766) (lf 1827037) (lf 1827037)) (lf 3195173)) (node (node (lf 100615582834823) (lf 123152819290152) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 1071941933532561430) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 134152767569976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 1351843) (lf 8265096207105371308084) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1130512370469748792) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 9076897063737167347768) (lf 15906726061) (lf 15906726061)) (lf 7084324422609508073488))))))
set_option maxRecDepth 524288 in
private def p23720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc624984d69edf18dc2d1857e9edb128c201461b87ee186a7b4c3291ed13dae2db84c708291b463aa86d0869b018c04a434b86960e141a64eef83ee3bba7b4c1f91ec53d9e38586e18efe1b827b2c00d0012063a7b1c5b100b6089220cc3f908311dde38686e78eee1b9a18ec06d08390c6618e837d06313d862948f5f8a8e1552758c0731d613d760be854b09ad3d6e0a38535096d065e2cc85de8327065c00a81929eb307fc01f82128ccb047c0aa46618cca15ac3304a458c92192c5224f578d56156a7aac5a704353d4e255851a9ea317b430a4f4f813e03327a6c6370cbd3d2e31b85a30cbd1dae1eb834484fb1cac3b5420b83ee00ac13e820a9e93027c07546758d1a1ab2339c6730ae619d27a3c6070d513c0e1bc8f030f1108de10085cd046d15761e98ec68ab7157427f855a8e4b1e0c3924f458cd221aa7a1c5670c293d06338866f0686135279fc33b09a9077e0e381de9e7b15242aa4f3b892a190279cc09f01d93cde101826700393c5e0298f169e6b0c8c1124f3387a60f92798c5bb08270fcc2094dff8d021a1c6ff4f2f8b8e184a796c3f300be1052795c2e307313ca61c08393050d3c9e10085c90afd3c961128f238c321b2a782c42f1e093c8608a80969e3f17240328232906717243094815852203ca409c833102a191c40948338c92192c4194f1d81061bfe37f8f1b8f0e1b3238bc77f0e2d3c662ee82231e2b18643b147138f0a1c4a782cf051e2a020a78bc3f308261d0e04187431e2b1e143654f13802a006c0764f118cee317a787c447085a2afa786c265054d1fce241848b0fe53c2e1fb8f098076102a783c57f0d1e18ec28d4f0587e607e43838743044a19a420a4f038f2e1c9a3c0c3a107bd1b0e361878088030fc42004f018f0a1d0a77fceff1ade08e46b04eff84a209146ac4efd8a0e14642334efb83ee082a778c2a70c2d1a5634586949c8f16f42ef4301840217242bf801904690a062ce869d0c121aac35483b10a563bc42aa82810a1a143c0798e851c8e39c432f830107313be65d6867b17393bde1f885870872100277ac6db0e013bce6d0867b1b393bc635583b101e63a147238e7104ca197c18582869ddf0bcc2c4802f04193bb6776810501f633fa776cce501fe33a2350c6590d41055e08f81568ec30f643b046bb838a0f3c06b81e88d471d6c3ae873083e307240f843ef8a6e1a8a0afc68d0d421a8c31b859d0afd05660ac800d02bd0fb60ff80390b4a0c2c10c409987de0dec1f640978132002404b46b9800e1aec35c442180e20fe426885cb08413bae2cd85e29dd3080419b82349dcf162410544ad895212b428d4e1b81420a7407542eb85d60e6220fc3f90b82107a6f9ce1b1bde19ec6f94e1b8d0e19fc70d4ee587ee07fc023801c9dc7124c28d47738f0a1dca770cb39166e146a39fc7550e7d3b7e3c386fe86e30bc41b84ead8b823b72382c12107311b063608704814f073405346f39d5a1bca20dc3f908353b761fc841c9daf171c3afc5cf05511bee1fc8ed68d931bec2a786c90ebd3b6e2938521137526b62a0854513593b3676686f28d8b11e436286f89db317b43094ed78b9e107276ac5cd04693b4e10082369da3047c0c74ecf877a0772766c7970ead3b2e09e814b00393b262bc865e9d8f099415641dd8a6a0772762c53109693b0e1fc84209d5f3abc2a74ec187f2173c2104eab838e3aaa75fc2010b9e08da75ec3b307d53aee24984ba9d731cec36dc77f0db53aa60e38ea88dcb1ddc372476f8efe1dba75bc6370cb93ad634686a29d671e1c39c4eb18b9e08d23a7c6eb0eb11b16362874e9d5f1e2c3ac4ead8f2e1e2274fc1c71d3d3aae29c8ea98766077a753c73f0eaa1c0a752c3b11cd51d4e39c87870ea5032e29c80ca8ddb1c7c3c186ec9d3f14ec74f4ea38e721e1c3b24ea1839207340764e9f8782077a74ec649074e1a5a74dc5ed0c113a6638f87830f1d3a5e2e286129d2b09941544e938b7e177a748c5970cbe3a3e2b985de9d1b159c3384e8b8d021a146be4e898cfe36a22f4c67b1b01179e2f385670bd13a1e6bf86871b4d3a162b985790c253a0e2b385690c253a0636387929cff02a473ec5f51cd539ee2e286709cef123c73b8a709cf3175c4b74e7790520b5c4b74e7582a6102425e477b8d8a1dea72cc3a91cb139ce3c58e629ce30ec41f24e63874a398a737c36d0ddd39b61018205073139ae132828c9cd3113c28d4e678d1a0efc30386a49c971a2c7254e6580c2024c00580ec9cc71a2c29386490d2d398672883de8f1b1cbc375c78d0dd51c763c6871c87f70fec1fe851a9cbf102400e4e5d85fa395272dc12b0c8612da72cc5270bee1a6272bc2e31cab09941db83989ca7070c29381d09ca31e2c3974e4f8772051471b47e19046035c3f04e4d85c20cb2725c5270d2d39260a681c08ec307240bd81f08e67165c2ef461b8b46102a30cc7850e0d03ce30c85710c3503c6078801301e51ade36487328acb1adc3b085649c8f0f4c3554e45823e00720f9c1c903e5390e24984b68f171e343c54e418e5a38fe3cb86f29c7b0df41a346ef875e0f92065c1c701960ef40ef46c78d8e1bba71dc4830a7e153a71cc5790ad20f0429d8e3703ba1a940a2866283bb071c0a381dc9c6f071c0ee4e35838614841d081d09c6707142a083c903cd38c62f983930a35) (q (ReplayFast.packedGroup 6 0x23fa7fac1670829239e427896702ca239a6e1c295044534ee1d98e3699ef0f540f6441f99ee3f446e1841f1a76357a7f9c9e102de2722745c06501253a1e17481289b873f447434db99d16370c1228db89eff3dfc20a4ff18a22119a7f7c50b0aa934ee69d8d5d1fdb11cc2618a569fd715240f74fe98962186a7e8c06708353d9e2de81969d0f3d9c6af4dc7889e029a4b1cbbf1782146a35fc6bf0e1d107e4b180351e423a1c0318dc7083e258c7e88d5e9d0f018c6e3841f12c600ec7438d5e9b8f371c0318963001a06540c883d9007600d40f984ff1edb142c2334dc79eda357c4b1803b1b8e3f460468fd1104633dc2398d5c9fa303fc67b4dc780c6371a7b6c06308353a8e7518f869e2b3c547c34dc788363db46e584391b8d258e03189631fa202527f0cf870b0e00c43b28eb308053f7e20987470daa12327e8c1b31ab521d627084f910e93f062d784129f53015c14a85b104453e1e2c385dc9edf171c7614dcf8c6218a46e749639abe018c20d8cf71ece35742398a57098235944b18ed5048235627b6c42d08463722388c7111dd53dae318862f1b993d9e2158d5c9e8302c400e4f199f7216ec14a87109e0b3a147ef4ee78a9207ca74ec5bd1db11d2e06d8f6704451c463a5871104453a2e12d82411b753a1e21b842b1b8d001e37280068b7316e47824e758b9a3d020d0c247034139662d88f189c73160c7f042818bda0a02718c6911c611e5e3488e388f0f3a2c7434785809a3f423c1c6231f811dfe0288f868efb0fdc7b7475d80be3ea23adc3f31ed51d560fb8ee68d431a3435047518a6239d20e8c1c303a107a60e281e88d371a2c34d420d83ee08320e9c1c303a507560e181d4880b0fc420241eb838a07aa0f3c1c503cd07960e281e4844f07e4113422183f2088220ac3f30829088e0fc82228e931a2c72c47358d163a7234bc68b0d2d10461f984108d331a2c34c472b887a3db2378c7350de11ca63ae875a8da71cac36946bf8eaa1afa391c7550e9102763be809c8dc71df4371471f8f061c7a36cc7970e451b563bf87508d7b1e1c36c46b58f0a1ad21bcc72906f1027636a809c800f1af400346b58d6a001a35fc6bf000d3dce34e859d1ee53f9e2bc86089f7316ec02f847308253ece0e38fb29f4b171c20c4f8b80b23ee27aac05f1f153cee2198fa4863b0fe418e4f3183fe3d52777c68f1e75082e2c6820a9dd7017c79843ef8d1a0fba35dc5450d75095612a8eee9ce30f4c7384e1b8b863baa320c06b1c3504a60e581288be71a3c320426f840609ba119c201046508c6100823083b3071c0ec41db838e076a0f0c1c703c1086e0ff821a843307fc10c421583fe085210bc1ff042d08be100822e893b1a442f942ef840a0bba1fec3fd0939084e0ff821283df07240f741f5839207d20f6c1c903d91a9634686a49c970eb47254ed580de3b527c4c06f1f113afe0398ebe9ccf14dc7334f63871a0e1c1a347778926134a147c17300390a2e145837f051d05c602d81f902e21ddc7b14f6d80623db278cc2451e313c7e0338e578b8e3b72151c3d71cad08d603282011e3e172414f82a304693f96178815a9fc701947ce47118e561c427f0c25b1f7d0cbe227846a846b08d419783989fbf17143374f1983f20a5c3138f189fbb3c542ee4fdb801603ba76ac20106863b527bbcf770bb93f6610083390b9a08c27cec2011f393db61f885871ed93f561f98fd49d8301cc7604f538246146a257c4af1ea5100e1f88402844b07e411240f981f2020a7c9c59d1f253f4e1008fd29faf008c0d480849fab130c20a4f7583f23dd2758c20106723ac27e9c3371d613f462d88f869f9f01b47614fcd8b0e16ac31385dc9e6b18dc2d18f349f3b17347ce427d8da609f42ee4fcb84fa1b4a7dfc62d0bb905c608e819f02e1133e0da8fbe8993133c2644fc98a6212da7e3c5c1083b0fe4033841c9f8b17047e1c3f900e610723b6c7870ed91b763c286dc8eeb1dfc3ba4fc184f6162c2fc47078e0e0b727dfc03701291c9e3cb872706f117962df85e50ad619c27dec11d033e128c01881369f0f07e41218f869f770ce43394fb98b6611dc2094fb78c6e19c27dac2011d6112f60d78094897312e428084bc8113017c044440b87ee102a370c0db0dc21d1a7d9c53503b51c4e288850b09a51c1e38987069efb0dfc15345b787a20d141be83e4860f170c0cb42ff860e0bfc1cc40898b6e3df40fc80888bf317ac2fc4fb1861a05627d7c11d02e13eb62ba857700393eae14880ee9f530fcc1948f6b1f163df67be87488993132428d4fa7830606fa7d2c0530b6d3e8e2e085de867b0cf41a083989f43080411a4f9f8b82065a3bcc7490c221d543bc4f3589620c3433140898b723cd2043c087000202227cec33904693e6e2de86169f3316542ef4f978b2a3e562e185de9f2718dc34e865c9e3709b41cc47399e361ce20ebc1d702b93e460138f089f1f07e42dc832904493e3631b866e9f1707e42dd82249f13170c7744f2587ee166420541a183f206841908f25010d3e1e14a82229f0b0a4407a4f83807a055a2dbc3f30b6e130420a4f81897e19ca7bfceb30e893df63aa870e9ef7142c2324f798b8a39ec2bc861c9eef3c043b14f75852e088a7b9c6090af21972784c3f10b1e128420144db87f23c2226cc4d90a12136a37dc0730df5) (ReplayFast.packedGroup 6 0x3c8c04145e38a32141c2f1846c9f0b085c0ff856d003931861e483de987b30f411c824f156130f65db82431559308e6118251048a2eda611cbc304722f8a2f1c38107260a340e681cb07ee007487e8c3d184615dc2b782510472178c5f14c3d839a072c7728b88984707340e583f70f4200725f3c10f1d412cce87e81cb039a2bfc5f38c23003a07fc2b78577178e08e476e8c3d16661c2476f90550bbe3182599c1cd039216ec02f8b3298470e041c9828d21fa2f9c57f81cd03920fdc1fc8c23187a00b42dd805f22022f1c13b859304723bec7c286fca20315b410b4f858c322cce6e182231f0a2cca87fc73f080143f628c81cb0a0e0734100801d07ee11b287dc25120521d5287cc27915c943de07b8ea08d4314cc1dd86a0a0b3173c0399058a1eb0c2c10a50f38406080415346579d3e00f4658418b830a062c00e421b8622086a328c6510cae15fa0c6c3d90a9606340f850f18ae6159c33150ef87b205ec0f650ed8a9605f40f750e38a9605f40f8418987b206240f64dcd890a14fc29080ab0e9e153a6dec0c703c102ae1d480ab03a532c629d90e2855f32c46e6824b1b79086e2d2821a85570abc1c382aaa1d7051c7d941d987720762874c0cf03d5439e2978e4ea1cb030c74f50e3878238da870c3c11d3e117c1f750df8186076a530c6490c96298238dc6d90e35433629690cc8463173411850dd8a3e1cd286dc49b025143662418822a1af0ed435386e2a1ab01ac11750d38d520262461c483118507660a281d8a1a3168410b50cf87a639ba866c6a71d6918ee186865e87fb048c31d83fc9da30cdc0378ed0a0e718f483950cb80de08ba74cc5a104290be674c82f8a19314a484350c785c20d5417c46158b8a1852862c2150b4a168435250c381863aaa860c3c103b942fe1bb82f88ab3151c2ac476b84521daa85ec08d0231401e1e89006a1770ef406081d90272050c0458f37215142e6247852b0aa902f605e80b3003942de24780c50c0e3fba85ac4672167167c20550a785c20e9c8534725879a150c0b7866903d60cb437bc7250ded42c603582aca0f30ef483c50af892e04a2856c22901c60a9a83cc52f20f142a606081d9051a0a1c0a190a8a1570a1c854c5a10431429e17d871f0f1e1a5a852c3b12119428e24984d4a143030474f47218a4e1c827f7cfef08d5427e0a68316865701ac00e429385260caa84ec06101e9426e062828ca133148c39a50978a921d8284ac3b5211942161ed9084a127172c20c472185c20e9c326813505f61c8438f86c70f1e075434d80a90bea0a32848c12f03a1423e29186470d2d05460a88e36a11b0f4c1f5508b87a60ab2844c52f1a75421e2a38556a10b0394773508381ca0ab2840c1bf20ff172c20e507d8b4a085283dc3a70e6a04bc3c986c703a141e606081de8ddf0f441b386eea06f010c10947d18b3608523e7c52f1d511bfe29781de8df301c420d46e387a20dac1f4444b8dc61be21bcc593206d0c9e3ea87d101ae1f3a192c59b04eb00e410b4273809a03f4040416d834e0bcc37f8086813b07dc1f986cd0d963b7c30c8f011df63d54209841504ea09cc193832502da0de435c844b013939160348e44a0ef16ec1115075a06e040478e507382420bba838c06b1fa941be01281011e3a4152836cfd5054a063407a506b8202021a834c5b10b12419e31885dca0cb01b472b48ff894e23fa831ceb3004e41220ebc03d03ae05747368f40a0c30ecc1f2504f8b4e413a82fc6ff0419411e02190469faf164c7eb505d8a9607ca82dc63905dd075e01e81d6a0b3169c023901e9dd301bc7745057808616941888218a0ab162481b4fc38b923f0a829c3d11cdd17c62d78435004a1624826426f8be209ba2bcc5790ad2198a828c5890b56189c814903681f3008402680f8a09f011c205504d84fa020a825c4510a3541262c384009eef16ac31284711eed3fa60228fe89eeb16d47ba50478b3641161848218a087164c20041038b66008408184711e2d41062e0831ca07f020c7918222a07b173c1194283860a0a0a81dc06501293f6e0878fdb012140e6318842d0bb9108e2118f189eef3ddc2094fab80c2042c04f8faaa06f00ac13b8efa85e700c4179820ca06b169410c503389fe135a818c3b71cd540be0a68e42a05b05dc094502b80c606cc04a50299dbe1d942ee50278a121552812c0330b26408c17987410d820832811c4a308054086128843d20410a0e1418212a043164c77d8ea70805407e7d0823304320a8c10b501d8b4e086280dc3b107ca40661c3828ca02f169c10b501580c606cc04750138072084a808c0670125403e01d809292a70d441a5832112a540360a283b90a7238da805c0330b1240262ee8fe58eca3acc2004fd78066100c106849f1fc93c562d88f148a0716c4125822288df01441258fd688d311a4281846e8e2316ec02f829708e21c427d5c5bb00be18647d582229fbf16bc2168fde9fab0a942e48ed29d473a8c50a405d80ba3f52803c36b07c90f9e1e883e68dc301647c582990dc140161718312a0071734119500184da15fa7ffc12900393ae62c5809b005a09ec0578eb908013ff636e80d89ff70dfc0ef4331866206527fcc52909693c6602b8f189e2b3ea43188f149fef05040944a15805a3bda47fc58f0805059e0b3890b02c628520b3c16702ca))) (q (ReplayFast.packedGroup 6 0x41542168701157a1b6c83285e3154130562248158959705640e581cd182a2b2c7728c33986611042238c1a98672b0421c8ab8959730540ac81cd0392112454e8acb155a2b04313827704a2415408287010e2e43e416e8aa1052204640754c1582b2004460a8c33088210d45e98c4517461d7c12e845b0c4e2ef4591827720aa446487c4c4588b6305a619cc1502b2004454e8acb155a189c13b825120aa1c0438b90f915421d7c55e842708b62ae260ac1590726072c1c481cd1dca30545658ab90c4e109c55e875f15420ab414c8941048a40f45584c15839a072c772825d088210d46138c170c4e30543afc393071207340e480f50ebe0c7260acc2707260e241568b2305322502607cfcd1f162c8a5fbce57182d2f4e22d8af097a33acc8244bcf982e17c45de4b838a32072c28381cd1dca119a587d10f1f0d17c602985f095af020c0298b9695a703f40808ad8959f017c72c4ab5813603ec370c4770dc118ee2e28ed88677094482a415980220e4c0e58381039a056419d8a9d1572167c7728287155a09448288acb0bda1a045678ad70d3a182219dc25d00220e4c0e58381039a1a1c340867b0c763b941438ab506762c1c6078bcf20de4144028804d18ea2fbc59d83391fa92ad612e8b0b17a241bc8288051009a31e45f9871916790cee0e681cb1dca0fdc12e833b1f262c3c5e9906f20a201445fb433b839a072c772825d09622ad460a8b0f17a60cec8819054956b1a7455a433b839607240cd81a303522d0419d818e956b167c1fb81cb039a18242be8e5e8c77141c28a8bf9185630cc31d8c2e82b300441ff86870d0219ec55a825d02b12ad62838515156a2b3c56b8ad30c7716747c986370d3a18ec25a4159802219ec3408687004e3b440ac87371d66186478087651f9a31347c38fb1170631140298c7d09d20212622cfad18893f4e7e985c90b8a2fca7e9cc790b9a2faa5c1cb830b8e172c63c4fb180a2088c1628082989b00443438ed102b23acc3b28fcd0cf61a041ff85070a2a16a42d785b1189a12cc5c18fad8a1e14546248bdb0c6e39d2626c01117063132768d0630d9931f602984149707143c28a81cd1d862e0c5f984d718f22c2c83680f916792e0e2108ed916063eb45bf415984ba009c2c3872b08063c2424f8b9102b20404835808303362e0c02881c717de3ec45a44b83970605660e38adb160e0c340ac819b036202140278ade9707071c0e4810120d6020c0cd81a300a631f47688159061a2e0a63ecb551fa62d025fbc59d0c6e3e4c63e8bf7209b17b47934c4d989231347c98c449f5b068c8354ed3867219c25e3c05304a62f1a75cc247178f06b40424715839607347d6401180222e82040c04f033a02022f1c09b01f602ba008c5e3002243dc554412d972e109c5ce401195c200442f1801f02022f1c38a8053025a09f4597910505220a945f182430b76088c880870908523b7c60f820b008e2f0a13ec0530c5a160c12e84350b5e4132096c05307e6040413d801f013609f475c8c1f008e01145e18b5903ee093c10586fd0e021c0c35a86db0da202b409680809d7304042148eb884fb18b42c1825d086a16bc13e80f88e2b007c72b810104f630e4316825d22261b34384871505ba0a44885804516aa44145938fa904e62f6c0ce81a70b923b4c5b9833717f9444e2c185190396143c2838515039a3acc76f820b12c63b9460b84410801443622390651871440e38186d120d543fe219844518692f1e00885bd0a32141c0cb846c977710043b8c73901051c660e681c9054a03d2008c5070a32178c28785151c620e4c1c48bc705521c64881824f04ba0964008846c8e6743fc3b84011801e00441c78515008e2f0c3998bbaa2071c641c98389178e0aa4283850f0a32145471885e3001e00441c7910d22160ffc8818251049a2b1455a87338b8616647ce857f0e6617ca885c5190a0e11b287bc5190a0e442a38cc39307122f1c15682910bc607340e487192226007c87b8623222e2a7401d803915e22bfc572858b05ba3bec88ccedf0e29445e311827b05ba1c543b68edf0f06082c881d103008e00ec5565103957200e45de50f78a32141c8858aca8e330e4c1c48bc705520ab414885e3003e440c57f87190b1a3bec380871721ee0b74316862318ca2c0c2e190411882014c83a8429032e309a87bc393071243dc156511381ee03b2888c3371ec92d162e7831c8e33007c28c850f0a0e145457f8ae517960404311911105ba1c5438c876d0da21e0c5de8045168a44540408053222544560e581c90336069c0ce8bbb16d20cdc0c74bc7a2062f1c5c45113863a258a888c5a90b9e170c5df8bc300a6160c21a904ca21f3f2c0414bc7a21a440c5e38c3d049e094411985c315892f1e5e3910317462bfc311820b0e021c5c87c81cd039203d458b4bc7a21a440c5d18aff15ca2a741278bc69f5f013c0ce8fae978f0e041c9828d039a07245e38920a21b141c28c85e3221700ec23650f9853203ec16e4bc7853203d456c4aff978e43e457f4bc784ee09ec5e35109a2120a6414a8beaa213146428785070a2a2c7c883c2971dc144160e681c901e9440e28c81cb0a0e07348814f8597ae0a545914b33839607347c245e3966614640e58507039a178c13c827b15ca440e772846ca20307340e480f51d420a4407b903ea1fb) (q (ReplayFast.packedGroup 6 0x1dfe10e8fd31742116c76c8c268d7316bc21a857d17422b6477c86cd0d963acc780841308e62be422d8c1520922bc235ac4350afa2e8435a8c1500422b645748f1908b62be235ac38907260a9c0088435009604b42be8ba10a32143c283851501061b2c30c86b5163e3dd47708743167a17147a846b5886a0044025812d0afa020c365861907120e4c153857d086a3ea40798c7480eb0044025812d0afa2e8457d8b2f0042307c04186cb0c3201d45bd806f17c607de2dd877e80eb2cbc57d8011180a01dc0b081f700e9157e1488f5083ef2e8460f8ab518ca17240b5ced9174103666028011009604b42be8ba107260e240e48f29153a443c04186cd0d963b7c780896307e63b2414882a7045201bc06c8bc315f62cbc5bd81f720ea09dc04d86b90abe23840b5841481b30fcc0968011009615f454e80830d961b7478085af082a2efc58d8ae516d2026c06c816b02de1e9435a4bbf825a004402585890afa17c45d0906f0c6244145e98af892c730e44b18755177d443e8878435183f307c2178c4ea21f30e4885c4470882311461a4c1f886a10a422d8c1ea1632c6c7c58bca9fb311dc78b4ec980ee04b42be8ec91e5204b403b81130fd20ae43fb4f9d97c62fac7e68bd682d32cac5bb8af917be3be4010809b052a05a259dc5850c6e2cea77cc0f915c13016008838900da0e4c03982a7025a01dc2be8c0522123b22757ceaf0d3130161c4801100da0e4c03982a717422e462f68b338b8e185a2f9cbdf052a2caa2becba10bce15f43d485f30e7e0044039838f8bce15f42f9873f00222e443d4806b00de0e4c28783890a2a097461c8b7b165e30141c78b33055a319426e8c6d0532442a602cc3908ee319436fc5c91db117ce12e824f178515f62be8aa8871f17b42f3838f0a2a1ea45c8825d049e30e45978bc300a603f42d0873f00222bec00c80090042026c7938219042e0c2c13885f31fb20a4406d86df0d7a178a5c8c25d18091cfe01f873e96670e4c1c48fd921623e7252bc47314ad2ab65998aad15892cce5998be3047a2f0a599c24b04ae2eda556cab1047e2ab23d8c18303751cfe2d08285042d15f639f8b8d00ca15f40088b330f611cfe2be8241172115f639f857d1f3a3e5c77c4c23821600422bec73f184628542be808d0e2a3e622bec57d01251cfe61181b300c201940338a150a1e145426a839307120e3c2ca8e9d1d260ac41a7873f171a443c5938c4918820a6c19484c51395443e5d181c9221a2cf42618329143d443614d84771fe73fcc47d473f8a1e0e4c1c482b10a2a13545898b6d16e62dfc5c384c105361cfa599c2851665308e6118f21801215f601a80108af7072c0e6857b0afa0072611cf21012a01942f38c22a217131c4f04f21a216168410b828500220184790510b812e044400880650bce2852881c2912205441602980271775440e30c822282d305a436550f7822200d4049506d83960734100807300393c7678e8efa8e9708f40414563861212da110c29b0b6a11d43a5416983f21b7430c8223044203642b181690d6940f62398b96a05310bc8864c33801203d2587cc33161e306a7eacc551eea2f7a7d8c527075a1a627d6ce4107bd3cee5c48e5f88ea11cc6204be780e640f25c4c5190a1e141c28a8b2b1dc211c45934a15973a09145c647a9848609745f147a38676446416e4707885e040a09bc2970e0e3dd2003c007026d1e865508ac48e7f11dc4f0412d80222b8407d8101162e0184554401180221cfc22d812c82b300cc2c98f3b06f104b672f85e70e7e05641c98381025a07fc100828718461e8450a87a904ee2f9c1008ae9071243cc56c82950f451ea62bb81ff1dba3ec43d3412d9f5a0e041c981590f5200e41438e5f0bce2e245708b9304ee0cec3808717124e04b472b875f17462c5c31390f8971300e45c44fad82b21ea401c8e5f04a22e223d4ce5f039a072c00e87a90ada0564122825104b63eb404a4fb1884e2efa7d6c71517122e345c8821906d23e823d4c3f90bce1ea47c2c12d17253cee75384009deb0cec2c490288e7f056439f82011f612e0e60b8471184d2cce01c8b32942b3bd457847b1971209345c8473f8e7e313439f87b120ca2e5a4b1c5190a1e141c28a8af504ee258a3d7cb8d052e2e8a39fc7b107262e0c5cd815900220e241538f3b0f5e44247cd8fd5005609dc82a833b0e021c0c36d873f1f5a28547c24fad8bc62c9c01d8faca0ab2cbc14a8be29fab2edc14a8b1a9f3717b47cd47af9e760e241c982a70f620e045c182871faa15dc3d782771dba2efa7eac1591f633bf40e581cd07ee00ec00e4f3b8f62056457a8f3b1f5b1c5476e4f3b8a32141c01d84668f633cec1c0839317060a1c5cd81590a32141c57084670396073401d801d08561ec413b8b88989b0e4c1c48c4c9e77146428383f708cd3bd613b8bbc969b18a4238848c835b06b45a64ed181063c8c7ba4ec982261faa0acc1591cbf179c5ce4c0584b2301263acae917d62f6c55a8b1e989b0aa48824c158042009c5784bf787020e241f24803856a0b0c4014acb9d921822560c5b31e2d2af677a80ae957310cc21f8c16953b00940108ae48e87014c3a18f3a82b300440ac8acb153a116c72b8aa1088210d45fb4aa1957a109c55c4a9d959605640e581cd18663b9460a8a9d155a2b0413b802b04a2) (ReplayFast.packedGroup 6 0x33c750807501ee04342d5862717be014458740f9801e000c1fc801700e641b401e80f901ee03f40ce8ea1162106767e180730afa03f403a85ab0c4e128c7f0416d81fa2caa07cc57d00060fe48368017007a00fc2c381a100e6003c72b807307260e2407c82ad17cd03e60678fcd00eb146428785070a2a3b8406d8c54801f000c00b857d00ea03e40048041007a00fc00781070c62067438c81a70b0e06847e68f8717962d7c2d6816d18f2302c19c823705221cac39d87410e2e1b4c36082df010e08341ee819b06e1068600481c90eca1da47598edf0da2100c0418087009e066c0d08b41222206b20d0c1a12229069e0e48bbd16a2162461385ab0bba1d943b48edf0da20954043808117f2066c8888b70833b18c40208107007e00f41fc857d1742069c5de8b511646162402680830d9a1b4476f8769041a177417b85ad0b5630ac617819d184d069e31881070afa3bdc0e487411d661b4c3b28083010e3e1c026804f033616b45898b3d06863d920d0c133041906762f686370b3a3c9a007c107002e03e401e80750afa003c041808700a206a45a4400f802e03e401f803d0082003c03a80030afa1b443b4819d03421b443b486cd1d660fe42be8ba117ae3e745a486310bda171c47f8f8717de16b42ce8bf30c6e15fa0d0c57d0da21da4834419d977a2edc2c386310b62177207cc07500060fe400b857d1742072c0e6906d08c6041c0ce81a101061b343658eb30c323bdc5de8bd703fe1e1400e806d01f106860e581cd0096014400e81ff176d067600b8075020e000c1fc906d0afa06745d084630afa1b343688eb30ed23bdc8348bd6833b020c0c8c051171901d600b81031741000e00b8ba1000601d4081c02708c62e4a03ac57d1742071c0e68191033a01d407b845f019a068413882850e82040c6af4075833a15f45d0807500a6020c3668eb30343412410d419d8afa041c0ce86cd15ad0676759819d1dee2e4a0cec463174106465d0857d0012010401e803f017e06447599049182e086c5de81070c6217c20c8c1a10396072436687450106021407e819b172e16bc20a84bf1d420644588819d162506860e681c900a601440268bdb164e0a9407541038d821d52001c01700062e84083810308be3152081cba1043615f40138fcd0b0e3f9203acba108be30d2001c0170afa072c0e381c900ea000c0818c4103423f342c387650ed23acc36884030106021c24f804b009e066c5b9818f066e2ff40d38f8316a906860d08ba0820715f45d080530b5e3c5c04186cd0da23acc3b485612092040a2b0c57d174211c47e6821b88be118c60d4003840215f45d081cb039a000400f8003004e008c081862703421b8407c806b003a0fdc5e78b51050a086c615845f0b0a3ddc60d41a188c6305a081c463184d03e62318b2281b70434750407580ea005c5d185b100a215f45d082970c4e3dd472c870b0ac2161c3ba861108be118c5c18c1a80eb005c2be8ba117b62fac31385f10e7e2eda00bc57d17420044096804b180a005c03580db221e01d45748bdb17d60084081808317be1b443b4845b1f3901d62be8011002e01ac06d8ba1180a443c07c8069009604b42d88615182a00840118af515be01d45818adb159e06842c28aed1e6a2c1a30ac011009604b42be80830d96186428182970022012c2be812d01061b341c9838900d60aa403b8ba1039203c408c845b20c6309a07cc011009604b457d8be318ca008476840db980a2e848878017174217b4008806900d63014025812d0afa03e406d8af517b62dcc01080830d9618642818f690522185462440db8afa04b4008804b180a005c0358069174217b406d80f90d6a18ec03a46b58afa008404186cd0d96186478086b516da205428146b5974217b43ad86b50a060a4430a906308b630ba35ac60b17423f4c76c40f998722bec5f18b7b004216ec3ae808318da1b2c881861481b72e842f68011002e01a40358c050afa03e435a80db18722f8c5bd875d0c2a31b206dcc05002e03e40088069009604b42be80db0e1e1b44391808300422bd456f85af00b9036e2be8c05002e03e435a8ba10bda0044034806b1ea2185406d8bdb16e63da462440db8022005c034806b009604b406d46b5802201ac025829101c61ad461c8bdb0d72140a35ac011009604b435a8afb17c600842dd903e8d6b0044025812d0d6a18c441346b98022012c096870f0da2020c0108ae08d6b2be45ef802121fa140a07cd029189e10d461a40db8afa2e8403a802101b6307c5f18b7b0eba31b206dc43501061b2c78080db16da2ddc2dc8b8681b716a402e407595f62b7c5748b0b086a1d7200bcc050022012c096857d1742005c61c8b2715ea026c88580f90d96186436e8fa917b601d406d82910532310406cc5c91ea101d6593857d15ea2e8488580f90d9618647d48bdb0dbe2bd45938ba11882397c61a80750882311203acba10afa03e436887691f9a311200bcba101b23014008804b025a15f403a84350b5e1ad435c802101063c5c36686cb0da23acc78087690efe005c5c48b3708b6303a00bc04b00de2c4c3ad8b3d0b5e2e842d080190afa182c2f680171e4e2cec81c477f802201bc5d0847308ee005c36f8b7e802f16bc0258415097e005c3ad90490efe08747e98ba11836315462e85ed0efa31643418fbb1801)))) (q (q (ReplayFast.packedGroup 6 0xcc236ec4f510e91b4e02b8dc285ef0eb417b46cf80ce43da360c03320851ae602f90768d6b169487a463b887e3e4229ac03111fd054629a81508c2f166c10c4283807e0a0a30ac2451f5118461ea8ee68be711dc31185b3053217ac30845ad8cf637fa181c3b303b9048618181208af70fe48364561808e405a281c3b5219912360238f3088c30f5487144238a92155a060c0c103b1105606190ea87df0ee40ee4007813600a400343898a8605940f3437182f60f641a2432b85520ab404f832a86870e8c84742f78a4e074a179c53903bd0b7e30383ee84ab115c230851a846f009c2c385af046e021436686cb1d663c0420184df18f908de2d780270b0e13cc2748f7f08050486090905a84430144281421b9d663b7c7eb41a18066164c201419180c6047c0d7819482db05b412e82431a1505b66458245191905a664582391911003e0e581cd001d040e21a8441182d01d67ee8222809701a407a400380062aa403a804b00c2308a025cba100ea040c0c8806500c6019c07b804b08b605a2025c50f0a2a13541c48393054e15f45d0816d08c6012c61a85f316ee130c49e404b809615f45d0842b08862c9c57a8bdb1872026c74e82211881064679080110e2a117c2318edd02db05b461a8437182d05b6212842b183505a65c98425172d040e03a8f210afa2e840e581cd0206004422f8b17173605a400e83f9207a06820b4cb170712080487987b5052a2e32081c3930a1e0e2428a81c900ce0194031808b054e135449c88e702d901d62be8075002204b41c480650726018415387eb0206019c5d0905502d21fc20b6cb6d052a2c4a0b4cf8508b6110c2f9410380ea15f45d08e9d002201841c4806507260a9c884810280eb3c845d081c70a1e14540e6845f019a0644231827102d21c54025806700ca018403184d5083e05b47c285bd00e905b60e681c7019a09c42be816b02d905a65d08f2108c605a4049416b8b2605aa0b4cf21174207340e380cd0bfe09c422f804b00ce0194030816900e906b60b18b648343072c0e687bb0f7a00720cec7e1101506460e381cd050a03320b6cc1718362f5c78c8b2282d700cc10d4103825a1faa03ac57d02062e840e381cd019a0a1403a41038a32143c283851517d6309c62a8c4108463b8203ad10907260e241548075020605ac00b86fd0c323dd47ea80ff163d05ae60d80ff1645040e6af80ff1635005e01985931df5000e5d0801700062ae422d90fe80eb0724078880d1e762e2423b8c3480072e8403a8002802f2e8400185951f46040c5d08003002e06740d0812d0afa004402580830d9618642ca8e9d18823dd47ca8bda802f040c00b8b9682d30e4c1c48ef0802f05a400b857d17420fe48368463046e05b475080f703222e4c1fc906d039a072c00e81ff035a009c04186cb0c323dd4832816a82db0fe400b906d02da01440268b1e82db0e241fc801720da0e4c15381cd039608dc00e81ff0af605a40018ba108c617042be861702d908de0b480031742118c1fc801720da15f41c98389009601b415382370e7e05b211bc5c11ea105b60b6816b046e306c7ea802721f905ae5e5816b184d08de31481ad1eea1c2c38786d50da212340418475004e2c8a0d6cbb717ae05ae0128771208505a608180170afa0044096816b0096006461a906d00e201b40b4416b9dfa000c7cf8011009604b408180030afa2e8457a8e9d0042020c36586cf0c321b540258c410c523dd42468bdb00d63cea081c0170006072c0e3816b0042008c0818a9d15b6411c576823702ba0c440d642378006040c0b5802100462b6c60a8a9d208e2bb425881ad8d0a2c1a081cba1020605aa0d0c45b08be30520b5cba104aa117c0b5825500a6103400b857d174206b439f81a102da020c3658f01216208dc5c48f3b1f16315211bc0530afa020c3668eb317423c5c2d984632086309a0d0cba10e7e08042be81cb039a07240358f39003a03dc1fb81a100a615f404186cd1d66306c8218d5e835b014c1c9838903920aa40d680f101ee020c3658619046d06b616f840d02da3c5c5c48f3b035a2f7a0b6c10702d905ae00185bd02d50b7e2d985bb17d509565d080031d3a014c2be812d01061b2c30c859504aa3e542068c75221241da12ac053025a020c3658619002201ac11bcba31eea2e3210dc4011d4e3bea00bcba100063e5c00b41a1974603e62388ac0802f03e400b8ba1000615f474e8009002201045eb8bdb0852007c5f58c4d0b662c7c07e8fd881f3005c5d080030afa03e40d08e9d043a007c0048c4d035a2c9c5958711166d06b6028821d01fa020c36586191e023dd47ea8fb918810686004845f002103e600480110082117c07c8429087630d207ccc17085e306a06dc59305e501d62e08f98802f002475680039742005c0018b9d088e110410d400f83fe00fc00e4003973a005c5d0800f0006009c10d4003802e003c001821b1741000e0078003002e15f45d080f900ea012c036845f035a2f7a03ac0f9001e000c00b8ba100ea036c5ef80510341036e1c983891722036c15341a18b6206820d6cb2b01fa43f43c241a18afa2e841c9838917224404153407581f2161c1ff800f002e15f403a419d88be2e8203ac19d221201d402681a1034f03f404141a18d961b4430c87690a063e7203acb1f00ea014472c419d80ee) (q (ReplayFast.packedGroup 6 0x13be46884ef10892a0e27084ed1505397e1cf8c60945b13d45164e5d817e0072172c2e51fed395612187109ca7168413a4dff85ca40b26e1c0fd01fe328a329c6531ddd0c462b084b5062212ca56dc03d15b536f601b8adb0129320607e80fb19010e7e1d0839f0746229a440c4f9110135de0da81b31ffd35c60338d698072024a440c4e109da2202470c03915f10c1618288e0909f13e427a884e99d335a46748101194535a6082810719010c6e1c6837f0635342e172813b02513276034806b167531f664c87fe93170a6414a8d708fff262c3ff8c7d1249262e4c589370592202264ccc7910050bce06182f286870d0c1d18e60991b13b44284c8b8a820f24644c54f1d9a07a2437c4f910dd28ae27a84ed145531f615982b70fdd21be276886e9007200c3fe82c70fd531e616682c105a62482412c4ef10491ffe15e82b30ffd31d600a800902b91c6e1e4891a85f71c6c17d4be78ac23a647ac8468950b0dac04c4a058a4e2f9c3a4446f84423c8c23749ff8b4a197a31ec63d150a281231ec64913fd0cfe19f863c96e7002c5b94c6d836607c2632c00b001203b231ec1250c7a0bba196c3cd065922461178a9d00de06da0edc1c3038a22420a1c5390286076a62ec18100c206fa0c5c54b0315316654b89830bae179c6d54c55847e33424dcc97f041226e25d1d07d1d323d642469037174527fe32389fe83b7031c0ed4c4f87461a62626c4931d8931262e58f06988b0f34510469b874e1a6a2f6ce9b0bda3d0a620c3bf0731302e1d28c0a85270a4c3934c398c9236d261ac5a30cc501262048048985f3b147a584b6950b192c54246398c72197a615c63f09360bba613c4911b450bb634782ed0731308e35490a485bf0efc16f4c0f981e27b260fc2e90691306e1ea83b107d5305e293907a8d7f0fcc35f4c158b8215fa607cb23152d1afe02f86bf0d71302e739872f180b0d741ef4495892e125417740a185420282593c03d1e9d2b2e2ce8aca86e343bc0bd8b2706e1300611482a697fb0ba41cc4bf984ca39ac144803f807e185a5f9c3c507bd2fae1d685270dd61e2c5f547f1879a1fc25f7c5670cbd2fae17b8e7f0d311bde023901c865b05bc2a1832d0dee079a376c6ed05f52f9e3c986c70dc12f8e0068015011d2f7e01f903482af010c0ab4bdb807e00f41894bd794422f4e3348a8e979f0ab4154806b1e712f2e1dd86590a661a925e3c40902a63b125d1c53108da144425d4b6996d200e4189407980f22e8a5e1c5971d1e19725dfc9bd059a29425dec3af1e652ede13580b71b8d2e8e4c182c913792e6e2ce86088407080c10082a896d30c4c5b4821697271a4478d45718ae218225c4cb8300de0a9a5c3c3cd12792ae63478ab897070ab41538b7f8b923e825bdc5311dc52dde6528c9b047e32625b9c00901dd09be5108983043e27b2050c0a104dd19163228564829f14e41dc814e8c6f18dc746865c96e3124c23184ba96db126c28d4b698626169418b4ad9862a168456c4b658a6e1a925afc069031d2d46030808e95cb172c33840ab95ca02aa597c3d51cdd2c9e5938348960713fc25a48e78a26141425a4247848e32746b4824b1af91a8635886a08a4b14944734aab8a7632c418686a491cf04c40e8476b80c20194153407980f22c7a180c17f0ed501e64c18aab16a22cbc1e9826505fa17f430185f506ce1a342be8e5504fe0b9c03c8e4706023bfa03ccaab16a22cbc1e9826505fa17d42be868d12c60d9c1b680f705521574581806b165601e217ec68d076e239c144850706161a9213fc3b705fa09fa5a8ce71165d2c0e13285c315820edc7238e9d04220a22555cb0315562cbc1e98a5096830eb47294b3d843e35da555cb03167a294203ccaab00f2222a555caab194a395412882fd19312cf61db86a907d52cee171834495f70eb42938afa84ff09fc1cc46f383e201a40f946958de61a5259bcab704b62b1a597c9ed057a260a595c03501212c9e2e6806b046503ae0308093001603aa123cb270492091c6524b279ade097c64d4b238c1a29ea58fcb0314a12c6e15682a70b922c5e0328fa0962708c475f822f00de1362588c3a30d2d2c3e33a8bb487f70da43d8415f87f6057a585c06100d206e2583c3c912792b5e280851108d908161028ad696070b6454b4afb8d323a0417b42698d2209a41cc428f82f20a3a57cc06101252bd60e081bb15e3018c0494aed879e07a2574c1cb05ca395256fc0e915bd053e0a78dbc95cb3a047254ab583e6027c55a413f827e053c00e43198632158425c418b831607c2570c38d06fe0e4c5674adf81ce007256dc13b00392b6618a83170086085a56bc2e500392b061548ac105592b3e736900107312b060358fa095730b9c1cc48e7876e239a55ac1f103e62a8603480ee953b0194117496384ca0edc0018e5d050d24f6069854503d123fe5d982a291cf0a24470c2fd073121d61e28e6082a30ee40a847f182de150c0f340ab8a4e02aa3f0c7490a4e3a0405547bd828a0ee40f047bb849e41d23dac0c1217508de21382368f4b014475c478588662f1a3a1c4330e851dfe128906e8eeb14b485b4771806640823adc42d1eed1d062d790388e3310e4751471588723c52040c0230101040e0818aa08dc30e94848446f889211ba36fc25120a117c612b85f0806300c48114331824a) (ReplayFast.packedGroup 6 0xa54286851308ee23ec43189e302ca18a44f08c511d261372263c42d165a2f847ec8c568033136c1ca83830ac6025c0888b990032109c5ca8f8b0ac1006626d811b00c201940318019098e179c5be44c7971e2e641c58395054e1a44347850d0722144c0ff86bf1662166c2bf85bf0b7a0d3c26e8b3f098e2ce235fcb9907160e54153838b0a1a07d4348868f0722144c0ff8b9f0b3615fc2df85bd069e13748868ba48ac70e2c08d80610a1a018c0fa80650032136c34883950d1e0e440ff808b0d7e2ca45ee8b75064230ec2cd857f054e16fc14a834f18960ca44e4880701a623da190c11b00c6136c5ba806517ba0184594808b0a1a0e2c1c882498ac607d41a8824906420d143f688e501a6253a35fc4310d7d158e26d85050a263cec7b4904f07da158a35fc11b07160184286806300ca136c1ca83910a260a9c35f8b9f0b7e16f41a784dd071614340fa8b8f16322e948868b668d7f0e2c1ca811b00c20194153808b00321a4434781ff0afe08447378c7c8237136c08d83f70ada15d479d85e118761094610411b8072024c1ca851702361afc81048918a0a119a35fd0f7021e029a08dc039012a066c04984db072a0e0c1c583910a2607fc00e811b204243dc0878df305e236f409481b302ea2da45c1828d1122116c35f8bdd15ee2ca460c8b5703f2015c1f88fba8d7f10945798b2517b22d4c5fd8029013607e414a82410d7d408626d85e71fca30dc2188c509fcb110c2158c3a9faf3f5c21b8425186d3f5e60c842b1839136e7eb8fe50072019c04a8d7107f20e5428b81ff09b61b3c08780a7003a37cc6728fd09be70e541c182130432168414644db9f963d547eb8fe51f9600e403380951f720fe43488517072e1434282851303fe169c37b84db1892053425b83ed088637ca80bc24520030a5c4a04fd79fae3ee42248c21050b3ee40ff85a7190e2f942b0824305093ffe33e867717f627fc6164ff798f63fc633b8c769fcb3f5c55d8fb9158e110c7f0cf9115853f7633b8ad09f233e442b04935959a2acc1ca838b0552091449a4fd98c4e091402b81369faf10f47e54fd587f20e5428b838303fe1b3c04a80a7051a007467282129fa70a644c94fcb9f722e7a7e1c1f905e202540cd83f1072a145c087811116622bf40538057003a36f408d8b5b1f77128c0034fb983fe166c60a4935852e24d2798c5cd17fe3cc461d4c878d221a3c1fc8c869f5314341fb81ff0b4e14143488517072e31245fa89ff0cee2fc2572c68f15c93e8e2d383f70d22145c1cb850d0a0a07fc7888585188e312433d8c7e9f3b1a046164f119e22111c8334f118d22145c1cb850d0a0a30dc62d8c491e213e5e30a8f7518ae30dc8328b2c9f230e541c18f9093ff1a3c34689fe9f0317747e58a0299d31b2c7808f810f052ad655a8ce893ff0c2c4ff4f9188ba3e2e22d828c850b09c479680510b8e319c7c58afd050a11746318c510c46041c09b4f8b9e5a171c633827100a20e541c180a902020a3409b845b0c52314260ac6910d1e0fe460a4c318d22145c1cb850d0a0a30c460c83f918913e1e010802315b93e0e79685a707ee1a4428b83970a1a14140ff8c490b8e19f463d861f1b59272e3488f2e898f0ca426389ca9eff1a341f286aa9eef13543394f6988622ffa7b2c4d71fa13d5621e84431839272e14b89ca9ea3317c33e8c029e9f10c45cc4f439e8610b421c8c189e8730dc2138c1c9e7710c421e8c189e6b172c18e4f318cfa312a796c6910d1e07fc1fb85a70afd1a0e348868317f63f347978c0c8d070fe434885170d1e0e5c286850503fe1a0c624857f0b8e3cb433e8c309e5b3f3433e8c7a9c7331c47e68c248d0716842d28e390b621a0c5f84e399c721a0c6394f298cfa2fd2609c6870cf6304a790c5870b0a30b278dc24500be01d278bc2791df53c5602b8245052a01d26b4c0651ad13c1e2988ff1097501d62d880749ab32ddc12b824b1ab13bf61d585f71d5d32262a0851f19112fce1ac8bf29c0715241ea81f0999f009c2c5840297bf0c2c5ef44bd80c600dc25e4cc7998e380c6674ef98c5204da77bc6d30bc61b6c3854e03887e380a663c4250866331a778c31f0c323d523a5c0250e95280e028824301051e0e2dd8f2c8e6700b43998782880b00cc20249b99372280a777c54721453b8e29884b29d4f031414544059d4e10120c5c3d50315390e2948e429dc30ed435383ea9db30db48694ed185c60da484f4ecd8762401a764c54d0d6117062e084189d87180432a86a4980b0e746024ebf8a9a1ac416f423780a608da3afd0650ebd1e1601287848e2b091438a44238a52108a195c393000617d41c0828c813b017c04e420384060caa1dec3bd2151254e0b089528b73017c2dc4eaf8a3e3aba176c1cb05d93ae61e383c513990c5618a8fe906253a8e1d586969bff0ea40e94ce5827637fa1c4c3c907111e061e4878095db034457640cd802600240664c878b9e15fa640cc81190e040467247d389f213d443c44eb89d61f4a740ced509a5370e6e18c87020e33fa73fc257047a375a739cd9d04ba328a59bc5671d8520961dd86a48faf08e41278cb48a7714ec35242e5892e0b92329c2e70ca51f4e41287d289ef2cdc12c825d180d04fe09f8e3689d713dc27587d69bff126c6ff48ab89ea22aa730c5970b360c52555c3bb1555))) (q (q (ReplayFast.packedGroup 6 0x1de315862118cd00c600285170bea11ec2b0850508d6031400c81070c5e209a016c24b0b62041c3188f80803f0a5c39e4005800a11ec12440058062006432280050bea007c016815718763084563858b0d9e201c03b41578b363ee455f83251c8e0594027c0ad188500b600f8645000a00c400c802d183230ec1f8858b0b36013c82389ff16ae311c29a87370bc216a42de85bf0b86310c6258bdd0bd618d40fc8564809f00c45ff804f0b7e19fc625404f80622ffc2cd80050d221a3c0ff857f04b21eac3118613188500b600f802d1f72272c6338019072a0e2c37d8be50552136a016cfb904861bec5f2401f8062013c00f8c19139630a200fc04f005a1a4400f80771e5e2b3203bcf1f174900b63228031003200b403b815713fe311c28285130966128452f4157806200645ff825f12d501de3168004805b013c01689ff13961a0463b40758496014403a402d87f21914348868f03fe00b42d4857f0b4a183a016c5d300ee13dc0028583003200b475987651f7d00b62e9807709ee00142c180190c5a17743b486d10032009c31d872b02ae1e945d481ff0b4a415c016415797f630443959057169d02b601c860b00320e54286838b1ad22be40498bdd16520ac4031829b13b2202c0fa80d311f1013e32280050bea007c027803900ce35c408781651faa2cdc10b404f8c8a007c2d580050c3e160c00c804f157609742ee87630c3202b437d8bd8815b0a5c110404f8c8a007c002858300321ccc02780ad153e2f7c56881571d661d947e686830cee239456a415780323c2433b800115aa39647588ab2815b00642c187330bea09747e687651d66333c24f80ad17be2ea400c8535168600643468309101902b600c839507060a3435a8b090a6a2b741849036809f174c27b87ec805b321c5a5401f80622e62002c0310ac6306461f8005157e394c138873f15ee00b42f38c3b0032412439d86db0bc61afc59440058e7e2bdc01685e718760064348825d020200147e68c4310662f748248739140500162c3873f15ee00b400c87650ed23acc35e86d1003e100c835808304e2127c0cd8005009e02b45ba81cf0262055c5ab456380321a4434781ff07f23ee42b18c2118c61cfc2d08afd190e15fc0168be50b52171c63382970e7a2b1c01c80671ae23f0c10c473d84860404028903e8ac71a4479785630df61a0e1228b8e8ac7158c341401f8032434400f90488d0700c40ff8c250b423ffc618456387f200643488517072e143428281ff0ac638e47e685a1190e31243418c7b13fe3fc2372c02d2091158e3b28eb300321b94638873f160a00b43958f090ac51b9600c862712d519160188c371f7231443228031186e3ee462883f90d22145c1cb850d0a0a07fc2d28c4913fe3d42322c68118b5163e34883950716184c07985c9054d131e14b89d8806300c4124440180b211cc7e0431f98e61cfc5844227805a10020adc71118e100c626382271f3a144c28284b3044e00c400c8237063e259425084a315a2056c5b1431f8c1e089e01885e7003214142898c21098e12cc63584a112c900c62f3803118420064282868d0a26131c2598c6b14c21a14250867913f2301c6378309044e2d6a018c031081a1a3c28685130d0219ec2638ad118fe092c73a8bf08063131c2f385050a2612cc18f8c2118d600c43428c06806312842c7840d00321434346851302b62d6c018873d0dca191426a8b7d09863ef43248a808c8b00e4815431f8a261414259803900320e541c585af1e421a04616864500ba2e14307831f048a2fc2307c6810c1d191600c87451d6600c45b1815b0c1f1a1c608415b80860c240ad85a102ca40da18fc065202a0cdc0878b831539064618f84bf0321129e2f38b9e844f30842c788e517ca017c2dd81f907e6141434685130256129c29a84bb0e6e186478088630f063bac2e284bf18ce19cc18f82270c1e191454648e58d1e173476948638d1e19bc33884bf06721e0c5f2480d92da2594326894482b700e418481b517c6056a263c5a5098d201e3998afc8fdb00644b746bf821e2382021c0432089131e347868d20ae131a2b1cc7720ae2d8226eca5b0c1a29c226dc297127105961ca838302c9131e473865c8033179c00c43218d1a1aa2124c5170a0a119c39f8464803300645cf411b9e1e2b0c21a8c368033136c00c8f0f023610d42138fe11575046e26d80191e1e2afc61b84411f22306200cc4db0072006430b86f702363cec61d416582220a3208dc0190dee10945ca401989b600647eb811b00ca006419084c700c2059412444c788562f82124c42b1659059619084db023600642b085a71e5a059404b838b072a018403282a70a1a018c1c88295098e2de426e847718ae16f41248b9e89bb203449d82d3048227441b68c02898f11cc07f880c8643136c08d80190ac2169c7968165012e0e2c1ca806100ca0a9c61b8b2917ba0c8414a8c3b01fe20342de847518850596138838b072a018403282a700c603dc04580f302ca30dc5948bdd188611d426e416587160e5415380f3098e05945b78b79162a2e0423984dd8c520a544f1416587160e5415380f302ca2f845908bed08e618a41a7c29913c5059628680f3071607d40b28b2d167218a414b847113c50596079850d07160e44289829502ca319c62b85bf08e60d3c26e8ff282cb) (ReplayFast.packedGroup 6 0x3c5a263c2a501dd12861ed90e288e313fc71b441f8866112421f8e00882710942188cc0880710f466543f98d52368a1fbc3db03e50e5e3e183f907ee0e5c2018d8508623622201c7c3084a1f0c1cb83f9087a36521cbc5750ada177a1a7c77b0c650c961ed81f086470ebc1f54133826604bc44d431f928e225c098884a85630194267429b8c323c047fa8224851b014c0128f1c850b16242ee428389262c0c851425f8cb23b4212cc3ab0bee147c34c42498076186a113c58b044d055e08581b302ae044437d8065099e3f8c01a84d90492107c0fc896714ba094469584a50946369c30d8d8883f307e469f84c51b3109267f184d900ca133c002904f001e0a0c1f6823502b6297c52e8ef303f236543128d9683f3130c2608d4882b7056c69384a11a59056e25284a31b19055e088815702b63f8c0d986fb02163bcc26c81f91b2a19ec6cc41f983f235247f68d0683f3130433d8a571a01056e0ad81bb1daa055c4b781f91d1235f20fcc25b0bd1055e088815682cb03142b0415b8402019405a8eca82af1bec09bc1371b3a10c46c94137888610ac6ca40898a521552040c09907ca0ed43544077849a37ba027c58904a21d0200fc01f12fe17544b4401f8bae176c5354019808e00142bd9058800b006400f80051e5a1bdc03b8c030616316c3408679009d01de33f8687009f317c2df8c50803f3e440024019809e0014796801f0102173403b8019015a013a040c04f003e304a03bc24504b62f52027cfcb000a3cb400c838b0722007c0278c3b17fe16f42df85c31886312c1a38bdd0c520c8c50b404f8bce301c0278be50b9a19fc637404f848202243888c6f0b8a319a00fc005209e007c2d3851300630fb40ab401f806200142d3804f00ee010c09b8081050a001479685a9003230fc61d8b570e7e16f42e1802315ee310c00f8bdc810304dc00285a700ee010c37b830b009e00c423d8f2d0b52158413883f700321a4434781ff02b630fc6238b570e7e16140118af7020e0974318802d1e222f743b387691e4e1c5c3688c4305ba43e4040829116522dd419b90d482b707fc00285a7190e01dc7d480051e5a1bdc09b81ff0b4e0974083850d07ee14143488517072e312403b830b009e00c423d85a9003201440fc80830da21da47d14137800a1bdc03b830b009e2afc5688fb90d022b1a03bc04f000a3cb42d383f70d22145c1cb850d071614141c881ff00ee2afc55b8fb9190e31242e38ac715660d1c56a8323126901de02780051e5a01dc2e185cf1e6101de083804f000a15841388f2d00ee0a1461d8bff17ba16f412c80511df2310a03bc107009e00c40028f2d0b5200642e984f702b61cfc03b8af717fe2f74010873d0cfa0a5c62585c5188501de2e98107000a3cb42d4856104e2169c1fb80190d22145c1cb850d0a0a07fc62485c70c62059403b8137181a007c5ea41379e52014433e813718f5056e002856104e23cb461f8c0917d2171c7c18051026e31c2056c63112d5013e05680051e5a013c2e6869107ee1a3c2d38f270b86056c27b824904be31ec33e8c0c84bf0924318847112e509260188c6318ce1cfc3838afc82b7001437b830b009e3cb42e18b9f015a0014796804f0b9a1a441fb868f0b4e3c9c12e8ff700a600c4383875b0b0a0c7a056c47b0d2200141fb868f0b4e013c7938f2d0b8600c45648ac7159a1cfc3188471153e041408c882c809f00640028f2d009e02b4083803102b616f42e28c6317ca31bc39f824300ee16e20adc10700a6001479685a90032056c5f6847108261d1c36a8b4c82b7041c01880051e5a0064121871118e2319c39f85bf049231ec01085b8815b0e541c58ab3158e16f41548acd08e2131a027c019009e02b45598acd048a1c42056c5d3081a001479685d100620064029825d015a097c08380830042092439f815a84bf1b2c7788ce884931c4458240ad80622fa45f6873f0e0e2baa027c5d30062001479685c5009e09740568be917ea1cfc08380770e8502b6002825d1e5a171401881f90032041c0568a0283f3174c00285a7004601dc39f8dad16ba19f40218c08815b1b2c30c88150d7101de00285a700423e1c0218164809f001479685c50dee2b5433e8ab706163f72018c0051e5a169c0ff8031009e01dc563862b03f202b455f41f9958e0e541c58c870b8e2acc56682a9202d02b600285610bea0e541c1828d00320fdc2d38f2d0062013c03b8ac70c56160c056809f0b5210341248ab303f2091478d85c505222b543ae8aa7018a2a82124c04f006201dc563862b000a15842fa839507060a3479685a707ee1a443478f270b9a2b3456a847112e613dc5ef8fdc815b2b1c34883950d1e0e2c5518f151566173c7938abf159a0ab4124834e80ef00142b085f5072a0e0c146807704be163a03bc0050ac217d41ca8383051a013c03b80ad04be092400c8a5884bf001437b804707ee0e4428981ff04bd02b600285610bea0e541c1828d053602b4621429b800a15840628d70815b17d40028561072a0e0c056828c84bf0184085809f1e72023c772828f15b604a2056c0050ac203146b880ac809f00142b085f5072a0e0c14680311e5a16a400c8fb90b7a170c31781f9018a238452d804f049311cc2388b3883f32afc5668ab30bd611c414b87791dd5059657e8b0d0cfa2bba0abc0431f91)) (q (ReplayFast.packedGroup 6 0xe5c09f4205872e0812312c39715b50a3e1cb828e8c3b0e5c56f4609872e2b3a2f8c39715c1080e1cb82028bdb0e5c82645eb872e3b2a2efc3970ca1075e1cb81d6817b0e5c05e45c3872e1ed22d7c3971e6d16ae1cb8f268aff0e5c2bf401d872e00722c7c6a918b1129e0878af8885f400c1a4822e881f047c0d7803704350e4683f84d4851b14342898ae51eed05ae34785050d1a144c32f86610b4612d20abc6611e9612d2043c38b176a021c1c18f7e8237170c58b4087894e046c043844902ad02b6028874a810f05ac2f380870236272c1c88067051a103c0d9877b0159103e0028b8f17162e945b3858900b639621c8c39507160aa43418ab3159a189c800428d810e272c08d850d0a2641fc146839103663d921c8c3950716272c154839100ce1dec0028b8f15c62e2c58c85ab0ef10e460338fda851b189c3168c71087a116c614416b9e9e046c0abc68312dd046e472867b1761021e348868d02d60e442c78086815b226c5d28b9f0dbe2b8a043c39702d6021c01d85e70a2e141414685df015a3a2c04a815708d502b614685e702d6226c1c88395071602b414882a9054e41944d4860904f2318c61f8be90b1218c478d40ad8bce05ac043889b0b5e177c146803b072202b42f5840f023610bc14a8f19131a09e461f442f81fe2f945ee863100b211cc7ef411b9dba10bc2e3811b09ba2fb22f5cb3504f226a22efc28d0bce021c44d806512de16be128823917c9103e6288c5317c216243168f14851b179c0b58087051a226c03380650bbe08e41ca838b00c20a9c28680630722144c2d784d51242103c14a8b28851b2ed42f3816b010e0a3409b45df97ca2f742168be08b5f3f94304428d913600ec1c883950d1e0e0c286838b0a0a144c81580950aaa2e7c2d785df051a0a9c08d8f6f09ae39ec80386748bbf110c5f045af8a1a144c7f184d71d8110be6288c630c5e09e45f2839507162cc415382951325046e08d842f0b56264c4f187a304f211d459a45ab8a2e14342828513052a441a217c60918ae3f4c596428d872a0e2c83282a9015b02b42f6411b8c6218b462940ad8a1a0e2c0858806810f05ac1c885e7000a02b404385ab0236357c7b58bc50c562aba08dc11b05190a162d78284851b31446318ac71876041c2c6824f085e0a3208dc11b1351021e1c886910d1a163c00286090c4a041c0438bc918c630fc31885f0810f0e5c31281070bd6010400282790c5e2f145e0844704ba160c3a085af00a609f43b187690eb63f7c01186d10f4611cc5a38087163a027c2ef8bb90f4e0a6c7228b6a8bbf1a442e482a50c3902b60b585e7000a16ac2ef8625015a2f1413c8c628c4b00145578279159102b62f3816b0b56177c304844704ba02b2304c62518a5177e20680050c1219dc6af8ac304a200942ef87548cef182400283910cee2abc1288631125d19de318862b888e269a304c5ab000a1a445e28c5118c62b1c317858d020e093c0128efb0e021dbc38b82dd052217e45998c668bdb145c282846a8bd700142f587c3179117ae13c82771601177e37e86190bbe2f841008c870b4619da2efc0511f2d16ae1c886910d1a163e2cf8608872300141ca8383050e118c2ef416b8bce2e7c3f680050b1e357c60e825102d6315c2d586271eaa17aa0b5cc1d000a357c348868d07222b0c220816b04e217b45cd829118b61b0439b8619044218aa0b5c441000a05ac6af467798b618ae33b87d6872318ac1c5868d01e60e442b790f31d3641941388f4302d518ae28b88908b1f145c2828631172a10e4315880d0f7e119c1c8c8330b1e0e5c01a83910a26042c04f8d77012120ce030858e901b2e9444d85ab087218c42f5462b972a10e43188691101a218c3158833159918ae002862b155d218e5ca8863113700145c54863820e203431885f10df62e62406c439000a20345dc825112dd203621c8631048a25aa403c09118da3d223f6c5050a2e11923ebcc5f11ca2f822c5c62d0b1600cc13c90fa8f8709ec57347ab8472093c55947a594f227a43068a9289bb13744ee47a3800a2f3413c8c70881f24a4493840f12551dee0888b2a8ef303ec39d4767892612ca3aec39707ae099417182a315d207341958bdb003a32746004747871a0dfc1894743808e1584818901c8e77094413b87a28e730e5c05a8e5c863f0e5c05d8f40826704cc18f473388c630d435245a1872e1684826400f872e003c00847078e0e32941218d6e8e0f09741228c9a8b530d742d446db87422fca36ac0e521dd1ad63038bca8d4703941ed8ec68d330f6c841467d8a960fda322c3d31d2914961d485248c7736e412682510472375231ac1b309b118ce1d990068c5716ac2f54625800a09e46af45df872a177a310c7d71abd187e127823904a232da11ac3b10469183e1b58e7087cf0ebc1f345eb8b0e00cc12890088bd309446af43f781ca0fda19bc37f066e0a9a2f1c0030c5a2e722efc005051108d627b82351ce117461d4827b03a516e6002839507060a221c4c3891c8231822d4c6a307bd01de1288076897714c425d45a5800a407a149c2e10525166e7288c6083c314e406181e087cf0d9c1f3457b8a72437a196c2e106aa19a4196457585c60d9c1e883448adb151c26945658a8e13522b1c3d520b914d634686aa89ef0f4c78644db8a9214bc2ab44cf8b1a) (ReplayFast.packedGroup 6 0x35d4122841d0b8e36bc15586271281017e2f38da91a5e06a412e82730d963c0433a8d7501fa1bec6cc827d080236b422d8da080671174677809b01f6166422d8dad0e021b5c3b98e470be636ba015c3071ae9005e00b8d99005632ac7e38da900be368431880691a0e41946d78297006603dc085873b19dd00ce0198d8f005632ac00b8d99013b00ec8084069805632ac00b8d990066363c7e38da900be36843188239052a18543bc80ff0e1633bc38b846305ba09e46d6405f805632ac00b8d990066363c7e38da90b123c7c22d8daf1b5a189c13c805f1a0e1854384876d0bf1017e0158cab0066363c01d84a68067017c0198da080bf017c68380171b3201a48328dae80d3017c683802b195608e42da862900d2056467780350216402c4b68da880d3005c6cc802b1956019c21c809c8067017c6838033005632ac00b8d990472410478f8da91b5e01a43aa8edf0eca10f47e6406984f209dc03440ad88be33ba02fc02b195600cc00b8d9900ce017c6d08715013b3ab46d4405f805632ac04e8cef00ae005c6cc82391e3e36bc7ba87091dbe133c02f409d80ae00ac65580171b3208e41bc86fd0c323dd4041cf1f1b5d00ae04e8d8f087e020c6d4809d1b1e164c0128051002e36642f88cef015a03f40154083813a363c2c98051002e36642d884410b16020c72c8dad05222e446d7409d80a2005c6cc8239013a36a40c88f750c2a36bc8328d06832300943848edf02230cec26780ef99de118c6d640ada082341a04ec0171f3e3662015c2390b2600ac267809d1b59020e02882390b62110411086190105027622f843b1b4100ae38186d1087e013200bc02b002e10946c7406999de017e22f8dac802f00ac00b842b1b41005e00b859900be08e422d845d1b5a33bc10586fd0c323dd47238dae805716ec02f8239040e01a465581111b4200ac04e8d8f08b611746d6828b19de224410588010dfa186411182c5134d02760348cab02223684015840d047225ac0c88d810366025a034c0170b76017c012809d1b4201a467785f102021cf42c68969052236b47cd8dae813b009400b85bb00be08e438881071b5e02b42de86cd0d963b7c30c84cf0446157c6d64069847211746c780690e6e1b02034c5bb00be18647ba8223102a36ba00bc05f1b52162404e80691956009401685f1002e3682034cda9013a16ec11c81111b4201a4406862d1b5a116c0ac8d8e813b36a42dd8239086a10b42138cab1b42363c01580690076024c19d80610dfa341c30c86d280d336a46778017084e11746c7401799de16242dd805f04722eac5d7801719560094041861903ee08846838291021a027c07780691a920a6c04e8084810700942c486cb0dfa1d8c0418efb05a2177200bc5890b7608e411286fd0e6e1d8c2ee862d1b5a36dc22d8d8f0066005c0d0820d04e2127c3258f731b65089630c8fab0c2a341a088c2391e32341c030811119de3eac08587370d82403c6c741979fd236ca088c2390e2236bc2dd81111b5216f411c8159032e363a088c631101900ae2dd82390222043c6778d0704ee00ac77b41918322409469741918b76017c20787090e8a08940c8878292db3f1c578896b8472259e26c81f912cd25a60568f230e95254e3438d808a770f0429d494f86d619ca4a2c30b206906560068009032924e601c903a901b094477a45a1839602f4195407780ee357a114c3d704ca0a9c114868d077e168405e81cb17f916861df868d07ae099419582eb0b410ef637a8e3f0f161d5c627862f0a9d067e1d0872d0e5e38fc3758e33033e0742060c0c107791a0e2998682882710cc2094767800a41623a5c0510e95069e40681a6877714a43b3425f8776097a200c42d080124d629b8ec2872b0e1c1ca475f80da1d7a495c00517711eee0028aae813b08e404e415f8d1a057a10ec21d12a504fe1dc813e84ff001413f45f180561eea182c00506090e561ca85f0925312142458972921f243c4af82cd125d243e16c82d11249125e24b84b48eb71d6c3ab48fb877e181c84d456f8ade348414a8de091f31a3462048f780562af477d48e7931633e414b8d0291cb148471d48e18366135a1abc3ad06ae0f7a431c64310c520ce247883291371aac2114735847209446ed459b87460d742cd87348fdb1fb4675889184f609e4673477184ee1dc243ec51f1621218e0958e428aef1504576456f85320a5c686426384c63c0a100cdd1048a37020ffc5770ade08040ff85e11dfd20ce2958fee905b3564413cb771ade08f46b0480d838e1a341e08e6c900f15042a28a7a8fdb09ec13b8d628fb3196481747d78faa436441347d58912121c23e882c8f871f0c24584830fa91f0e3ec848510f917b615685ed054d1efe2458485121d1ed62098cbc8f4f05bc1aa8669079a39323d1cfad03cd1dee6c0867b1af91bfe1ed80e503d90ece1d9852f0dfe38dc70183970c2116861328ec7054e39ac2d082868edf38fc71947698dd61e2c5a08e5b0d2d1d6e71f86ba8e97090c7ba44c780d6131a21dc027087601445dd470184f602ba1cbc09f007a0e5a36fc1f306f6077a341c65916e22f2a0d3c52d0a920f0471b86ff0cae3b9c0f8809f072d013602681a68cef01b420d46758c2a3c8c13940079682001c17b46518a8e1dda315c17502fe1ce21cbc3971c89062e1cb818a827f))))) (q (q (q (ReplayFast.packedGroup 6 0xe5e0428bb686f31e946d8433b867623521a7cbd300010cee53c8dcd136d0c7e29f8a78845f4354117806f19ed0c1e65881111d3d02de65881391d3e195c11180b7013d0bd61e7848301ae3222179c72d0f120f7c16fc68510f90b763218fc8855f149c37487890ba23ec20ffc1ff09ea1f0214dc36717790a661d0816f0a861e8a14bc5ef1d690a161ea854b050a158a063c0b7018e0072147c5970b2a14ea0c5c57b018614e40a1813903150a1608881f084f305d40bf80fa8317077c1bd825303da1b7c0bc818b013d094e07080dd0039088e1ed808503d9062607081888317142c0c541ff8f961f040ff8278843b123c79e420b8d4e0b7a0ffc21d03fe1ee20b8c32902e107fe0ff854707e236442ab84590ab507fe29587c10d4e1f342a385550f8a11ec24784f109f61f1c3cd822306061e7c3ce81ff0416094c3a642818cce08da13ec52d0d4e155a10ec7c104fa087427887c6843b151c3e08f61091e1e6410e84fb04461e6a13ec7c104f313943e44277891e3d82139c52b1cee1552129c78b0dd62d044318e4a846f151c7b8422980d2007420484b4809f050c027421d8f8a1f04240821c844f021c28d422580e23b7210ec79f0f8a0f2410e4223a1da05f47b8849304433cd426a421d81a60fcc1fa85450d8a07a2106c3a318c1082e1f983f508f2034c3cc41ff8a8a1f120fbc3af1e5506a627c886c834317ec02b4197874621d458841918a5a1a920c5c0fb1ff6029a0b4c6b31b45057e1a7879082b7042c59541598b3a17bc02b404d809a08a209fc04d0b4104460268396821b01343154107809a0eca07fc04d0eb903ee026831e81f3013439c40ef809a062a06cc04d182902f6026813e815b0134312409f809a0a3a042c04d0c39020e026815e80d301342f5405f809a177a02ec04d0179016e026877c80af01342bf401d809a0072029c05b1f1d01460238944809f14ac2aa850b082a030c85a8832809b07fc3d6403382d2090c1278d08805f14bc7af402b8cd20002014c2af0052376411e8cd48053095c11f8cb8804f087c6ef402587720bca00ccfb51d0100062f38da90032363c21e8000804711c40f840018bce36a400c8d8f000232ac0138bd10eca1b3400c8d8f000232ac01385e71b5209747e6804d1b5e341c83282371b31000601280010bce36a401189672056254a000c5e71b5200041288d648003008c0008d750bce36a400c803904b636041f6902b056207e425c815b09b22972012c5e71b5200646c78035006e00e46778d2f1aca128c3b84023800200a200bc2e921b500062f38da9048a00646c785e71b52008c6d680011b3200946d080171a0e02b430a87091d661b9200bc0171aca00046cc80250d7e3682012c5e71b5216c400c8d8f0b0e1d0431887630e3208946774001804a000468340258032363c2f38da90b0e015c72c80828003179c6d485b10032363c2c390651b5e396431380012011008e00b8d650bce36a42d880191b1e161c01185dd0eca3acc1138cef004a36642f38da90032363c6b886cf0216368438a8d06804b00646c785e71b5216c42c380230bba1d94759822719de08943b140238bce18b46d44019804636a4015802f0032008c6d48025195612f40fc84d91a92005c6b290471b02090410e402f804a32ac7e380231b51009600c80231b5200946b290471b023fa43428db2804b008c6d480251b323f140174025849e008c6d4843300a6103401280171aea013c6a481f90346021436686cb1dbe3c0402e84110b6636bc0288d0708e600cc6d04051854a3e6c2678dac809f005c6ba8019004636a47c48d81032e1644012878505ea094c82f402380323fa4011402f802e35d2016c5a7008500a637d8d748033179c6d480190052359401683ed004500b64a98da880471a046d940198032341c2f38da91a5e32ac011802f005a36642248d75195636a418e804f0b8e36ba016ccab005e35d42f38da904ba34bc011843500a23684388802d1b5e16142c18db31b5a0a046db40518bce36a4697802308b636b413e810100bd013e2d88051052e396439e858301dd00be2f38da91a5e008c0178dad009e366413e81070202368402fc45d19dd013e00c8b451a0d00be00c8d07005e36bc15280d8805f179c6d4825d1a5e008c0148d65175a116c6d08447020e03e43b38d988053006468385e71b5234bc017802900d236b402787651dbe0cec2318cee809f32ac00b8d751b52094407d8d99086a013c029805f1b421dfc3138cef1b5e027c08684c681f7005c5a28d7480d332ac00b8d751b520944017862d099e3b7c3b2805f168a366202fc435050900a600b8d751b5200ec0148edf0eca2d146cc804f094e3682014c2510221006600c8d650bce36a4697802f002e35d402f8cef00521bec6cc405f84a2162407d809b04ee23da014c25108c636b426786fd1e0203fa00cc0cf0bce36a4697805f0052008c6778cab003235d414a86150e1e1c8c0348d9901ff100422e8da08033169c02380cf175a019400c873f0b4a36646d685c90c5a36bc23b815880bf169c02380cf0bce36a45d6805f195603fc03280190b4a36642e48daf08ee189c0acc2991ad2059408a845b0e86278a07fc05f1956033c2f38da91aea0a5430a87090e1e1af439180691b3210046d0845b08ba36b467780fb01361c02034c5e71b52) (q (ReplayFast.packedGroup 6 0x3cc465860d118e179c36941ef8e760dc429081ef0ce6000439e8a93143e1b6c39887291c7629e239ec669058628921ecc4e109da23321b8c3d905c60da41b8473b89f21cea12ac6591796124c12a8eba8e770b0c44640ad9c9e076405d80b1015907be0f7814903de05f404681b88e731c6439bc8110e321c8e16989428e330b0438ac2c310751c4627083b28ccb13d42768a62807b199401e8037022508a629882288d8b043417480f889ef13dc121825d19e107fe04681b503fd11ae7ac846a849705d460f423f847e32cc6e8824b1b81095e1be8128847f1b1411f825719751b166ed823d19ad16f638885bd0d891c4621b8443088a3302387ccd108623322217c00b18650d162178344827f2a5c16a8982809b1a3402682a301c604fa14cc70f053227ac15d897e8e1f274c52782bf12b90c360df830d03711c1618580808e07159c7418ac080df01bc0df448d891a031430383bf1cd62a5c4f682bf130507be8768ce504a502b604f850109fe07c40f7838501c2094c05681288e032da40db46fd89260882174c2e9027a42ba372c4f1145d11a607c8468891b123454b46e19eb2404c08946df964627b2246c9bd0596260a136c26d1d2d11ae2468e9908d90d3e339834f14410ad615a89ec88d311a42358409089e0072110c22121d90b9e1c682e70bd9196e132865a816702cc02e8481011606fa32dc6d507b6196a1acc08b003904ee09d814900390a6616a82c3127d07f61ac829883f707ec0fe87268da7175471346d1841e0072367c547110d1b061d6876888331b0420c46cd8d4e4252365c0010cf219ec6d346c98c523692362ce05087e3342360c6770ab9061613283d7030911e623c88648d7f107c3da455d8b8e1bec155435b86c6216211ac86906b6213208ec2350ab9001e08e80068d7b09ac00e469b84d606aa33ac66912b10676079819c8ce30f54132865b81ca2e2437f453d8056284a18fc53d063d180e2a68c2283570f5c79541a581be038c00e419f874206ac0cf8c610dd206943b741ab9c6a0e840cf81ab18c10bf657482fd0bea180c00189631572017407185ec8caf13e4276885a8c5720fc42881351095186627c84f510c1054e0a081530039172615b82c51381023e2e4808e85330f3414c419f8a42067a2efc62f0bbd165e2cb87d683ef0f440fb4615807e111a0adc06102b50c16738826507a60cac1d88304878b0f243d14357878a0d5a099c19b026503fe1db80fe878f0f1c1e488fc8b6722f424188b6833b1ac46d88a3f0c1a294a01fc459007e429422c8615007d023e40887e701ae20ba01fc03f08b2023c23087fb01e215342f387d7092233fc6ce85db0339023e2d984590762153430c86a90c56023c01a80390c0e0a2a315c03f0ff615342f387d7092239ca2f4c5e91b39186601f87fb0bce025c38345b38b6600fe22c8619214a00fa312c531080e12d2311c163144917fe2ff84d88c3b16bc143461988b200fc30ac54d1e8e3a940648e71010a3d1c752826507a62f3c06483b105121aa474182fd0431035606a88e88c0b32441218d3c860b0c14143448989f23232075c4ff1ef5023e0328a9d200e023a01fc54d0922116401f80f107aa152c0758ab4831b0f54230818d052b0dcc1f2403f8a9a124401f42398ad63a3201fc4590c0a025c1d89007153a08e401f42418c4e367a11cc485091224a415e89d8807f3bb467f8d6d052a250c1208239048a35ec6af8d9d06da00fa302c54d0922370a075c0eb08c2025a2ffc4990ce1024624985fb0bf202422fec5cb1f6d17ee01d8037096917e60318067214517ce37d907f0695061e1c88584802f061c00b40fd9a0a03f4654451d8a42147446845f18a9a12422e4c5f101a217222f8c91101aa23f22f7c265076242ac75245138a2a144a2f5c5df1c2a189c70e45df8c4618b470b45dd83961c122d5c86501a2035442344f7990a0914641443b87a60ec42ae84f708763a147418b930b5510ee1e982651706157400a843a8ba332d41228cd085d70bac2c145138a2630ac1cc45c981a6279217cc2f90d3516f6224843d197d116676484590b6516ee3ad8e3a8b6b14cc3ec45b38a9a1f5c61345b189ea20a22bdc65b0af50a5e24984d300e23dc2041c297010516a627a88228b4b147c29088be8b430b4c16089428b3b413c14544598a9a12442cb8458844305f42a582211eb905a624881688b2f12143ea848b14b1164603484b68b1b072c5b6458b807601140dc45778aee02e400e4589879230120cbc359032d161e52289f50c8e27ca2c2c5012065160e30285ff00ad15de2bb801c8aff0b4c15e89d68af7101c77145778b5e371a2afc6fb20ca3a52240c1810901133e2768a36898f13b427c8882897b060426a80670371129e1ce85a90a9d07ce27c84ed10f5061617488f8810b152c1ed81f303e20614042448182ee007223cc60d10fd11de036801c88e743842ad41a787b6069a238c4f5121511663588da28897180c2fe8056888f20dc220ca9305ae25f221dce8505dd10e61e9842d8d523af2011c1730272008a1d9c837076629320e9c3a503a510562b58fe6882314ac2a88226881f00ec0e04401818e3aaa1fac4f513b50fce2a086c90aed0bae34782ea83ff04a400e400783fe001a1f8c8371526032c16889b68213112c08443df8a4e1b821d9c2d312f9) (ReplayFast.packedGroup 6 0x15341908493109e179c2bd80bd1f6a1aa45e58659033e0e3c25982ff0562116c14e8116814f09ac06f844f016a029a0d5c1170232038c07c419f8cb22f2c29886831d7610242b0845b063604640a9c76b0129053e2e684d881cf1bbc35840bd9dfe09d438340a183e602842a686a9179619643a890d10a9a12442cb85e70bd2213a050c0a109d621bc166865681430bc401283d3075e0fac05e819f05e200942a68321038e053c0738f1301420f4c1d78367193a1af40d540a185e200941e980e7014219041528bcf1d5502860738f13029e2d440e3854d0d520c84178802507a62ef47558cb102a60c1c5558f3908c61cfc17f806d014207bc30286210f86086c1168163144a122c40c422d8f7e1f8a10dc4850906188c3f241ef83de35b46518d5f1b3e364c6c3874b0852086c38440bd85e200941e983af07d61534354853706420bc401283d3075e0c5c5b285f50c020b9c56c800306ce0e64135819f029e02f40a98217064e0aac1168b171b8613aa193ce47053e3bfc24443178a9a1aa434e83171556067a18bc54d05e200941e98080850b1afc20f84130805083676b8fce83e7153424885971b4507be3f989290fed077e25f86731e8a00020ecc6bd1705074678282aa82d33b040e882aa81cf039c25f86dc82a73aac22f8aaa81cf05a4178802501ce19f43778671152626dc165897c81cf111c2a680e70be2165c1fc40e78392152c178802502d218542b180e701d2054c1d781df033d054e346815303dd06de2ff84d482d305a40db86dc83a30a9c7428e830b8e0e520dbc2f10cfa00920cfc4eb0cae07cc6e684ee82d313e42a687c302d2153435084c6832f124c5e340bb8b560c9a012c4e1004902ae35483e680ab15343504025804a02ec2a680550dba0db404c86a90c2a39bc1c388fa80ab02b402a8025017624640db81d9015626cc451852103a102ae05584f514c902ae1e78541032e14840cf88370156153c2438a68836f02ec0db41d9a1860fc20e8c5bb135506de27c8886832f111c86188d30572228a0a2c117022a022c07c40bb804a1f4c1428055062e065c2da80bb09da2a2a05dc5b506da02ec28e85bb041902ae3ac86eb0eae38fc1d48dff03a202a405540bb99ca05140ec80b1017603ec240808b036d0c5e0568055050a153418b86a901e2165c2488d1b01ae03442d44317850a1f4c02a900d0b6a14742768a8b033e16ec41543138d6a131a17ac08d06b10b7e488860d1239044608881be850b0154056891d057e23ca107c14d07f508362768a76837b13d451941a9822a427408c419f89160fca012c19f152601542e78025037a067c1618a4b117614842dd8a38833f01540de85cf004a067c0d482c3041a29f41d08521079e1aec06b8e3f191611f41798a6e841b0f3c46d83a305e638fc35d88c8835306a427a8a30835301540d485210b7613d451441a9917e0bd445b419f837a173c01281a903c208340cf84ed09ea2a2c2da8876841b13e427688430b6a233a0f0c2c300a906a60d484f909da21c42da8a42835301540de85cf004a078429085bb035216d426741e189f213b41428840837b02b402a8909058624720cec25d1b5502ce29886c080ab01544e240ab8256172202ac61900aa0db41d783f50a3e02b447e8541015615cc0a6819d200e39bc1c283c306260c5c369820f0c86339405981bb203605842fa869503cd06761b6814d075e39bc1c28b691c91065e2a68ed8815701540ce861907ea015405584f5131902ae0cb81bd09c213d422384931016053416e80aa837b0c0c4554197832e13b44c7419789da203c806853911590156056861907ea23f42a0851f033607840cb87b713aa22bc1e483a305e613b471f8e3303d2001c37586f10e5e1e5416f820c800f015400381d0832f02b430c83f50c7e23f42a0851f09c213d427683b9076e273c1e483bd03ce07a40b080cf13ce0534172819706d240140de820f011615da0cbc9db092605347e489c70c86065a1dcc9cf059e26320f0c63f077205140f0463f89c2173e30a8c7c87eb18641fa89f08b930db41d781e703d2058406781b70e02022c046838d1b8e08121fac3f50b6a15ca1fac4e107e915ce27689e68a7f0da40c1866d0696173c26c419d807e1bbc36940ad815a067429f89c5165e275a191c6a9064514fe0ce86188a7337344ef45258ae62fba0cec0f3033a27f4504860d13f617542f38da485df18fc17744e3890e3bf212ac4e11459067612a80ad165e06721f4c669103506762a6819c850b16d445c4255815a095414283e911420afc46e43e9a1860094460428584aa0fa40a884c683bf14e469d828503bd0fa646e82c50fbd095612a80ad0b920fa4271854d0a4a1a8443745258a9a0f542928e670c0e1c1475345258a4a120c23e8a708a4b14fc290854f0eb21bac39883a90a4a0744095873915160afc4bc473981e619645e587391b3e116c25c47398c1a0acc4c3473193820afc49943e98b9202b41f48a53057e25821f4c54d075e0f5435480f307d236c41b3860d045e261c59e8a248b9329f415f897484ab095427c87da84ab0954271c88d057e216212ac5c909c61852056c255015a271212ac0ad05862822056c0ad04a91b4e3398001139a19a44f4425593de0b544a140ad815a1ce20f7c53704a902b61ee854d0e761ac40f780ad11ba))) (q (q (ReplayFast.packedGroup 6 0x302006c049000e02b40628e670c0e3a9c006830b203501260cf8006801b428434680c51cce14dc3038ea711f60cac80d826707da40d40288113001a002456b846d01ea142c230804907b102b600380cb1182237405681e1028609540b941438a3e050c46f41e183c20b0c45841e1800e196c44940ad91ba02b416a8896815b085405681e1000e0edc2a088cb0906237c1d18eaf018a39f210ac007077e03143038e6b03c102b600380ad1125027e04f822883e70da40f9420f8a6211a20fec311174507ee36a8370830b072c0c24127824e0bba027c48f009d050e75f8006815b196c0564007800e050a041c303115100ae10485db1ac1001e0158083000e25bc4c3854109c62622003c0830cca001c2a681fb13f608243548ba31acd07ee041854d0bce1aa42ed8daa8107020c3328007076a14cc2f390c503f607f427a896e83fb08241658d610bb629c20fdc4f513f5077e45082cb11b90766354908c805700ac48e82cb11e5074e1bf908a837b0b7c47e4111822207020c4c4df151905ee1b082090bae37143e88df682f3034c51e417387921504253405594160154513414389ea26a205bc17505d1020e0418a5301670bf44d2409f839a0122041c08309ea29c2041c2cf05aa24ca02ac353043501360ae81cb1ea50126298851b089e08a2015c09f00920c0c01584e10092118419d402b805616c2024c4590057027c003818b016602b4024802b0dfa13844f483a70d16235450f89b721ba070c02640498a621d84877818902f6142c06e86c505d211ac00e8069011a0122015c09f00aa00ac37e8a948057015425f86730056289a02ac0b7000e027c05980ad0a9a050c27080b301e6020c23083b50f4a287c4db893512fa08bc10a805481071ac40418a4c8287027c05980f30a9a0f74358814306f2020e34685310392020a0a1c4bf0ce61cf400040b7813e02cc37e86d28107152c871817d092613547ae8b7b06f6172c04140b387ee1bfc053850902f205cc114409f816602dc04f89e7056e26c2059c0b7037a20d204fc0b30047050c0118173072e027a011c3db044607c409c80230a12095a05bc0b71506118451540b7837a326405981bd07ba001c2a680b70cc21ab40e981d90c9a36d20ecc9c3059a20f20e9c007102e07161668996837b062c059c1bd09da02cc4d88dcd14ed02ce27680b3106906f627688d0816706f427680b313cd06f6276800709420764072831f11a214845008117022611ec054854f0e9e074a059c9b105722a2a02ac209043e36fa026c3cb05c2098a01fc1d903bd0096053814501c603e485e801c800f0bc40128007007e0bfc02683ef112600fc17f8055041e001c02680b280ab001c026805501671384238405585fe124c02a82a30a42001c02689010db61cbc059891e833b13d446340e78dd60712003c2ff007e06741b480e707de001c12f81bd05ce0bfc178803f07de001c073819d04be0da40de839f093e066c16781fd03f608d20fec4e1152106f60de88a505aa22520dec2b1073e0f242a082f1007e053424f819b0632190c0de869703f608b43c441bd89c226d20cec0e7000e0bc401f82ff07de127c0cd8055073e06f40ce872d0e5e38fc375878b03fa096416787f111a507f61678235144607f454841bd81ce0bc401f82ff07de01541cf83c9000e127c0cd82b1037a0c5c71981fb055e138445142af879215040e282f280ab00fc17f90cf00a9095624388c2833b0b3c163889f0db6255a073c03f219e0954003c2f1007e0bfc1f790cf029a127c0cd85b5041e039c1cf8007033a0b3c0fd823509ea231211ac51f07921504157822d838a1dba0fdc03f029a1bac378872f0f2a397c43e83510469067616784f514dd001e1cf83c90a82127c15883171c6607a40de819d114a266c3d9892f000e1e341ab419d89260674397878b0459067616a819c837b26fc16a893081cf0bc401f82ff07de433c2da85a5092615040a6849f03360c4c0de83ab05ba1e243c98e3f0d8e1ca40738a0f117a0f340fd40e785e200fc86785a50a82153c71f819b0b66039c0fdc1c503cd039e1e680e6838b38fc34581c503d207ec00343179c7e1cb41cf82f3114e1b6c4ce431389ea268216ec2dd1d45096645a825914490bfe17f84ed13610a8e17f82a313490bfe17f8307859e0b1c4c342ff85fe00fc8678a5285ff00fc86782fd85962582173c2cf058e227a158c51f0a42229a151d0cf007d08d63218318845b0b7443e421b82de0f120a7cfb5029e3e820f9c2e3060204ec0f7c1cd0d35013601f804d03de076637f817902e61b5407283db011a07620f7c04d007e077e37f817902e6039407c8112809b01341ed803f21c61c420cec92512461b6c44a40a1859e0b2c3f7404d87b639bc01fc0a105e2009401f854d033a013414d86ad05362c3c47f419d83be06742a686b309f20dd46c1835b0469077e18980a0833f099447d419d814200fc17880250c062ef41e983b704ca1a3417e403f814200fc17880250a9a0674587819f05462ecc050854d0d661ad4440419f8142185427c81de833b028430a84f905e2009414d81de832f0f3443540e79166239450640bd83be221a050c6dd098e065c249857b0142179c427809500ca02f2050c0a1195a179c0ce884e81431534073854d0d621b74178802501422ef41e984c70a62) (ReplayFast.packedGroup 6 0x1b426a437185960b721aec35d05f50d9612b821e86bb0d940ce435b8bbe17ac31486311c410d666dd8243195d0d5e66b82431bb507fe0d981fe8467022c1194313887a1cac3a9831286a7130c6ca420f891e083a003c007181d0d3e00386de8533001c14c413f800e04fa137c00704dd0cee003848c865b001c1a7401f800e007a193c00713710c860038c58863f001c31e41db800e076a18dc00718890c66003885c862f001c4c84313800e13f2188c00714fd0c2e0038a868603001c52442ff800e2a3a17ec00713290bee003888a85e7001c44442f1800e2662177c00713750bae00388f485d3001c4d742e7800e214a161c00712910aee003893e856b001c49642b1800e23ba157c00712a90a8e00389808527001c44e428f800e25fa13cc00711ad09660038a96828f43ac0a380b7016209e417a81b884ab053432c84b6844714bc7278072843b1a3c348805683c30afc15d881e83870dec80c41a7805606720c4c52b043900fe1258024805700ac0c481a7007e001c15a41a7800e123413188d9000e1c6c6058a98805700ac167818880570624504848f04e22f9c4c385e7005629c20c4c00703862a3c0c4822304aa070c0f09085034d078654a835d11aa398c3ca86b70f0224620e1c0070312070c0f08a988387001c12a82230386096416189bd0cb627b212cc00706ba0a3c0ecc00711b1070e345822306ba062435581d90386398c3c487950d6e137c3c08293212e421421182588527139448641d983b20956549825503122a6a12ac0070446062412a8a96851f398c3ca86b70f02246a12ac8dd1cc6137c3c481c30d16095484b90851136096636c835d073a279c50e8eb90cd20a4a12ac35d11ba398c3ca86b70f022472111c007140e07860c4848f1ead009e1e4852707421e041e280270e5906260c481dd800e1dd424641d985aa22820e2ca9309ca29c20d3c2c313d106264db84e51351041e0038995137642644d7407380460fc408380730a8e14bc3558556827332a46d3846f1ae5031e0d381c480e7041c6588073036a430474f852f00460fc47af80cb0272117c06387970a76317403290f10c2606220e2c5ad1bee19fc71441a78c8619e42d686851bf101ce01183f1038e041c2a3852f0d1a3d7c74f84550a36126486083c100e60a3c331845f032101ce08383c100e6064474f852f00460fc422f8f5e80e7041c860857921e2008c1f885470a5e32c41e08e9f038e1a347af80cb08aa146c24c87330272008c1f885470c2609cc063828500da01cc0c4c2ab18f9041e065810682f7001c3728a4082a3107426c4107800e2efc10f40e7800e29b203cc07912ee19244a340798c8e192c4a540559b86087a011c0070046439c03c84df02a1008e011805506060aba02ac02300aa039c06581c481cf008c40b405593ee008e011830303b20ac411190890256041c02a8189074e192426f8a1d122a0b841aa82fb0f4d015618190d70c1e0dac33081890c92137c545897902f626c2011c1d900aa008c07381dd034e19a44808a2504b20b3c50e8ecf133d039e0ee80e7034f12fc0ee81798ce6000202ac17903ba0ac40d386ab00aa136c48f4055873a150c02a41a783b2069c0f087e705b224720f0c32d144a0b6440d417983ba039c25f8673056220840f082a3142205e448341e1a18209520bcc35505c205e439241dd856207640ee81e10d261aac3308c3883bb0f5c84b852f2182051c0ee90eb0d560dfc2ab8509096a3d6c2d1865f1d0a2f3a0f0c1e10562425c26f891483c30b9c1ae839d03c220ec630872d1c7e2c1c53e41e185ce032c0f042e784aa430452a42b1800e12fc158834e85bf001c54c42dd800e260a160c00712350ac6319822c846b001c4de422d800e2c7c10f41d983b208b487389c5045a076411a830321ce0abe26f8a00846b08b40ec82350582439c4fb4263800e281a12bc00700f1054600381511061086e0038a2083b3076412b810704c6086c39189d684c7086c160826304ad0a8e35584230cc2161c717426383b2425c25f8673020e14f212fc007163d095e25f800718b2095c358421b90221c540ec821f020e20820ecc1d9078e086c1ae823505820d0c4f38ecf18f108d60ec82351d9e200a12cc5230b35095e319834e845f001c5eb41d9845e095c181825901960c0c26f81d884b3137c545425798fa3b3c12ac4df148d08be1178303046b137c41a422f89be20747678c7c845b001c10d86930b1d08a600389ec843f001c41c421b84361cdc38c821b8436032c10f883d13860adc4f8421f843e088e3538472843f001c18184df150d086e06587fe842b001c53d419d800e29420c2c68d030a06720f7ca09059625320f6c0c51d49078616c82cf1009076616889b0833f217c0b9c2d11119001e00387d2801b0ae442f4007801a05cc003419d876e0da40f781f305c6401418086d082e7138430a414384ca0ec4752832b05d504260698109170d03fe16282d105ae2482073c669142502b620d86f900da07b2013c0e70e5d0036003854d001a099405684f5146a29c416a896e801b13d40068521000e03fc76689dd14e2009c48685bb14b5009e50c89dd08c203cc26e867314d208bc4b78669004d03fe27a8a35018327741618a70815b0ec447d81d880a30da407f400d801a02b4003854d033a1aa4024cebd070e)) (q (ReplayFast.packedGroup 6 0xf4c29481ad1dc200f485c850d0bba0f8c0368463159612ca036cf610ce603ac25885e7018d018601d8152807b0f4c030812f1ce2033c24781131dc200f4377806d034e071c0de8649137e261410483611ab5071e2928f8c837b261c1b08dc5041227020d3c48f00da3d8433081a3130e0d846e282510bce37da0d1c6490c962a22097c12f06d60184067848f2186044c46e8e6303461e4c7b086c707be077c442412f80c2033c1e98ee11535033e03083d31dc200f4067852b091e06f419c83330342003c0d38645025d06f603080cf07a63b84738812e819f01841e98ee1007a123c0678e7103163c140e3418b891e14ac7af40cf80c2123c29590c307a63b8401e833906d60ccc0d0800f034e19140de818b1ec2068c06741c7831606f62df801106b5069e1e985c51e0a3a0c7428559043a0f8c30441a1854e09b4155418b8cde15ac20a85e106b5044e01e811306d60ce403086ef031609c4433894d09e628045d1848f1dfe3d842df866f0ad63a4a0c5c6ef031609944cb418b807a044c19c83d3054e003c15485c506661bbc4cb8613076209a2030c33b07a610b403081bd0315018616e833b0dde1aa4542806103161bbc19d86a9150a071c60b826280c30cec0d08061115100fe49582430f7500f601e833b03960b7a01ec03d007e0dac0d383d31dc2223a0d3c3d31dc200fc2f386ef0d96149433084e909f6299c3288225046d00fe01f86ef007a0dac0d381eb182e13ec4fd41eb891e3d8444381df89ca21e20e7c52d0675072e01e803f034e1bbc1b586930d5206f40e781a1038e2e8c6b38327182e0b2c17e41bd8d26308a0d6c48f0ab5069e37786930cc2179c36541a38dde0dac0d18883182e28020d1c4f30a56137c3678554807f00f41b590c3007e033e42284f311a100fe01e836b2186211401f80cf1ec2430c27488d4819f123c01f406d84263d6401c8118807f430c0ec403d87ae4184738803d03be22a201ecf33076a00fc54d803f022600f4799837f2116033c1eb837d0692058434c839b1ce229f44c389c1123a08241b085450c92398c3c4878f1c7e1c7c85f81ea807f1bbc7388f33076a0f5c089812f034601b43a487930d8e0f7c1658859091e00fa036c9330bae19241b0806c834739c41b88234825f270c165898882271bbc73889970dde07ba01ec1a3034e0f5c83086ef1e660df41da83b1068e0d2415286e1014e06b4089803d037a071c09782fd05962822097c35f1ab63494104812f1151071e18c82cb05e506f615182930586305c1734113821a092c17a8112835b123c08b8115006a043404a41a787ae42b20d1c29f1ec5068615182b505ce0a4c1618a05051d06562518312831b18040d0418b86760b7a0afc15f1f6105f60de897501ae250a0adcd5f1cfe315465a413382661114221842b199504ce387844908663822098cca70346351a096c501204d04468598832820713042618d5481cb399c35540e18ce6000406ec67512f902be859861b16c902b62c28f5e810314ac7b690b880b3151c13e40218042037402c867d0dfe02040ca834d00420f5402c867d015a039419d8103022e044c22e86a9198d020637f80e507aa0cec3548081066e0faa04dc33b0d51016619d86a90042306c0988132804300841a780e080430cec357829107b603940ad8e831d0a055413282a70bda1bec13880dd0206078c07b80c51d4e24e470d81111a3a38446798cdb00b2026c010812d015d056e3518155846a0b3c0ce40e181e60382096cffd0dad04463168e130c5a10d466f40e186761abc6d840dd8206062419d811108c212840be90ed04421abc1a780f301c2037424d82f5003a338c2c5843f1c0d04460c4812d06761aa40884133862e0b2c15d4131857e0ae415a4111950a02644a7801f022104b60c4812d0316069a096c18906761abc0fd801f0ce6044611785e71c5504263068a1a8207062407340ed8cd22862066c5d51cf101ee1ea83b107ca072413f818c80eb05dc09e90da80df042c088406d9afe3a446be406b962e01bc7d04061859609e2020c52705f100462b38570801f072c00740038396000c007c0e301f20042001c38107a60f9400185f500820e4c0e5838107a60a441ee806104e20cac14480c902b62f7c007820300d601b403a829b04220c2403d8b4916aa2a9412186b90e161c5c16d862d1c8e2d6203dc30917be02a403d8f670bc61c1c4c3407b9c8e000c12285f50a32141c232847b0a2a12ec0e381c9019a03b409887dd113201ec3d040ed92e21fd44a888eb12ca01ec08440cd8bea141c1c086a510ae214442a86470c5a31a203ac32b0192000c2fa839307020a240e581c70a2a0a445fc86f7043205541bc84bb0b0201d4099862a80eb000c5a48b59154a18b4081807480c3000c2fa81c701da3a84004806b00c203341098c3d025a2bfc3f440ed839a07241b380ed0392072c0208b5f000617d41c981c707a601ac03080cd05522aa40d68503025a000c2fa85190a0e11b47b387a90fee1fa42fb87f8835b06b41218b8c835b072417382b1035a0aba1bccc3d06f200240074041871e0dac2f385e3008241c450a89868083179c2f1839307a60aa4538838f0bce0dac0e581cd00d63ed400e801100823e121c7c3d307020f921bccc3d0c2e09163d48ac5048a2ac21bac1cb0a1e14540e6801d0902) (ReplayFast.packedGroup 6 0x10e08885e703d61bec0338e57097e078c1a88e651ae2033c02180d083d707ac6ca81a31b1107be225828a81a3239c77f80d10fd507ae0d581d71b09061e84381858a02161483f856482f7372c0d18dc8829f151c096839101590446058808b011a06cc0da814e81030444040414fa17214242478f57025203e46858e8706dd04a6247855b21721424295808110661a7425b90b280b7151c02d90a281f704bc06688f081db03b47f580fb15f1043e08781290fde061440441298afe0b1449b410f92be15fc41d40fb836a06cc05880ed0a9207c41ed8b731fd503b62a481f1070a3fac046810f04a604b409440b786a6350a058c14f06d608b400bc2dd0676053c1b58369036a02c400b86ad016e04bc19d80ed1b563a440fd40ed8cc20c7c0768d38816f022c0da85c3016e073c0bd82c705d102de07d8fb28163053c1b58369036a061c0e280b706020bd401580b11f65061e0e781c50621053e0a7832c82a33a4477f414f83d6087c0f7836d0092404c19d808b05ba06cc0da814f0bce07fc0c3852502a23b7414141518a4a3d2c0a841ff8cc20c7c0fec735040107ee2498fc8830f124c25b84ff030d07be0f5821f067601820f5c1eb020f0b7402482c90469020e349804905fa398c041810683d7095c1b741e1a0fe2382013c43f004d077e2ec802683af10f4013407d80fa009a0eac47f004d073e27880268397111401341c789ce009a0e2c4e5004d06f62198026835710c401341a78856009a0d2c427004d068e21280268327112401341478886009a097c5db004d040e0818146824f04bc0934081891e02020a1c3d3028503063de80c080570f7401541898a6609520c2c2bd03c105e62cc8f0a82ef062401041738d9a0cea0b7c1231049016e2948547046e124c72185cb096a3b74004805a82d310dc013409f89260a5c7b88177013d059e13283b107a60e620a3cd51098a383a06ac1471075034606880d511c5034606880d31275030e065885f0f9e030c0b987da82c70b4442f415988aa2dea0a9c35b1075051e417860d102104de47386d2826704dc01341279bea18a46f74125824e049202ec05d0c3904c62de8026825f18c43138df0824f18c412041258d923672091c1cf0a5a0d9208ec005209e11445bd411387d220da03fc07f004d042e099802681cf008412c40d7850a009a051c0a308ed03067548072812b13ec013c0e7004e151c139402794d2042c0138113118e025453880c110523b3401e89a905722772060c0e721ae29cc53887e11d9a26a2013ca71004e20a416c8a34804f009c5398a35022602540158a7101ae06140604027946a1a4c013896e822702540898a350c66042c534411392de29a401384e910f243940114027812a0d8c5398a69004e24340739097021713a443c402787460f241c48543068621e41e28a6302de286408588c71816009a085c147004503b6131830b026a0762071d04f0629035e16782d5124d015608b8054812b05e40768a6880b7186c02d844d0959012606580491d9a042a03ac3b117f23a742ca809480930cec35480e300ea012410f407581c6087c1d8908d04520ec4371821b07620fac04c836d06a2423460d86e3070e0e1419d81d90582098c137821505be0eb429382e10c921c8406b872506160bfc03a8b131a1a0e1c21781132156070a089c0a900ba2c2c09586ed03a9038e06580f718360ec437180e28217087c12f80e302160bec27d80e68217118419640e383b20b0410d80e3043e042c114825704c60e9418d880703d21bd471f871d0f161cb473186db04b20b7c0ce83b505a208d41328e670c0e190c1448207218d042e162825881c7087c0698214819f066c67d8cfd1a0206d40ca8cf4817f068c50440bd86f60ab2052c0a50731029e19d821e80db058c10d40618d660c82021c55d0839003e132803d07a602f4867800f014e2c6a007c087017a433c1e9803d04ca1c0c73883b1004a4214030800f01c6157c1cc8127008606e4092833f0ada0662021c5dd0086075c1434061a0f209945c18b8918ea06e2012c18b004a09941e9806d00c2009405ece71007a0dcc062830480c3123c03080250bce433c04380890266143c08e80a7811a042c2f740959f2a1912030c3d3004a09940308ee10762433c01e8703031614a404385e7038a178c1cc843b092a18e406f80e30b21018601e827700c101b6106816880c342140c980bd02ce29c4030848f1a81018631786310c5235146a18e9d1a8d0096036848f1ec20094842803d00c2045c14e82a1083202542f38132812b064c05e813102ce324469e8d411caa34fa030c48f025a14a47b0803d210a01b41e9802506fe0f9413585fb03260dcc0fe82e5034a00740b480650bce04dc030406d891e3d841e9802506fe0f94135838d219e04b4036808b03fd01b65d18117053a10642f3813300c33bfc4b74025891e00f47b0867300da0f4c7709085004a433c329819305ca018405f80f9034a1dac08b40618a5204643b58061041e119c783801102b10096053806d0a5206b41e98ee1004a04b425b80950c4a197c41982ed1d0a0f8c03782ac814f01b41e98ee1014e06ac3b5806101f2083c5658f06814f3d8401e9085032601b41e990af06fa0a5204acacb1f9101b603680a707a61dac01b8069012901b6247811701c6046407c81230282)))) (q (q (ReplayFast.packedGroup 6 0x6e205ccd4d192a08f46a740a98df2035a00cc5471f6a00642b240a5814a146a000c673000220b406e408582222a4a03dc1ab1941007e295801e80db02fc6524061803e060c1b48185037d010627f85010081007e09185050d520f9c03082590bce007c6fd835d053201440aa406186ce0182020cf3f09a500fe09d803f02ea043417a8118807f0da4171870106f60d12010c02100da0b02008c7ab007d003e22884ae801b2234006887305aa2162006c88d00222194007800c8023003c42f887f05f6010444682d10fb6123c0d6802502e6220c7b9888f0022191c0ea80cd1f323862020c2fb0a06223c007885f10fe01043ed848f004a223444185f703aa191c0668e1f17863852020c19f001f010400780b88083003c17d852b01de010424780c5065e06a2020c0e91119003e17d820b111e17d4446800f08f20bec43f80c3108a0754066815e801f17d4020800f1091010613283b102020214064807b050d003e17d820b111e030c4228fb10f1238fc00787db04ca0eb41d8887f0a8a034c0f48afb03ca0ddc0cb80a902c20a6c07e814304560a1c4338645040e171402083510695040644681770fb6058c17d80ef07aa15243798e03039239c4198808702cd03be446817701d31f6c162886481730bec105888f018621141d88ea50b722fac05480c901721bd417b86f10f2a392c07e8101109207243088e0301de03a40b383311ce104060f687db032e24f443f40fd85f6082c447829b0c92219a07bc37b1ef902fe0eb8c9e8147028c68c81a71a2d028e0a381ab1a2901e6018803515e901d603a867f0cf2344203acd230d0a344a001c003020e01d4000810100b2028c05f8023178601e205fc10700b203b407b836d0062198405f80fc820301d400181170881028e00180ff020e0ec403a81570a8e028c1f2838b013d028e00180f7020e01d40ab8f6101da03c424982370a5200c40d88c8108ba12d203ac0030462041c07f867304723de42f28059014601d475b81010f0e0db41f080bf1b69040607f83b101da03dc73783e5017e00c407ec0f101f901d633990c91ec2124c03a85170821028e3d78a150bc6250203ac67309263d8429485470a3601d40ac8453038501d633984930a8e14a428d8f6100b208e47378f4d08a20eea001c00300ea1e1c03c85e5000101e633c867f1afd01d6083800307a63b8473785251f6e3a44011c0010cfe1dea001c023020e0f4c7708e6f052200c408083b104ca01d40ab85470a26028c3308003037200643838079027234b2001c3b104ca0f4c28981b118ea135c5c19073051a000c0b340a382020ec4132810707a639bc0ab85131ec204d40d881b3014504d61328ff90dee117414341018062041c1e98ee11cde04f40dc8101174604d40b585251f6e3ba40a88547013d05460838ee11cde14947db800101ee111c0a88674826b390c0ab4101827a00c408383d31dc239bc330813501da03dc65480fd02022c2c79c8cec827b00c4011810707a63b8473780f7036206cc0518661195203f40808b2719d9028e0d88031020e0f4c7708e6f027a052c0ab8547046e08e41468f4d174e028c07e41b38062041c1e98643026a055c2a38f61046e0eec85185cb08ba0c74640415781ee111c339800102220b5c33a4135820e3b8473780be8047041c1e98ee11cde03dc18187cf00464184330802f006204d405fc07905ae02fa09acca908ba009c6c64107820e097a011c02307e104be16e82d704b1028e29484932146028c28d412581ee168408740ff81fe04944c982c91281049615b82bd125d03b6076812512860b5c4f74125857a0b144c341178da6000415e8674822319a45124103921e0b4c16b82c9134503ee0f58045081d03b607b83db21c603960e2844681a3151c5bd40cf9fa219dc08b40b18a5e008c84383f080b717dc11a403180620db40da80b10366016c02c80e5019e073c50040cf816200c42f3805b019e03440ef805906da06d40d980e50cc2073c54686491b4d03962948e430926055c11b40d1819e06cc058803100b601641b681b521120dac1a880d1019a2624450894d12b2149c73190a70f1e04d4361897905021a22068c6431c8601e2067c987036602c4018836d00b6033c2a381e100620dac0d980b106da016c0678fb500b2179c0968493091e198405f8d7103f9033e02c85470bce428c33080bf130e04bc6d3405b819e00c4058894f1fa2179c0d9810301a22a4c02d897c81a3179c7e88103088d033e066812f038a25ea02dc2bf059627a400789b6806302c40d981b501da179c01880b1036606d404380fb173a34ac067805b038a245c47682d51209033e07d80cf1206244c16a88ea819f12942518da704923622021c585210d00c62f380d10076044474581b300863f440188111076607e40f18e65019e010c0e840cf81e6049447389ee8063034401d845b02223a2c072845d0a12033c145859d0dee084401840cf8ac2033a072c0d108b600ec745845d01ca413c0f740e58162010c068852b0aae06cc7e883b303f2117401d8e8b08b6101c072803103df0a2c06740e5895203941b4867281cb1bdc07280ce81a3179c0218fd103d5010e2f380b10a8e06cc0da814f030a421c021803b08b6044422e900f1d1617e425e840b209e12642b380cf03de1aaa067c7ed1dfe24bc49282d90fd1) (q (ReplayFast.packedGroup 6 0xe46ae80371a52012400f8055023636142c98d6b0476128c20280da80ab00c407d401380ba004c049404f9bc637b40ca8d328093017400980490bf2403a024c04900ba004c04e80311af101260bc805d002602743438d94807f13642df805d036d00f60d58de28057006c0e68e68804b006c0504017815e17f4055400b809e004c02e803d010200ac0258031004a01bc045801300ba106c00580a3007a182c00b803f0c162584034807708ea28ea01fc1d31e65005e01e860b0062009403782ab002e023410c90130ace3b1c1eb806a802f00ac0258031004a022c009805d0836002c01e860b007e005c02481030e7e03aa024c08b0026017420d804b00160154012803d005600c403780a30092433c0be403f80620234045846306b6031405a820502762da41d78a528057002c01e860b00620094037808b0026017420d8509011a00ac0f58165007e031405a80f9040a04ec6858b690e8e043405e90ca807f00f43058031004a01bc155801300ba00ac025808b018a02d401f8064801700f43058031004a01bc009808d0116002c79286c502360196155805d026d005e03281a7002d01966f281a31bd501260e2895a8017004c02e804b0116106c005403d8bce012c045801300ba106c0328031004a01bc025808b0026017401e81dd01e63a0c782827500920f5c125814480932dfc31d80e0807b00c4012806f0096012404580f3007a1aaa06fc61b018d00960258115004a037c045801300ba106c07985e700ca02060e287a480cb01940a381ab1c15019670681a71c2d0096009808b00aa012c08a80f5011a0204012806480d3049c03b824d1b9d019603480e700c900f6799803d16fe03da081c24d04b605ea002c1870009006600c800482033bbc00240d181a20012061c0c3000903a60a7800481cf04a4002408181020012012c0250009016602c8004819304b400240c1a10e0012044c089000902c62088004815f08dc002404f809e0012056c651000902ae1dd8004814f380c00240a19ebe0012041d0c9000901967ab800480c33d84002405d8a8e001202dc529000901562a48004809b1a9c002404b891e0012024c55b0009010e2ab80048083155400240358aa60012010c5510009006e2958004802f05a46f14013a1720012005c00b1b26068c6c3400b834e05a46c240079d5a1c4a002c041025e001402480a718450016114812f014e0b7c021800504c60104097821f2186076400b83df0dd238fc0324005809a0a643778035000a0134003804b219604bc05380f30d5201842b782ba800f04bc05380ab009a001a002c04d00920edc00b819b006a04bc10f800b0026006c0e6826700ba001402a81f7031e001e0798007002e096409780a7043e1aa40108d5680ab0a64026c041025e0132024c049025e087c020803d0086096402d812f043e005c01081d900aa029c403831b03ce1bd43c58fb105bd016e09780a7008210e40244055825e029c16f805b04b101361e980a7064501260268228802f012400b80cb0201012602a8017801a04bc05380411db2076401a81db008204bc10f8049014e028401e83d3015a0bbc1758edb05e20bf434583ad010619241e682e106aa1e2485387271c7e04ac13089ad002e05848748b88815b0dc412c40a1808208a4024804c81370f4471e900680cb1aec10a406184520afc12c4017825e087c0dd80170371015609790c3043d013616e82b30469010e01a82c0808304fc0ce4035825e039c10f402f82062014050883a803f010400f809b020d007e0208087005e00d40c185470aa6062c02180310be61ec48518565006e007c288804d018211742f381ea8087062c020802f0aa6021c01a8183037e06e41b4836b0bce01cc0218c7500aa3b7433686ca80ab06e42a3856501ae14442c5804c8087060c020802f037e0dac2a3803509260eec22d84510d56032407440418082062c1904041808243240834041805e060c02a84910162421c02181b9037e0104030866d18ea3b7202ac02f0306061c248402f805e156c190802f805e015402fc5e7021501560c1802f09b2015402f8031020e022c01e90030b6d017e35880558306053a017c183005e00c42f9402f83061bec017834b06d602b4358402f8cda3b74017831d00a900be0c1802f1ebe3d840dc806118e900d608c803521ae045c02f403580ca00d4355405f8232021c0c1805f0cc100d609a8119044601940c1869d0d3e04e409e80af024600d4878841d0ac902be01d80ae806b126c09a812315ae00d40ae8078827b060c0dc830d0bce3fa463a90f11dba035a09cc11900ca151c296869d0306124c11b90a30c9e19543368f3520fe1bec02b81bf089a38c419a81a101e504d60c5811882470464043818300bf0c3402f83fa82330194083833b03061ab4829803d06d616dc0df85250465019619090c900ca0da408c866080cb3e9c0c18186803f007c843818306d217cc26c866b0a7e019482986aa80cb06340b7405f8306151c1b485f309aa145428884d9030e052429f8ce5061e3e4c0f9836901e6017c1a0833d00ca08cc2d783e518f9017e59d8575070e1aac24e805e823314b484341178a8e060c1b58eef21023dc2083c107043d044612187fa821f043c16a883a8203055412c40fd812a02ea077c4c9212503a62a9822681930e040c840bf8df2) (ReplayFast.packedGroup 6 0x162c0ae401387660046000800c801f27041668a52800b0014035400780be025a002c00f000a1bdc029904e800b0014007805f0bce035c01c8031000e2bd2007c5e7000a003c008810b08ba035a008c00f00be001c03c400f800a003c00380310076040c01b400f81ae042c22d805f00020a2c01740098002020a002c6fb0bce001438380670072005a002c0090bce0014206805f001e004c04b400f801201da002c6fb1fa2424c37c800b00be00141d9400b800201aa002c061000a13140eb8193198900267cf805f00161bec00880090bea116c22b84630b3e15f40078047042e413c2c180d10b96007437c844700da007a007c6fb0016056c00784f7020a20ea004c00b0df6002400a815300fa1744010861f003a32ba010c6fb0016091c023904f128a00b40fd90930df201b42234015802a002c37d824708ba00848278047042e2514016874303863f240fd85090cee1be4223816d03ea071c0dc80ba8043005422e845100160ffc01486fb0022006c556828b09ee09ec0108419055601745bd851b0816132c1928c64804303fc41d82bf0ff9005637d800b0ace169c76e831d006601c415580210002029c07e4009801215a479740099cae002400a8fa500ba1bec00580110816015c1228b7a80430494087401f9bae090c2e8401d828e09742e8401780be024a007c15b0c3e18c41ac400b80be0272003c1af0005001605c84c519b2377411e8dd28007000c20680131fa1000e0028087001600040018021006a013c1d985e7016e07e40f58069000e00c40dd400788a2146c00783fc800703a42f38002800b0004002800b07663f446cd84c31a95000e7e881328003005c000800b01c900062f38003002e007400f80070dee0002001c01d0005001e1b68006803b179c00b836b037e026400e802102161084760809a803b007c1b581c10c661bbc02281bf023e0574255817f003a401c1c1802a8007179c00b805f1d82111c001806e803f179c06b80171d82007c1b585b70842026a00fc5e701ae005c20c80170ce6179c06b8ec10262012c079801f0006035467081111bbd007e06e808505ae044a00cc56b1d1d005e2f38059002e007c009840d00ba016c02984930eee04040d78c2e802f0134012804b1076008c1b680170dee0dac02c87fb0bae01242498019104d012633088131ba2093c66b4025809a008c1b680170dee0dac02c805d01120324330801900be204c0314017809a0124011805901ae0dac1b680170049018e11f87fa809b008c1b580028093008c1b5836d00b206c46268003004b1984098804b01ae3ed441d88130ff6175c1ab4023810e01740e081bf0302009402983af0276006c01580c10996008c06b838501c500960df81810382047c043805d080200940a58064804b05740228026804707040df8181027605241d78183010e008c02480de8047073402e80d70262132c2688035018e04840524007977a017c377800700060352003c05f0046199c003402386da017c59780f10132013437780f300a6008c31b808f1a1e1a1468f402386da026402680f300a637f434386851c4a2f0c716400786da008c003846101e2023c02c836d00a62f0c03a4007800e1bbc03140078dde001c0018112800f014c00f836d0132009401a805d01160ebc73783851cc20e2c59780f1009a2fdc02981bf0302001c28d84990cba0202045c08b01e60db433f8df481170db42e9802280c71e94334808502122732029c08b00a6053403180310075022e0298bcb0312116c0644063829a07041b686ab00c50196024809e807b019401e8ca480c7179c0a6805b0182022c01880bf00c5022e02d80c10bce39247e880639b5606ac6cd4053829a016c7628509008612e432c86ab0116053401881bb00c6014c6268b2f0dde0662045c14d189a06e42f380a8810713a40064081811e01d203bc5e7004d01be33983e900dd01860308193017101b60e5806d028e131464a403b80be070401d8af480c3324c0eb8c9480af11342278057082e0072029c05b0282125a014c029010201dc37d8d8b00c2376412186fb1bb2006c5d0805f03963854228807b1b5a014c37c8447098a354a029cba1097e017428d84cb1aa60ca4029870d0dce3ebc33c8d371fd2388a030cd8b005202045d085c11d5a002479280d108a20182040cc63184a166406c40778052330c7cf8cd480532e842e9819319862b2402f814719a61a0466e8fe9191e006c228807b0df636b465c8077097e017408e851b0052132c0b88c9680f7006c22880ee80ef111c37c84c5192d01be0378ccd03563362037c1bd0326383a036c1470396336202fc06f0096006c036805e80df002c035406d8096010402e80ce80d70254006406983562e5a01ec1bd1b2900de01e8036804f01b40c980271b1101960c9807a80ab017402d8090809f004c206801b003e124c2fd8101015a021c024403d807a068c6f3403d881a069401e401f8bce007c009840d03d5012602e8481099a00aa00fc03b0816186c0bc801f0026103411c8635018d00fe0308083092611440584037806e37b2009c0130092018c033801f007e07aa01bc1d71bc5004e02480310336004c01b81bb00aa013c6998d311f8e075c69a404f897e01942e9804f09a2065433d8de880cb179c6be40558062004c01b81bb00aa13447e3802280ab))) (q (q (ReplayFast.packedGroup 3 0x29d443d80cd173a01ec00f86cb00060052002c04f006e21ea000ca7d007228fc000800d12ea175c03f80050032001c66d4039804e29f2012c01b0049004e02f8012806f017c02a401781da005a004c0090b1900d602f8c6480672c1c00b403180be111a017cad3002d00b616b80168057034c00b402985a2005a013c2d9002d0096004804280470024020401f8012006c0208087007a009c265904a803b168400bc01700be007200bc00b002d005600f80148007000c18640218002030a00fc05f201a0004039400980be0174223800900be01740e283b2803b20ec16a87fa802f017c410400f80be003c41d40158372) (ReplayFast.packedGroup 2 0x2403b803506ea00fc30d4009800200ac2f38d00800b001446e8005005a2282003c3071381001600380cb0009001e04a8020800b003c01380b2800700740288a248003000400585350bce006c0118095038a073c018800500ee00f422e8451000603443af802f1551000e00d8023000a01dc2288009007a)) (q (ReplayFast.packedGroup 1 0x240198e3f0e5a00141d08011001a009429a8bf30b1228240018006801300240088a5280130044012800d0d5603340e28013009e00a44d28e6703c6) (ReplayFast.packedGroup 0 0x4a8001002e0032000c00100162424013891d0003025400480270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23720 : (runProg 6 (evenMask 217) (s23720,get4 s23720 0) p23720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4803 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5637 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u38 38),Z6502,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2777 102),Z7735,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z162,Z5036,Z162,Z162⟩,⟨Z1131,Z5841,Z1131,Z1131⟩,⟨Z2037,(R (R Z6716 u16 16) u80 80),Z2037,Z2037⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u24 Z365 24),(R (R Z5257 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1337,Z6084,Z1337,Z1337⟩,⟨(R u109 Z2314 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩,⟨⟨Z547,(R Z5410 u84 84),Z547,Z547⟩,⟨(R u93 Z1487 93),Z6280,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R (R Z7442 u16 16) u80 80),Z2522,Z2522⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4858 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z957,(R (R Z5701 u63 63) u127 127),Z957,Z957⟩,⟨(R Z1817 u103 103),Z6548,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2843,Z7833,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5958,Z1190,Z1190⟩,⟨(R u44 Z2150 44),(R (R Z6784 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3207⟩,⟨⟨(R u65 Z440 65),(R Z5313 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z6120,Z1368,Z1368⟩,⟨(R u45 Z2333 45),(R Z7169 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3569⟩,⟨⟨Z573,(R Z5454 u100 100),Z573,Z573⟩,⟨(R u29 Z1503 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4910,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z994 24),Z5733,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1834,Z6586,Z1834,Z1834⟩,Z2942⟩,⟨⟨Z287,(R (R Z5147 u63 63) u127 127),Z287,Z287⟩,⟨(R u24 Z1209 24),Z5998,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u44 Z2197 44),Z6842,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3328⟩,⟨⟨Z495,(R (R Z5336 u84 84) u120 120),Z495,Z495⟩,⟨Z1404,Z6170,Z1404,Z1404⟩,⟨(R u45 Z2386 45),(R (R Z7299 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z5505 u63 63) u120 120) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1536 93),Z6368,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2604 113),Z7498,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4969 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z5772 u100 100),Z1042,Z1042⟩,⟨(R u102 Z1967 102),Z6654,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2995 u124 124)⟩,⟨⟨Z331,(R Z5193 u84 84),Z331,Z331⟩,⟨(R u29 Z1255 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6879,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3385⟩,⟨⟨Z512,(R (R (R Z5372 u63 63) u84 84) u127 127),Z512,Z512⟩,⟨(R u60 Z1428 60),Z6220,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2491 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3765⟩,⟨⟨Z722,(R Z5560 u103 103),Z722,Z722⟩,⟨Z1639,Z6420,Z1639,Z1639⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7629 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(R Z4774 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4815,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R (R (R Z5649 u63 63) u120 120) u127 127),Z894,Z894⟩,⟨(R u102 Z1756 102),Z6516,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2782 u120 120),Z7770,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z167,(R Z5047 u120 120),Z167,Z167⟩,⟨(R Z1143 u88 88),(R Z5848 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2048,Z6734,Z2048,Z2048⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z375 u16 16),(R (R Z5267 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1347,Z6092,Z1347,Z1347⟩,⟨(R u109 Z2318 109),Z7082,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3500⟩,⟨⟨Z555,(R (R (R Z5417 u63 63) u84 84) u127 127),Z555,Z555⟩,⟨(R u93 Z1491 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R Z5709 u100 100) u103 103),Z979,Z979⟩,⟨Z1822,Z6556,Z1822,Z1822⟩,⟨(R u24 Z2850 24),Z7840,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z247,(R (R Z5101 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1196 u88 88),(R (R Z5970 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2170,(R (R Z6790 u16 16) u80 80),Z2170,Z2170⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z455,(R (R Z5319 u84 84) u103 103),Z455,Z455⟩,⟨Z1380,Z6136,Z1380,Z1380⟩,⟨(R u109 Z2356 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3594⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1508 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2575,(R (R Z7477 u16 16) u80 80),Z2575,Z2575⟩,(R (R Z4276 u84 84) u100 100)⟩⟩,⟨⟨⟨Z87,(R (R Z4936 u63 63) u127 127),Z87,Z87⟩,⟨Z998,Z5738,Z998,Z998⟩,⟨(R u44 Z1838 44),Z6594,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u102 Z292 102),(R (R Z5168 u103 103) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1213 24),Z6012,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2229,Z6848,Z2229,Z2229⟩,Z3339⟩,⟨⟨Z499,(R Z5347 u84 84),Z499,Z499⟩,⟨Z1409,Z6182,Z1409,Z1409⟩,⟨(R u109 Z2412 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5524 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6384,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),Z7525,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4991,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1973 102),Z6662,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u60 Z3009 60)⟩,⟨⟨Z343,(R (R Z5200 u84 84) u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),Z6050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z6938 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3451⟩,⟨⟨Z524,(R (R Z5377 u84 84) u100 100),Z524,Z524⟩,⟨Z1442,Z6238,Z1442,Z1442⟩,⟨(R u113 Z2507 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3799⟩,⟨⟨(R Z748 u16 16),(R (R Z5576 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1655 u80 80),Z6432,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z7695,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,(R Z4784 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4825 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z5661,Z927,Z927⟩,⟨Z1787,Z6524,Z1787,Z1787⟩,⟨Z2810,(R Z7786 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R Z189 u100 100),Z5068,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1148,(R Z5858 u120 120),Z1148,Z1148⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z6764 u16 16) u80 80),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z392,(R (R (R Z5291 u63 63) u103 103) u127 127),Z392,Z392⟩,⟨Z1353,Z6102,Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z7125,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506⟩,⟨⟨Z560,Z5426,Z560,Z560⟩,⟨(R u93 Z1495 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u84 84),(R (R Z5713 u100 100) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1826 44),Z6564,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u24 Z2859 24)⟩,⟨⟨Z275,(R (R Z5114 u63 63) u127 127),Z275,Z275⟩,⟨Z1200,Z5978,Z1200,Z1200⟩,⟨Z2182,Z6801,Z2182,Z2182⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z472,(R Z5325 u84 84),Z472,Z472⟩,⟨Z1389,Z6148,Z1389,Z1389⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7238,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3618⟩,⟨⟨Z594,(R (R Z5493 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1528 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4945 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),(R (R Z5746 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 Z1951 102),Z6608,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2979⟩,⟨⟨Z308,(R (R Z5177 u63 63) u127 127),Z308,Z308⟩,⟨(R u24 Z1217 24),Z6020,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,Z3357⟩,⟨⟨Z504,(R Z5356 u84 84),Z504,Z504⟩,⟨Z1413,Z6194,Z1413,Z1413⟩,⟨Z2469,Z7364,Z2469,Z2469⟩,Z3691⟩,⟨⟨(R Z694 u16 16),(R Z5534 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),Z6394,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,Z7554,Z2626,Z2626⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5008 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z1095,Z1095⟩,⟨Z1983,Z6676,Z1983,Z1983⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z350 u103 103),(R (R Z5204 u84 84) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,Z6062,Z1307,Z1307⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6965,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3458⟩,⟨⟨Z536,(R (R Z5390 u84 84) u103 103),Z536,Z536⟩,⟨(R Z1462 u124 124),Z6254,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2511 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3816⟩,⟨⟨(R Z773 u80 80),(R (R Z5586 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6440,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),Z7708,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4789 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4841 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6536,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7805,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5078 u84 84) u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u24 Z1158 24),(R (R Z5868 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2121 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5302 u63 63) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,(R (R Z6112 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2326 109),Z7146,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3550⟩,⟨⟨Z564,Z5449,Z564,Z564⟩,⟨(R u93 Z1499 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2551 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4897 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z990 24),(R Z5726 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1830,Z6578,Z1830,Z1830⟩,(R u113 Z2928 113)⟩,⟨⟨(R u102 Z283 102),Z5141,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1205 24),Z5990,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2186 u108 108),Z6813,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3319⟩,⟨⟨Z486,(R (R Z5330 u84 84) u100 100),Z486,Z486⟩,⟨Z1395,Z6156,Z1395,Z1395⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7291 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3633⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5499 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6352,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2590 49),Z7490,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 Z1961 102),Z6618,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2991⟩,⟨⟨Z321,(R (R Z5186 u63 63) u127 127),Z321,Z321⟩,⟨(R u24 Z1221 24),Z6030,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2239 u108 108),Z6872,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3373⟩,⟨⟨Z508,(R (R (R Z5362 u63 63) u84 84) u127 127),Z508,Z508⟩,⟨(R u60 Z1420 60),Z6210,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2485 u80 80),(R (R Z7398 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3759⟩,⟨⟨(R Z718 u80 80),(R (R Z5543 u100 100) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),Z6412,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2647,Z7618,Z2647,Z2647⟩,(R Z4747 u120 120)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5020 u63 63) u100 100) u127 127),Z158,Z158⟩,⟨(R u24 Z1108 24),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1999,Z6694,Z1999,Z1999⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z354,(R Z5225 u100 100),Z354,Z354⟩,⟨Z1329,Z6070,Z1329,Z1329⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7069 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3464⟩,⟨⟨Z543,(R (R (R Z5402 u63 63) u84 84) u127 127),Z543,Z543⟩,⟨(R u29 Z1483 29),Z6264,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2515 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3824⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5610 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2757 u38 38),Z7721,(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R Z4797 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4809 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5643 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z6504,Z1736,Z1736⟩,⟨Z2778,(R Z7740 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z164,(R (R Z5041 u63 63) u127 127),Z164,Z164⟩,⟨Z1138,(R (R Z5842 u63 63) u127 127),Z1138,Z1138⟩,⟨Z2038,Z6718,Z2038,Z2038⟩,(R u60 Z3067 60)⟩,⟨⟨Z366,Z5261,Z366,Z366⟩,⟨Z1343,Z6086,Z1343,Z1343⟩,⟨(R u109 Z2315 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩,⟨⟨Z548,(R (R (R Z5411 u63 63) u84 84) u127 127),Z548,Z548⟩,⟨(R u93 Z1488 93),Z6282,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4860 u100 100) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,(R Z5703 u120 120),Z959,Z959⟩,⟨Z1819,Z6550,Z1819,Z1819⟩,⟨(R u24 Z2844 24),Z7834,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z233 65),Z5096,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,Z5960,Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R (R Z6785 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3208⟩,⟨⟨(R u65 Z441 65),(R Z5315 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6130,Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z7170,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3572⟩,⟨⟨(R u44 Z574 44),(R Z5460 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1504 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4917 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z995 24),(R Z5734 u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z1835 44),Z6588,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2946⟩,⟨⟨(R u102 Z288 102),(R (R Z5149 u100 100) u103 103),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1210 24),Z6000,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2198 44),Z6843,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3333⟩,⟨⟨Z496,(R (R (R Z5339 u63 63) u84 84) u127 127),Z496,Z496⟩,⟨Z1406,(R (R Z6176 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u45 Z2395 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3642⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5508 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z6378,Z1553,Z1553⟩,⟨(R u113 Z2605 113),Z7516,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4971 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1969 102),Z6656,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2996 u124 124)⟩,⟨⟨Z332,(R Z5194 u84 84),Z332,Z332⟩,⟨(R u93 Z1281 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2249 44),(R Z6880 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3395⟩,⟨⟨Z518,(R (R (R Z5374 u84 84) u100 100) u103 103),Z518,Z518⟩,⟨(R u60 Z1431 60),Z6224,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2497 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3793⟩,⟨⟨Z724,(R (R Z5562 u103 103) u120 120),Z724,Z724⟩,⟨Z1645,Z6426,Z1645,Z1645⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7688,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,(R Z4776 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4816 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R (R Z5652 u63 63) u127 127),Z906,Z906⟩,⟨(R Z1762 u100 100),Z6518,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2787,Z7772,Z2787,Z2787⟩⟩,⟨⟨Z172,(R (R Z5050 u63 63) u127 127),Z172,Z172⟩,⟨(R Z1144 u88 88),(R (R (R Z5849 u63 63) u120 120) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2050,Z6735,Z2050,Z2050⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z380,(R Z5271 u100 100),Z380,Z380⟩,⟨Z1348,Z6094,Z1348,Z1348⟩,⟨(R u109 Z2319 109),Z7101,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3501⟩,⟨⟨Z556,Z5420,Z556,Z556⟩,⟨(R u93 Z1492 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4876 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z5710 u100 100),Z980,Z980⟩,⟨(R u44 Z1823 44),Z6558,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2852,(R Z7842 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z261,(R Z5105 u100 100),Z261,Z261⟩,⟨(R Z1197 u88 88),(R (R Z5972 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2171,(R (R Z6791 u16 16) u80 80),Z2171,Z2171⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z459,(R Z5321 u84 84),Z459,Z459⟩,⟨Z1382,Z6138,Z1382,Z1382⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3613⟩,⟨⟨(R u44 Z581 44),(R Z5482 u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1509 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4300 u84 84) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4939 u84 84),Z88,Z88⟩,⟨Z999,(R Z5739 u120 120),Z999,Z999⟩,⟨(R u45 Z1886 45),Z6596,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u102 Z293 102),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1214 24),Z6014,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2230,Z6850,Z2230,Z2230⟩,Z3351⟩,⟨⟨Z500,(R Z5350 u84 84),Z500,Z500⟩,⟨Z1410,Z6184,Z1410,Z1410⟩,⟨(R u109 Z2421 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3651⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5526,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),Z7533,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5001 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z5779 u100 100) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1974 102),Z6664,(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z3041⟩,⟨⟨Z347,(R Z5201 u84 84),Z347,Z347⟩,⟨(R u93 Z1293 93),Z6052,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2253 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3452⟩,⟨⟨Z525,(R (R (R Z5378 u84 84) u100 100) u120 120),Z525,Z525⟩,⟨Z1445,Z6240,Z1445,Z1445⟩,⟨(R u113 Z2508 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩,⟨⟨Z750,(R Z5577 u120 120),Z750,Z750⟩,⟨(R (R Z1656 u80 80) u88 88),Z6434,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z7697,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4785 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R (R Z5662 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1788,Z6528,Z1788,Z1788⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7790 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5072 u63 63) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 Z1149 24),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2110 109),Z6769,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3158⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5294 u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,Z6106,Z1354,Z1354⟩,⟨(R u109 Z2323 109),Z7126,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3545⟩,⟨⟨Z561,(R Z5427 u120 120),Z561,Z561⟩,⟨(R u93 Z1496 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4887,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R Z5715 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1827 44),(R Z6566 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2861 u64 64)⟩,⟨⟨Z276,Z5127,Z276,Z276⟩,⟨(R u24 Z1202 24),Z5980,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2183 u108 108),Z6803,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z475,(R (R (R Z5326 u63 63) u84 84) u127 127),Z475,Z475⟩,⟨Z1390,Z6150,Z1390,Z1390⟩,⟨(R u109 Z2361 109),Z7239,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3619⟩,⟨⟨Z599,(R Z5495 u120 120),Z599,Z599⟩,⟨(R u93 Z1529 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2587 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4353 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4947 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1003,Z1003⟩,⟨(R u102 Z1953 102),Z6612,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2982⟩,⟨⟨Z309,(R Z5179 u120 120),Z309,Z309⟩,⟨(R u24 Z1218 24),Z6022,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2236 u108 108),Z6858,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3359⟩,⟨⟨Z505,(R Z5357 u84 84),Z505,Z505⟩,⟨Z1414,Z6196,Z1414,Z1414⟩,⟨Z2475,Z7383,Z2475,Z2475⟩,Z3726⟩,⟨⟨(R Z695 u16 16),Z5537,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),(R Z6398 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,Z7555,Z2628,Z2628⟩,(R Z4741 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5011 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1096 24),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1984,Z6680,Z1984,Z1984⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,Z6064,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z7026 u64 64),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3460⟩,⟨⟨Z539,(R (R (R Z5393 u84 84) u103 103) u120 120),Z539,Z539⟩,⟨(R (R Z1463 u84 84) u124 124),Z6258,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2512 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3818⟩,⟨⟨(R Z774 u80 80),Z5601,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6442,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,Z7710,Z2731,Z2731⟩,(R (R Z4791 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4848 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R (R Z5686 u63 63) u103 103) u127 127),Z934,Z934⟩,⟨(R (R Z1813 u100 100) u103 103),Z6538,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7806,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5081 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3183⟩,⟨⟨Z406,(R (R Z5306 u63 63) u127 127),Z406,Z406⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨(R u109 Z2328 109),(R Z7151 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3563⟩,⟨⟨Z565,(R Z5450 u120 120),Z565,Z565⟩,⟨Z1500,(R (R Z6318 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2552 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4900 u63 63) u120 120) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R (R Z5728 u103 103) u120 120),Z991,Z991⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,(R u113 Z2933 113)⟩,⟨⟨Z284,Z5142,Z284,Z284⟩,⟨(R u24 Z1206 24),Z5992,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2187,Z6815,Z2187,Z2187⟩,Z3320⟩,⟨⟨Z488,(R (R Z5332 u84 84) u103 103),Z488,Z488⟩,⟨Z1396,Z6158,Z1396,Z1396⟩,⟨(R u109 Z2365 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3635⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5501,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z6358,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),Z7495,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4558 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4959,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1007 24),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 Z1962 102),Z6620,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2992⟩,⟨⟨Z323,(R Z5188 u120 120),Z323,Z323⟩,⟨(R u24 Z1223 24),Z6034,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2240 u108 108),(R Z6873 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3375⟩,⟨⟨Z509,(R Z5367 u84 84),Z509,Z509⟩,⟨(R u60 Z1422 60),Z6212,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7400 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3762⟩,⟨⟨(R Z719 u80 80),(R Z5545 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),Z6414,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 Z2648 60),Z7620,(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z5029 u103 103),Z159,Z159⟩,⟨(R u24 Z1111 24),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,Z6696,Z2030,Z2030⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u24 Z356 24),(R Z5227 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1330,Z6078,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z7071 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3467⟩,⟨⟨Z544,(R (R Z5404 u84 84) u120 120),Z544,Z544⟩,⟨(R u93 Z1484 93),Z6270,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2768 102),(R Z7722 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩,(R (R (R Z4798 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4812 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5645,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u38 38),Z6510,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2779 102),Z7742,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z165,(R Z5043 u120 120),Z165,Z165⟩,⟨Z1140,Z5845,Z1140,Z1140⟩,⟨Z2039,Z6725,Z2039,Z2039⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u24 Z369 24),Z5262,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1344,Z6088,Z1344,Z1344⟩,⟨(R u109 Z2316 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3496⟩,⟨⟨Z551,(R (R Z5413 u84 84) u120 120),Z551,Z551⟩,⟨(R u93 Z1489 93),Z6284,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4861 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R (R (R Z5704 u63 63) u120 120) u127 127),Z960,Z960⟩,⟨(R u44 Z1820 44),Z6552,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2846,Z7838,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z239 65),(R Z5098 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,Z5962,Z1193,Z1193⟩,⟨(R u44 Z2152 44),(R (R Z6787 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3209⟩,⟨⟨(R u65 Z446 65),(R Z5316 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z6132,Z1374,Z1374⟩,⟨(R u45 Z2336 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3575⟩,⟨⟨(R u44 Z575 44),(R (R Z5463 u63 63) u127 127),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1506 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4265 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4920 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z996 24),Z5736,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1836 44),Z6590,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u102 Z289 102),(R (R Z5153 u100 100) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1211 24),Z6006,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u44 Z2199 44),Z6846,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3335⟩,⟨⟨Z497,(R (R Z5342 u84 84) u100 100),Z497,Z497⟩,⟨Z1407,Z6178,Z1407,Z1407⟩,⟨(R u45 Z2397 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3644⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5520 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z6380,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),Z7519,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4978 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z5775 u100 100) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1971 102),Z6658,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z2998 u124 124)⟩,⟨⟨Z334,(R Z5196 u84 84),Z334,Z334⟩,⟨(R u93 Z1286 93),Z6046,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z6886 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3417⟩,⟨⟨Z519,(R (R Z5375 u84 84) u100 100),Z519,Z519⟩,⟨(R u60 Z1432 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2505 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3794⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6428,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7689,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R Z4780 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4818 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z5655 u103 103),Z907,Z907⟩,⟨Z1765,Z6520,Z1765,Z1765⟩,⟨Z2797,Z7783,Z2797,Z2797⟩⟩,⟨⟨Z178,(R (R (R Z5053 u63 63) u120 120) u127 127),Z178,Z178⟩,⟨(R Z1145 u88 88),(R (R Z5852 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2053 u38 38),Z6742,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z383,(R (R (R Z5276 u63 63) u100 100) u127 127),Z383,Z383⟩,⟨Z1349,Z6096,Z1349,Z1349⟩,⟨(R u109 Z2320 109),(R Z7106 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3503⟩,⟨⟨Z557,(R Z5421 u100 100),Z557,Z557⟩,⟨(R u93 Z1493 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4879 u103 103) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,(R Z5711 u100 100),Z981,Z981⟩,⟨Z1824,Z6560,Z1824,Z1824⟩,⟨(R u24 Z2853 24),Z7849,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z268,Z5108,Z268,Z268⟩,⟨(R Z1198 u88 88),Z5974,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2179,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2179,Z2179⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z460,(R Z5322 u84 84),Z460,Z460⟩,⟨Z1383,Z6140,Z1383,Z1383⟩,⟨(R u109 Z2358 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3614⟩,⟨⟨(R u44 Z585 44),(R Z5483 u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1510 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2577 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R (R Z4310 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4941 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),(R (R Z5742 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6598 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z2965⟩,⟨⟨Z294,Z5172,Z294,Z294⟩,⟨(R u24 Z1215 24),Z6016,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2231,Z6854,Z2231,Z2231⟩,Z3352⟩,⟨⟨Z501,(R (R (R Z5351 u63 63) u84 84) u127 127),Z501,Z501⟩,⟨Z1411,Z6190,Z1411,Z1411⟩,⟨Z2435,Z7314,Z2435,Z2435⟩,Z3682⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5531 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z6388,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),Z7552,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5004 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1975 102),Z6666,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3045⟩,⟨⟨(R Z348 u103 103),(R Z5202 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),Z6058,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z6943 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3454⟩,⟨⟨Z528,(R (R Z5380 u84 84) u100 100),Z528,Z528⟩,⟨Z1451,Z6242,Z1451,Z1451⟩,⟨(R u113 Z2509 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3811⟩,⟨⟨(R Z771 u80 80),(R (R Z5580 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6436,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),Z7699,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4787 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4836,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z5666 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,(R Z6530 u64 64),Z1789,Z1789⟩,⟨(R (R Z2835 u120 120) u127 127),Z7803,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z5073 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u24 Z1154 24),(R (R Z5862 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2115 109),Z6773,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5297 u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,Z6108,Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z7137,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3546⟩,⟨⟨Z562,Z5438,Z562,Z562⟩,⟨(R u93 Z1497 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4888 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,Z6570,Z1828,Z1828⟩,(R u49 Z2895 49)⟩,⟨⟨(R u102 Z277 102),Z5136,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1203 24),Z5986,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2184 u108 108),Z6810,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3317⟩,⟨⟨Z478,(R Z5328 u84 84),Z478,Z478⟩,⟨Z1393,Z6152,Z1393,Z1393⟩,⟨(R u109 Z2362 109),Z7242,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3620⟩,⟨⟨Z605,Z5497,Z605,Z605⟩,⟨(R u93 Z1530 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4948 u84 84) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,(R (R Z5752 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u102 Z1954 102),Z6614,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2989⟩,⟨⟨Z310,(R (R Z5182 u63 63) u127 127),Z310,Z310⟩,⟨(R u24 Z1219 24),Z6024,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2237 u108 108),Z6869,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3366⟩,⟨⟨Z506,(R Z5358 u84 84),Z506,Z506⟩,⟨(R u60 Z1417 60),Z6198,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7386,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3756⟩,⟨⟨Z696,(R Z5538 u120 120),Z696,Z696⟩,⟨(R u93 Z1582 93),Z6408,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2645 60),Z7582,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4743 u103 103)⟩⟩,⟨⟨⟨Z139,(R Z5015 u100 100),Z139,Z139⟩,⟨(R u24 Z1106 24),(R (R Z5819 u103 103) u120 120),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1987,Z6690,Z1987,Z1987⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z352 u103 103),Z5217,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z6066,Z1322,Z1322⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z7038 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3462⟩,⟨⟨Z541,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z541,Z541⟩,⟨(R (R Z1464 u84 84) u124 124),Z6260,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2513 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3821⟩,⟨⟨Z776,Z5606,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6444,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,Z7719,Z2734,Z2734⟩,(R Z4792 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4852,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z5692 u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1814 u100 100) u103 103),Z6540,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7808,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z218,(R Z5083 u84 84),Z218,Z218⟩,⟨Z1186,Z5954,Z1186,Z1186⟩,⟨Z2133,(R (R Z6782 u16 16) u80 80),Z2133,Z2133⟩,Z3195⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6116,Z1359,Z1359⟩,⟨(R u45 Z2330 45),(R Z7162 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564⟩,⟨⟨Z567,Z5452,Z567,Z567⟩,⟨(R u29 Z1501 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4903 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R Z5730 u103 103),Z992,Z992⟩,⟨(R u44 Z1832 44),Z6582,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2934 113)⟩,⟨⟨Z285,(R Z5144 u120 120),Z285,Z285⟩,⟨(R u24 Z1207 24),Z5994,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2188 u108 108),Z6839,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3323⟩,⟨⟨Z489,(R Z5334 u84 84),Z489,Z489⟩,⟨Z1401,Z6162,Z1401,Z1401⟩,⟨(R u45 Z2383 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3637⟩,⟨⟨(R Z615 u108 108),(R (R Z5502 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1534 93),Z6362,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2602 113),Z7496,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4560 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4961,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1008 24),(R Z5768 u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 Z1963 102),Z6622,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2993 u124 124)⟩,⟨⟨Z328,(R (R (R Z5189 u63 63) u120 120) u127 127),Z328,Z328⟩,⟨(R u24 Z1224 24),Z6036,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2241,Z6875,Z2241,Z2241⟩,Z3382⟩,⟨⟨Z510,(R Z5368 u84 84),Z510,Z510⟩,⟨(R u60 Z1426 60),Z6216,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7402 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3763⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,⟨Z2651,Z7621,Z2651,Z2651⟩,(R Z4752 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z5032 u103 103) u120 120),Z160,Z160⟩,⟨Z1114,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1114,Z1114⟩,⟨Z2035,(R Z6698 u64 64),Z2035,Z2035⟩,(R u60 Z3061 60)⟩,⟨⟨(R u24 Z359 24),(R (R Z5234 u63 63) u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1335,Z6080,Z1335,Z1335⟩,⟨(R u44 Z2264 44),(R (R Z7072 u16 16) u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3488⟩,⟨⟨Z545,(R (R (R Z5407 u63 63) u84 84) u127 127),Z545,Z545⟩,⟨(R u93 Z1485 93),Z6272,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6498,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2769,Z7728,Z2769,Z2769⟩,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R (R Z5646 u63 63) u127 127),Z883,Z883⟩,⟨(R u102 Z1755 102),Z6512,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2780 102),(R Z7765 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z166,(R (R Z5046 u63 63) u127 127),Z166,Z166⟩,⟨(R Z1142 u88 88),(R (R Z5846 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,(R (R Z6733 u16 16) u80 80),Z2047,Z2047⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u24 Z372 24),Z5266,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1345,Z6090,Z1345,Z1345⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩,⟨⟨Z554,(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),Z554,Z554⟩,⟨(R u93 Z1490 93),Z6286,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4864 u100 100) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,(R (R Z5707 u63 63) u127 127),Z962,Z962⟩,⟨Z1821,Z6554,Z1821,Z1821⟩,⟨(R u24 Z2847 24),(R Z7839 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z244,Z5100,Z244,Z244⟩,⟨(R Z1195 u88 88),Z5968,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,(R (R Z6789 u16 16) u80 80),Z2156,Z2156⟩,Z3306⟩,⟨⟨(R u65 Z452 65),(R (R Z5317 u84 84) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,Z6134,Z1377,Z1377⟩,⟨(R u45 Z2339 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3589⟩,⟨⟨Z579,(R (R Z5469 u100 100) u120 120),Z579,Z579⟩,⟨(R u29 Z1507 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4274 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4929 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R Z5737 u63 63) u127 127),Z997,Z997⟩,⟨Z1837,Z6592,Z1837,Z1837⟩,(R u60 Z2958 60)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1212 24),Z6008,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2209,(R Z6847 u64 64),Z2209,Z2209⟩,Z3337⟩,⟨⟨Z498,(R Z5345 u84 84),Z498,Z498⟩,⟨Z1408,Z6180,Z1408,Z1408⟩,⟨(R u109 Z2409 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3645⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5522 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z6382,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),Z7522,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4990 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z5777 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1972 102),Z6660,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2999⟩,⟨⟨Z340,(R (R Z5198 u84 84) u100 100),Z340,Z340⟩,⟨(R u93 Z1287 93),Z6048,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2251 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3427⟩,⟨⟨Z522,(R (R Z5376 u84 84) u100 100),Z522,Z522⟩,⟨Z1440,(R (R Z6236 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u113 Z2506 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3795⟩,⟨⟨(R Z747 u16 16),(R (R Z5571 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1654 u88 88),Z6430,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z7691,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5659 u120 120),Z926,Z926⟩,⟨Z1770,Z6522,Z1770,Z1770⟩,⟨Z2803,Z7785,Z2803,Z2803⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z5056 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1147 u88 88),(R (R Z5856 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z2071 102),Z6759,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z386,(R (R Z5288 u103 103) u120 120),Z386,Z386⟩,⟨Z1352,(R Z6098 u64 64),Z1352,Z1352⟩,⟨(R u109 Z2321 109),Z7124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3505⟩,⟨⟨Z559,Z5424,Z559,Z559⟩,⟨(R u93 Z1494 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u84 84),(R Z5712 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,Z6562,Z1825,Z1825⟩,⟨(R u24 Z2856 24),(R Z7852 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z270 u38 38),(R Z5111 u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1199 u88 88),Z5976,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,Z6800,Z2180,Z2180⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z471,(R (R Z5323 u84 84) u120 120),Z471,Z471⟩,⟨Z1388,Z6146,Z1388,Z1388⟩,⟨(R u109 Z2359 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3615⟩,⟨⟨Z593,Z5489,Z593,Z593⟩,⟨(R u93 Z1527 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2578 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4942 u84 84) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),(R Z5743 u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6606,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,Z2978⟩,⟨⟨Z300,(R Z5174 u120 120),Z300,Z300⟩,⟨(R u24 Z1216 24),Z6018,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2232,(R Z6855 u64 64),Z2232,Z2232⟩,Z3353⟩,⟨⟨Z502,(R (R Z5355 u84 84) u103 103),Z502,Z502⟩,⟨Z1412,Z6192,Z1412,Z1412⟩,⟨(R (R Z2459 u16 16) u64 64),Z7326,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3684⟩,⟨⟨Z671,(R Z5532 u100 100),Z671,Z671⟩,⟨(R u29 Z1567 29),Z6390,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2617 113),Z7553,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5005,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R (R Z5784 u100 100) u120 120),Z1091,Z1091⟩,⟨(R u102 Z1976 102),Z6668,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z349 u103 103),(R Z5203 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,Z6060,Z1304,Z1304⟩,⟨(R u44 Z2255 44),(R (R Z6944 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3456⟩,⟨⟨Z531,(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),Z531,Z531⟩,⟨(R (R Z1461 u84 84) u124 124),Z6244,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2510 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3813⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6438,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2713 113),Z7706,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4788 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4837 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),(R (R Z5668 u100 100) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1811,Z6534,Z1811,Z1811⟩,⟨(R (R Z2836 u103 103) u120 120),Z7804,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z5075 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u24 Z1155 24),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2116 109),Z6774,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5299 u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,(R (R Z6110 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z7139,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3547⟩,⟨⟨Z563,(R (R Z5442 u63 63) u127 127),Z563,Z563⟩,⟨(R u93 Z1498 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4893 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R Z5725 u103 103),Z988,Z988⟩,⟨(R u44 Z1829 44),Z6572,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u102 Z282 102),(R Z5140 u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1204 24),Z5988,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2185 u108 108),Z6812,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3318⟩,⟨⟨Z483,(R Z5329 u84 84),Z483,Z483⟩,⟨Z1394,Z6154,Z1394,Z1394⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7278,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3632⟩,⟨⟨(R Z612 u80 80),(R (R Z5498 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6350,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4950 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z5762 u100 100) u103 103),Z1005,Z1005⟩,⟨(R u102 Z1956 102),Z6616,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2990⟩,⟨⟨Z320,(R Z5183 u120 120),Z320,Z320⟩,⟨(R u24 Z1220 24),(R Z6026 u64 64),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R Z2238 u108 108),Z6871,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3372⟩,⟨⟨Z507,(R (R Z5359 u84 84) u120 120),Z507,Z507⟩,⟨Z1418,Z6200,Z1418,Z1418⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7394 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3758⟩,⟨⟨Z714,(R (R Z5541 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1590 93),Z6410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2646 60),Z7606,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z4744⟩⟩,⟨⟨⟨Z141,(R (R Z5017 u100 100) u120 120),Z141,Z141⟩,⟨(R u24 Z1107 24),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1996,Z6692,Z1996,Z1996⟩,(R u60 Z3054 60)⟩,⟨⟨Z353,Z5223,Z353,Z353⟩,⟨Z1327,Z6068,Z1327,Z1327⟩,⟨(R u44 Z2260 44),(R (R Z7068 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3463⟩,⟨⟨Z542,(R Z5401 u84 84),Z542,Z542⟩,⟨(R u29 Z1473 29),Z6262,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5607 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6446 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2749,Z7720,Z2749,Z2749⟩,(R (R Z4795 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4855 u120 120),Z35,Z35⟩,⟨Z941,(R (R Z5697 u63 63) u127 127),Z941,Z941⟩,⟨(R Z1815 u100 100),Z6546,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2841,Z7809,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5084 u84 84) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z5956,Z1187,Z1187⟩,⟨Z2136,(R (R Z6783 u16 16) u80 80),Z2136,Z2136⟩,Z3197⟩,⟨⟨(R u65 Z434 65),(R (R Z5312 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6118,Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z7167,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩,⟨⟨(R u44 Z569 44),(R (R Z5453 u63 63) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1502 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4905 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R (R Z5731 u63 63) u103 103) u127 127),Z993,Z993⟩,⟨(R u44 Z1833 44),Z6584,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u102 Z286 102),Z5146,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1208 24),Z5996,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,Z3325⟩,⟨⟨Z491,(R Z5335 u84 84),Z491,Z491⟩,⟨Z1402,Z6164,Z1402,Z1402⟩,⟨(R u45 Z2384 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3639⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5504 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),Z6366,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),Z7497,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4574 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4965 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,(R (R Z5770 u100 100) u120 120),Z1009,Z1009⟩,⟨(R u102 Z1966 102),Z6624,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2994 u124 124)⟩,⟨⟨Z329,(R (R Z5192 u63 63) u127 127),Z329,Z329⟩,⟨(R u24 Z1226 24),Z6038,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6877 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3384⟩,⟨⟨Z511,(R (R Z5369 u84 84) u120 120),Z511,Z511⟩,⟨Z1427,Z6218,Z1427,Z1427⟩,⟨(R u49 Z2490 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3764⟩,⟨⟨(R Z721 u80 80),(R Z5559 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6418,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7628,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5035 u63 63) u103 103) u127 127),Z161,Z161⟩,⟨Z1128,Z5838,Z1128,Z1128⟩,⟨Z2036,Z6704,Z2036,Z2036⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u24 Z363 24),(R Z5248 u100 100),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1336,Z6082,Z1336,Z1336⟩,⟨(R u109 Z2313 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3489⟩,⟨⟨Z546,(R (R Z5408 u84 84) u120 120),Z546,Z546⟩,⟨(R u93 Z1486 93),Z6278,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5633,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z6500,Z1712,Z1712⟩,⟨(R u102 Z2770 102),Z7730,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23720 ok23720)
