import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s30631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 7674728341350577111096) (lf 90117)) (node (lf 1044936279962468488) (lf 8264961087021922041886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 1135017065582559304) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812293645844612) (lf 918826688060915747) (lf 8707908146763358076998) (lf 900812293645844612)) (node (lf 101716973740197) (lf 92366493564968) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1130531059885998102) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 972859988789952534) (lf 16577896691) (lf 16577896691))) (node (node (lf 1482901) (lf 1135006073083625524) (lf 1482901) (lf 1482901)) (node (lf 105565532897448) (lf 7379517380278345973806) (lf 105565532897448) (lf 105565532897448)) (node (lf 8191327264458147414166) (lf 140754334302278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224555201) (lf 936849882931986464) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6509830175) (lf 1135019269370642508) (lf 6509830175) (lf 6509830175)) (node (lf 141300197744825) (lf 9298167918430513791028) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 7305649318299359805448) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 118758396592166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3416479) (lf 9076770962947600744504) (lf 872488965)) (node (lf 11068532865973856059404) (lf 918821190637289502) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906181) (lf 138546787516494) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 17181032462) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 878307491996762156) (lf 1153049061915164752) (lf 11610988677)) (node (lf 65424767508503) (lf 7379508371979579588652) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 140754334023716) (lf 14027432137) (lf 14027432137)) (node (lf 974951) (lf 127553416003606) (lf 974951) (lf 974951))) (node (node (lf 963857191810515078) (lf 100066497790006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 7896107279136445759534) (lf 1564851) (lf 1564851)) (node (lf 14564384969) (lf 1130534363923857512) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 1071965570347876384) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 123152819290179) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 7896125297933001785398) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 114361557975096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 783715955963707422) (lf 7969930296323065118788) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 7895981175048344272936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980235) (lf 1130534357481406472) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 1153003977911222292) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 1135001672419401772) (lf 1153052362060709992) (lf 11745222795)) (node (lf 135802505322663) (lf 7527136367765052981292) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564237461) (lf 16846094424) (lf 14564237461) (lf 14564237461)) (node (lf 7986913369) (lf 9076689879462610255894) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972959253) (lf 1008913531800387648) (lf 5972959253) (lf 5972959253)) (node (lf 1581245) (lf 9298167915131978907694) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 666607513789169672) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 140753058463776) (lf 3490079) (lf 3490079))) (node (node (lf 100616656707719) (lf 756691606333358110) (lf 100616656707719) (lf 100616656707719)) (node (lf 98530627489893313900199942) (lf 7896107289032050409536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 8560181037701221892104) (lf 6778560549) (lf 6778560549)) (node (lf 3277139) (lf 118760544075846) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 1008895937332641822) (lf 1153051260133146692) (lf 13355786375)) (node (lf 3691421747) (lf 864783492666884136) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130504671472320532) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 7231952420594004721684) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13959790728) (lf 819754099167117364) (lf 13959790728) (lf 13959790728)) (node (lf 466999) (lf 963864884029276204) (lf 466999) (lf 466999)) (node (lf 103367511432038939215151126) (lf 1130538758749208632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1098968476816801824) (lf 2072701) (lf 2072701))) (node (node (lf 1212556) (lf 109958679560259) (lf 1212556) (lf 1212556)) (node (lf 4228243487) (lf 8265042163909842763828) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 8559964864919107715080) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 135250937036836) (lf 3457325) (lf 3457325))) (node (node (lf 57727112224777) (lf 7895990176750040891422) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1008911877164236864) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1153040260990173192) (lf 7986864231) (lf 7986864231)) (node (lf 3473761) (lf 135254426697816) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8560181064089500958776) (lf 1204357)) (node (lf 11745468587) (lf 7527136360068471586846) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1135019264605536332) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161833) (lf 7969885229540465754124) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624254603) (lf 963862685005930536) (lf 9003074066341757288518) (lf 13624254603)) (node (lf 134702859493557) (lf 9298122875837170237480) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412361) (lf 1130538756467507222) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679221) (lf 140747554947094) (lf 7852679221) (lf 7852679221))) (node (node (lf 3691241495) (lf 900827140072210486) (lf 3691241495) (lf 3691241495)) (node (lf 499755) (lf 8264961095818015064110) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 1107986671322202144) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 123158389325902) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 864791189248278582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 7305658325498614562824) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506497) (lf 7674674288259443916838) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 9003074058645175894072) (lf 2483134469)) (node (lf 130303739125901) (lf 9298077834343338311710) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 1135030259722092640) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 7674728318260832927758) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 918841537910636588) (lf 1153052360450097232) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 8264952087519248678956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 17181098006) (lf 7986896983) (lf 7986896983))) (node (node (lf 2214780949) (lf 900825483422752832) (lf 2214780949) (lf 2214780949)) (node (lf 2056371) (lf 918829986730311726) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 1130534364192292972) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1044949469739221024) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 1135030264486920288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 963870381587415094) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (node (lf 3375437) (lf 130854232637496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543577607) (lf 864780749256523806) (lf 9002947964452679057476) (lf 1543577607)) (node (lf 96218744414351) (lf 783718699374067752) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 972858889278324756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911371) (lf 864786790262095907) (lf 1153056760509939822) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 864785693971841068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118761350267028) (lf 16846323828) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986683961) (lf 8781623039076013375510) (lf 7986683961) (lf 7986683961))) (node (node (lf 3825475593) (lf 1135012670153392192) (lf 3825475593) (lf 3825475593)) (node (lf 16980091061) (lf 7527091336166825705524) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 6789068426640514777096) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941))) (node (node (lf 8486285992611741450374) (lf 7379472335485979164702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 918839882334961728) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1153030365385375752) (lf 15638241445) (lf 15638241445)) (node (lf 3424599) (lf 135253218738246) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 86868935335966) (lf 7969930297422576746566) (lf 11208417415)) (node (lf 12148170899) (lf 900812289685913640) (lf 12148170899) (lf 12148170899)) (node (lf 1062963875027697860) (lf 1130531059751780372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407344877742) (lf 7305793440084505690132) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 8265105209906579554348) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 972885277557686299) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585126035516) (lf 12348489760) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1302559) (lf 112155421147171) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 7896125296833490157620) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 738665108095631368) (lf 14967038111) (lf 14967038111)) (node (lf 3522863) (lf 9076626836764408348708) (lf 3522863) (lf 3522863))) (node (node (lf 92919941079177) (lf 6715425577628246376478) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745223) (lf 8265060189303468556360) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 9003074032256896827400) (lf 7986798631) (lf 7986798631)) (node (lf 3162467) (lf 135255500439656) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 7969930289725995352120) (lf 1335431)) (node (lf 15772016811) (lf 864777997390446622) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 1008918474234003532) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 9529720846) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217674757) (lf 1008913530189774888) (lf 9076897071433748742214) (lf 42334217674757)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 138001863180320) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549875) (lf 8560027923010472411158) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488019) (lf 963870381587218467) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 7527136368864564609070) (lf 516123) (lf 516123)) (node (lf 6510288983) (lf 1130531064315183192) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 972885277557686304) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 138546787237955) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 9298023804341949300790) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 9002947947960004640806) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 1153056756886061112) (lf 4630814725)) (node (lf 846771849111306380) (lf 1134993975838097438) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 16845438984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 8781587005880947834894) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 963864889196724268) (lf 8781695132953935151192) (lf 25840603750411)) (node (lf 135802102669491) (lf 7379517379178834346028) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 1130534359494672422) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 8781478923887937257494) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2214780937) (lf 918841539252813888) (lf 2214780937) (lf 2214780937)) (node (lf 4362575925) (lf 9298077843139431333934) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1108016358136594459) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 140751447654432) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 6346436652957855711262) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963909) (lf 8265105215404137693238) (lf 13758963909) (lf 13758963909)) (node (lf 7852597349) (lf 7969876220142187741192) (lf 7852597349) (lf 7852597349)) (node (lf 3490125) (lf 108864805060676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 8707836088069808390212) (lf 2617368583)) (node (lf 131403384938639) (lf 7084360464600666636328) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 1130531059214909452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026924173) (lf 95668451000366) (lf 14026924173) (lf 14026924173)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 1153051257046138902) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573028833030750228) (lf 918844288233209928) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8781316786604770230280) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 107763145932836) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 8264916051025648255006) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 9298077853035035983936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 9002947931467330224136) (lf 16443547845) (lf 16443547845)) (node (lf 3391835) (lf 129756331606096) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 774711505823563816) (lf 9076734941847163109446) (lf 1122313)) (node (lf 1482805) (lf 9298059825442386935848) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 1130538756333289492) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 9076734914359372414996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 963869287243235380) (lf 1220629) (lf 1220629)) (node (lf 466985) (lf 9298167914032467279916) (lf 466985) (lf 466985)) (node (lf 135804250415303) (lf 1130537660042870852) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975676) (lf 14496235552) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614550798350) (lf 1008918477656555596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 963869282075787316) (lf 12819226783) (lf 12819226783)) (node (lf 53332287299617) (lf 882780298318970888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 8560181053094384680996) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402121) (lf 810734799580200990) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 1008916274136858696) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9395503116) (lf 15638257863) (lf 15638257863)) (node (lf 3342691) (lf 135255768875116) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 9076734934150581715000) (lf 1597579)) (node (lf 59926403915789) (lf 7896107270340352737310) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 117655261069390) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 107761669537806) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11610988683) (lf 810742501865848876) (lf 9076770976141740277840) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 7895990184446622285868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220488) (lf 138004682096672) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980549813) (lf 107762206408726) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532423) (lf 1008906383028650038) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 864786793483468846) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 1108004263508508699) (lf 6510288969) (lf 6510288969)) (node (lf 3416479) (lf 936857579513495584) (lf 3416479) (lf 3416479))) (node (node (lf 29140078338053) (lf 117655261069347) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 8265042165009354391606) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 1153040263003439142) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 756694358199435294) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 1062952877763625100) (lf 1134993975838375966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443753096) (lf 1130517864806744072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 9076870019049658892302) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593097067773902854) (lf 1008913530458210348) (lf 1153052360986968152) (lf 9961593097067773902854)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564352149) (lf 16845832248) (lf 14564352149) (lf 14564352149)) (node (lf 1112522164304265398) (lf 7674737329858134196246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972877321) (lf 963875879145463872) (lf 5972877321) (lf 5972877321)) (node (lf 8389107765) (lf 1135002771931119662) (lf 8389107765) (lf 8389107765)) (node (lf 12765570287955020955674) (lf 1130538762775740532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3359007) (lf 1098997064119549984) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 7379454321087469649950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9298167919530025418806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 9076680864566774104072) (lf 7315693637) (lf 7315693637)) (node (lf 3539279) (lf 129755526299716) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 86866653634590) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 1071961176664260750) (lf 7379517376979811090472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114897932) (lf 16845488142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076637231) (lf 118757188632596) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 114358739894408) (lf 1008913530592428078) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543159) (lf 7896125292435443646508) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003847) (lf 1130531062167699512) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693417238545760312) (lf 828752495148040224) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 221203) (lf 963880277192015939) (lf 221203) (lf 221203)) (node (lf 532543) (lf 864790092018352180) (lf 532543) (lf 532543)) (node (lf 6376054863) (lf 82472499068936) (lf 6376054863) (lf 6376054863)) (node (lf 3457321) (lf 127554355527716) (lf 3457321) (lf 3457321))) (node (node (lf 57728185999399) (lf 7084333437505344225310) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1135012667535769664) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 8707836055084459556872) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 17181573200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004103) (lf 864783498371137576) (lf 8781623065464292442182) (lf 13490004103)) (node (lf 93089501971846011145191444) (lf 918826690477129768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465414) (lf 1130504671606538262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662138960) (lf 10066591766) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1220755) (lf 1008905279020490804) (lf 1220755) (lf 1220755)) (node (lf 106115288703145) (lf 8264952088618760306734) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068487) (lf 1130522267014070342) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014640652350) (lf 16509747232) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 122058542669974) (lf 112157702848579) (lf 122058542669974) (lf 122058542669974)) (node (lf 11806208975238779568160) (lf 8265105214304626065460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12986944728738332016672) (lf 1062924286098145288) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391803) (lf 1153040262869221412) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160329) (lf 7084369466302363254814) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 963880278936961096) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015)) (node (lf 3309929) (lf 135256305746036) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 8560172056890246201400) (lf 77978150488493595035746308)) (node (lf 1044936279962452104) (lf 819742001116659742) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485877828) (lf 963882476215320652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 918826693899681832) (lf 8781695123058330501190) (lf 1006739467)) (node (lf 134702591025331) (lf 1134999473396236328) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523156041) (lf 1130533258909286422) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 1044917583901622294) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1135006070465912884) (lf 1237015) (lf 1237015)) (node (lf 105565532881064) (lf 7527091332868290822190) (lf 105565532881064) (lf 105565532881064)) (node (lf 9076798002144061571222) (lf 1130522267685158992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249042656) (lf 972878680487821344) (lf 17249042656) (lf 17249042656))) (node (node (lf 53330676293663) (lf 117653516173379) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197728441) (lf 1135006070466281524) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345441489) (lf 7969732104954111623176) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 127554489745446) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1153040264211398712) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 7896125284738862252062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 1008923971792142422) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355938164705535279146) (lf 7674674275065304383502) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13758472325) (lf 900814488306475052) (lf 9003074071839315427408) (lf 13758472325)) (node (lf 65424633258023) (lf 7527082324569524437036) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206733) (lf 16845684774) (lf 15101206733) (lf 15101206733)) (node (lf 974935) (lf 129752439291926) (lf 974935) (lf 974935))) (node (node (lf 963870386419851410) (lf 100063074869302) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 8265042160611307880494) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 1130537662458789992) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211529) (lf 1107994367903711264) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 123158389456992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 7305739390291907379208) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 118759604551736) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 810737553727979550) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 8264916056523206393896) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1053954476615417994) (lf 1130537656016338952) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598572) (lf 9932374036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 1135014320024813612) (lf 1153055660595642472) (lf 10671480967)) (node (lf 135801968320663) (lf 864785691690139692) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449493) (lf 16846225512) (lf 16443449493) (lf 16443449493)) (node (lf 7986913337) (lf 7969930271034297679894) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825377289) (lf 105564055928896) (lf 3825377289) (lf 3825377289)) (node (lf 16980123837) (lf 1135002771931398190) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 6051198663690790535176) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 140753326932000) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 6420241643651337650206) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8707754990291166740488) (lf 15906709733) (lf 15906709733)) (node (lf 3342675) (lf 127556637229126) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134610055) (lf 1008893184392585246) (lf 1153052359644790852) (lf 10134610055)) (node (lf 3557187603) (lf 7896071247040891846696) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 1130511268542185492) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 7305739396888977145876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 864790095440904244) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 1008900880974069804) (lf 4362543157) (lf 4362543157)) (node (lf 103367511405016791359471638) (lf 140754334187576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436585663037532) (lf 1107975676205760544) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1540244) (lf 109964249923656) (lf 1540244) (lf 1540244)) (node (lf 516143) (lf 900818889037381684) (lf 516143) (lf 516143)) (node (lf 778271) (lf 8707538817509052563464) (lf 778271) (lf 778271)) (node (lf 3359023) (lf 17181212708) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999369) (lf 8264925058224903012382) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 9298167925027583557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 8707908112678497615880) (lf 7449927751) (lf 7449927751)) (node (lf 3490145) (lf 17181638744) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 8707755016679445807160) (lf 1597573)) (node (lf 11611234443) (lf 864777995108745246) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 8265105227498765598796) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1153040261258608652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 1008898681950502947) (lf 1153051260267364422) (lf 13624270987)) (node (lf 101716973625493) (lf 1008898683024703528) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 140754333909014) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329415221) (lf 90170020102166) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838725143) (lf 918834384642531382) (lf 5838725143) (lf 5838725143)) (node (lf 499739) (lf 819750797209681966) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 1130537660848177232) (lf 1777753) (lf 1777753)) (node (lf 17248813248) (lf 140749836845088) (lf 17248813248) (lf 17248813248))) (node (node (lf 352291) (lf 10939662414) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 7896071254737473241142) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589619408) (lf 7674593206973476683784) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522881) (lf 7674728331454972461094) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 1153051259327840312) (lf 4630618117)) (node (lf 130304812884133) (lf 963857187447881758) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 1130481580922486792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1153029266276384782) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988677) (lf 94568939372588) (lf 9076897076931306881104) (lf 11610988677)) (node (lf 93696104703966975552176150) (lf 810742498443296812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12470512451469747699730) (lf 1130522264866586662) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896951) (lf 7674674279463350894614) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675913) (lf 900827140743299136) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 7896125293534955274286) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 1130537662727225452) (lf 761939) (lf 761939)) (node (lf 3211535) (lf 1062963868517138464) (lf 3211535) (lf 3211535))) (node (node (lf 8412526037914533249156) (lf 138549404860528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 1008906378532208694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8781478916191355863048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 134152767569976) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 864777994370547742) (lf 9076734940747651481668) (lf 2617319431)) (node (lf 131403384971431) (lf 7895990182247599030312) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 1130494775330652172) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 1044916484389994516) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96217938911367) (lf 864786796906020910) (lf 1153056760912593012) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 9298023798844391161900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134154915823764) (lf 16509747227) (lf 134154915823764) (lf 134154915823764)) (node (lf 7852597337) (lf 9076770944255903072278) (lf 7852597337) (lf 7852597337))) (node (node (lf 5972959241) (lf 1135012667535679552) (lf 5972959241) (lf 5972959241)) (node (lf 1548461) (lf 8264961099116549947444) (lf 1548461) (lf 1548461)) (node (lf 8389402717) (lf 7674512142180183867400) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 6789149506826970382372) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 7527046288075924013086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 7896125303430559924288) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 7969930263337716285448) (lf 16443613413) (lf 16443613413)) (node (lf 3490135) (lf 17181491270) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 1134996726899245086) (lf 8560226107782356140102) (lf 13355901063)) (node (lf 12282388627) (lf 7896107275837910876200) (lf 12282388627) (lf 12282388627)) (node (lf 936861435992506508) (lf 1130533258775068692) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946281) (lf 1153029266679037972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 918833290969448500) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 963864885774172204) (lf 466997) (lf 466997)) (node (lf 119311441748119) (lf 1130522266879852612) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088509751603462204) (lf 13153894432) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 18144022421519) (lf 112155421147203) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 8265060178308352278580) (lf 12953575583) (lf 12953575583)) (node (lf 123160269340830) (lf 747672307484590088) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375413) (lf 8707745998485074772004) (lf 3375413) (lf 3375413))) (node (node (lf 128104447402149) (lf 7084360459103108497438) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964745) (lf 918844282663174216) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1153051256106614792) (lf 6912794663) (lf 6912794663)) (node (lf 3195235) (lf 17181769832) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 8707800052675719594040) (lf 1597575)) (node (lf 8633859947400709554314) (lf 9298023791147809767454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9298167931624653324364) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 891790796242812942) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1207006482449645572) (lf 92369916395560) (lf 1153056757825585222) (lf 1207006482449645572)) (node (lf 6936804533563976614036) (lf 7379481350381815316524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 138001997414432) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576181) (lf 91269531746326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 963870386754863158) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 864786791201767470) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 1130533263338471512) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 1044942872669356064) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 138551552344142) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 7527172402059630149686) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 108860778528776) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 9076734924254977064998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 1062952877763674276) (lf 963857189192777758) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 1130504670667014152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 1153040261392826382) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43432789794827) (lf 963864884029186092) (lf 9076843038133824847960) (lf 43432789794827)) (node (lf 105015777091751) (lf 7527091331768779194412) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309182611) (lf 1130537658029604902) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259798) (lf 9076626829067826954262) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825475607) (lf 105564055650368) (lf 3825475607) (lf 3825475607)) (node (lf 4362575917) (lf 963865983540903982) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 1130538762373087342) (lf 778267) (lf 778267)) (node (lf 3424537) (lf 1044953867785797664) (lf 3424537) (lf 3424537))) (node (node (lf 30239724199943) (lf 6420223629252828135454) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495621) (lf 963870383332311094) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 8560172030501967134728) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 114362363281476) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 918823944785068062) (lf 9002983993249698086980) (lf 4764852231)) (node (lf 855780147877691534) (lf 7896017203845363302440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827885064449117683724) (lf 1130533258238197772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856700463) (lf 107762072190996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14026924169) (lf 95662746656814) (lf 14026924169) (lf 14026924169)) (node (lf 35737953558581) (lf 900814490990870572) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 1130512370469748792) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 1153052356557783062) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573028833030750216) (lf 109962102161480) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 4362592311) (lf 864790089736650804) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 1153002877594271752) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 108862657576996) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 774706004842872862) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 963875879145553984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 9076734907762302648328) (lf 16443547813) (lf 16443547813)) (node (lf 3473755) (lf 130855843250256) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4899282953) (lf 783718705078321192) (lf 1153035867104346182) (lf 4899282953)) (node (lf 64324987412517) (lf 918826688195428392) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523106831) (lf 140754333892628) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 8560262109091584475156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556941829) (lf 963869282075697204) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719541) (lf 1135001672419770412) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1130538759554515012) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910140) (lf 15570108448) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86441664369572064459407374) (lf 1008918473160097859) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864796144030826654) (lf 1008905279020580916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517712) (lf 891787497707929608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 8707755005684329529380) (lf 3408183) (lf 3408183))) (node (node (lf 101716168319113) (lf 7896017198347805163550) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 109958679609416) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 828739301008474124) (lf 15638257831) (lf 15638257831)) (node (lf 3178857) (lf 17181802604) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 8560262128882793775160) (lf 1335443)) (node (lf 11068316684945203691532) (lf 8265042151815214858270) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013061) (lf 1135024762163740750) (lf 119311039013061) (lf 119311039013061)) (node (lf 1049465172316979368) (lf 108861181181966) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758472331) (lf 819749701120606252) (lf 8707908152260916215888) (lf 13758472331)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078771784) (lf 17181925408) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1135041812513980596) (lf 108861718052886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782210711) (lf 1008906378532118582) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 9298023799943902789678) (lf 1548467) (lf 1548467)) (node (lf 794713) (lf 1130538760896692312) (lf 794713) (lf 794713)) (node (lf 3449251) (lf 972886377069330464) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 117655261069379) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 900819988549009462) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 8707908129171172032550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 774708756708950046) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 1433647) (lf 7084324435803647606824) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1130522262853320712) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 675621310113693716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863866925062) (lf 94568939651116) (lf 8781713156148537688168) (lf 9961593105863866925062)) (node (lf 100617327796375) (lf 819749697698054188) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161584277) (lf 16845930564) (lf 14161584277) (lf 14161584277)) (node (lf 135805122822326) (lf 7969885235038023893014) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5973155863) (lf 963877535526600768) (lf 5973155863) (lf 5973155863)) (node (lf 8389107757) (lf 963865985285799982) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 140754334679156) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 140751984590880) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120685952352403462) (lf 7527028273677414498334) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1135007169977909302) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1153029265873731592) (lf 7315693605) (lf 7315693605)) (node (lf 3178833) (lf 130855037943876) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 107212987547678) (lf 9076843027138708570180) (lf 9597689991)) (node (lf 1071961176664227982) (lf 7896026211044618059816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082829) (lf 1130485979774369812) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 129752305074196) (lf 7449927727) (lf 7449927727))) (node (node (lf 114358739894408) (lf 95668451278894) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543159) (lf 8265060173910305767468) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 891802890870751264) (lf 2072827) (lf 2072827))) (node (node (lf 221195) (lf 963880284506996808) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 9298023803242437673012) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 6789077433839769534472) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 129753378816036) (lf 3375405) (lf 3375405))) (node (node (lf 57727112241161) (lf 7379481342685233922078) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 8781623031379431981064) (lf 7986815079) (lf 7986815079)) (node (lf 3375457) (lf 127557845188696) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520453) (lf 878307491728326696) (lf 9002983994349209714758) (lf 11342520453)) (node (lf 93091568025198314593337380) (lf 9298077839840896450600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 1130511268676403222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792527921232) (lf 828744798566613014) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12147925139) (lf 1008913530995081268) (lf 12147925139) (lf 12147925139)) (node (lf 864792845495992488) (lf 810743597954924590) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122609976533143) (lf 1130531063107223622) (lf 122609976533143) (lf 122609976533143)) (node (lf 210014640521278) (lf 2097184) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 122058542669966) (lf 112163273179212) (lf 122058542669966) (lf 122058542669966)) (node (lf 1441187619047702560) (lf 963869283820683316) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12986944727638820388896) (lf 1071931485487104008) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440955) (lf 9076843009546522525732) (lf 3440955) (lf 3440955))) (node (node (lf 828755251310133384) (lf 7379517371482252951582) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333810761) (lf 9298122893429356281928) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 101164465455116) (lf 16577781959) (lf 16577781959)) (node (lf 3391851) (lf 17181868148) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 1106053) (lf 3441009) (lf 8707746009480191049784) (lf 1106053)) (node (lf 1400875) (lf 9297978755151535980574) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 1008918473160114252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7584161895) (lf 17181016076) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 918841537642201128) (lf 9076843028238220197958) (lf 9597722763)) (node (lf 134702322573461) (lf 8265105207707556298792) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412365) (lf 1130534358420930582) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 1071939182068498454) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563219) (lf 864791188510081078) (lf 2080563219) (lf 2080563219)) (node (lf 516157) (lf 819750794927980590) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 1130531063778312272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249042624) (lf 1044936275599491104) (lf 17249042624) (lf 17249042624))) (node (node (lf 6510092321) (lf 117660831105102) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304824) (lf 7379562420672666271798) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958062288) (lf 8707601867903835865096) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440961) (lf 135251071254566) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 1153049060304551992) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 8265060166213724373022) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 9298167937122211463254) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8781478919489890746382) (lf 16040960235) (lf 16040960235))) (node (node (lf 1417357) (lf 900827139401121836) (lf 1153051260938453072) (lf 1417357)) (node (lf 65424633159703) (lf 810742496161595436) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 1130504672680280102) (lf 15101206729) (lf 15101206729)) (node (lf 974903) (lf 130851950936086) (lf 974903) (lf 974903))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 900815590502498350) (lf 2056383) (lf 2056383)) (node (lf 15101272265) (lf 1130538761970434152) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 140750776483872) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 1135030262339436640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505150469) (lf 918834387058524214) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283)) (node (lf 3490121) (lf 127555697705016) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 810734798842003486) (lf 8707800059272789360708) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 774711502401011752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 828743699054985236) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 810743601377476654) (lf 1153056760107286632) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443285653) (lf 16846258284) (lf 16443285653) (lf 16443285653)) (node (lf 7986815065) (lf 9076734915458884042774) (lf 7986815065) (lf 7986815065))) (node (node (lf 5972860937) (lf 105560633008192) (lf 5972860937) (lf 5972860937)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 6124985639985762959368) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 140753461166112) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 6715389548831227346974) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 900825486107148352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 9002902895471056437256) (lf 16443580645) (lf 16443580645)) (node (lf 3359063) (lf 129755660517446) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 1153055658179723332) (lf 11208351879)) (node (lf 7717953587) (lf 8265006128515753967656) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323533) (lf 1130512368053829652) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935598) (lf 7674674278363839266836) (lf 16040935598) (lf 16040935598))) (node (node (lf 10134659219) (lf 864790088998453300) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 94565516820524) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215052822) (lf 1130512371275055172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711436585663037500) (lf 11140382752) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1540236) (lf 1135017065582231619) (lf 1540236) (lf 1540236)) (node (lf 516127) (lf 9298059832039456702516) (lf 516127) (lf 516127)) (node (lf 15101321431) (lf 8781325793804024987656) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 7305739405685070168100) (lf 3457327) (lf 3457327))) (node (node (lf 10920940896786378440740) (lf 783713204097630238) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 1135012667536048192) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1153049057083326472) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 9076689898154307928120) (lf 1138823)) (node (lf 15772000427) (lf 7896071241543333707806) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 963882477960216652) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 82472901722126) (lf 7047028777) (lf 7047028777))) (node (node (lf 909820592747806859) (lf 1008898686447255592) (lf 9076870049835984470086) (lf 909820592747806859)) (node (lf 134702591025317) (lf 9298167911833444024360) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 262171) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566517) (lf 6789140491931134230550) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838921751) (lf 100066497511478) (lf 5838921751) (lf 5838921751)) (node (lf 516147) (lf 9297978763947629002798) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 1130538760359821392) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 891820483057057824) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 417827) (lf 7516831811) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 8265006136212335362102) (lf 140750441922744) (lf 140750441922744)) (node (lf 106994141370981130044981282) (lf 7969741112153366380552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 1153052358839484472) (lf 2483200005)) (node (lf 130303739076749) (lf 1008893184392675358) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1130485978969063432) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 8707754993589701623822) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758734477) (lf 94563235029036) (lf 1153056758496673872) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 9297969755648862617644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761491) (lf 1130531060959739942) (lf 1761491) (lf 1761491)) (node (lf 7986667575) (lf 7969822184643240591382) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825393685) (lf 918839888039215168) (lf 3825393685) (lf 3825393685)) (node (lf 1126004373065187498) (lf 8265060175009817395246) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761931) (lf 140754334613612) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 1071971067906097184) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 138546787516483) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 100063074959414) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 135252279214136) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764803079) (lf 878307491057238046) (lf 1153035866970128452) (lf 4764803079)) (node (lf 105015105872015) (lf 8264925063722461151272) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 16845471756) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1062930883167911956) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 900827139535339566) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 7527172396562072010796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154513055892) (lf 16846340214) (lf 134154513055892) (lf 134154513055892)) (node (lf 7852597305) (lf 9076843001849941131286) (lf 7852597305) (lf 7852597305))) (node (node (lf 5973155873) (lf 1135014321366990912) (lf 5973155873) (lf 5973155873)) (node (lf 16980091053) (lf 819754095744565300) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 7969660047360073564168) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 7969741127546529169444) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 774706002561171486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 8265060184905422045248) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933)) (node (lf 3539287) (lf 118761215164496) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 1134993975838007326) (lf 8707800060372300988486) (lf 13356032135)) (node (lf 16308953267) (lf 8265042157312772997160) (lf 16308953267) (lf 16308953267)) (node (lf 1062963875027697804) (lf 1130534358286712852) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856946257) (lf 7969885233938512265236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 918833285130903604) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 9298122878036193493036) (lf 4362543145) (lf 4362543145)) (node (lf 122610110881991) (lf 1130531062973005892) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 13288128544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664234464075638292494) (lf 112163272900684) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 918833287546896436) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 9127067656) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1153029267752779812) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335497) (lf 7379508364282998194206) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1153052355618258952) (lf 16040927463) (lf 16040927463)) (node (lf 3260771) (lf 130857722298476) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 8781587028970692018232) (lf 1204363)) (node (lf 1417261) (lf 7527172388865490616350) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 1135019264605814860) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 90169483231246) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797121270128132100) (lf 1134999476013858856) (lf 8560262142076933308496) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 7527055302971760164908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 138002668584992) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 7305658333195195957270) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145171) (lf 963870381587324982) (lf 118209782145171) (lf 118209782145171)) (node (lf 417819) (lf 7896071250339426730030) (lf 417819) (lf 417819)) (node (lf 5973401673) (lf 1130534362850115672) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 1062957271447273504) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 900819986267308086) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 114358336749576) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 8560262118987189125158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1008893185466564638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 1130511267736879112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 8707908115977032499214) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 1008900885470511148) (lf 1153049062452035672) (lf 43432789794823)) (node (lf 101717107859607) (lf 819749695416352812) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564352197) (lf 1130538757541249062) (lf 14564352197) (lf 14564352197)) (node (lf 135805928259766) (lf 7305793441184017317910) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5972959255) (lf 105558351306816) (lf 5972959255) (lf 5972959255)) (node (lf 8389140541) (lf 1008901980485697582) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 140753461166107) (lf 680011) (lf 680011)) (node (lf 3490073) (lf 1062968266563715104) (lf 3490073) (lf 3490073))) (node (node (lf 56628540203047) (lf 6641584558137745408030) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 9298122883533751631926) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 8707745983091911983112) (lf 7047258149) (lf 7047258149)) (node (lf 3408207) (lf 118760409858116) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 918821190502998046) (lf 9076770969544670511172) (lf 2617434119)) (node (lf 1071961176664260774) (lf 8264952085320225423400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947084) (lf 1130537656284774412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960527) (lf 108861583835156) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026907785) (lf 1008901984982138926) (lf 14026907785) (lf 14026907785)) (node (lf 3825655861) (lf 9298059827641410191404) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1130517868027969592) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 747687700647411744) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028833030733832) (lf 109956397858883) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 675614713043927048) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241189) (lf 9297933719155262193694) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 1008911876090347584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 134154378182736) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205152082650513412) (lf 810740302842593320) (lf 8560262136579375169606) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 7896125290236420390952) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806735) (lf 1130494776001740822) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657386792662171752) (lf 8781623037976501747732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1243022085866012676) (lf 963877534721294388) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107974313) (lf 7084360467899201519662) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 140754334285892) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548161054703804) (lf 15838576672) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 104464276177038) (lf 1008918479804039244) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581121) (lf 98963563331636) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 972852292208558088) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 9076689887159191650340) (lf 3424567) (lf 3424567))) (node (node (lf 128105521160357) (lf 8264952079822667284510) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 1135017065582280776) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1044912086343483404) (lf 16577847527) (lf 16577847527)) (node (lf 3211625) (lf 135255903092846) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 8707836081472738623544) (lf 1597587)) (node (lf 11068532865973856059428) (lf 900806794409476126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 123152819290190) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541313192) (lf 114358739402766) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13758472331) (lf 864785697394393132) (lf 8781695128555888640080) (lf 13758472331)) (node (lf 31339772698647) (lf 783720900679024684) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078755400) (lf 16845668388) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023543) (lf 114359276273686) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 1008913531129298998) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 7527172397661583638574) (lf 1548459) (lf 1548459)) (node (lf 729161) (lf 140754334449752) (lf 729161) (lf 729161)) (node (lf 3482023) (lf 1044943972181000224) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275589) (lf 1135024762163740739) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630403) (lf 9298059833138968330294) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 130851011411976) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 1153051258119880742) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 774706001822973982) (lf 9076689904751377694788) (lf 11074117765)) (node (lf 61026049810471) (lf 7379472340983537303592) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996939) (lf 1130531058946473992) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639757) (lf 6789077440436839301140) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105864873598982) (lf 107213927350316) (lf 9003074085033454960744) (lf 9961593105864873598982)) (node (lf 135801968418983) (lf 9297978762848117375020) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443400341) (lf 16845946950) (lf 16443400341) (lf 16443400341)) (node (lf 1112522164304265398) (lf 8560181045397803286550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2214764553) (lf 1008911880586788928) (lf 2214764553) (lf 2214764553)) (node (lf 12953559221) (lf 9298122879135705120814) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 140754334695542) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 1062977062656868384) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 7895963155152276619294) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 7527172407557188288576) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 7674737322161552801800) (lf 7852564549) (lf 7852564549)) (node (lf 3211601) (lf 17181474884) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 963857187447791646) (lf 1153049061109858372) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 8264961092519480180776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1130494775867523092) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 130851816718356) (lf 7449731119) (lf 7449731119))) (node (node (lf 13959807116) (lf 95665028358190) (lf 13959807116) (lf 13959807116)) (node (lf 3825655849) (lf 918828889500385324) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 1130534360702631992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 972867685371379744) (lf 2056435) (lf 2056435))) (node (node (lf 12684796045) (lf 1008916274136809539) (lf 12684796045) (lf 12684796045)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 7305586267904576503816) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 130852890460196) (lf 3391789) (lf 3391789))) (node (node (lf 31338833158153) (lf 7527055295275178770462) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 963875880890449984) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 9002983960264349253640) (lf 7047274567) (lf 7047274567)) (node (lf 3408225) (lf 129756868477016) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004101) (lf 900812289282998307) (lf 9076770970644182138950) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 963862685006020648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 1130512368188047382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 891795194289324054) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 98966986162228) (lf 12147925125) (lf 12147925125)) (node (lf 105565532897460) (lf 9297969756748374245422) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 1130537660177088582) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014103650366) (lf 882806686598234144) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 999903581552427150) (lf 1135019267223158860) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047669792) (lf 9298122882434240004148) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 123710025179345) (lf 140746615422984) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 101166210285606) (lf 3522875) (lf 3522875))) (node (node (lf 1044936279962468516) (lf 7527091324072197799966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852041) (lf 1008916275210747976) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927)) (node (lf 3457387) (lf 17181884534) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 1138821) (lf 3457393) (lf 7969885253729721565240) (lf 1138821)) (node (lf 3154485291) (lf 7379562407478526738462) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 112157702864972) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161865) (lf 1153029266142167052) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 92369916117032) (lf 1153049061244076102) (lf 11476770955)) (node (lf 103916265447589) (lf 963862686750916648) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434573) (lf 1130537656955863062) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 1107967979624333334) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 900819985864613942) (lf 2080563207) (lf 2080563207)) (node (lf 499763) (lf 7896026214343152943150) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 1130533262801600592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304157438144) (lf 1071957873766367264) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 123151745400899) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 7527136373262611120182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 91268592222216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473729) (lf 17181229094) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 8781713129760258621496) (lf 4630585349)) (node (lf 130303739125925) (lf 918821192918990878) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 1135024762163953750) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 9076626824669780443150) (lf 15906726091) (lf 15906726091))) (node (node (lf 1679501) (lf 918828892922937388) (lf 9076870055333542608976) (lf 1679501)) (node (lf 93696104730989123407855654) (lf 7896017206044386557996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 1130511269750145062) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986667575) (lf 135249997512726) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386419851398) (lf 900825489529700416) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466539) (lf 9298059828740921819182) (lf 1466539) (lf 1466539)) (node (lf 123159866687688) (lf 140754334580840) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326217) (lf 972891874627551264) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 1135030259721961539) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940561512800755778) (lf 9298077847537477845046) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990851) (lf 7969822176946659196936) (lf 1990851) (lf 1990851)) (node (lf 3539273) (lf 129754720993336) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1105927) (lf 819744752982736926) (lf 8781587035567761784900) (lf 1105927)) (node (lf 11142328850567594819598) (lf 9297933724652820332584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 140754333794312) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 936830091722489876) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745353871) (lf 819750800632234030) (lf 1153052362329145452) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154915823812) (lf 16846274670) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986815033) (lf 8560262110191096102934) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155861) (lf 107215269527616) (lf 5973155861) (lf 5973155861)) (node (lf 1548469) (lf 7379517383576880857140) (lf 1548469) (lf 1548469)) (node (lf 137453853360330) (lf 81372987424776) (lf 137453853360330) (lf 137453853360330)) (node (lf 3195173) (lf 140753998102560) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 7084324430306089467934) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768159698950) (lf 9298059838636526469184) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 9076689871766028861448) (lf 15638241477) (lf 15638241477)) (node (lf 3408215) (lf 130855172161606) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355835527) (lf 89620801781790) (lf 1153056757691367492) (lf 13355835527)) (node (lf 12282405043) (lf 7527172394363048755240) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1130522263658627092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902830) (lf 7969822183543728963604) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013707411) (lf 878307492533633076) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 1135001672419491884) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038389123694614) (lf 1130517868833275972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585662906428) (lf 1044926379994693664) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12617678988) (lf 1135017070347386952) (lf 12617678988) (lf 12617678988)) (node (lf 12953575607) (lf 918833285265195060) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1153003977105915912) (lf 15101321375) (lf 15101321375)) (node (lf 3506479) (lf 8560118002699601379364) (lf 3506479) (lf 3506479))) (node (node (lf 101716168335525) (lf 9297942726354516951070) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453641) (lf 918844280381472840) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8781713103371979554824) (lf 7986798663) (lf 7986798663)) (node (lf 3539297) (lf 130857453863016) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1153030368606601272) (lf 1204359)) (node (lf 11745452171) (lf 8265006123018195828766) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 9298122895628379537484) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807456308923179341512744) (lf 7674521152677973508110) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 1008898681950724136) (lf 1153052359779008582) (lf 1155085)) (node (lf 134702591025301) (lf 1134999473396514856) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 2056224) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564533) (lf 7305649325995941199894) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447049751) (lf 100060793167926) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 7379562416274619760686) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 140754334384208) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 936856480001851424) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 13087146062) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 864791191529979958) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892581) (lf 101164197019656) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 8707800042780114944038) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 1153055657374416952) (lf 4630683653)) (node (lf 130304812884109) (lf 86868935426078) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 1130494775062216712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 8707800029585975410702) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 107213927071788) (lf 8707908156658962727000) (lf 1171471)) (node (lf 101717107957927) (lf 7084369473998944649260) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 1130533259983028262) (lf 1728659) (lf 1728659)) (node (lf 135805995245751) (lf 8707691947592964833302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5972877333) (lf 918839882200670272) (lf 5972877333) (lf 5972877333)) (node (lf 1548349) (lf 918829989012013102) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 1130537662861443182) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 1098992666072973344) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 138551552344176) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 1135007169977630774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 17181376568) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 900806791725080606) (lf 8560262135479863541828) (lf 1543626759)) (node (lf 131404458746023) (lf 783718701655769128) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 1130504670935449612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 90169885884436) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722761) (lf 918829992434565166) (lf 9597722761) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 7896107278036934131756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134154915709076) (lf 2097403) (lf 134154915709076) (lf 134154915709076)) (node (lf 7852466233) (lf 8781713111068560949270) (lf 7852466233) (lf 7852466233))) (node (node (lf 5973155849) (lf 918844280247222339) (lf 5973155849) (lf 5973155849)) (node (lf 2072765) (lf 7379562419573154644020) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 8559955857719852957704) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 101166076067876) (lf 3162407) (lf 3162407))) (node (node (lf 1384489) (lf 7895981169550786134046) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 918839884616663104) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 8781587002582412951560) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 127557308317776) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 1135014319085289502) (lf 8781587036667273412678) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 900812291967615016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062963875027648652) (lf 1130537656821645332) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856913489) (lf 9076689878363098628116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 945853788350218387) (lf 98966985883700) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 532537) (lf 1008900882047959084) (lf 532537) (lf 532537)) (node (lf 122610110881943) (lf 1130534361507938372) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606975724) (lf 13959299104) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614550798358) (lf 963882476215304259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 9298077846437966217268) (lf 12819292319) (lf 12819292319)) (node (lf 53332555735073) (lf 828737101985218568) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565))) (node (node (lf 128105521160359) (lf 7527082316872943042590) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 963880277192065096) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 1153056753664835592) (lf 16577798375) (lf 16577798375)) (node (lf 3309923) (lf 134156257230956) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 9002947957855609290808) (lf 1335435)) (node (lf 59926403964965) (lf 900806792127774750) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 1008923970718318670) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541542568) (lf 101164599672846) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1155211) (lf 783720904101576748) (lf 8781623070961850581072) (lf 1155211)) (node (lf 9002857885867424759956) (lf 783720898397323308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502292552) (lf 138004279394336) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104664461493) (lf 101165136543766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 963877534855512118) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 8265006131814288850990) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 729175) (lf 1130537661385048152) (lf 729175) (lf 729175)) (node (lf 3326211) (lf 140750642249760) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 7896107283534492270646) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 118756383326216) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 9002983976757023670310) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 1062952877763674252) (lf 9298167906335885885470) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 1130512367248523272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 1153051256509267982) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 1008900880973979692) (lf 1153051261475323992) (lf 43433863667727)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449555) (lf 140754334040102) (lf 16443449555) (lf 16443449555)) (node (lf 135805928128694) (lf 9076680872263355498518) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 3825393673) (lf 107215269249088) (lf 3825393673) (lf 3825393673)) (node (lf 4094074925) (lf 95665028448302) (lf 4094074925) (lf 4094074925)) (node (lf 614427) (lf 140754334629998) (lf 614427) (lf 614427)) (node (lf 3522841) (lf 1071975465952673824) (lf 3522841) (lf 3522841))) (node (node (lf 88859811084653856798556166) (lf 6715371534432717832222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 1008906379606097974) (lf 15369609413) (lf 15369609413)) (node (lf 7852630117) (lf 9002893888271801679880) (lf 7852630117) (lf 7852630117)) (node (lf 3457359) (lf 127556503011396) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 918841536971112478) (lf 1153040265016705092) (lf 4764917767)) (node (lf 1071952929991475342) (lf 7084369471799921393704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939107644646129676) (lf 1130538755796418572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960495) (lf 114359142055956) (lf 7449960495) (lf 7449960495))) (node (node (lf 9530605704) (lf 1008901980485607470) (lf 9530605704) (lf 9530605704)) (node (lf 3825655861) (lf 918828887218683948) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 1130522266074546232) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 11006148640) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 253979) (lf 109964249645128) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 6124994647185017716744) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 118758262374436) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174537) (lf 6715398556030482104350) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 105560633098304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 135253889826896) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11342520455) (lf 819747502097350696) (lf 8707836089169320017990) (lf 11342520455)) (node (lf 64324987297813) (lf 8265060171711282511912) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197523471) (lf 16845553686) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662171728) (lf 8781695095570539806740) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147925139) (lf 1008905283517022260) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719529) (lf 7896017207143898185774) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 1130517868967493702) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640652382) (lf 15972810784) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 122056462221454) (lf 112161125695564) (lf 122056462221454) (lf 122056462221454)) (node (lf 1441187619047702584) (lf 1135006070466002996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600452128) (lf 1044909887320227848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359035) (lf 8560262117887677497380) (lf 3359035) (lf 3359035))) (node (node (lf 128104447385737) (lf 810734801861902366) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 8265105225299742343240) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1062926485121400844) (lf 16040911047) (lf 16040911047)) (node (lf 3228009) (lf 17181818990) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 8781623057767711047736) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 9298059819944828796958) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 1135030259721961550) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108407095464) (lf 118756785979406) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1155205) (lf 864785690951942188) (lf 9076843033735778336848) (lf 1155205)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 1130534359360454692) (lf 123709085556937) (lf 123709085556937)) (node (lf 974963) (lf 118757322850326) (lf 974963) (lf 974963))) (node (node (lf 819742003734659206) (lf 100063074762787) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 900815588220796974) (lf 2056381) (lf 2056381)) (node (lf 15101272279) (lf 1130533264412213352) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 1062958370958917664) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 123156241973344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 918834384776822838) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 17180983304) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 107764488110136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 878296495940796446) (lf 1153030369411907652) (lf 13221601413)) (node (lf 61026049777679) (lf 7527046293573482151976) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1130533257969762312) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 7969669061156398088212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 1135001675037114412) (lf 1153051262549065832) (lf 10671480971)) (node (lf 105015642742935) (lf 7379562415175108132908) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443449541) (lf 16846028880) (lf 16443449541) (lf 16443449541)) (node (lf 7986913385) (lf 8707754997987748134934) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825475605) (lf 1008911876090257472) (lf 3825475605) (lf 3825475605)) (node (lf 12953559213) (lf 1008901981559586862) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 5534689829625983565832) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 1099005860212703264) (lf 3473695) (lf 3473695))) (node (node (lf 96218610196615) (lf 8264898036627138740254) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821735768226848834) (lf 900825483825446976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 7969885227341442498568) (lf 7852564517) (lf 7852564517)) (node (lf 3244369) (lf 114362497499206) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 963877533244899358) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 1466419) (lf 7379562412976084877352) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 16845537300) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935654) (lf 17181081620) (lf 16040935654) (lf 16040935654))) (node (node (lf 13959807112) (lf 1135002774548742190) (lf 13959807112) (lf 13959807112)) (node (lf 3825655849) (lf 9298077842039919706156) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 1130537659237564472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 1044925280483049504) (lf 2056427) (lf 2056427))) (node (node (lf 12617678988) (lf 1008916280780783688) (lf 12617678988) (lf 12617678988)) (node (lf 516151) (lf 900818886755680308) (lf 516151) (lf 516151)) (node (lf 778319) (lf 7969669054559328321544) (lf 778319) (lf 778319)) (node (lf 3440941) (lf 134151425392676) (lf 3440941) (lf 3440941))) (node (node (lf 57728185999397) (lf 783713201815928862) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 9298122889031309770816) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 9076770936559321677832) (lf 7047274535) (lf 7047274535)) (node (lf 3440993) (lf 130856380121176) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490266249) (lf 900827139132686376) (lf 1153040265150922822) (lf 13490266249)) (node (lf 93091568025198314593222676) (lf 1008898681950814248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644899552838074382) (lf 1130517865746268182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896947) (lf 936831191234117654) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220741) (lf 98963563241524) (lf 1220741) (lf 1220741)) (node (lf 101717040857256) (lf 7084369475098456277038) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076798002144061571270) (lf 1130538759688732742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720439936224313406) (lf 891813885987192864) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 4362346527) (lf 1135019264605519939) (lf 4362346527) (lf 4362346527)) (node (lf 1441187618913452064) (lf 1008905280094470196) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 141302345490649) (lf 90169080578056) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 114360350015526) (lf 3350935) (lf 3350935))) (node (node (lf 1044928033423917192) (lf 7896026205547059920926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 9298167929425630068808) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 7305793459875714990136) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p30631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fe3c8879aa47b1f643aa523b8bea44ac2d0866089df13bc2758546a47347043f94507872616f41d645058a0a14ec283516380da458a91bc4ad0a0548d62f384db078948ce3ec8724a463017404042cd8bf601841ea42cb85960c84166522f8b8a186a913c189244d1cb6406872ca45b13cc1ea522b8012001408f5229800a0482913c5df00aa06e21e7c39d079d489603383d2a44715942c2514f80da453a910c4f1079d487e20e85c70c29049e0918e45028a3c0a091c143029e3922007c127001e048a90ec18f007a069290dc3570aae467a325c5250b09191e32585910c8d48661109217904a1d864048760a42b1c142c552138baa06b2908c4bb0a8d483e3128660a41b1a0434d520b8d02174434d52098632481e2b3817a839b0dbc1b881cca40b0db4162520381ca04828ffc58f0b2219823dac7ab10421ed23aed1ff0eb91aee36d87068d6f1adc2cd86baa4033f447e9866b1f9d47fe410882ea21b44342a351fd81f2058a8fdc36922b947e632990e4a3ef0c8c119477d906e0c5c3c6877ca3eb0aa48f9c8310eeb20543ba44b3896603e426551f1898a058a8f7c58f0cc147b635a86b3058614028f5c3690cc146562b38584a327464c8ca51cf809a473a8f4c5ed0cbd479e14f81b8a3cb0da41c251e38476198a8f0c0110b55477e2f583c3872a0f0a8eec5f70cbd476e1ca805907894766133832ca3af06442fc85aa8e9f0f9c3a751d583da17e402f81c8a3a7020402d80dc903343f43f9474f8e9e206403a51d1a3821eea8e7c39507861e6603a87991033206439051cd9992472e35f8ccca3931afc68651b38412094a342c5ab0dba1a142a3474f872a06243a7879903721a9c1e242838b961bb4320828308ce46cc32151c78bda185a8e2c2e105de2e120d1c1870e9a068a40fc35506ed1c6640f87190fba15d2409c8230daa1c6e38d8812a3870cd437243ab87260eaa1dfc395077d470640c8798a37f3b5c77981d51dc946f65e2817f1439067e0c3819ea37704f409881491c7946e61298662a36f0ce437250eb8bda1852141c5cb0dda190c32086ed0e0a0cfc2e580a908d61514332913121d6448c104869b05060cb28dac3930b660fc41d547498e521d228d9c705067e199489890eb2246082434d828d046146c634c86f0a35f05e41b88664a35b10ec2a48450a33f467c2ba51ab876211aa8d4c15706ba04240b751a782ae0d8405b8170a30f0d548c351a58d2a1a442d546f78d461bda8d1c33b0c761ba28d0c577233f0dec22cc7e30fca1e22229c4530a5a1162872c54d0c6a43928cec7c90e791c4e246864f21510e3e0c780370ba60a340f981aa871b0e3c18c838c8e23000c389871087af01ac1eb519b8aee466637e9197a1b21f6a399c8150e650f5e1ce84fd0bf60f5a8cacfdb1f4a1b247f45193a3263e8c3638fe0a3271b443628faca323064415a81ef039545e61ce9178a31f0b0c8be518d8b8a185a8c5c5fb0d020ae435c518984ce0b1a8c3c33506f5461600a8120a307039409243d1873a0f428c0c4ad0a8d45fe2ea804507711e563ec87948e8f206c3a3517d8d021ae21e8c4f3081e0f428bdc5f122e145e6279840f07a945de073832ca2eb13c435c5173873a0f428b8c39d07a545b62fb85ff04a9458e1ce916c8e73458c39c50f98c9a096239fc71d0e7d1ede87c87b6a2df189432f516d8bfe0f4a8b5c5fd039545a60c881cc81d703ac08f516781ca047a8b2c49f0b09458e41687daa2c303fc07c801ea2bf168434d515d841209628adc5fb22b30e741eb5157a29615da8aac39d0bfe0f5a8a9c3410715454624f846a8e53203439447b3905a1eca397c7ff0e5d1bce36d86f28f23206c3c8514f8bfe072a3e2c82d0f891c7638e87b6a29b20843ae514ba1c61f723e5c7e50f951f2638d87c8a2930d040b2474d8f2a1f643a651478f22206c3fa5145869e05928a1c68d06721b9a8a0c33d0c3d44fe1a08384a27b18240cb8f58a27718943214677905619da89cc5f50cbd44de1048254a26b17bc30a51338b1e1ad230fc10102c5187630e858f0c3d44c62cd85a10cbd44be2c785910cbd44b62af90eca25717d435a482b905620b440048078e3a201a894c6fb224f436440e51258abe193c37b5123867e0e12890c2cf064e097288fc193032a0cb288ec55f06b2193c88cd11906f1446e1048236a233433c37e50d38c9e434a88bc74f10321e3a88ac6090cf1444e36086bf1e6544061a99100a2230bf4774510f866a0ccc56a510d81da05e23b6c8210ed9442e1cf83a10a8d4426130827ca20f099c1048345065944160788150a207438c3c1510184c20aa287fc5c50c2943f640c874e8ccf433c1be46658cca1664333478b906e0ddc38fc71f0f151da638f8768a1f7194435286f88fd3193c2af86a50ded1c3e38787e90b1943e64048832a1ef1bf487ac24521e720cc3b2c8090ec943c632890ef8ac61bf2876c64f0df943ae1b487048ec720b43b150e981ca007a873c4ad0995439633b86e91006438e410881ea1c31e0486fc82d0e7143762b081570c9e0d9437e817121b720d43a0c7e50e814366416882aa1af0be486ac33d0709434e1ac855f0dfa43461bd90cf905620b43c0457b861e0882056c0ad069605921bfc48d0aa615da1bec37f060a0df221fc43f08d115e62bd85290af1433616c835306f9) (ReplayFast.packedGroup 6 0x47ac8e4f1eae130c7af85b109824a8c7a852bfa5de4b8c97a52479ed24b0c1d68f5525be3a2c76b816b1ea64afc0ba8f7b06d6491a95fc1cf1432043495f8f48a5eb29ac08589b8a5df29ac0868a58a5b30c6416752c3a5864bbc06e8f5507b64b647a852f380724bc62e383b8a5df3da47a952ed89820582975c53d0b114ba62f7861a9edf04d47b752e782ea0dbc1b881c6a5cb0d040b14507805e141a971c36f02e94b8614e92bea5bf11cc7a952dd8632058a96dcb33021e2c12925c5ef24954b662e38033014e0ee2961cf6925863d520ecc1d91e9d4b5e01585dd25124b5691f83c4a5a711ac968c53d0b094b3e3df8792a59b0ee42e884ca9ef7159c0bb4f658da23d927b4c06122e53d9e7bd8f690d8a3d9a965c0610ffd4986220808ca2430db4890521b864e0b3a1d6d27b0759451e8a392c4875b017490d83ad010207e47a743ad80ba020402e8f5524364b2c06e83ad22e649847aa51b1a58a16cc01787f510431e4495143ad80ba0eb40f68f4e875b073c8b98f5323623d5c7a492bf0536460c41083aca3633b5c2b8814117e246c472752cb80ba3d548b992c2a5930c740b152c78bba0f0a1d6cf491ea6477c1d692c0a58b16cc30752c39ea60f947ac52c1a3a2126a95fd1df257b48f4924521ba4363b5a944c449236949e62e683b89ef71b247bd5261a4c23d4a7bdc6d11ef5491604b801ea437017490d9244a4c311cc70a5247977e06145f85245829a3d5a91ad12f21d5486e29391b1027e393a8f6c57f0a8d46c60729278a35b17b48b75101868e05920eccf5903b23d22416c5f9039120862b68526875b393c70a8f5900a619c42ee83c31eb61e6c8838791075a3d4240ac02f2545203614d800e901317fc1ea47ff8be20f523fec5f524891fee02c92468e9f17a43a747f18bfa47b23f7c18324350a0e312828288c70e6c23147ed80b249823f2c39524691f8e02c92888247052409147d98db646c237bc55b0ded1f5e24291ac82e3055c0b841a1830e06821d3c393074d0ea61c983a8875f0e4c1d7478d85a644020b9c15702e505be0ab816e82db055c0b641bb831206ea1e2c395078906de0c481b687830e541e043c7872a0f1a3a1c78d0e851cde3c687368f831f943e047b18fca1f8a3d2c7e50f611dfe3f287a48e6b1f9439a47178efe1c5a393c77f0e4d000e3ec80028f3f1f643cf46239012188a3d7c8090f5d1d6640487588f4720543d1476f902a1dba3eac8210fa91dee410877a8e2b208438a47ab90421eaa3e1c82d0f851dc641687708ef31ffc3bc47bf901a1efa311c7fd0c451f563fd86228b1b1fc42c647d38fde16323e8c7ed0b1914e63eb85388f9f1f4c29c47c38f9e14e23e0c7d50a711dee3e8853889571f0c25547798f8212aa18bc77b062d1c563bc831680071c5400147178e2e000a95dc5eb00b211cc1e152b98a3e488a924c05924910b061f582c0a44b0e7491241cd83220732909c18f2425477e02c91dea34f15848d3512386d2448a1e8c06b07a145e603591788427064c10941c983220722221c39f088506b60c781ac8357063c0d541a7831e069a0d4c18f0351071e0c881c68de31b6c37846ef8db61bba1eac39d07a909be0ca826e834b063c0d246f58db61bd21dcc39b07710b0e03482c2a52717ec949519180d246428bfc39b22fd118e23183b8a56f0c9c19182c686030bfc19e8300a56b12b427f52b382d202f211cc4fd231508d611a831d04714ac60309158875b00bc1d6525f80c247562fb9170859b105c1ce84f10599441e2e6925e849f0db488341cb83da017c0c891d50bf2092c12781caa55f017c0f692548eaf1dfc3ab526983b249a2956c44108d9072e0e592ab855e0cb2954c5f50d65206640c860ea33700e42119230a2d715548cd42c383220b0c8b55239a472183a953c2a109b62e5a92ac19124a948862fd9220875b0e4c2d983aca5430e54950515580da4552952c189047e06da951c393075906e60c481b8a4d306242ef9268a29f06448a752a189aa0f128a7c2b5229d4a7e0339158a53b009c03a52558bfa495294dc681253317f4359481b8c4e151a392c7d90e4a01d227cc4f910354a5e3ab858d0efe1fc2916c06b24594a5625c8546a5270e7403584fd07a90f4e1ce806107a54a4601a80808eef20b43bb8316a51f12bc077528d8b86495a945c36b02e94a2614e9248a50f1a0435a5285873a17c420c83d2a50706448a75281867e08c293fc5c5238d49f62b4836b02f549ee01a803302c149e6901812524ef0dbc90352758bde185a939c5410a7a13fa938c34102bd49be1938252a4db0d9c162831b0709496e212925aa4d70ae40925269853a06e292fc39b007e497a933c4f50572003a932c28f0605479e0c491e6a45b17c41ce84152459498e2cf801ea4c30e541529235249248f691e879ea4bf119c1dc445d88ba151a40dc4f70a8d0b060269242857b0af4160832c8fd7206c3f5858ca4bb06440e5440b8be2102c92dc5c70c3549660c4804b23cf17a48f352578c4a191292ac2b70395494e1c9802707594946108832ca49f009c283524d831217a415281b8a4971a043595249831217ac0dc51918be64642923c395031217ac0dc83c50536134435c52458bd606241ca912b0d6e16842688661078a08ec3cf923d036d490e1ca85e709a60f12920c4d10d6d)) (q (ReplayFast.packedGroup 6 0x1bcc2e584a30c8a16642d086b506be4d6431286270d0e1b6c252855b0d5a1ee43b5933d1a322d8c5698b2526b60cdc13082071a6334c43be86fe9a33423468c533d95ca2dd419b826105ae09f40788162a11b19741de908c8f731ab42ad8e95042e0d0c38086f10de6172c25186450b32168435a835f26b2129431386db21b21bfc9ad87b91a334cf459b47b98d5a156c1af90d90dfe19745728b75040e0cdc13085130eee34642be87b8a6b72fcc32e8b24a6b30da41c5533d877a1ee42be851320f91ee62c384b70a8d085e74a84a30f724cf45d28c0716da30542af8216a6a703c4972421786be0cdc13082d70d1a4d54417876d21c609ec37386e50a5e085c38a533d9d2a4d4c99e8bbb170609842af835f06820594068935510620b5c35287750552040c7bd810914714d5e35686faa67b1ee49a9863b0a9a10ec2408341267a05929aac35f0d4a1bea29dc53b098d4d4e74a8bad0f7230845ba82610682058c07882d50a9a0cdc8d188230d1a1dbc13e4af38aca2bca9a8c0c7240d2bce28f85868f733a542518add15762b945798aab0a9a157c1af86a52252450a3b4c7690f713a561b38e950b06454a74ac3671d2a44fa9a7c7cb10694d262fd83d29d2b1294251934d0e0212041c18e95268e14745f58bf315a630040b2854d0c7610ec99ec08f2692468a99cc7a5104d3a569a68383268e3a52998c8230e361b6274ac4a509464ce49a682f70e02191c7ed8e9526624d3c99e8c00a69f18ec7ee534d86ce454a9a5c4430a8d4d2641287af08a94d1e0528164a68b08c49a1c20d0c814d0626584c7267f010c93c50d586ce0bcc86a533d8c1a2a3a0d2c04103494cee32e901ea6730d9c2529333227d4cde081869d05914cd60de8252a6670bdc30e533197d6183453c4e95948a183456941a78b92069a6c4c0b7149d357603591729aaf0db4955825c809301246ae805900ae355a6aec0491b1201546ae40498092012c0268e94a65f1724996c03703514b2e20c92caa0bf17142e3905ea1d3018c874532b8bd606da137c0e704dd3b8e0328ee2a3ab019c8ea53298baa106c231482d80ca20b2993c76b04f94c9601d815d223e4912991c7770eb6088291fd23f23bd1c963aa83d90e494c460209310a64317047a5531f8d0609ba98ec069056a497298dc0410ba60a440d5531989f6456298bc0270b66208603a88210e45084e109832ca62b079c8a744ed89da13a42a352398bb219bc2389238a627171c20e8463807e118a988c1f50b924c3e14581aaa61309d4984530d80d645ea985c5c1075510462f88410a61316fc0d053078bc6008423891cea60b099c16453038b8e108430d5301853a2962208c411244948e691c83c2a5ff10b401b81f724614bf602a829d03714bee2c79170a5f317240d452e786d2435a95dc28b02bd4ace29d8584a54313541f183c4a53717040cf874d25454a162ea81aaa48f15a491b518f867e0e141918236a31717540d45147806e06927b8c06125093d961a381629e9700c49514ee384a217e48b4482d84a220b2770d14725113b6e02b92a0901b17f48c7400180023852114c2290c52021a396c5750ef61f721ebc66f1eb90eb610885aa80033b5c000880d255e07b41eb805f075a0f647aa8f6100a611cc2f383c30f3a1cb477092e71db63a2a770c2b5038e003c11d92b29db705ac26d8a2a901b00041d6880d1db23b6c21681f10be63b74367918d1dc13b6e76c8edf0d8e1b34771929b1dc120361d6880d085a3d5c748c14d1e9d3a3e3648f60901b3d641d6800100be0f5c9238f5507b23a3c23980530bba0f0c3ce872d0bfa0b0c0e4823b101a3a2a747cf4f0d8e3d8240ac5990c810a26144838306050c061808162810f021c109480d809e3dc205ec36b0715000670a8f491eaa0f5c1d683d9000210b421292bb0f421d5c3ce872d08e63b5c7ab8f510ae24bd42238f5b017a04d474540bd8bd6014c05e823b047e3d7405cc5ed241d00061d683d907ae3d5495d879d0e5a1e6c3c8805308e63b5c7ac8e8f1eae108c7a880011d16017440640019eae108c7a885b307b205ac05c8001254520362d992bb0f3a1cb43cd879100a611cc40a8e4f2546480c0008f4a817b203405e4e8f9eb23b5c1d683d907ae3d5495d879d0f7e11cc1dd850b0ae210bc97a849b088a19c43378f5b1eba3d8c2e686250c821bb43658f5e87af0eb41eb84191ea53a3689791c687af0eb41eb8f57082e3d4a1ebc3ad0a160f5c747842f00c23d64362915b1ec10f5e1eb8f531eb21b143658f6123163d7a406c169101a06ea1ebcedb1eca0f5c74881351d193a4636881331d214bde2f692e29ee305ac05e4f659eca3dc27b7c44723693b6e76f86d11db13a3e28583ad081a3b6c7b78e8ea5eb477c8e88496a5c7170c30b52e1863a0592934c05524d14b0e2fb9158a48f01fc1d64f679ec63d6c1418f5e87af0f5c7b34f4b82d202e21d6ce15075a4b0c7a58e8b00be20249238f5281f703ec077528980564a2295fc68125513d2e7a58e14a48f3d5423992be9e973d541d692c3248e18740e781f925c611cc74592e103f23d2c977c1331dad4b869708f4ea5c74b2c7a952df821a042c4fd52bf97de04340858b9525c6285a923ce151eaa0eb49618f691d16491c95f8f53237e05ac09481351e9211cc02792bb0f361e743c8872d0172) (ReplayFast.packedGroup 6 0x58c8a4856306ca4ecc9f287010c8e254c28585830c560da41c282d1163a358c37e8ecf106220cc41a8775100e1d0433a8609147a0bdc6f386a502120ab47f8817300a21ff435b926709e23afa6b1c2d10c8e158c1b2864f204e19bc7f2861d26664c4417c8de71ac63d6a813c6471fa1358e8f986d304e62d7a58ec81d1046436438d86fd0df61a947e882d10cde1b647f2861d26660be45ce868d168d18ae4a993470cf6085c0c093e3068245240b193b327ca1c042b183650c5619445498b27163a0cec2a686e9103a436437d86a30a3e2c82315d3470cf6085c0c093e3068245240b193b327ca254c2bf87010c8e158c1b286fd105e438c767862b1ac63e9a315d0270cc21b7c3159294a04f191c2f685f51fe21a946f382f7147a18247f24d6385c20e141b38de6947b29c45338d6314793b3e10b93470cf606041a093e32292058c9d993e50e02191c7f64de7973a2ac45c98d638676320e2a686e892a74ecc9a382170cf606049f183412292058c9f287010c8e00ec7ee814d026a052c28b895326da19948138ecf1bce017404082f722cd254e380834102c645242b1836506d20e144a986fd106a1d040b980af27ce44c489790eb1906094c108865f0bea3fc436086c5217a0a3c34d4c83a7ba320c0e58d62a7cf3b3c9ee825a92a7025c0b1803b0c9a193c4a9895717de47f430f92b9003e4f7c068825aa7cb4d649b68665218e191c37893bd01aa37b4261814b21714f8e56893b317d218e41a08165011e2b442b1836527c64f949f38313060e43545cc86a50df620bc8a68220a7cb0b849f253e7a3e64f9686a8b98a3e7158c1b286a5021247ca9f1c56306ca2d8417593e317321a94084826123e54c8e1039322a7c70d9c5b08ad1070a0bdc9998a6d243a44f29f0c6a504c21df437d53df837e070c17f53dd856a01a48b353db8a2e4ed635184e0a7631b543b586fa821f043c37f9109a1b605ca10bd3470cf644241a0816327621c04378821727794ec69d98ad3211a2fac600863b0a9a300419d83650ac61ba440e90d90df61a8c9a9d2b917f144260c08bfc943302bc87c47678ece09124f6c6310c6e18e437980a717d9276e03481c6862f1dd418b47678e821d9a33dc67b143926e61b3913e8cf74d1c4e493b1143e0cec9da8a070c6e276c168910913da0bcc17c867b13f626e430e8a1b0d4a18249a9871b0dae145c50c92b90946191c7f253539062208c9aa85290dd14426168863706761a343728823104a1dbc3b093d713720bdc4fd935322114f5e0cb821d27970c4c13d467ba762287c9da8a0713b64d1c4e486370676152c3748825100e0be44dc93cb0c122854249867aa6c703c40af49dba762287c9a389c90c6e0cec9da8a0726c60e141b4836713f6276c41790e327ae1ba24edc6a513b54d8e9da8341140d276e4ed93630ca21be29ecc1bd04a94f5e2a68165014e28528dbc68d236d4ec69da8a07268e27241a193b1066e187c4f653b1a7964ec29eac5d30b9e1bd29e5d3b5140e4ece0539148a7634ed450a93b3105e4f2c50d8a070e020d0c9d889fb06be1a941c5836913b61be432e8a16a7974ecc3ee85490aaa287428d84930ae54ece9a389c927a24ed450387ab27661c0450d8a1d0a9218e424993caa7a7081c11053b3a76a281c1a186f1276a281c1a193b2a7a3023c8a253b38d0e1db49da8a07071a0b440b180f1051e27b413e826127654f3e31d854d0dd54f361a786f2a78715348d1475f86664f0c3c18377061e0c34110827d0ede1d7a9e1d14d0eda4f0a9e5c4550876285a9e4c43b08a94f1e31c93bea76b4d1c17789c906664ed450e53c58aca16229e1c221062609f29e0c5cb24ad4efe1ac864f0abe19da9dec4c30b1544a689491a2a76b0d641bb878121b24ed29ddc0030fa54ee61ac93878ab64e1a9dbc3590df54ed68968a16a76727ec9d8c36707154ebe3469392a75b4d3c27053ab85ee0e129d4c6090cf54e9e3ed90d9274b15549aa53a39782157486c93a186ca4e1a050c4a30b0902660508098a73f4364876c56106ca43b29cec6510df9026604c801e88db14f4236478d8d4e1e329cdc56326a94e6688186e8a72f193c33b5339a672113a8f9c2a923e61bea9cac43b089d4e4e130937f86724dfa9c8c81d0f6611ea369c6a50df61dac369538f83a63e0a9c6c0c504a54e2e06a8236a713438c37353878d461bea9c2c81d22854e0e2b080b702e54e062e781aaa6ff09f43b788230dcd4df619f9358a6f712b42805379814a45129bbc1b1054d4dd635186a5172d4dce21d847aa6e34b44236536f8ca219da9b6c6510c9e2c7a9b5c05b01994da641387b10ae51ee635287b926a94d1e1a59346a6cf02a411b53658d4a0aa233bc6770df94d8e1b1836513b54d461b89350a6c3436c0b8535f8f6e11e29aec55f087634c29adc65d0df944a63519128a67b20bc8a0d0e32285423610b833f268d3a56540865d149d34c637e87b708f5085e8a082169a33449c37347b98daa1dae38d8830842f3a5425184a5042e1c041a186f10de6172c32285a10b32189c31293590ed62eb45cd86db0d6a2bcc1e78bb30d4634623b5c2170e022bcc74a821706861c0437886f30b96128c32285990b421ad41af93590c4a12941e7876b16762bac60c8b7b0cba081c2af833704c21a94698476b9d2a085c1a187010de2))) (q (q (ReplayFast.packedGroup 6 0x28f450c942ca8a71b7c106832c847b514c12040cb862608f415340c9819603229fac3b127e9522e07b80fd003d52261ab82ef28465142a43d3f702f152163128232a9070c9c18e83ac8193032400f548182f24434092547f916a22e42d547358e6a1e22a3ec99f134616aaa3dc63715b551e6134801e8ecf469c1b08766a8ef06fc0658256a8eb00fc21c43ada23e0eb419652f9807a4be235cc5930b1e1ae2a39d42323514ac621c92b1085d071e02f81c6a8e30c4c120546f876211a2140c281065951b631b8ef4a8d70a2c11a546985de3c2aa33c71f06f151963b093ee990718d4641543b85da0df2a14c20904654dbe1b1936e8da70d7c36942ad87be0ab240cc3e510314e762ef942885830fac160523987ca48e2770c3f11dc14b5e1f292d6a7230d8c9ce45bf8b7e50ea878c0c527211a5e242869682db15740b642e985d243c2950c05725414a6e018929a8ef30e643bc44ab873212aaa2dc56328b54d5e1af9356a61700c4985532b80b24caa82fc5c320bd493e1fb924ea63317dc98c520380ba480a406c4f5101948861ce92208fcb015c3f2544586d6481a98fc5cf28890a16142931ea31701148c549538686254a997c1f7265d4bce21292f2901301b44045213808a484aa31c36521be43642b1945b02de1a740818502a8c315242498576a7974f2c10d545f82c605940429160a8bb03fc0b3545b86ca1beaa2cc1bd24094d5e2ad9356a8af15542ba545585de0df2a29d0d90dfa1be429982a30eed51462ae810b02dd513e2ba944da32e1bea99ac36d2669512e295852906b21a8c9d686faa89305ec10b54478c7e1bcaa22c03d045a06b2156c5dd004e16cc28b92d525450aae156830d0555510e0e68178a63f039c98f544180ba460aa1fc4f10d6d50f62c18702a87709dc0d0481980b248e20dbc819036d50e603180cca3c717ac02c90fd23c5478600991e0a81f1074a07543783de4b8a9f9c47127e550d62038460a2af455c374446188c245faa19c03d0b9e08b40d452db847e11dc96d89dea863074c03a542f8bca19bc1f881d51dc150b62b18170a857001406654298b5e076c307542780ca0332a12d1a7284743841bc47878ec21e1aa10c5632736436c8d4530787ce4c1aa05c5cd0072107ca05541f8b4616542508644a83b10ac30e541b8be6185a3a4c5f30e91457e8af864286ff0dfc9cf87daa7e7178c8e7474983de185a04ac74901291e6602093f2858301343cc82c0a83307ac30b54178bea45ba8f1d1e3036d505602683c4a82718948eb541187360e7421a540f8b9a502aa06c5cd0836502e23083b8924f155c49354098be60722a03c4f1059150161ab837882db042c0b647d986921f62a01c10105f550062e685cb098d4ffe0c9819104a54ff604580850a8e4fee18f8164a7f3451401d936ca7ef044c08c801ea7eb12b429084c8a7e70a4412d53f1841e09629f5c39b073e11a234bc54927911a4e34986970b554f6e2aa93a5232e15d29e7c36f0ad2046c0bc53bd887210c42f89158a37b0d8c32e90f6a3470dbc08b8174a2531ce42bc51098a8214f4281492782e2089639c8574843f0894184821e8cf7410c6e683e120d509ee2ce859f23fa007a10bc21702fe19ea10bc2170cf606049f8827b177a128c053910888f71304235427b84f6085c33d9347157e06049f883650ac611ec9338bc70a9a2bcc8948bc088f719ec10b856306ca09ec9a38abf237a468c1a791450dea023c88393bd177e10ec2438927225a193c295883110661f2438e84c708f612b40b593db17814ef610b867b03024fc49a38abf237a468c8a2809704f60d3c37a936d0db611142bf92952747189c2215397837a0c0a9c8c07701bd468e1b28bc70a9a468c40e90d9225a2efa933c34f0de109ee13d861f868e187a493c43b0cf6085c8de84870c72499a13dc217268e2afc5a783370d0e19ec0c093f104f6029c5de892727222f1c9e792b9274620729c8c927042e19ec13d80a7177a4d1c0c093f1157e4db49de86ed237a2efc31c84871fa1249e10b867b04f6029c5de9347157e12048de8bbf0c7215841b2939684f7085c5a782eb268e2afc19b86870cf624ac493818127e245140b28161178e0c6418e80f101f203fc88484a327d646f45de827b2722153452f8b0f26fe4e34130801f170a030499a5109977e158406e92b9015e2f0408593a106ca44229c8c48109462ef45df93cf0ac210ec05b865327214fc60bf8bc2a7df0ccc9e9538d863a0c640df938c84b7174c0d6425784b60c8c12b53ed8a924da48d153a18aba4e829f5c6e50c6e2f129f4c6870ebd4f9e95b8254a7cb17240d653e38c724efe24393be8a731c7c29c53dd8e0a161a9ebc0a722894db61a78162a4cf11548f9d39f0f5109ee0cb868d0676208c412876f0ec21da413d80f10626058404782230c76029c5de50f18d1a0cec31b86e5104620943b7876127ad43be0538160a1d70da412a50bd8a96450a813c4b101dd3b3e1a186f29d7f18245384de786861c041c5410f8ac60d94356810e9ac701940e34b1d8c12430251ec36521dd27b6381838c8ffb0d848784769866e065c174827e8c5702dc122876908f5085e33d9347042e06041a093e3229218ac31893b30ffa2b3431a8ad512a71c0437947fd868218dc31c89ed0e022fb2315c341268e19ec10b818127c6) (ReplayFast.packedGroup 6 0x2132acbcdb107e2375aab4ce1f2ad23e02acacd9503a63dfaac9c35728a156462ff85aaab1f4db4148958a85870b0c27f43459f6e0f847e1422d868a0a2c1165577aaea36c4abb8dd6ab1b36646c883df1b2515062a084caab170d2437a544da89a15daac4c555276d0c8619083190529561e2aa91a186b24682ac2c5792b0711641be5579831e55e2140d38f0502330c618958183b6328aabfc4af01f555f66b68ef303b63b92abdc3f9208155d6aba904f07c241d2abcc193046555de1ef8dbeaaeb0fb41fc9034aae70cd40da557186ca249aa27c34929894cb68a586e69f2b1554a274d8d86c20892134c18f1b19028e051801e81f709a407d4f778b2e16943244f4d8b9e4cb26c6c19103f50a1e834909507da372a112c557044a05ba140c2870501360e7bb8d8303aa07846c64d839b06076c7a64f779eee375c0e98f94aadf152c2a48a28aadb152c2a48bd0aad7018406f5569847e3f7aab3c0a702c9559687193c2aac7380c10c8f568e7315dc39c817090df508c0b8485786c2249a41fc857107e4f0c437537786b64ddaab0c51b0dad286686c90df04120db450c555f86b21e2c9c3475da7a61d749c854ff82fe53fa270c4e1228553c6a788832a783499c9e093ccaabb08dc020938096f31d8c5bc51a5a34a1bc2aadd391224e320aaacc4ad28c5555e89386e8a91f1a1ca47555584c2552a157d21d034a057a0b6c32d055e094a0a9c16d0a2e042c0a955538b8644ea8bec5d30d351a06340869b0b1e45f2a97c5cf0359521ea978b80a8e3065400d801102420b3a16fc1b105be51c49bb51038f164d5a879d103103d1dae3b586d6848743cc121545d8ad2521a055c34b01565172a76c35f29d9091e1b682469db32a2c0cb8aee9be737cc90e8ed88dcb18dc3725551847e3e1aa6dd4db04f914ce19a86e881974364065853326a9553e818902f250e1a04a8846858bf61a12aa6d49b0e7a1dd4aa4554b840e0cdc38a55498d4a5272372c68d0dc9527613082d52939523e078827c8ec70d943b19386a8b30db40de83650ac65164a4782c6a9fb1b94139d14d0e2a09cc10e51efa27618948f740bd868202f2a3dd47b18262bc431c8c28a8f753f431a947aa9fb53f45775447869a511aaa3c34d0659551611886252a87173c320554185aa0aa2a9fc4c92416132a341c6830d3554f60788278a9ff0d94a7f54a1837a0db4a50553b837a54e61b69136a2330d6488c51f586be53b4356810d23e954de86f90d9143154d62ad855f182d4df6381937caa670cc4a91553186ce4eaaa76c55b29d9032e13080caaa5f0b4c5dc552d8672320a345c68b0fd554ae0c7819103f954a63328ff6a95752ac59f95278c9e2cd2a55c6512955545e0869516aa4b0cfc1c540cb8d4a032a99bd3370f01548e1ac9518aa431e0486c9386aa3f17c42d55121837a4482a8ec36d037a0bdca8e8741106a516c51e869d0c9a4f9aa8ec2f706ca158ca16816f015e040ca8dd335064e5162a8cc2e506f1545e1af86ad23ea4d5a8afc5cb22bd1bde32686f6a66f437ca164247a1be436499b83271431090e123830f048554562e286170b361a6a50cc3651431544e130882f10621db43ba871b04fa0aa409786d4aa23163c34d550fa67a4e6a942c045250954362e2869aaa170e841cd84c6a97f1a94a5f550986b244b2a83c56306ca05baa82c3490d321bd2a16c3652859540e17082ef171954068b38162a9ff0de4870949aa9fb18ec60844e18a561382930c3c9086d0276107809d24c153ee0479362a9f311cc7e554f78c9a02bc12b54f58c6e1baaa79c3b1099153c640386749bf73e9c7a782191bf54d8651e83650ac64d82a77d421157153b635686fea4a31b7c928520584924812a75c4ad0a420ec426354e98b86185c2cc8642822f045c088801e9ad735ac0348252a9cf12b40924d6b84b2094c2fc925c9ad335dc6b581d51ad1532ea659266a69f4d3c26e54e58962151aa71c33306f5538639e873302a1537e4b88975003d4cde2b1836521be436499b54dd8c8e3bd290bc06b02491bae19d8221242e1baaa67c207299d536e078936c8ec720d43a09450847b0d8c3b1823c836b0d641bd41b3836a06cc9dd54d980c6047a065c35b21b21dc40658776a9af081c10d54d58a6a1382a69c65106c643d49c8530b888e4c2aa68c363048b194412254cf8ca61d9a7c1c1df1f0553362a184c8a9970a3c9b654c98e161f62379c70b0de553169b6828f0de94e3ea628f59271e3662a62d4c503b607847a44d318abe34c2116c22d02cd43ee1ad90faa98f367c7c381d31ec553166bf81d51b0d530e2ce85a30cbd0e261b58388a91f1a74081948e82a7054c39e548d86ca158ca468a3ca983193c7a254bf8d462ec2a5ec3df1b7952861b294a0a97750845c641538e66054aa5cc17900c605eaa5bc81d21b24d5aa5acee51c2208fc77b54b3986232e40f18cc2a96332e465181d7186152be2f786b4a95b0d8c9c354ab8cba3072a54c05d0249529e3ba82aaa94308241299137015e1934a50942ca94b017c92e54a39fbe3f6c3358fdca943436c51e549f8ab64e42a4ec1090551526e2b191a8a9330cd437346f98a661bea065c0cb0df1525e3858f0aa92b1824779535b8abe4d6aa49c7071df55246a338836a91f516ca46d0db02dd4cdea2d933702dd51e60ca94789433)) (q (ReplayFast.packedGroup 6 0x50fe36d8ce519e21afc67a8cf30b0650fc17b8706abfb484c308c04506560c7c30855fb839e012493495f98bbe012c0dc829b0dba57d466486bf0d96333466086b5287e576c65e55f58dba1b6ca0655e9abc2012c36e86db197a576ca068cc8abb71b6c2d886bf0d96333466085f5199e331c38192390b0632fa920c721238249048ed540f86ea0bf2a06c28d22f949a602481f5198547161459212a3731b7c19583250bee32ae8ea91b88c234ca4a068236870f052464b429f8dba1acc35a84d105364af2024c04903d20802024d5d7197207a418f8325065201242f78611058e0a7c9348387238931ee3518d3c853f063c2e4951f18f632f41f583e724d20114195831f0652347468784c1097e503c9898297046e484a024c18f0b92547caeb8cb90092578465e95db07c232ac66681cf053e49a465b429f853e1a8c95e4cababb60f840e786dd0d661ad426884f505364af40a78caaa57b4af48ed55dba4d233d2aebc1e91861547e36f86dd073a547aa57c6df0a8a14fc6798ce5073a1a12a1ec14f0286319a624c021004631229a4c6bf2bda12fc66f52a7a4d2338a67fc6db287a57b2654c64f164931be36f91dc98db0e7436f86dd031e16ac2e987ed2bf61af427886dd0a7e150c35a85028fdb04dc640479f87da0fe467243c79a220fb461d404986520c9416281e9039e14fc2a1820118ca31bc2eb86110bda17c4284804924d234f2024c04906560c9412a8329058a32e465e83c718f61e7c9538c748f3f0a7c3f68b9b18da194464243c786560c9412a83c718ea32c415084db18da19445d943c7a3ce1d543cf83c718ed31b63518b06878f0a7c26d83c7176604b4364864f18da130468a4c7ba4d2340463cccf507c2311a637c18f06520c9416281e90402172463286df0dba57842d5853f0a860e742848329064a0b1463d8c6f195231e46228cff07c233ca63cc917053e0a9463c4ca9985e32a41f08ca698f70e741948325058a073c1ec8c7b24d232dc29f8543073a142469e829f122f1a8c48b5269863e0c9463ec6db070a1c1263dcca518f2334c3f68ce098df14fc2a1839d0a120ca419282c51212256c3568ce1196a0a746444c658dba52ba0f4c1e903e649a41ec95e92bb657d49a48c6506520c94162853f0a86140435b4c65806e0c7c19482cd18ca175425f84c1052e06b463795f919a531be1668c65098212fc1ec832b063e0f9463795d719aa18c4af74c6f8d9a31bc0968c8698cb31941ef8c7b19a21b34678812d18c7130c6314c6599a631f40968c650d9a130c67e55fb8d9a34e2afcc6cd19f957de68686c719a957d60f995eb2bd157c667186c71a79576e93483d92be2576caeec4f31ab9576e0f9926907b257c494995e92bb657c493483d903e64a4caee95e8abe357a493481f303d257c4afb95f519f20fec67b55f7a4d257a4afb83d90baa0c7c2318164abe357c4afb84f5098257e2afbccbb07be32f2af8c325065257c416394412bee003cafc95fb2bfa0f941f88ce4abfb33dc1ef8ce6abf714fc19280d302f557e61ec803706560c7c19485d5077212fc14b81ad015208dc318940b197a0f9468686c72bad57de65e83e92bb7576c66b55f1abe232f4afac3e9198157ce3688cf8abe332f41ec86dd07be0f9435980370b1e149c65d8cbf09460ee2af7c463046d57a60fb8cc2a4d307dc66195e903e607a40e79268abdb1b1c3628cd6a4d343f49348ca2abd732e43638ccca4d332e49348c770d8e33343688cc1059a13d465e95c30d6d57a60f981f70f1e330c65c86cd19921b4466084bf197616cc95184c3005e317aaf3ccc70cde32faaf2c66f197a17dc66355e38b1e1acaaf0c6df0dba063c1cd85d50b5516de2db8447074d577e3638d32abbb1b443628ce0abb35764aedc6c71a35576625f86c71a71575e66d940b19a9575667d8ced07c230f2ae9c5b30b6233c2a00c343280157462e890e6a8870ad4a2155cf8bda17e40ff43c780ae136c1e341b78bbe06da76acd6903c2076c76a510fa68e443aad8c3590a9656c2ae6c65122d5533e05b94ceab970cec31b9156ab9305e410b55c78ace0dac0bc55c5821246a416a94e08ea7009c2dc92a2834717040d147298e521d4aae1c29b24915706053846eab7f07447c35431853643f4924532b804a50c28edc5eb23b5445e11d932a875f0ebc88b81baa09309d482455bd9b4e04d46ad4ed99db22dfaaddc5570aee465ca2d55b98f2a0ebaa26c5552899068e0d183ae8393017c0e455b7815208d23a6c03126121d341d74a478c72291aadac51b0af151761b5945cab6704241ae8224a8031c0437850e78a3e439a40dd4010c821b7c40d551784c2545a99bd33706f956c619a94571f2a1f743f390e30e3e526436183789027204ca4c55af866a18dc9cc94e2ab5b0de422c8578ab5715b438555a98be20f3aad3c57908b2548aad2d1970af1568e172955eaa330cc4a8c477d840e1df49c8450f8aa2143c2ba417386ca05caad0c6a309c9567e1b18f94868b0d141fc83ed1f61567638f837c855b0134156559382fe564aa9ac5552a690e261a08388a6b70d8c9ad45bf805a16fa98cc06b2631566e0128f54a7970cdc9e553e186be4f823a7c0590e9d455e2a59156aaff0a2c7b25479868e522ca3c829887670eccabf801eab330d7c57f51998aaa46642ba484d8302) (ReplayFast.packedGroup 6 0x29d42f786a30e0634f262ec1e9197d314e2e486df0db619046294507989e31543668c50855b1b2c15641e983d2142c93481e90a16150c263438781aa0592156c6d119bd07a60f48507070e0ab43668cd6855b0e1c28381e918ba07a41564c5d8d9a338a1c3d349252e349468881e901de1b7429f8325070e163c35984f51902317461e842919cd317609b8cd8870f4d2494b8d2503d23364688850700921b7c36e8c5d00820e1c2fe8c7123c2320494e813718790e1e66c80ef00920c941948cad070e30f4214932919020b149c5930098bb1a1c623c5430999141e95381e901de012429f832519924c6c1e38ce318e6050c62384292652572464d429fab92323a0f4d5f519924d246668cc1252e03bc36f86dd078e0a7c63485dd03d21acc35a84d109ea0a6c15b850700b233ac8ed86610f4208ec8ba4507994e317463a850700ae4b520f4ccc1078e17f465b85f50bfa3304afa80ef252e0f1c14f8c6919d60a6c35b84d103d2476a675ccc12bea0f1c987805901de33ac96381e983d21e6a987c1e90ea133ae02c8cc12bea574c2ee83c701de06ec9878ceb0fea07a63c881e8a61f194c69b4ceba61e10a48be8d3698d333b463485070f1e43f48e08ceb0bae17f42fa8cad1a4201648ed91df09a24fec35b4ceb8dba1acc35a84d1056e476c656429fa52e03bc02492fb051606942c785cf05fe0adc6758cc3188e32dc0ed829ea61f4c3c30753fb853619740dd5349a69257d494b93fb1985501e0048005056a04929fdc6bf19914d2694b93492bda34429a4d349252e0ab4693538b81de012429f8325296610a49948ce6a6931b1c65c52bb8d7e0f1c95d5329806e10a4918530f988e076c65b41e99a7633d40f48c72a5f7010498752bbabea345a953d2691a2d33fe34e8cff2be14a762148080a5331b04664529799f6109c2a19269098d49660eb9258a4d3012498d94cc99f70c7c67d80d102c945f632e865117e533ee29f832501de33c6a248c8e99d70cac18f938a81df03bc1ec80490c3933461f38cbe8f3f0e2c1e3c5830db61c0a152c0490a8a11aca19846881df1e7c15280ef2baa30f467d83eb078e130461acc69027a325a3cfc0ef054a1e7c1ec8cd122fd1e7e3cf8c3707be30d2668c0ad00920c7c0b18101055d0a960778cbd185a0a94617ccbf07b632ea152cc2d054a03bcaf0805b00be017465e8c2f18ee14fc192832b04a619940be83290a86330c62c8ca3198e17bc167850925b530be1f28cbe985b03549fd42a5806e0f64024808081df0f6407782a5009200dc0308080880f0fec66040ef9ede03bc1ff84010092101c8c58c2d0d8e1afc9a495f51a16184468b4c2d8a7e0e740c786df0a8a175434280492316346c3088d0c880f1b746758c2b080e33ca615c6c70d7e3344afa8cf0854b063c0778c350baa14fc1ce86df0a8a1a1462283d9101230f461582a5187130ae1fd8c3b097e0f3635f8c42854b01248c585d506560c7ca1a95ee81df0e7436f832b0a8a1b7429f83250652063c1c98f6f0b660fe48be87f10d0a16ac2eb85f701de011c035806700c20f3461682cf04ba30ac6178c4518820a9411f8189160e2c140dd86550d524a5a077cf6f07f245f41ec83f11862063c1ce8049065615141948543006e06a4918929101de007c04c808d01a632fa8becf6f07ea0fe41ec85d30b9e163c2d98393244a4bec023806b00da01846168c2f187630fc6218c2b0bbe46e46208621047e163465a8c448b1b062433e82a50b1a45d63ab81ba9edf330c404c18f0b92547a148c6dd0bf645d20f5d283280e2022024c291197a063c02487f10ba6079c0f58cc319721b346644d398dbe19ac32f8cc699cf572464b4ce199be1b2c66b4c87804e3dba62dc5cf1989203662d87f48fe31b7c36e839d2b211fb66688ced0d9a33c2148c2912bad0ab618f83250b060e1435d4291809207ac0f382ad19b20eec36e853f0a860a4469186c31a4a47143f884f50fd90a4602481eb03ce336436e86db22fa0a440a18c68855b012415695e10bfa203436686d12bb1318e3378cc6901b012415695e10bfa079c9a48ce0855b01240f392a719ce012463182ad101a345c09b8c870d8e34e4638c4f523892036024926905222032633c72318b71e44929480d855a050c09b8c6718b620343638c70a4d31b7436d917c98c7339c678814f0286318c6754ce78092079c67351c58dba4a62673c6cd254d01260248ca2996b1b742034cb38a7e0e6c0c785d50dbe15143428cb52bea1afc6594755a63e03820f4c3df0a0d01260f480491861101e2fd84f10d6501269348407039e01241f6804b2bea332435f95db053e3332203d5fb21fa1fcc3a8879124d2177c02481cf0dba1b6c3aa8407238a5034af085d507361b7c2a2853f031e339c2d88cfd1a2e1a143628d38880f101c8e2d5f52ba6471467886cb19d5494e2d991c587f2494a203c6dd0db6503494e91c5080e32f294ed43519fa33e63658cf8a38b1754195831f0a86118c265823723891d56afd90fd0fe649a42ef8049039e0c7c0c795f50eaa0e6c2ea95e12392339cafe9329257547262d88cc899cf339c1ff95e50c1d339e36f85450a7e33dc685868523911d56afd8755246649a40e7943f253a0ffc1fc8ce6a53b32ec025929ca87f0124afa95fb0eaa48cc0259269039e50fc01383f900e9)))) (q (q (q (ReplayFast.packedGroup 6 0x18c4195831f046e00bc02480a523150a061c781da83d7314462b86c7189d076e97d84ca82fb01c41958325050252ca017ca7d03b601b42ff8809054201c40f58481005e458c8ac843909e632040988c96805f063c53e81db0fe2174c0249283005e2024150807103d6120415280ef02fa111c66482c529660adc8e542c594ce1afc21c8cb519990a4628d81852b6105f60c78a7d03b61fc42e988090fda29f40ed804925060adc0be41db997607ac01780ef054229f44048cc30ce2321c3c887f5185500be66281db03d60124a198507031e29f42e78809005e208467641db997629f44048cc30542009c0388a7d101207ac24082c508720a948da878f21fa18cc0ed8a7d05420ca465785df009606e414d86a505223fc2194ca7d031e1fc42e98884858b07ac24082a501de012453381db94fa2024150818f198633140ed85cf0fe2328a150c02f0542202465e42a194fa0a846618c31058a07ac24082a524d20ca436586331a550ca61ce86df0a8a14fc0c78d131a2e173c35f86851a350b1601b804906510a861ce80ef0dbe1b742a1818f05420b141d48d210bee16ac2e984c70a7e0c9420b91d52892325a194c06106510ea601b839d00921b7c36e818f198e17dc2d585d300c233243658cc10653105c04042c585420e7436f86dd031e30f462085f70b56174c62186bf0d96311465a8c3a854330c407781eb09020a9415085d30cda150c65d844717d6105c26342a1806e07ac336864d09020a940248325031e1fc40d48cbb226e111c597865d180d07ae53e8809198600bc35481eb19ca31bc67741eb8d520ea40f5802f058a0ca461b8cd3054257ca194c6df06510b1636f82c506530ca48ee8c40865303bc29f83250826497c069944919310b16afa802f186e33f467c82a181de012429f8325265210a4ae48c9283d729f435483a903d657d46378d2f1a6e0f1c3658d1483d71aa41d486ab081e29cc207860301de0124192832919ba078c43e917903d60b146428a59054231b243ec5fb2bbd1aae1ce86a907521b7c36e818f0d56175c2d585d3055a335c36692a68d57180c03894b30d5616bc077887d0f221fd43078d390bf6464a43ec39d0dbe1b740c78cc7198217dc92785ab0ba63322354c3a90d5616bc30180ef009218842ec888114fa29e465d8c31197252cc1c98c39026e31dc354814f19811aa620784f310fa4a4c53587eb0d52333261cc5d90cd616bc077818f0fea183c9ce81e3194a1fc42e98cdf0d96458c2078cd694f329f444086ab0cd630e43f990fd186229e465181db2bf130e635580ef186229e4615d39d194529f60178cbc910300bc65e80ef0a7e0c944404a79809214fc2a185ff250601b498a82b722e2456420785028d5700bc65e88090d56330a539d1632371221669586bf196a3fc2440c41301a633c2410cc2b295d1aae1ce86df0a8a14fc0c78cc50b9e1a146668cff199e1b1495d43a9805e33dc4048d05075200bc67b88091a0a0e7436f85450a7e063c2e986852bea57da1d4cd0b0d7e1b2c6868cb51a0500be0178c5c83d31b7c8f4402f8dbe0ea48f483a919762084223844903d20a943198d1f005e1aaa410ccc303d20a9431983a9077603bc024832b063e1aac017808f046e208401b912f0351208666284330ce22faa355c6df06560c9432f86650bf2094a017c049105a3134651802f03b6033c61843a9998e07a41528cbb08e20ea40f482a5198a18ce36f86db2a85141e2248c4c8753111c3368c06805f00bc65d42c980a611cc963417d985633ca017c1e9054a0e5407780490dbe1b7436d818f02fa00bc16485b907521724283844714f6221444083ab0b561e3c2eb85ed0bde29e433686331a661a7c38745078752172416485b902fa00bc07881e901de012428394cd254657d43c78cd52382050c61c8037085a48c49748c7f0fca3432283c0f1188d0ea60be80f10a860ea42e984cc87530b242dc817d005e07a4152839501de012436f86dd0db6063c1d48d05088e29ec4428881075629e431985ab0f1e19b42eb90fd1a421c3c8eb85f5195a3494355924887530b240f482a500923174223867114f10b260f482a50dbe1b6c16495431a0d0b260be80f1299a05f407881e9054a03bc0248543099a174cafa82c90752148428f8a6714da121453443a981de01241d485070d4629ac2928a85090a29f2283c6a314e90ea62e986df0db6190468f924b1fe10b2636f86db0bba46c433786411a5a336c69487030d8e4ae495f8ff082fb07a415280ef0092150c62f931b098e31740be802b0892299c44283a90a4214943c7879114ea29dc87e87f50d46141c41082c90bba3b842468a7290431b7c36e86db031e17242d585ef0c823fc2283c0ef104231a4164cd25238a1adcae18cac82fb31740248c5f2636150c26381e9054a03bc36d817d0592141c2238a67074e14943c887f510421c0c69348218bba19c496245078092141c62d92fa8a0f012498d850902fa2084a1985069043336c3668d1e8a130124695943318a90b262d985bd1a4505f6024931b077631a40be8c53104250cc2de8d2a82fb4c442e480ef009214fc19283290a8610b497f929125d2142402d82c914d605f452c92df0d5a3222410c0ef0092314ca198c3f009a009c4104c698b9203bc02486df0dba1b6c0c7844714ce221429085250b56) (ReplayFast.packedGroup 6 0x465c2b949098d464e1c418871b0a2e1b5a0d5c1f703551c86390859d0b2a0e741cd89090c29221636d839f07422212484c4a50baa10c2466c0ad0c85214686c95088e4321441ce839b0e42129421747219102168c2ce839f0742258c46686db12ae197c32789090e42221410b47218e423d12484c88112112336440892b12c6259c0ed821726a2233488787050ca2162c24084a321ca2542428c85114fa0e32454c8a912f618ec45e48a98c6a18dc4544a7d90a229f45fe8385064a1c825fec31f0e4129f6440839d073629f2428c881073a0e6c4288a7d885e24260ed9195042d2146252885090ff0a9474044f389e63f02428c881211a4524068944510a2085c43f82f905ee23a4484895b86ba553243fc881042e16742ca839d0026002c43f8a7d035646fc778931d24aa0a94282895a94fb085c428801d00264354484811f021218247414a79873e0e842a386db0e0929ce7e28f53043237fa535c369236522064408a7307d229ac1ec859d0b2a0e6c30a8fb694e70e6c535839d1f6129ae44083dd07ea0f642ce8595073a18547e1488190122202442c5670a8d2206442839b1101263e23b898e94cf4de4322493b8c8a4de4320485f927605fc42f4a598bca4bf2442c39d1f8122067ed83df1f6921f6aba83eb08020fdc81b482187ba0fa46d941a38062068a342c5a30b3a16542d3947d12ea18d44d4454587ea3702284c37102f5076e2a281db0a4a15140ed85850aca1a120edc1db0b4616744b188210a12197c4ab864f1e5920864b185a30b3a0e7432f89570c9e3c82284c1db12c60e7c1d088210a12151a410c56712ae2144239847126c1151625281db0b4616744b185450e42255c32f94c08a8b12940ed89630a13255c2d1859d0cbe193c64c41db8a12076c1ce8c9307be202464b41db8a8a0e7c1d0872123da0e7440481da8e430e7c1d085810a8d1516284839d1e4a1c841ee85451e751426284839d0736324478b8f0d07c618cc788480987b21aaa3f6c39d07361fb478683e51e251fb61ed83f11e391c861ce839b1e2e0f6c79246ab8b3a165430a418d87f252f20c5c18b031a1c52354d0d926b515162a28c950c663cc2342c59d0b2a004c1cd92b10baa4ef2284c6850a120e6c2c08c9122151a161cd8f0e8c6715fc885461186b20de22eac07f0c2d174e2e9896d0926263a2e9c485091a25ea2d8c55312ad15162c1857d1936442a284c39b1e2d141e019947489e73f8426d8e9e85670acc95544218c4a18a412c441f8b1e1664322405f80be4a4220ec5b50c1d0f361a09358868b0d14ac643a9867618dc2a586e886530d04a2f42ad8b961bb490641db83b63ccc79383e51e350a961528e7d09ae3c8a152c4d509a63a1a146d2cd09910a06249848d17cd077e24784950912301a0edc1db1e520fa478c41db87f60f8c78e417d871a0e141a1870281df3bcc0ef8ee880930f6c91f930a808b0114545860714d90116304860d17f900be077804502fa340c01795e100924a141408cd5051a342c36586c103b50a0636486d103b734342f78d0482fb012401785d523160cac18f8281005e05f40ed8049250a0a3498d841f054a00bc20e81db0da2330a152cc61028a30ca0edc1db094601240be931b01de00bc942828d19ae45fc20f943d1875076e07786db054905f60778049005e17542a181db02f90a963818d1c82fb03bc0178cfb083a05f46708cd882fb00bc67d841d01de0a94077817c854b1b341568d1682fb05f4691428188c257ba0bec6cf1a2103be01780450092462c3088cbe808b00bc024918b008a1204077817d084645fc040805b015203720bec28102fa32e43688cc0850303bc01785d50092150c14042a1881a3da20f5ccbd199a134c660417d81de00bc0be8425198505f6024861d198503be15283cd054a32f40c7802f0baa1fc41d48cb3005e57842fb8c6300924a14194818f0baa1fc4301817d0a7e0e6c36f85450d0a0ea414682a10bae03bc02581eb00ea48cc3fc91c90c1d0ea615283a9079b3dbc65e43a9854a32f401785d507361b7c2a2853f031e1a14af542a58776120401795e100924a142ea839b0dbe1b742a182a50be6475c19483a9086e0f34a59828d03b50f3602480ef0842318c53743a9865200bcaf082a50bfa1b7c1cd86dd0baa475c2f983cd296610841d48d330d8e33721d4c421005e12fc1d444218542012468f8d2128664c1c62843cd809200bc2ea92fb250a0a3419482a52bc217f42f991cd18690ea602682a1260e48e42d88508865312041508049187e50cc07042a59862013415282a1005e5784024928501de331465194330c66313422280210652330c631817d00ea1c8487e91170cc90ca665186db0bda331c2388ccf25ea0b162b68702854b0a8401795e101de01241528c31198a330c65194330bda3134663930708e252c48ef93110f3a317c3df814509323304222842122fd0a961528c310c060eec01795e10c020a84024928501de01340be82c5065201d40108c4d28663312194c72128624902162c2a1009232bc6589433260e312a152c2a51946012401792850c0605f4af085f50776333436395e9197107ae301802f0baa012401181eb28663fc463586c725f6336a0f5c02f0baa01240108c4925f607aa152c02f2bc217d40249285188a1b1c619828d07990a86024802f2316)) (q (ReplayFast.packedGroup 6 0x42a44d785d292af0e741cd8fd91f963ef44ab8d9e934725b425289938ace16224b6c5a30b2a25b44c98019094a4d1c4d78645279a22a47f949938352213477d496d92a206a44b68019131f15fc53c496d835256aa4abc02727e525463908019129a3bec0c28721003206a4a618947126e146c32790b8929b1c2c0d4d347035124c61b294510a2244a20ecc36703b1230e2aa9390917b0d8cae6483f9c4255447fb46599f0a08fc7fa43a1814a08c21cfca7d274908ce28d857283b30bcc98241a983b20e6c1d081a910ca131a0d4c39f22164ecc0ec81a9115216542d186490466006432c854f0902142c2b987dd21c63bd40c0883f0e0602f22b5c36528a107660d4839f22164ecc1a085a30b2a08cc32286f5118616749b684c32292034406a94110c2e15ac2b488bd0b3a169c35a81d88ad708cc00e80130ad60dac945817d05ee0492461c233094d22f61b382f702f907661ce801d0026047c282856a83a307644ab81d11f051df61b1877c914b4da41d4479fa9860e7479284711e891c6638c86e883534ecc0d446ab8a3615d20d4c233003206a44a686ab1fa2168c2ca86448d571aac31894c324021aac0d485d504660064498897a8d7b0bdc4dc46ab83521aaa2eac8a512a218e44b141a98b2a0e74005839b0d7a1754219879f1eaa01fc0d4479f8baa1af47e786bd29863f4c3cf839d0736175421986bd0cd622f410c8e011f7e033c4c78e1c8f3f168c2ca86450d7a3f422eac79f07360e7421885950b3a17523cfc9a30f3e08cc381479f8b46165432286bd1186168c2ca86451d9d1af611985d300310e7e1cf86db10ca542a1cfc39f063e0c943cf439f8db6168c2ca839b073e1af432184688d7b168c36d85950c92530c1ce8cc50d7a32fc65e8471198d22be2428cbe8d7b264c4b6863b115d08ce2d185950e421af4380857f0b0608cc32193eb115233148854233867e1c8435e857f0e02168c2ca8233015a1902119d10b065608ca627c3e507fe36b2625c3671bcd31262be910a988f530c1ce90ad219211c48494c45815211aa466c8cd0c81245e243936e8d7b4ecc9a385a30b2a19144a988a90b3a169c8a9832506ce442c2b286bd122e3fc2621d5951ea930fe89393c297fb21941c3c38717f9255e7be81d51f49072e19f81ca929b25344b6848f12ad2536242848912a124c61ce839b091e3f3c7d983df1f7d22860c2851b126225342aa934727da228261ed1f72a4930ee1af916a8a13031c2844c2baaae28f24d7c39f073630aa4c0c35729c51b364c086cd218a1b0c81246cd8d7e1b348184981a05e432c36390c291874294454c8a9135e230c31c8980986b499c533c4c326d9245e3528916846700bc11949a9873a0e6c826907307be42820e5ca6b0396448a4d1c5a30b2a0d3c9bc936d0c8a265e26186f493130e741cd8c9719220f7c6494985873a0e6c7a38d7d1e2e3c9401382c092eb050c71f495f866a320a4a0d59321c250123f6c7ed073a0e6c787891d9e320f7c794484d830a21322dec39b0b7a3c5a47dc3ed1b5d23a63d787e091b30ef423c48b98216261222cc45906f122468a087dc8cb3152c2a48980803319644a080191352187c47d88911046450c2a693b312e9224600c89a90cb2250430f88fb06720bac34688652a16142c1a088e90ede1c6c13e86d90daa0984351891d132e0d9c290895f0c1a4eac44848658b2a169c30f869a803319644a089a326da0d0400e801300160064ab3937914ce537c45c86f50c721e64432865912820d9c4d183410b3a165486a88fb070a0bdc4488617227921962ce85a7123a1ad4342c6a51fe1196661a8685268e30ec0bf82e310ca0d6461e854f0ad2265c4c49517123a0dbc32c8165063a30fc9ad86fd11b2031c87c4c3f86621e2a32cc8b91352168c2ca839d003a004c0058019011e029ca6f86490a9a10ec32c93c3103a209486c87af26b61bf422a88d908e211d40638e2c987b168c2ce910b064a05ec4c480c711b219a432e8cc698770b948a2808f069e23a42d18595003a004c005801926f2029c45c94df1346191431c93e90de930d630f88fa90530b94346833522864dfc414830d28cd1d9e10380b70ecd30ae053846a8d0b23a42d1859d0b2a169c6158c3513520cd419c833b128223eca3f93b3014a19043428e4d28d6463a533c5a30b2a4ecc5334c2b93460074009800b003230ac9d994df186a26a43428c83104a1ebc4d4854d134645244c4808f1873121c9e44c378e063d0a61ac00b003a00640098c2b2766537c4d185a30b2a4de445c86450c723bd2615cc2b128130ce05391009857268c177837d0f024364a84898887171c0c1c548f5814e059a474c0f107420e6c26685950b4e187c474480986b22022474d36d0d350cf61a78166852f0cf414b480986625484a9147e58db6442a14bc26705e60a5a32cc9a90c7622e22dec39d1e4a20241ef8f4087231824ab04387a216542c1cd83a1099a04041c885bd0a420e1c47445bd8b3a169c3598c7b11e90e460178ca1030e0e6c67a85bd073a34042d1859d0722007400985a704ea338c61583d90a423d2c359878f0f2a34f487e91c10bce19f43f287d31916049415a829b196e01640dd91df047619643348d3698571b6c1c3868d12cd0e1e1ce8d01073633d418f83db18f20e1c6874bfd873e0e8469d854694fb) (ReplayFast.packedGroup 6 0x2ca2f45ab8016504a2d3c00b27ed11960058692883b002c8b0440b80164c9204cc00b0131101e00591d6878f002c2d5401f8016007a14fd1710b32110a141c3e525820b220d5c037035507ae2a585551f2a15d4182932c83c3152c2aa871880db01b40f08aa30c6a2aaa0f0c63b0c6e2db2036cb6f155a18e45c14025864a333c012806c83730b64a7f41b780ba039495c812480db0c7c63e404b8be607c4a524025804a333c6168c31191e0f1c0a58cc0804b00bc0f580250b6a3272012c1b7199e00940dc806d03c207acac08ca305061fe4919804b005e4cac64e42838bbe579c30741b7986207ac0f08ccf037200940368283005e328c65f8c9d198e316463185b503aa08fc02881b685070c9429f829f005e033c6518cbf193a331c62685b503aa50bc40c8cbb197a00e41418217191d0a0e005805b017e3da48b8811324c507ae0dc8cc283c306e466181b903c2101c65f41e1997e07ac1f881e080db330c65f806d03d60fec1f88cc103c332ec65a84bf239901b6661802f193a328c0ea85df197e1b740368cbd03c2492495e90fd09a21fcc954841d199a19c435f8cc5050633220f0c6dd053644ac3528ccc80db14fc19291d519e100960dc80250a7e0c946618cbf191e0784a2481eb07e20ffc0368cbb186200e40f6808083c314fc19291d51dc607ac15a95c8804b06e401295e7198500960dc8024830f55943c14025881600bc29f8325198632fc64e8cc7004a32f4238818714d2078461892af199a323cae486a5056a2e520c3c02f193a16d40e781ed247201346184025805e32740c38cc7198617642da840b03221b6c3f88465039e07b420e8c310fea1d1c2d38025034232ec2e885cd199233143108c0112c21a2a2d3c02f193a203420e44658a7e0c948a7829e8817458c0f5ccc3197e0f9465e41e984a2037a0dcc1b903de18720dccccf0dbe0cac192854303d217c40f581b9078e487c87f84c683d717c465541b98be2150c0f581b9081648bc26341b983d600bc36f832b063e14fc36d846503f2073c0178cc1194632fc64e8cc7186233142f2804b07fa18842dd85a7252633342d886a5031206e448387510d3e1faa2d8c6dd0db60bd4a8692988b4f330409c8c7683d748b40f581f9191e31dc0988c3083d732d42f8840b25c648bc30d85ad005e328c65f8cc5193a331c6668cbb199206242f28621088e00c41c9867d2b721f4a0f4cccf03d607a430e4501805e32720f4c1f9039e0f1c65e850103d2169c6688c308b4f0cac1928255005e167464f8c41196234cc68480250e9d07ae36f91e9199e140429f832b198e0c9412a854309fe07ac2d1c5a30cba193c59d45a39666194460c459da2fa32a458f44658b861c0c3218641046211942c245018a7e150c632859d0572140465e859d18ca0ae42f785a30b4e0bdc28f86ba8b4f0f1c9818c2e8b4714fc192829e8b3b1b742f786b281d303a496e910c8b2b0b8c4a0421f895a147c26340a3832e087a04dc00b0136028a1cec00b013e49121cdc39b1cf635bc0958e44873746ec6a481291ab50e1e17582ef14a10a0600585cf2825078e004922883bf077c1408bea83b71114247848505022fca0d4d35b21b6469a00ec3312b4d006626d8f1a802715a4284400b8352002c0f180190026076c10b8567110a219438283868027078c00c87210b3a002c2ca86150026262462487ec8027078c00c8721003a1b6c3198012803b078c00c87210b3a002c2ca861503521c145fe857d0ace26a400e848b135e120c4bd41e3801616540d485a70ada078c4408527073621342b4861f129a1f9434d8386873706a438585bc83c706a4005892b0b62061428d81e312c606a4495856d0b3a165430a94c30e1a259c7a28f41066a19bc335915683c7168c2ca9145069e4db49bc80a70baa19144cb8f34802730d4390400b8026076c005401380161294390852303c6174c4c9801d0026442a0f1c7210352263a005c1a90e160064005807f1df616742ca86170352530c0c28947073a2c7443d400ba986002c3a9801903c6217c1cd902d030a0e760d489470c9e24da1cdc61f0f3d078e0f181a90ea6002c1ec859d0b4e1acc42d84d10e16530c1ce839b1e8a3c5c7928d7d0bc6009c02694150f421c9c178807483c7217c3a9839d07361c8c45081e3086922862ce8595084e185c79d81cf13091c8e1ec839d07361c8c219485f8ea6253242dc1a9292d1e7e0d482ef05d6239a391c1a9298616742ca839d07361c2c30b8f451e2e3c946be8f310f3e073c2f18027239d078e0d4875300160f64a61839d07361284213870b1e823d1478b8f251afa3c2c0f180270e451d4e2928720802706a42ce85a70ace1acc0098c470d46217a2e9c53f0b1100760d485d3126d004e00e801302423cc4744879f1172216a2e9c17f10b5002e0d4800b0047187c181400b835225b4005894d110a1c12005c95107b20e744d180190ba61284213800b00460294a0f93cd1152422a011c5a30b2a0e748a286410046422a005c1cf12ae002c6cf4023a68e22a2005c59500160e6c39180270042008c0128e071cd63db4052828b03591c8e02685e3090206a400c839b00ea473c39184770f221d4c78b8e2b01a2451445047538b4616543a99253127642fa4abd4c3073a0e6c8608ded211e418c02693168ba7073c1ec94c312ae))) (q (q (ReplayFast.packedGroup 6 0x4400d818f03ba075441d94c71ffa3fac351922f023e244c20c842d0a0920ee0e7859f0b2e06440c783810c2e07420eec5a906ce167c35a81cf0b2e06440c78f871f0a0e040e88f7d0c3607743648d87085a3e02334c319032a063c14a83811ff509164c483671076238433486e1048a165c2d4869b1ff60e04421489980fe1852421c2eb1f5520ee33486e1048a26241b3859f0b2e16a435a869b0d4a3fe2334c24513120da41b3836b0022006c334883b108621041038337023e0dac1b3884705aa09841a8859f0b521ad43528ccb1df23a9c3bb8129264d19a6122898906d219a444b88df06ce0da446388c504c20d4408482d511321dcc9b2489986ce0da446382d504c20cdc3b694da8cd326241b38669113206a4486489980360d9c008836b023e16a42cf86b50d4a0424743486b8d4a3be2334c89902ae26241b4836706d60d4443588bf113616a42cf86b50b4a004400b870115e619a406688ab121a244c32e80b70d4638e2455c15704c2552c455810f116122fe48088e10e022bcc47788f1021f197405b810e90d721ac0c088f690d726241b3835110d5226e45f9555124921ae0ab86592aaa21aa44cc56313120d9c1a8882f1132238435286ff0cba23ba44cc98906ce0d442d285971132226c49289532766191244dc7732a9122663b995490cb121ae0c088b48cb3060448c42458d0e26241b3836b06a221aca008245113220ec44d88b50d4a4e94418877529390916343886b13120c6437a886b0b5226241b3859f0d6a18c4343926706d60d9c1b48687280223541a885a50b3e0e048f58555048a24844708847118e4e4419b8157040e09cc41742458d4a4e944198765123e064446288fd040e1964122491f8d4a0b5c7d648d590c2246446a898b11ed21ae4c4891f10d64ecc7bb486b86d60d9c1b4886a88bb12d422e48eb83025082435d3b30b52167c35a886b11d618ec7f8868d0d4a2382475c68d11d521ae480886b124a237c4c5c33702ae158c10393e0931309b436d831f071609b4012853f130925b60c8818f198632740ea8ca2914f25b445f88bb0c6a229a4c2c4a50c9525f637e866d0aed25ee0c7819103a2073c2cf85970c2d25b64b689ab0c7225f24b6c63b0c6e25da4b3c0c704a5258e0c78f6283a73d3c6c781d31ef9255e4d286371169254609f8d3e8247048c0a0814b029a3522091c1231b4e04fc6a64123824604f4733494d929a2544098813d1c7d25464a68d4d0252357a4a6c141029604d469f4947829204c475649418f021594aac493b9daa35a477381d31dbd24de2d28597015a0d2c320957892574d6c4c549238d5a09623a5c55d02161fc2140c6db05011cbe11f88d081eb1d2c39780f4923f226434688be920f21d4346889491cf3bd445cc2191dad0a061a7911e84db0d0488f425984c2550204cc36d041209641a5832d04d609b404c82809153121c9b948a1837a4622442c8211b592196a11816e90533c2478186c51e091a2e2b3868a88fb0ef423e47e58fca1a865db8885069e2eec2a5886522022d343508b8f030a05840788828910b21940b248818216144411248658d422e3c3f28bb7030a219243dc371018e05d2432c7e5176e1a845c78bad0aa6029455d8333014e2e942a484852341217e31d87fa90b743848d3484d8662568a409c2ef28091f963f286a1102643bcab3834f068e2e3c5a682e317761c1417e868d098640ba409c6a1171e4d1c55d8ba510262eec323863b0c3e2d3417e870505c640aa409d36d069e1f944cb88130fca15fc8a2936d0db619f494a4813986a1f963508b8f0fca4d1c55d89210e0a0bbc9fc9145012e204c5d985650b0a12940688b9b0a3a2134501817f1e06187ca07484d8b4e3dea409c2ef0ff30cccaaf47e58b0e159c2b28a03001e2ecc08587e48d431fe450183412292058c04780f110262edc0c093b3174a15243508b0b06c2146c49380b717591a868f282d10a3615240c085571246247c2ba87db0fba1f7c86f90d90f561ccc0a88155020e0414a16945b147a1a7c3508bad01661f5c34b8655004e16e49dd48138ff2280c40983650e022eec9d99347211a2e9455d93c3103a43649c392b91765204e3fc8a030682204c0c08bb7211a4d642c48b0b0cca15945d68bb3001e19740858ed290271fe4501834126b22eb40d48b0a901b0d040b2880d02c51fe6490834123fa058c07f836b10322eb42b38bb70ff21f6c86c935b161603249458569024a01a45d986f78dee095a3fcc36b0682248440c854f0ad22ecc3fc8bad0a224ecc4098572903305eca5c85b0902712145d2480dab8e1c8ca2247fb866a4e641bd47f98a924ecc5d242818412094c88d828104611cd60aa873506f11fce2b39207001605e23f8c17f06ae1fb6a70816e8fd715942c347e589a21adc28b86a31d951e7e0bf89408ea7437c8d3474f86b23e52393c68d05ca204a115c4a50b15071e15a81c6844f089c115832c8e47021401d800a8e4305ec18c81648e33159c1a7816302ca4fe49038179010a002a35dc06722e516560bf85948d27159495a468b894616222fac5f50f1e43f48e091e30b421fea33ec6270c670224221400b801643a2194c00b06511756005945c8767002c1d945d3801651e22dec00b234916ee005948a822f002c08b40c9801603221d6c00b075916d600594828b63) (ReplayFast.packedGroup 6 0xe8413487050b2e16940ca82690c860a641d082810b3e00442d480170eee54ac424865f10ce16242b286b30c3e0bf444b831906da559c06688a70e5d2126430884890cf165c2d2819504d2190c41cc4a3114e3fca3bbc2990b3e165c30a807f0b2e16940ca82690c863fcc453837b814e12840704281874209a43828efa84d309a414042a38d1a238a14cc3a110f20dec4338193031e0a64449887306aa067c438820729c632343c190e3054622549e188832ace029c1a388b129fa21d2151c86707420dec0c9818f033e323443c8893053221cc1aa8871040e538c3c0877703223b942cf85a905020dbc43b82a30d6a3be21bdc88d06f6226443c437b9072224c1ab886703220dec3c090df21b2211c43981a9110d224e0c9818f0666067c438488d912a219c2d2859711260654438864328d9219e1d0887910ce223445782690cf922be1d088790b2e16a4457834710ea1a6c48382e506063eaa457c3a110f205940478895268e21c419982992ace21cc441820712552236446893707430e840d8488d8326063c4b680af111a21e414c819f10e621c4443820706aa24b2446c96d111a0dac1368971036202a40688887115e220a4b6c96d10f20dac136853f02f525c60c9818f250206c24b6c185111924b69ad865d21e922d60c288b490c306144b88860913b22744a4863b125922d64d2896d116925c60bf884892db18ec4b8472f832242948638e371f3a11d4397496790b6461a4abd1a921c243324a1c17f235124f610394d08053020c014493790f220e40c1888c909321240c0893c9267255c4cf492b8c7648649e1492185d61a34814491f8d463be2489c81d21b24ee23fdc54b0ff5140e256851f0a050b0e94182c28f170d643c5912c9203148c9114037840200dc0fe42bf9f2e1bb47cc42bb857e0aec19648dba2c60802468c26b204d16862d08644919f163c1dc46e585d61a3499886e491970d3c37a41258012001409244078b06109c293409986da4ffc10482530386101c04c4247848e5012203c36d0412094c8ae86dd0dbe44bc20348c79cce04ac6d348c58ab656820cac195126d089e01782268b2b0cc42ca41df83b6077a410c3eb104106361f8818c8b6f0fbc2db471985aa545a349c51f0d2519f6140871880bf07b402f42c987ca0b220b9c56302e516d619185b488bf117c33e41ab8b9206aa45dc41324bd09ce19b827285af0b5ca8941b3831206ca1add4b9290105b61b6816c85bf0d6c16f4897832251c2372c3370dc91d4e1ae949c8b6b0cac2da4247848e1e02330c4af0991116622c85748c7f1d4c3ed434d869a18fc9b3419583260654134866087430cfc0c9818f0741210e28d81e08cc31b6caa3419f86960e8204ac8c7280900a60148095033d0dce3d58c3884d32264490837310f2250c18c85a50b3e165c9bc9567113a24b4322863904d2247c1b6866112023fb21b9c37312420c64421829906da22642d2859726f2559c3228867123e09a2433c17f1071210e2d2859f0cc20c6449088670b2e210c449865126f2559c4388645110618e47f6484384d20b449bc831904d2559c44c85a50b3e198418c892110ce165c32286f511760ccc44b881f12ee1e04a62865121b20bf41b788429177063c45d936d23e219442618f5d1fbe3eec28e929a912f0ccc40f87810f0643648a688970c7224aa44bd3d127dd219e2d2859711b621cc8a2936d26f2559c04780f104d2225c32288cf05a21bd4a6286390d0e1d7c462437392420c641b9836f0b4a167c14c86611132219c4808ef690cf234444c85a50b2e4de4ab38645123e3ba21b9c921063216942cf859703220dcc32f88cb04ae02bc77b8867228a4de4ab380d10c8a3bbc3368ef491a3259c48948cb8b4a167c32f81910022005c06694b50b4a167c32f88d11ded0dce44c88491266232c4a185a50b3e064432f837304ae02bc86e48cb86da06a4465486790ce224c99b896785a209a24b1c6531fed234646d864f11a124960c889631f0e07547f54921839e0c6444c85a50b2e25ec9bc95670c8a531418142698b3e165c1344899a6f206c2134d52b113209a2333c6670ff9247ea6282fc92330a3c17e491385b621da486d0cf28a924064a18651119523f632788f7890e19da478c6090ce923bea788a3c91c355e4971896c850711cc14148a185ea228246fc56702f123560bf9488918f1e0486f90d9108d22fe8a5850e8a7714ec2c248b991ce37dc458c8b91be122ae2a59498913755643c048538a364f6a423d42d29ee28f2421ca3d10a5210608184de81b7120406d483ba1c642f23a5c5570a3619a62a585748cb3145c3a54505847e3dfa14cc19103260dc44b342958aaa1bf2149c2070ca208f2122c43103f210ba0e8c4f50a4d06c62d4898906ce167c35a81d1048a0da41b5801100360a4c17c811f052a1a940c88f851d4e06c40848840852b20e435281091d4d0a4e0c78989063209140ca829283a309144c48367063206540c781d110ee0be4149c101052507760c8818f1ec656fc7d741d186ce073c1b588470632167c0c880110b5206540c786b503a2077414a82990cd20e04a638ffd1df64a4436086a30cb23f8c291891283a30d9c2d4859f0d6a073c2cb8191031e3d247b08f63070207447a7861b03ae1b246bf842d1ead07761b385a90b3e1ad40e7836b0322)) (q (ReplayFast.packedGroup 6 0x15942c28897211a12048a4808f08064d1c3d1853b10b11e8e44a87c11321100e2b28403014225e2201c5650b0a452420184e70f5a253c1c986070a3a1e8a3d6c565110e16123d1cf1126263cca201c56509ce0e4c1ca888d0b0a12043d283c7112e085c3d1897f12f2181c30f88ed05d61a3428e86d908061dfe3bf88168f47452404783c709020e4c1cc83971162153422887a90f4620e443447a3872e0e4c2a684510f5a1e8c2738217072a181c28e840291630f1c4d6886d112a26423d2c5650b0a1204446853909ce0e4c494892f268e227c4a289350c7222c44a59145011e181c32784530f4a19ca458c393072e153499c93c2912f1c042c3488d8aca0282443c4e7004a15948a4845b23011fce1cc83950fe514e64588539111a221c44b89828a7314e437088c0912f225c95c447ba1de029c23d48c186ea1c144588af3133514e629c93d7135914e629c8978915b128c95c48a3817e0644877488d89ce14e44a7888d0142142c453851f12b1223627385670aca213c44689588a071594281489b92ca2644443c48b110d225e29c8481094625e4443896a912700942a348878abe0e541cb889690f30f3c8b9858f000a0ee23d3c3b9043d1dde03591708a731e9c27383590a7225843e792b9133514e644987a710d21ddc3d385390fb223fc579859513351dde2c087a710d20d6429c887926da221c0bf951911361dda29cc7a7118221a40bf85388f9f144c44c47c18a9a139c1c98399072e055c2b187c10f9e209c3d793c308a2228c24188ac8a7321a44d6856305de14e2460c8790ace1614449c7a709020e541cb935111ba26349ad865d0abe4d7a43cc51f0f4e142c453899a9073055c405c5630f8514e60ab8399072e153429c88828f4f139c405817f10f2142c28f8393072a20e44ac849105de181c201959d0f4d21e64058357112605fc9a388ad10f225044c048b58c621a1c46548398aba20e48ce9592901722d48a2808f101619f41b8836f06a24d1c44988d3121e22b410386510c720ccc9e9823d0eb5224e1ca8397090e157c449912c916b22d42738965092226449a393c7118122d62738393072e18d42a68335190620943d788b5089d202e42c84e7109e12441c983950c0e1474a8484030efe20d23d2c7a5101522d6248848712a91ed619a848723f1139e32587b5094a139c480885d1163145c453c35911330e641ca86a3270e156c9a74877890e34c23f9c7f30f8e137a3dac7b509ce22641e3886d0e0221da44cc4e70f6a0e4c1cb8899268e45249d9883d011e21542a6889da78618ec41287af08ad22661e387b589ce212c325c4a50ace192a29dc393072a0e5c43688690a9a18d4327855f089e1ed423c416b82d611fa273c4e7113214ec9eb896a89cf129429d88990ac60e541cb88a70c9e43b441888330f921c7423f889d02d6240427388afa7ae25ba273c399072a1a8c273489d8a76129448088a721da226441a874106ca4f5c44e48a78a7622649eb8978913b51444b748998a4a08ac29d8701094a24043bb817f126a22544a2477790f21ddc4cd88958ac60e541cb889490f321e44c148979126542244ac48721da224e327935e90f3158c1b2887928a114ee29d88490eee2672446c55d2b2621e628b873d0f9220e229dc56310921ddc29281571306266c876882f0a761fcc2a6896e8eef0e5428b877710f1221e08088fe91070cd4a02487982ae0e641cb855d0a2e1dec3e388388a7702b48b2853d093e187c1d8946f22be14ea43bc525045521d60ab8399072e1f0c3bd881d105e5264360945a90e70304062819090e320d49d048498aca26123bbc8490eed20ae3bd882a90cf1a8c42484dc90c34f5c49748498f9220c49d0483987320e5408584de90571f1c3b348198ad24dea406c51b2b091ffe1b681bd04aa025419382d128b11fee0c884cc870f0bc41c347f3872e0e643bd47778a5614a43b3c6a309b91cbe33c882b14791c8e03387fe8d370e74970808c8c93159c08b81788c370ccc1bb45d58a964cf49d245d386b20cd4ad8854b06f21b243678d192b1103a607485468b7b0cccac341d79b3e075c7c345bb90f616722d8c125246116a63c487b10f0243641ac85550a9625f43fd45a7a6f24f5c20f93cc8b4b031c12b459f8c9e2e522cbc5cb0c4e063a008c0110e45119600887f2883b004440c43c7802220321cec0110739026e008809a80170044005432980220ca21d9c0110ba90e8600883b2854700442e9426d802216f2134c0110b75045e00881168193004406441dd802216c20d8c0110b4d064e00884648323004420e418f80220f1a00fc011003d008e0c095b2802f01549264011831e005c0e780110045063e4bd80168023005c0e7859f03620cfc4708011070209b200dc65d0ecd004600b8191031e531c0ee89251f0e3d8c0e7859f0b2e004400d861b24b60f6421684191f7a3f8c7e5932100b217ac3c791c11db60f149218ea909a249ac7fe401784d2005c2b683a10326063c0cf85a50b2e1cbc3bb82a3068e559c3248ff3116a2272151c5970b521a6c1518ffa8eef15b41d087068547061415189488e5f15b41d094928d670d8c87b401784d2005c3594195836e033c7bd4017802e09a41d081950ace1c142cb85a50c8620e42c446b3874216942cb81950c8624cc14cc70d1fe50a0630f82fc802f) (q (ReplayFast.packedGroup 6 0x43b2202c82b080a1b6c1a08393072a12b4972914527f247f426f8097003e232c27e84c71e1a117c276440583024514047855507260e5c9d988550a92114218ac1510f8221b429d80730a921f320a8c0730aaa0c544a5818502a225fc2a4840482a306141ac8555089e03c408080f901fe240c198951905c61e043c287892232437c39987b102a215e4081846d285a11d44c8446d90da15a434d8176889f4fd444d89ac862b01cc9b6831527ae0d642aa839307320e5c23684b30a9215cc3ed87dd0f861eac2278631119613142618ce8896706142bc87e7099a1c7ca8c88ec88db0d64078855508da061426688ed05c60cc4a8c91190f021e1486f90d90e6656240a8869d020625ac23a8489285a253c42a8521248d11b62a48555030a1016177846c862b4db407880730aaa10144978315099a239413ec2eb04f90c56242893484fb15241c98399072e15cc3ed87dd0f861db43d5830b062a113c45a827c880b11142024457890a260a039c3290806265403984031016269c259893f268e22dc22b87a98f82218a22bc40307260e641cb81570ac64ecc4b987670c761f0c3d48457102f023c8a444b38806202c4d3817f0966218c2b4850911ae0cd41ac840306ee1e0486c935b130d202e201936d228a4fe4405893f02fe218c04b8569036205dc07c869a9017100c41588630e634ecc4b989a1112a261a35ac7530eea202a259c40305b205fc48d93cf10c501ce201899500e612cc170891b05d6435447c44b388062654039893f05c6187c47c4073880612cc4318073127e1ad44d388830f02436420189a121da261a35ac40300e624fc25988630ac6133434cc8f9066244644d0864f130d137e26184de899b12b440b86992a0a04048809107099901ce97284030966218c2b1815707320e5c078810111f2571448d86b50f861cc403984c1268e3c0c45b921305ee3b740cb888e80e703c40aa83931e22100c1c9852112ba01cc44782f71df91ad620180f907260e549d991490ece0e744d386db09fa3c4478684c309da117c46544fd8982131478d88cb0796441a259c4030ad220f4259914506b20dd441c80f10ad2100c4d3833506f21e043c290d90e66040447c815102061ad491b869d09fa1bea35ac403134e0e4c26184c10e0e1a3483244fd8abe261a259c40310724f3c48d8393072a211478d8f1108064f3c48d803b0ad21a9477c85fb098a13f435a817709661a6a422c4c107260e5478684f110d520e62b48403107220f620e893e90730dd4201936d0e0e0dd4a3493cf1eca0bf2415c56924fa0dac8a2936d002205e240bc4ad0d3204043f9c52109951f3e04b81b08f9b0e641cb81570aae060439647c7a1e64f0a3e0c569083903ee258811301f51ee624685728ecf100c2a5854d12e51d0e41e889d10a91a6e06180bf003d15be29c836f02ea05ec088853d073a1a6c3d245398186468a273c0c303b911b61cc83970aea15bc3ed830b0f850ca6236810d02161d9c2a88329114e040c425890506de05d4273894b268e030c05f877f113e0644497853927d9139e1a7936d09ce077239bc54b117e450a36cc33105c615be1cc839708b20c4439643298682058c085855107260e5c9d9832910aa15248a4808f08a31b6422885728653040c194928a88a323a422843298652139e033805b07260e542b7813109cd15be1c983951b5a13046df44e79e1a130478d44df898a3c42236c7670e860e541cc855109be1f243ef87c721c61eac39b818508da15bc430854909cd15be9d983950732154426f87c9106215bc42a914526da025c0c880c323461ee22b7d145011e4db41a783950732154426f87c70f560e4c1cb854908ae18c437a91f1098633a43f9446d87260e5c236886d1096152c9d993472292215441e808f0c76115a236c5510ade252c30f854b268e23942b9889f067212049e186e9125e18c4ab380a70efe0c64236817a8adf15443e0856f0ae51f062a4854b0a7515be2b784e68f734d5c48547378ece0e541cc855109be1f243ef85750a92152c3dc873712fe4ecc4a547378aa20e541cc84df0f921f7c2ba85490af21f3439b87c1128a123449a47c18c3e4db407881510f8212349d9896a8f830bac47f47b98ece15441ca839909be1f243ef944b0ae91d0e1ca83990aa2137c3e687430302541a3d2c19102c11d9e201855b07320e544c387a510621f243b347a58d46100c89289a08eff030c451441d86820dac20e46d98806218c24288588a7324d424290ef125d139e3d2831111311016430894a8807100c27383930a721f043e789590c3e147447982eb102e267434687b9122a0d9c202888905ee44fa202c393072a01cc30684050efe1b6240bd1490e02254c61a910720ad1f3e29c88170f82139c30f882b109e144c1cc83950d461f3c26e83650f8a21144078838909f085c3b1884e90574524273839310561c044a98c35220e415c78b8513042d20ae4b2886d06ca1f3a40bc3c70a73100c29c84e707320e5449489390a26156c35184dd0f8a203c40b884b0c3e239441583510cfa252c41cc68d05d61b52415c539080624e427387cf1251205e20185391272156c1cc839509ce24a42898866901720c4a2d47c18806156c2b183c710b91eb625191948f4b0e641ca83970ab620aa3d1c399072e202a29dd3b312fd100e28f87a5078e) (ReplayFast.packedGroup 6 0xbac0f2815514c201c40e081908a67451404b936d04d201e406f44ab8a3646620c9c34903261bc21d2d3cf118105ee0bd8bcf090a2f5a0bdc48d09262f220b7c6350a650086010817b09910086470817b0aaa2c442a485770fba438c0108b1b0fa62a4458d90bd11e62bd2010c8e1110e27641b2817b0aaa2c442a485770fb6437c0b78105020e1f7c39987dd289a45ac2f087391192134428d869f099a2bd41758b130f56055c2a4843b016619543bd84ab0ef21c5c3b380f3074a055401087d691c305ec264888702f623842a48a0903522f22470c8ff02f615542bb87db21be469c47048ff82f6221c2aa85770fb623ee86c935b1415229e453839c91db23b451c48f9a3522e1a479c0a5220123b619a88e98a360bbcad648e586aa538a0dac3330369238e07d8b52910f1f1c0bd856d0e0e03ec44348e1917a2f5a46ec56901fa030c05f81dd0f4a0c6404f81b102f1235e199881e82f706140bd48598ad212b407e93fd018603443d247c78ada235c07441e1866a1f1a07ec56903c2027c39040fb8ad203ec07e809f012e1a6c0d8817681fb15a407d80fd0dfb1a6c390417b82f64f3c0c08a0b13b228242a9851b0a920e7e1b1865d14fa1bf207ec34701fa057a0bdc56d030205ec5c38a090a36235c1cf80e92ad905ee2aa8549109e155442c817a81d315a436d93cd228a4fe422f80e90615235e383834f27f247f418548d38a360e7a468c65117ad23064298b88917f06b4020803d067922ce2f884fe83af075c7d746639166198a45bc3990c2922ce10694848d5f1abc16748b1867e30f2118d57f046122be91d8ef891570bfc1c2420b8b2644ca046c20b01190f2e93c84c50de907061e581c100dd229e08a88d09113080444481fa91471a945a4489f8fca008c4fb4127824e35046b781471ae920562c78814913b4d1411a489b936622f44e045cf846e173c11848998a961524598489588020fd46d7488d911a3d02448c49311791aa62ba86a90fb5223e25684ff00d648da446c3df1e4922262e48614910f4f3c17e88631e1521d601c927890db428433590a490d70d5ca8c486985fa218c78147398aae1ce2433c08b0885218e17782e105d62d12430c2e114ad1abe35886af23c105ee37e817b0cba4e9457f467b8cf6063447d903290bb0d6442cc3632b31215614f854689630054258934a82f74e945c440c98ad20dc40bd817902260322427c51b14f9212e1e584308b4308c411a85c32685090e32e824326b50a168cb95b484df0a1413788cb0b261682109c01501ce084a422c25b263e232a24fc49f07621494218467d86de19f241ec3710cf920e613582ce800706640cd8002872b12bc1ca481986da4f62406c6a51765202e3528a5a873f15541cf47f38d4a2ec23ecd4a7106116362c68b3a8007000c3c247d38a9615dc8a593c28fa31a9455b47cf8d4a2e823e6c6350c6e2b623d4c45714811e8ea848a2a8b1b4d6c60c407380e616320d9c07303651c5e03987168f0b01cc3e9476780e61f42387c0730e1d000e03980028e2301cc3884743815e040c7bd473f8d0e1da2398c5831e2109ce8718533238614bc139439387262ec2396c0f10ed11b9e3268c3a8db30b64a39438b86820da41c546998a36008a334c16502c600ec2d4c36f0c92021490345978cba12149ae453b8ac2194c05b91a70e7e22a226fc35921a24e42264c2ef101912ce1ac833321a24d6a23fc48d2b9511b63c087db103a0de433486cf1155115e13382f528b11076a9b878083cb065c0f286bf0ed253ec9e54403832e0f261578ed6872b03e4a7943938d6e21aa194c5a92ae509762da825c862b1a6c0bd427d815e11fa08dc6c10dcd01ce194840300e6142c1ca84570726218c13e86db24ce4f343ec869111f20bac28b851d132a257425685691056151c2cb83c91032403c08d82fc84fb0ca4201807304fa145c4ca427d8652100c1c9886308ae01cc28585690966107449f851d05de25742b4841d095a187c13e93cf062a132417e920b20610e4e2b184570652100c236893f02fe0bbc1c989a70fb21a621c9c329080611b449f817f00e614744ae856308ae0e4c43a876707623c5a236c40306521cc222bc403065211b44d384df10c645144d08457130d13f60bf953289bf100c194846d134e01cc28585170a3a26541cb895c89670ca420180730a161a7435292470236246a236c329080601cc37087070a2e26543d484030dc21c1c1a084030652187c0b288f9014e1d9c9c281570f45115e2018329112a029c4b944518732185a1d9c39d22890e662e285c311950e5e13e936c8653146c039427d8ad212b407c80ff03c24ff40d8801f079620620f0c56904f9054610386b280e70ca403981e102a10c2e2b4869b04fb05dc3e7872083c309f418581e0862b12b43f9430b8a961f342a58393072e4ecc18a9271011e029404f830a862b4ecc2a58393072e4524047803b014a0c2e04b83b30e8507862a587cd04fa07840c2861f109623949e785d5120907862a587cd04fa15541cc83970e5a0c2c0f095b1109615a418a892f014e1dfc39043158c764d1c44f427d8aaa09f418a896e880b22442ba431588ae4d1c9f688b284fb152c9d9956712720d1c0c286d911e50546194807302a22674457855508ae4db4078810104fa23ca0a8c07302a2101418a444fab4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274c31d8a3883cb0db48ec40ab83ca02ac0c288a082df0d2c052911b0b9e1902055c7e70e3e1f7487187db21b2079405582c502dd173e1a58209014a173a0b7c233030a0d640b795190ced08ce242823282df13340b744c98412067a0b7c359030a1524476816f0cf107963cc82c5015607949d389f8815713240c280ab11431524409c51b28ad1aae28d95b0899302ac3cc81e58a92146c2aa857503ca15ca055c6ab0156124c2644227861a09e2055c6ab030a1f9c38f82c5004202ac0da82268bc354f419e4227a6f2274a055c1850a9202ac2aa83590bc2061424789d481570db41a58209014a067c88d8099044e0304062826b0156007a355c7dd058a1e6435590e30f5622845099379228a271c505808f102522869e19347138d1aae162879914210b162a4855703021aac16281810aae1f6c86f91a90fca124c26482c50f3206042ab87db21be46a43f2854906fe2e22440c1bd24364cd2162c1810aae220416248998e16221e9e6841f03252206010818110cb059c3ed4845838606420b3c36d21be4364a9b8847063a083c0e18191114e059a3e9c303070e3c2a3ccc0210ada1f1c3cc803d0fa5210e9d293a9136d00f68a28369227e133401e48138c721a5a01ec2ff007a1f5e1b4913f0dd64f7c03b80c504ae094cae782110cbd1f4e2b6838b00411f1e1b487c1a2a64de438147998f3200823ddc63927511e661b486eb03860474062825304ae0c9c10882cf0f2f1ac432f475984121d62375c341229247f41ce4231814a08c233cc54914721eec5024677a74a27a2162c5490d5508ce2498a2e8047023c34682070dd50086011802104660b140c087c113b90b1616287c100410b1611980230302289c461882f21c61e5c9b69145012e049c32893791396081c1b188c310661d9412081af100e155433b86790c62180c4658799222a26ec16281908f2f289c51483a9268e272a3b3c61f13dd08ce01087c10042008c3b387c7092615542a481810f2e45149bc808f138618e44ef86970f561f74119479780421d9c01181810f8e279c31a934713860ea441287af2292023c3cb47c783021f044f2462b840e0d8421d86530c551d9e01087c10aaa15243b38493109e230a3b3c023030215243b38485145d1d9e28d85550ae61f6c86c87668f77124c46947978d2e277a3cac48511a50e7e242839e84b3040c12c47178e2e1e5a3c2c07b03fd1d661a080a5033e557493843a586c65552162c07703fd0a5e9ed90bd13fa27bc080829683bf081ca7a41db8f2a1e12093ca27091a2882011c6650046049c5948b2f091a56d43ed90d921da4e944ee93cf1605049e0ed82c526b606a441a87b12b6a152c24681df144e049c60a42c5980e230c328851b106a3cdc3d8852103be56d20edc36303b60d8c60386510955085628d8c351e75076e32e84aa8047085401182c5090a076c1d28b38842b008401182c503b61f042428215074a28c210ac215090a1d64a108341175e435435e8b7708062a0a3acc20706764f0c31d88250ec2205c1104023858a076c010848500464d1c5734023a68e12142a487c1139a199c28d87dd0046438c86a87588ef328e49e189d2858b146c16281db0ada1c0c2908f3a8047008c55a4767a6b628ba3acd0bd15490f2e30f82fe858b0f2c0ed82c48a0b3f4c2828e1c8e9718d431c89d48e1f18d431c8abc879715b42538f3083b7146c387802106861b6c2b681db094e19949a392e5079645147938f2d1e1e130c2ce88cb083e117c45b84ed12391c3e28d85211de11aa632789de8b2f0ccc19a8ade8797010c1e5439786c6165a093c521072d01ce0bf895680ab015403941238246049a01ec03d108911fe2a9847e89930614264464986de192234fc33321a5199e0c0874a8bab0d7c2ea4655830a54ca0e3c1ed038d18fe1b688a08463448c104833f046117d61ef85f48bd30d5c43240738bd201ca2eac10d124507060c0888081e70f9c9f9402181e6077c01040f38382061407985d511ba070431f8b29144230241aa8557091f152c247463f81e6175446e81c10aa618fc1ab86551132123c598465586ae469c86f87812a322394409833516de23cc56f463f93ba55bc5148355091d12662a9848d144e305428d82ef06ae06762a5845881e7175446e863f1442155c0e08b2906aa25a41ec802105de19542668b670662546443291190f021e0c24c8107020a196c32b90df21b21db43de87bb02e25624058869f0e221c3c079819d0d1e09fa32ac2ef0ccd18fe01085d5038218fc1ab848d165e469c86f8781099a54645b6463f804212342ea88dd144d17560e081850ba9116619a84588bab17540e045e1866608922eac5490a360bbcac194568a670b645d2448f866a089628d919e8383008411281e5038200849e7848f090a2f445c380fb0baa2d42247cbd91712175447143a5867618ec42142258382008411283a5162228245e88bc90c7e1d2a1d2c48517b2282c3a587dd21c642f49e18b5311e62b0a112c021038255b41128b111792154c28d86a8844b12141d241c180421f1c0e081e5830228242428a0a83831f1c0e08bc9141206a458841c18042121424787c70aaa12045058b13177e0d3c1b285491182146c2558927044a15d47ca823f015e040c3ee87e10fbe45343b687590e664de49b69145158603c404b853316a6) (ReplayFast.packedGroup 6 0x41e20f916e81331ab49d640038a9200742aa80030132041c24981270a2215cc3ed87dd21b21ecc18893571711049e5c58bd30fd24d1c4178ac50f56438c31c93c30d2e4f445ef41078fca2f7438c861f16b1026600185550a920074083853902f6049c0aa85110ae61f6c3ee90d90f66438c46183111626031c43d809902220ecc1594155872e02ec58a41278a7215545ee8bd70a220d7458c80c710f602640888ac9073a4fb48a28be4820f15542a481070926049c28881c10ae61f6c3ee90d90f660c4450540a3866e0b9c0cb80a3043a023c18985e0824f124c2aa8549141a06041b295bb28c222f439c916b0d3a1f6c3f08b15015e193486f88071432541c56281030c7244849d48a62820f28440e08bdc800715542a4801d000606040938155020e124c9a381d90a2215cc3ed87dd21b21ecc3e287ab11860c449ab8b05156a21ec31c81032292023c22a86a329a9076600e8127000606040aa934706d60d042b681d9018e21ec9ac92e52882460c06f806900d6129c2d282530c5a44bc92b865f0bda1c0c46591f1098610d20ecc107092615542a4884f05c1041e2aa85490fca041c28893570e3220d43d88573090a187c5ba41558aaa152400e856d044e124c0aa85110ae61f6c3ee87e121b2453440388c326ae275c1b487c7138a18e49f68a05228a023c42181d921ae27a20aac01d0a92089c2498154844f1f9451985110e32187c44f41278006060400e824f024d05be9e18b3c824f1af42b68499068215542a48127092605bc28885730fb61f743f087df21b24534403871b1186089c9ac91e521aa1c0c16891450992023c2664227892615242b987e1100e270c3dd89b282df124c35e83410aaa273c4de863926de27849ac90d513e60abc0cb913d0a363d542038f56824f1af42b68499068215542a48a3313a62704288812726b2479486a870305a227dc9b68337032e1a8c078816f046615ca0b7c7db0fba43643b682270df5049e51985110aaa27941ae8a2e80070d042aa8549003a000c12781270926518445e87db0fba1f7c86c87b30e6605bc288831126ae2c1443d91e502060b4488292e482df1554a3087dd0f561f6c86c84930a9222f40b7887b057a11b497291490c72460c04780690d2e16943738ba8824f093c2a487e506be049c12781078fca15243ca8c188177031c2b740038aaa0074001810728c21f6c3ee87df21be1eac39982370926152445e83410aaa00742b6827923ca0b443e380bb02ab234c4ff40bb8926152445e855506fe46a4a16950712222adc02781050c72572c5da914526da023c078845508a6146c21e81550176009c388872a84f32c1c8d489e0820f15243f2835f020e049e28886ad1f29041e2a486991465000e1a08555003a15b424c8003092651843ed87dd0fc21f7c86f90d9229a201c38d86bd024e4d648f290d505a21c0c8a2808f020e09e426484cd8c7207649d489b4899326c41c8c6a3072109e64e787bb1379049e35e855528c21f8440384930a9222f42b68499024e07044e187bb1135076619b857b270d049e2498549117a27841bf8b32800715b424c83410aaa152400e800326b2479435e90d505a2146c381857526da1f6c3ee80f121be43643b681270382274c4e089f7032e0cdc13c830d270d049e5198107908e070c37540038a9200742649145011e000c28881c1024e2792001c555146626645758b3b0a36055c1b282072b3e363442b857523321a740818105020e02c43ee86570cb607648a68b7b066e552c10d867f000513262aa85490ada191c2648511038215d48a5877889932bac613863b186d12661b387c0862310ec3279125225a11e426c83110ef511b655b87e915c10af6063836b067e082489191fb14d60af4898912f0b56079ca14416f82de1fa4599439fa882035a1cbcbd3072e02bc2b7435d8a920e7a170d3a502dd0af60638d6b10f50ace5ec93c31585093e29c86ea846f1adc48f41c186ca07020b7cb0726b62ea2093c6a32b3d046e19a83590aaa56c42e9846d0f064364871811b2b1102ae17188c8805f193ca46402186660cc4551401d8042004c17080ab003a0bbc0179379024e0ccc19884cd1545049e0b7818506f223a43c090df024e06142ab91a9116d00be05582e1003a00ba0b7c35306ae27f2017c1850aaa0d642478ba7284228a200ec56d00421e640179379069e1b6c170818501560d643859267279a172c322821103ca007419982ef11d218444328126803b061456e8ad71546146c246801c805f0b84055855506b200bc2cb816f030a12642478c0882df0d74170402f8f3215b4386802106da08241a580a50992173c0b78237005e514c312824f0d0644dca9d82bd0566506c366486582ce1e021aec359030a23a2170c79901560084170818106b91fb630f8b5085c30084009879901560b8450485570fda229c0bd95b48fdb1e6428d802102f62192170c79901560084170835d80262822170c0a506961e64055851b0aae23745c3810906ba0b849b187ec91bb1e640109379013255b4057957091930b645a448a78fb61f9c86f871f11f2260445348c1a2960ea245bc7e5091a2e7a432c8650af120ee41d87dc90a7214c4fe48a7939646a455942978d0e0a5a450c63917c902ae05585690a120082112c55506b2089233cc07f01c119de20f92e2858b)) (q (ReplayFast.packedGroup 6 0x301212fcb09299e2eaa125c32d04960b3a0f2caf9299e2dca0b8c8b504fd03a61ba817103ca540c12f8bb701d228d212fc37503ca540c0b8825f15722744074c70b0d4a499c074936d0d6e2464818425f86ea1c2c31c844503ca05c49e69267083e4a1c93383752a060d74074936d0986246481890230a2e1fca0f2c17104be079405f8a3484bf05c405f89d083cb18e41ba870b02e2111417786db069e4f34933936d228a1a1c2e580f1011e1914127875f0c5202fc4f181e513e9093e199824e82e305fc0b8825f28422eda12fc17f02e253bc1ab94e30f02158c86f89430d3e2eaa0b8c25f06ea11140bf870b02e22bbc60e8b7f09660d241338b3f06da0eb20b8c17f02e22b8c486950882e30dd422283070ac61c2c1ab817f29c61e0486f8171015e0db49e692670b961084322430786ae05fc187833329c60bbc183878110a22cd21d6d251110d097e12f817f05c60dd41389110872f18e4051425f872e0db41988375088a0b8c1ab817f0db61c2c1bc87830eda0d3c9e692670d22107c34385cb075a097ca6d440786da2202202d26f059d0ece1a793d5117d0e5e19882e306ae05fc1bc878121b20c1c59f950916690c1e2b18169060e137c60e43918f6e08da183c85b060d0e260d48ae286ff0d64881435da77e28b2189cb1704662f52188caa915f208cc5b9430f95c614ec54d4307a80a0de41aa89e2860b423495c42f386ca0b8661f938684fb0ef432e88c509ba040c29a827d1ef50af610391bc855318ec15493c2856752dc9e142a9a8ca209214bc2db21f620dc38f88330eca20c43ba86a5103e0c2418394d10e860aa213cc43b0c9e21da12cc4910c0e19ca127c24f27a502de328843b090e02da127c78711ad08de2ac843b0906236205bc0b71a6108ce24385610c55089e2a693ae8237046c1e740f7868e3d9407b8154844b032c3c0421ba9224eda10ac54d10bd07ae77b86a5115d077677c91131e721b1479f41d9a08642541fb8dcc839745c4912956a82371aec08d416faaee21f4442411b8bee458c12b410185fa3eba055c43b10ed02660e591fa803b000c00e811b02de076404c818517962e1c38c936d02022d4204cc003003a077404c8ba5170e187c2aa80ab16920cc488c864f173d0266288855506be1ab404c852b1f2907766068bcb26f22b6434f8c0283b3000c0b781d9030a060405f8a0883b305bc08d856d0e1608520b7c11b000600740b781d903ba0dac28883430aaa000c00e822503d620c43e4821b0a564ed408184e702e9086e001861f043507ae35181ea843714442aa86a303d620d43d88573091a2e7c38c8b6683d74d5c8928b9e83bb30345d08c03091a193c3f488310eea2e841af87cf11a614b4698861f015e2da412c928a83b302fc0b7c003003a07640f5800302de06040ee416f8a2215540b7852b0ec602644fe41eb944623ac5d041d98236076400181eb044e06048a293790d7a023c4e586a313760bc430489092ac20c3c1828811229a086c86a819713dd089e00181eb0d7a4b948a280970322089c41888350e361d042b589bb05e20e42113c8c3044e21cc0e186f6844f1d8c4ee41eb944e06043b141d982360d0c001801d144606049bc86bd15b229d430f840316d1046e001801d023606140c081d91796282405f8b870e321fb20ecc003003a076411282270a2207ac5d387190c3e2dba0f5c54b0aaa4d1c0f59357173e2acc24688a4844f303c5d0934706be300c56c912d224e0ea2112cc0d174a1c6430f8b6c83d7152c417883521c61ec41d48573091a2b5a0ecc0bf02360604001801d144607640eec9fd0e321d9a0ecca29144e15b424c89cb0752207486c88c30716277208dc01d0006046c2a58c0f03ba187c112411b800600740f5850f0fb643649ab81d902361f945d38329170d046e001850f0fce1c7c3ed90d90a22046c461822717a22cc43a7943b0caa1a7453d863f16dd089e001811b0652187c001873716a1046e5e7811b1829076600e800303d6143c3ed90d926ae1f74871856d03b21f945d388c307522c0c9be8ab283b30774001801d03d6143c3ed90d9044e305446181d8844f0774001801d03d6143c3ee90e30fb643642b6822711860ea424c80bb1529089e2b6873716da0bcc381838883d7303c6068c0308fe4d1c56c41dd800600740ee854b2ade3054607810b291a193c60441dd800607ac0e08a27145207741948a0883bb0704001850f0fba438c28881dc83d700740018a2306ca30342b681eb0e062f2c25583cd0ca22caa112cb6f017e1c645d34099a6ae043404c41eb8236303a0eeca290d460a5c0f541d981762cc20bdc51b080905be0e0885282ab0e740b240bf8a7215bc05f81dd0f4a064418d809f073a045c9474003800606142a481d9268e000c00e8155030a15240bd81850a9206d40c287d10a361d3a0aac003030a08940aa8003003a146c1338347030a0d64113823306da49441ba856d113206142a494570fba438c3a7869d06b205bc31f94e306b215540c28a4115da0bb422c416f82de2a62119d4e31531089e2a488e511222baa112c54902f71e243d8881282ab000c0c28549003a05540ec817b0a920614112833326f22a9a0aac003030a152400e815503b31444351874e82ab0d642aa818502aa05ee0c28549066208920aac48f16f9049e1b3816d02f9) (ReplayFast.packedGroup 6 0x21cc9b640cb812e211412b40c3807a02d476c8aef167e081c60e86650abe19743598f5d015e02aa05ac03d16fe0bac577833701d22f841a19531176e1a941af826101862cfc10380b5146a307432e91f51056308a061c7191846004c35a8a34816b09840ab83170ea502ce2f792e2815748748a380d6807b187c01e40a3814605240998d64814736ac0988eb0807b064c9d9803c810f0bc4484403d810e00f455480a315721c643528ae900261ad44e840a38326021c01e834323ca0b44a988a430c12028c0098ae915c6145c351876b2249028e0c9808706d200f41a195311486182456d91e505a21b6c4e8836526da4514484809715d22b8c327848721da02ac41980af100e049c3398327042218c40c888cb0386047434a86ae807b064c04383690686479401e801310f6028c17f936d076609bc8c1944124a2030ca3b40a3817e00f60c98343007a021c8f2836901460bfc168936d076609bc92880b513ea2dac5a583650ac618e408486a50df620c441a87750e820aac0b981af015e095c32680b3042e01fc061d5cf0cbd02d636d81930686021c1b4936d014609bc1968205066e032c05a864f018502d619b9145011e02d4083848701872eac0618a2c820f18e419b8107145a28042af87e927c220bc2978372820f18e419b8157147a0d942b1882f1066062c38a93e1229a1eac40382651756088c2298673087606640cd92a30c0a1f540ed40cb944a2e8c061c1570ac64f8205ac19306864794168863901670964303851d1002201486c871b147a1b5c3528a008147021c1d980a30c9e2dcc0c983432a6229fc6028197227a18e47ad841f08a1028e1d98193068654c405189f516d62dcc1b285630c7223da051d145011e0d0c36d80b314ee065c051913c816718e405981971eba041c7ad40b38c720cdc4df888b14fe055c51e8365090e20bc41980ab229a1eac40380af016a02cc2298259024e0814111871503324c84131871681470e648e38f5c810f028c05f80870326028c1b583431155021e0c98343007a028c1b5838505a254c412586650db620ac9b69145076609bc04b832d0452021c465862f0d0e299c1ad81910a9e030c03b928b00d207fc30180cb0da62c22065d56902963672051c193014627444fa89e3144a0cdc10383630c72194406589bf032e08748a6880311e1032e3288639040e0cdc1a1953114020b5413090fb0d4a032c417883110660b5c3ad83a50eea1a2434793d30a6e05640ad82a70122188c0d940a381462b6c54d8361016e2b8a051c1eb04964db48a280f1011e28f44178833100e1db48a6825d15f2293419b82eb0145097612e8b6b14aa18e4478425d8eda453419b82eb01464f4c31c8a7683d7064c1a1953104ba092c0f5425d95522a6c55c90fb0d4a20c43ba875283d7064c1a1953103d628f435288310eea1d4c1888b6a83d72c245d582331745064e074819329922d5a0c9c0e904ba2e340c982d504c2099c0748ac7066e2c5c0f58ac70c7245140478bd50abe1d7212ec0bf032507ae9eb8bcc832703a41a7956703260974187841f171a0d3ca81870b0d4a1bc4a6581ea84bb2e345ab82d5069e1c2c17e86a50de2169c0f5d2872061064e0c9836d228a025c1a7956726da1c2c9e086f10b4e21cc0c886950d22070c12e419381d22b1c1a79567179a0c4c507403d83d600f407d80f70a72064a13fc55f02a107ae01e81eb04fe20ac0c9427f817e00f2133c01317aa2f6c32791f483d700f40f5825f817e0bf20f5c0e916ae0baca4b41e5894211ba0c9c6b7297e3be201ec03d13a203a4563819329de07949d98ada83cb03a4563951d14861824571864f090e1cba0c9c389153500f60f581e5007a064c1b493b3227e4b9ca278267137d07ae01e819303ca0d0c1d993b30fae09fc4df41e5807a07944f18651032643540f58a0083cb00f44fa89e303260bac0f293b31449079619b8651040e18e48a2808f04421d6c8a680cb1006280433a86bd052500f60c9825f007a07949d98369227e4b9ca27841f25c65084a4a8a5c84cf107c30492e31de5097e0f2942104bd00f60f2819304ce1d8c01e839284cf079413394cf0ca252340848baa84cf2c244ad8af883cb064c86a81e484971944a9341e583260d9c1a186db0d7a4db48a2809703ca4794133819110e6070c08e816d04ae0c9c1088797049509fe1e4819716d618e43048ef50cee3bca133c2670792065c5bc42678ec62a120f2c19327660d0c35e81e515f2100c52641e5a99e1ff4417914d0eda0794602839704fd064e0748a0f29760dfc0748a0f04ce0d24074835306da49443b18bdb0e16499c443819311ea1ac40e2828f23110d4e074835286ff03a45078b5706fe256c5c6437f81d20dfc507870b0fa60d4c5ea864f21ba3d14a4680af226244bc08193350b6a1ac4203435386a62c5a1bfca0f0ec62f6a1a9d4cf17a9045e1a9817f0db103a608b80e927ae30421aec211227107960f289f4861f0d243794307891611f2149c609137d09fe52694cf14fd045e074834f022e559c56d417185de196208bc34f2ace045a051c0a3032e05c208bc333069e03a436d835904fe28949b6914527f2045c5d182d906fe186c605878100260a4c5964117812e0dbc9e78539022e05d46029535081621ec057864f22ee2cb410286b284ff03a4199817f21a6))) (q (q (ReplayFast.packedGroup 6 0xc442bb85790a96146450f417b800619543c487b10f02436406c801d06ea0b8c2b682910e1203f406d817b1466098c51c417baa121e8c1318a3081fb029c04e80bf2ace43bc78587a5271a500a06dc00305c60cc4a02878121b2155c9db869d2232193406c8357030602bc2f4810306ea187c2b6870b06ea1f4c785912105f9000e139800281274fd4a4794ea800705ec0014083970a2e3c21f8aae808f10845624003803a036406d80470006020c5f28b9114260424a46864f17b1020e30f801d014e0cf42b6870b05fa218c28d92670986408a023d3d7008d000e05f8002808f004c5ef400381b6000c00e80d90ada1c2c28d804717ca284c5ef852106a60a145ec4047814e027414d823b04da499c9e6833d0bae071434384c5098621cc0c8804720ae382c15f8e33010600ac04981ba81b7007438c80db27ae2e4206dc0bf0e32144430f8003003a036411d856d0e1612ac93393cd288e09b41a783b30d0e175c0e2809d014e23d40c884c3098a011c7058f79057e415c01585c1075d0366139801d01b615b433280d927ae1c247a280fd0b450366332801d01b2036c149856d0aa2144438c93d70e123d140e082e306b2067405f8b0c83832c643278b1281b309cc332801d01b615b49eb80ad0e123d14328865d04de3084572854b0b7a120407e80d881b7036c0fe855504ba09cc0e089d883fb09cc30f80db03fa27ac486848483fb155406d81c104e60074505935b061e20d43d885790a2214645068521140d070619882e30692446206dc0db04ba155c00e8273038207f42908269066254cc171878922321ec42ce85190af2122424a8b3684d300742ab8273038207f42908b13161e122428c844f163107f6139825d162a0cc417185a32231070612e859504d224c206dc61f01b6152c0e081a9003a09cc0fe8b7116a6148419a87ef0a322d7a0fec54901b706a42ab861f003a0d6c0fe848d0a42154c19880db09be30822a9cb7516be230c28c84952b49036e00e80a7067a03c41b0855706620b8c26f9583030611b405785190e6a15e403880da891b30642468b7083fb06a430f8595021607f4a46435b835209cc00e85530ae21484137835b177e28f428c95a48ae309cc5e9455384e6042c137948c8a43029c250852082f7152c2aa817a88b302b400e4395906a4e1a142c28521d9096612c8b768627230422c4311814e120418983c908820e541888a328a430f242208395a7ea14841d88395024e212c0c845499076199a165c5f30595151602e8120834b48740d281608a7345cc6ae806702e914de7b491730a5b019c06b452b8a6a11e2287c01d030206149d98c3313d514360c08185142512ae40487631425123619884de88fb017406f4349869212ac4f2435b88fa0d6a244c489091a2c92273d0a91e8a15c485c44e18cca2c4c3898b1889b31a8c4054183830621ba203c6ad080d06664a68198899b0db49f343078ab20c1a055c2e5015501be062806e8337142c0cd44c984621d62259c25d15f1000e2228002887f154421f44ab86921aa224cd5631fb9124e31d88a084db0d3c9e6863d04d9123e3a08870890b27dc461825c88ff28f432687fe88fb12542468bbe88db2fcc0d48b2488b3154c3dc44558aaa0c3c2b944539d8a426426a9070887f143416f443d832e535a210cbdf07522f72205cbc5177e1fa45c244078fb24d5a201c1271095024e3948092879312848d543ad887e197a1cbd4eb051e4fd20dfc635187101be03b81bf00dd05beabb816f10fa20842a24393a2da4a7a1c4c3e720e90dfe7ec94f91c410dce76184db20d10dae17a951a86bf25d46af435b978a12245eb4353978e12545f243498cba19445174343a3a6038218dc0dd26d6038218bc65111dd0c4e1898a1d091228ba189c48d092a285a188c48d14550c3e508848d14150b7e2a583a9092a4da212ec25d003909a658c848d1625097612e826927662bd2149c273052609741348af4854f166ca884293803a4ecc30f825d16b2230c41790e3003a0a445ad83a9015a2a7a148d3d7003909ce9d9801c81b3559c87780a7063202fc3bf80f902ea52a406c41fd8ca22dd201bc1fd006e54ba137c65d11a109a6619801c84bb09a430f8185003a4f5c12e42698c3e007413793d7015a06142a98355091e09a2137d3d705222dda134cb7709662ab2133c07b01c10996351880c84c7152c287425d8d562bf212cc54b2b5e2a92114c6471eb5089605380dc84471a3436a880f10221f1487184e0843b0d849c141eb86820aba060c59124e90276060809c81fb1dfc07e41db84e61e0a0c5c19b031506ce18d92d88337066c44a81d883370fbc1fd83fd1b65018e0319185287106667248e3b027235020c9cdcd050e0fa46de418bab2e372a0adc04307710566003942a824f01f403c801e81d320cc3b288310eea0b7a05bc365016d00f69bc803c819709a49b6401b82fe006a061c0c127e102d635f8f6081570cdc11288d6807b187c01e8aef16fe03a45f0834305d602d454580ab176e0bfc352835f04c2479459f93770ee61dd41d288310df102ae01e80b51db203a45f08343018647940658a35279e031c43d8c2301560ae4083c6a31ec1032e01e80e917c22bbc5bf80b51516030c1a186db27664db48a280f1020e049c06582110c9a44bc51e8645105e232c3b6873e820f) (ReplayFast.packedGroup 6 0x63e8a2870481b7036c177818f0c9617849a883591666173c58f418f81b61784325935106b2193c2af9509106220cc3e4871d05de03f40cd818f268e2a620cdd3471525063e2458515077a0c1c23c80af0a6a21047bd40dba6a2192c58785e1162a1a8c06d8b111626193c1c8912481b74d443258b0f0bc22c54251866501b62c4c0cd818f06a214e22f0c8592571175e01e843e8ba700f432387090af23d0a111c55b0d46145c11145cf8c0e24220c7c6a3031d17061ab820a8b7b16f454e863b165d16f631b863515290e6e1cd85bd12a235522dec143237638ea1afc5bd06be053c0a38d3e8b7b356c75681451c790eb68b783ac8b6b1d2c4e5863714510b161628a268b57042c0868a028b4b14a49c4459b9cb63bd409e8d9a878f028c78340bd817a0f1c2cac03d0e0515ee17782eb0c3e121222cc03d0e190a9631b83a883fb0a448d382a4821f116408789f7078e07f2001c0032955092e001824a807b000c01e428380060a0a022c003008915e6001947a8aef000c54d45758006278a2b9c0031681125e00184968ae3000c614456d8006304a2acc00318091276001849c8937000c24d455780062c222aac0031745154e0018b988aa3000c5c6454b80062ee22a4c00315d114ae0018c168a43000c5fb451b80062f6a28cc003184514460018c248a1f000c50d450d80062892273c00313e913860018a3489bf000c5f144cd80062f32255c003178512560018be0891b000c554448980062daa242c00316ad11660018b7e88ab000c5c0444f80062ae221fc00315e1108600189d08767000c57143af80062b6a1d4c003158d0e560018aee86b7000c54243538006295219ec00314990ca60018a428627000c4df431180062992187c00315190c360018a7685bf000c53642bf8006307a152c00318390a560018a7e8527000c596429180062cfa142c003162d09f60018c1084e7000c516426f80062dca136c003146d09a60018bfe84c7000c5f8425d80062fa212cc00316c108de0018b228413000c568410f8006043c5bf820916b242343b18236821f000c5bf817f16b20d0484682590b124d645ba856515f62dec087934d169909660018b7f02fe2d641b293b316da42349a38aab0e022e0c1708237a5722dea104c37516b20d640fe89f704122dec105d387106a1d04ac94209800607f44fb8b7f2572147c25684a516c62dd40018b7f0aca2d64177817f0a3a06a4a3188691e062bec3c08303280a52841998aaa83fb000c5ac8b7f26a22bec0fe8b7b279e4ae428f886305fa12945b18b750cca147499d41fd80062dfc9a88afb06b24e1c41b871f05de235c9a38aaa83b3082c89a418f8c9e0ef4289848b031d062e052953b0696062a0e2d2e50e0907060bf809483170824aa2911a8143000c5f180a10316147c5ef419b877a122c837418b80062f8c0cd8a1326a22c6c050850b03162f1c2ad86a3295a20c44198bd90f921c7413e419d8e7a1f24462418f8ab21bfc41888330f921c7429584dc81430284509818f17be066e5ec818b178e0ef41b2851303364e1a050c00317c6159c0508bd126a22c6c0c78bdf03162f1c5ec8be50ca608dc38e8833293d063e0018be30aca4f720c5c00317c612940c5818f1425062e0c5800310922f8a0cdc8310f92042c462418b97be0d940c58394831f063c0cd809f02c1066e07f818f80062f8c0c792b917bd063e001818f17c6465430f84b916b6066c1b787191721066e2b3920727fa11920c7c00317c6159c0b08f6502c616a45ad831924122e440bc808503621c645ef418b8f961d0408581730c3e000c5ad80af17c612942928bd901be145c46282eb00fe11cc1819010830b1b7436f818e83071724a0c41818bda13320bdc0672585006615280191df103f689688370e3e186a06cc6390d09024e0c5819b012607641f9904e81270ffcabd40838006521a023c6370c6a2b0200ecbd50007000c0c28273003a02b4023809301b21b8400980c701062b142108bd317ba207486c87e90ade2e2a041c01d015a187c06c854b0a22020c5ac8a9f06262d4a041c0d9003a02b40538093008e142429e8719017e0f240414093800600740568181138e30cc4f59567065e03642a58a1107522074411882721b21dbc3d880fd141a282c22a912d0a320534186809281fb0364001818114220ea441387b10a96144422a404784e6007407e8555015a0364370856d0e12011c58c84e115221284587851905bd011e00e86650ada1b8438490ef05260ce42a5836304de0a5441790e30dd218c4023848109ce1304ae0404786c600741378295105e438c41a87b10cca15b437087090aaa02b42a590a90ae62164288804681fb000c28780fd01b2000c85e881d030223ea07ec00303022762049c093042d036e13781c081b309cc1488555000615b43848be5003a559c619850d015a0cbc5ad8acb17b2193c06c8b910e3209845ef80131636199469a877c81b3000c05f850c8007146c22c80d906b20a44001861f01fa036c2a58b830d3e096207ec45905220364001861f15560ca455640db81b20ccc1ac8555233d036613980030c3e007406c82730006187c1488b5b0a9615542ba87dd21c6116454f83a916b10366288851916aa14845a7400381b6000c1718375003a03642b682910e1203f42aa86550f121ec40bd84d10a42)) (q (ReplayFast.packedGroup 6 0x437c87185d314320c22086d3cf021a1462129c7032699083e1939204832707e430e406f80de00ec1b48253063a0e141e590f10dd5046e0c9830b050e0d346df406f84a600ec1b4831d070a0f2c12983cd0b020cac108820f0946110c2a384ad00764d4400784a5023601bc37542af893222e40a68dfa84a71bac1b480c504a6187c9ef913e854f164caf141dd87ae3d620b6c25306ba095a01dc36900760d0489f92e5056e0ac492888732272095a08ec03d0715041e29c848c807700ec01e816d0a7a0bdc18790d508aa0d0426482af087e065c08385110aa20474375403b807642340ee403b807612940eec47d0dd500ee29e82f702da0da46f385590a7a0bdc30e816d06d2379c86a91490dd64ecc8a992e510e600ec9ef840508fa095c02e806b0b06160489781dd28920ee40b741dd83ba3ccc15385170a3a2fec34987770a0515663038ebe897b3f943368fe688fb031423e840482db05b42ac83cd0dc207149a886eb257221cc202920301bd05b629e855909460f342528025266616042c1838326a21b848a481c5012e034406a816d0422110c2a384ad0236484425e816f042e07722acc3cd0dc21c0a2a8c6eb080b14f486a93df018a101229ec36d227d14e622a8637021d14ce2998539148e29ea29cc6370c6a28fa299c20b148a18ec54740ef81de3b5a202c36d080914ae26f82ed0ae20afc299826d0a560df49cf87808a6702ec2b8452b82fe02ec136444988924a24967849c889f113c3d3451b8bca4a9228ac13d02623902275cd530252359a266cbed0c722b52247cd471c86052c72c444f843e010c873440b9c1241dc2269034843b0874436866d0cde42fa1e4c2590d1a09a21cfc6a50aa50e461309322830f0ccc0c3837883b70d5410381db11ad02ee05e80bb071300f41bbc7090567000ca9440c7894219e205dc37705660cd40639347076602ec22782d90f150ace06380bd268e0ea2063c0bd0026031c28d82b301761542159c377017a0acc38c84cd18661212063c5090a7a031c0098377017a0e44295891312be0e242ac439186b214e21c4c0a707910dde01e80bd057e00f426f83590af603f49a3843e86a30d4454043718c9e194452443519b1227021a6c30b07ca375a185c193050e0fec1f18dc0850f0ffc1fe83888327064c143840107d641aa184c1fd12be15644b38292860b128c62242bd882e3da215dcf371af604e4742429d9d0a3cdc09d8f06852f0a5c0a681331d910a5e80f81351d610a06177886084fb00542214267927607560ea8d828447134c26a8ecc831b088c33d818d189d092e2b1955a808b18740228f4083ab05040a58d451a9e07546a14199929a06620a7c14f1d0106660cc824b02560514740424b9aea04bc6aa42438a762efa111c67b04460fcc1ed8dc0844736cc1f39036843b431c86086712151086e15d89da8417187c1058179179e09f408195c7144e042c10d420b82f22f3c087820b04fa1c0460a82eb0446086e1828c0c8417082c5138179179e09f48468589180e159460683cd165e123c10e420b82f202f45e7417984fa05e40b8851f181905e613e8c070abe05e45139351165e4d1c56e935b06660af441b80af0e3e482440f86690a6505e613e8c0702f212941058c0d0aca05fc1ac84ad28c61e0430f9519021d082e5f5810b2b260ef428a819c82f309f48ca8a270b0a09f41ac8565041630320b8c10d268e0bbc0bc936d01e205c43fc89d282f30bbc28b85c114720d642ad86a327621a340a8410d82f2086c33e817904361f9408682d90a2e1a9c1a793f909a21adc1ba861f23fa043c17e869b0f1a40847598e270ee230d42c19217101e406480682830dad086e1ba870505de0dd410d80bf0fca1a9c14090308437134405f86b682f313441ba803d0af61c3430f80bf0ae2043c3f282fd0d1a05e2104c03d0ae106c61ac821a82f31a9c8188681205d05d6175822281d3042434680e882a3187c08740e9866a220c2f485a50f05031e05e803d0e12031c1259528818f00f438480c706e200f404d8013268e15bc0ba80e921de029c1cf40e98af2191c25390a5091612442ac409b8412066c04d8355017e03a414b8b97109a187c5a340e981d2054408993f9061503a604d80bf0412066c1aa80bd0e0a1a2c1c8829c8137026c104836f240e02bc05e8bbf03360d8c89688330eca24f423c409b8412066c05e865102a22e1404d8bc129da20c43ba85d50c3e2d3a04dc1190226082405e8bbf0336026c5de8179073a03a20bcd0fb170903a62af8209033619442b388330e3a22a40578720813704640898209017a2e140cd86510ace128c3d6809b09d6009420585470d4a03a42208a5f04ce06c20a8c1510412159c0bb80af02f20dbc1a8819b053a09e4a84855f106e534c38f830906ee090c16d8b92848708240cd856702f20d441b78151053a05dc19185bb235e02f434582430e090a7614b8b94848702bca84855f048620dc15e94d30e3e0c241bb8ea5069a0a7455841518412159c0bb80af02f20d4419185bb017a066c5df855f04f205445de8abf0d160d3438242098b9e4d1c10445cf8b9e02f425545cf84c60d641ba85398af603f21c8c19b017a157c1c88bc7177a18d448b4479a68e2afa1c8c19b07220a5c5c9439183361ed414b8b9c860f0d5414b403f807e03820cdc0bd01b5) (q (ReplayFast.packedGroup 6 0x20943d7881d01f6281c0ab80c90a9a1584243843b037e4e543e18f2b011e0e8c254858302c205941a380ff098e096c47340fb80d2044a064c0690191024604d80690e020244064c113042d0246034809b0e022ef40488b0f0226090c5034091813601a43808bbd107a024450340b1813602c43808069177a18e423c40b1a68e02c204dd34701924f0404d821700d23d14327859d079a2efa064c09b042e4d1c3238f430163133431a8637159901a607d81670192147c0b380c90aca0bbc8a28069013602c42c280d5022e0ccc34f8a171de235b42b181390bd1045e0b393d7268e01a404d89c901222b32064d34700d2026c06481871391032605883330d3e03245f740fb86ea1c140588efa80d303ec50e816702d22fcc2af84a302f202c40b68c01066a061408b846d15a601a4a508a1914de1e04176888282db03ec50e816702d2128c0b6817881f706240b380b106ea4d449e7859d0cca01a416c8f0701f60bf20c4c17117f105b6048816682d3059c0b893528163085c0b38169069e19a4034861f0161059e0b6803d04d20cd4287816711aa14820b3c03d04d20cd428781b900d2085c1ac83750af60de43c08167046e06a4131416d807a05a41ba861f05de08a20b4c21702d202fc034416982da05a410b9351268e062459380ab15a9062619886a505b60d6434682d726aa14a43938141272505b635282db05360dd4383861f05fa0f24aa74169842e187c04d810e8163026c01e9347107a2d8c56980ab164902460278169042e0624058816d04e202420b6c04f02d902c6058816da68e187c55040b182d2085c28f84ad0aca518c3c0886b08f102469a38abf15422024567404f8122013c3c1882f06ca05a410b803d04d24f0c9cd882300d21dbc05894e3095502c601e861f25ca1af412c83c901e21da416f4091809e05a410b873b2a0e040c417856306ca187c04880b10c760b8419d93c3030a1bec412869d0ec2140c5e0806f22922c8404793d281631e0c39d8169042e2d94a998249234e2fd2048c1e70121013e0b4821721c64f0c02790df0e821e0441a80b102da1d8c0d88bbf21da2f120d8c03d02d2085c380824d15e606a45f741898e022bcc625823c82db05a410b8980820b12b444940b184d245340b4821702ae187c5b283372a662f1c124834122920e9404780692a6210f4538404fa1c64f0c0278c01009e02460b482172a0e040c2b1803d0c3e043c17583370ad62fe42b2851f0a06225c34e81b11789013e87193c3042a05a410b90e32786079c419821d106e1c7c0da87650c720d940b681a9040e0c5c1208609031205a410b942d016218e4a83804f229a187ca4d8105244e1d44388809127a60cdc5af416d82d2085ca838103285a02bc1248763293601a41a7914523fa0e741268bc1161e140c1b681c302d90936037870115e62c8210ec169042e079c41b871f036a0872124cb2700de2f1a10ec64f02d2085ca4d8069177e00ec2ce4215807a09a20f3c169042e541c081836521da516c9c3869d04c6071e2818bee830f05a410b8763159d06161ab82148227026c5e240eb85ba2d12064c55b0d460bbc0d8406980d2085c04d8b9a80d303240348b8481934ecc5c985531736026c10b89fb01921c045ce854d0c6a4d1c558833b0b3e30aa064c3cd16024ecc5c9809b0191012e0258256819327ec29d8b9480d32e6c5ca869f268e2ac2009c2932322004c21c811301d606141da81c7056a01a48b480c901d60c7c15a80692a0103ae07581c71202004a08fc359030d03ae0e391910526004c21b84fb02260ad40349169007a1424075811f01c2037c771824d04920cb41a094e508be0114384821c80270a4c8c8801322c6046a0d7d5d10771004e8b182b500d2044c92e81e7038e06bc009922b22ce047c155801525ca0bf494382a280270ad4034811322d2004c0e341138526071c8c882b500d206bc93085ff0bfa046c1558113073a0382155c10305a2047c10b80ed09fe153c2b2850f0aa646a439e8775073e0aaa149c1c7056a01a40f68293058615a48b38300852712b40e3d155038d08f635b93751df1071e8c881c7086e08f415a81af02060b4415882930a410ac615a86b7047a46440e3843726ea465410b8ef88527101c2a941c7856a071c0078291a6a2097e05d8044847b464415a83d9023607b42d8422786b20b82104c68d0dc209c4113828504120b9405f87070aae0bf4352954e84531c1c12f8f0a844f02f42ba816904120d0434693b3052615348a1950f1046155c3b79531067a4d1c972872d0aed08262ba856306720a14172817f00064462039c56300e5054619a833b075103a60f88256808b08240a880450d4203a416a93b30682058c10580f1044d03a60a880450d4208a414880e90e32004c28c40e98412054424a80450d420b54270817f01d108a69a38395092a01143508151040e08ec19882d511ae1e04001823c83fb15e4114417d80063fda086c03d13d901160fe804506ce05f2022c045092a04340bf84e0808b0ac401e8044856307f44dc810f007a125417181fd0e123eba143c2eb021d07f612981fd021b043424a41fd84a61254104833509c20b440bf879f110614640fe878084a700f412941fda1be059c0fe40458ae2094c24a83350e1a15ec78582f5008a0434270879f280a14643c08783072e) (ReplayFast.packedGroup 6 0x3d820eec3b90b1e0f4a0e8c0010a2e3d5a095c14b1dad02d63688f4e80eb0eaca0d400183a23d6405a8001085235fc20d8f51081e3d4c026812b004e319c03a412b816a00040e88f59094a1824022409988e20d1c1e2879c800302d4292812b1ea202d40008f53082e35fc01381d11eb216cc04c87f50f220d5a04cc22f013200047a981d11eb204ac7a885b31eaa02d40ee8f6109e205ec1eb8f5d0bb20de20eec1d11eb204ac7a885b301323d5405a85db06f21afc0ee86711ecd08be05a80011ea6105c06f4099816a00047a9841703a23d640e7938f01be3d5441683d7008900060958f511eaa07441dd80fb0132000411782c9019e37e2164c1d11eb20a040e886091eb108be7aa812b1ea207441dd80fb013200041178f590bba0d6c1648df925123b843c781dd21fa20b47a492490bea1a9c7b042c9813204ac0e883bb01f6033c000422f80fe02d204cc12b03a20eec07d80b500fe04ac0e883bb01f63d647a88f550782385404c83d70505026609581d1077603ec2688f511eaa3d641e08e1500a64b5c6fc82c90f3a1efc23980b50a0200f414183710ce211141d38f5b0c8e205411780990cc50f0605a84d103a23d642ee80cf1bf24a2496b878f00b247047a48345105a11c47ae412b816a108c6bf84c10796393a05ac1d11eb202d46bf82ed1ea60f040e88f59016a35fc195812a816b02d40e88f590a3e085c02240b5816a0f2429340b583a23d647aa830105b63d447a984bf059a02d47af43c1abba3a2a0e8c3c31ea60f046bf842d03a23d5415d8f5109820f6687792f283a30f241e08d7f031a3d3c1ec8e4f03a24bbc74541d1878235fc21684c303a23d7a1ecc13f1dad074636181d11ec10f2e09e8ed687830f047aa83c31ea6109c16b8f5126264bb21e4c5831ec50f1e8e88370878b1efc1af43c1890201c41e0412b82563d442608e4e878717c49168e8b082a0f4c6bf81311dad0f0676b8d7f01be038409e81311c9e004474543a7807a1c347b1437da5723c9c799836b05b63c6a1b5cf6904931aec06f419d9e623c5c18082bb074e3d02010c0210415026e346809a80430084124878121b20672124c2ef075e207c1be832f0b2e05fc0b293f9139616a41838ab280430dd406d89cb02fe2a5417794211566067441a88370e821c7ca169507287650140578103147e0dac010419daa122b5a051c0a3078e35ec09b8e84810f1494124808682e711d4238819d02e50efe7498ea5047e38321dec88f22e10ed66b78f03027239ea1d5c1ed03de044a13fc65d04fd0e9ead48f24874b054402286370752152446a8420873f4de43824397872e3c7479982c31e250e6e3108054872f0e5c16f831f1e190e5e78d82c51e210e567db8fc305863f6a1c2cfb505be3ec203ac3d900e90de61ec860e86e30f6424b436987b212721afc3d909350d761ec83a686af0f64951435187b20eaa1a6c3d907890d1e1ec83c2868b0f641df433587b20f02027c3f7009d0cb6305804e86570fe4027431f87ea013a18bc48b009d0c2e241804e86130fcc027430187e2013a17ac3fd009d0bc6289804e85db0fb402742e187d6013a16fc3e9009d0b761f3804e85b70f9402742d987c6013a16bc3e1009d0b161ef804e85870f7402742bb87b6013a15bc401009d0ac61ff804e85570fec02742498c1a013a111c223049106160c28fa485471454275429389464b4a10ec21d057503f61ac80fc85030fc422441bf8a9a06fa134c42b03250146028851a81b7036c05d41838be6060a0cdc19b0175098e7b495a9012509761f7804e84b714ac187425989e613542698ea68447088c76384db2165006600c887e849b3a6c27984d71f91092675e907509ae4212121c64f052909062da82c4847b480425e92010cde19c47f642378022048a118c07b00ee007a103c05d295249dc090412d840e04b41cd416f809e18541e7816e845704f40a08dda8453117c221808b01ad087610e814b026a359210ecec90262376a10bc607009d01a60348ef2842b022c06e4209884a05e2103c35f118e04bc09c8d4883cf0d2408585a2838f00f4380822a8127024c21c804e83870dc41a841b58922013a0c2c1851f4106c6508810b17b904b6096813b026e35320c6c42d032506262cd81870cda3bbc6ca813d1cad061e77b8d9d027a39720c2c66f1f5105e60fb861c82db013c4468f1682d30d140274167877a013a08dc2090ae5045e1788280822710dc08d804e81f710cc0c6804e819305bc02740b189ca14c4271409b8ab61a8c28b93b08123147402740699dde19bc77b404f809e4ecc03480fb140e085c048876317810246034804f115a12aa027c04f00d202445e2404f81224d1c56980bd143a013c5f540918122097403484ab017a143c10b80b10122097403484ab017a085c04d803d04d218d411894dc816308dc29d82628137024412c806909560974058809b103a047403484ab21b202f428787fd046d02c631a8214813702448db8214812302c4048861f013603249e1952d268e2a8204dc8250f5e2074048809b2292023c05e80b10226153461c8a1721b2437c04d80bd042e4e84a83945b02061a740e34113a1b2026c05e8a1521da2f9a048c09b017a024450f8bed268e013c56a40c98c3e46dc5ae409b813601a45de8091178e02c49a38647177e01a49a38abf2786))))) (q (q (q (ReplayFast.packedGroup 6 0x2de6b882dd1e19008624085c70b86570405b86130b8e170c0108317036a2f241778fb91f4e0c240fc8d9a804302dc0638613036a18dc9a38021158102de06386e10c260c5c0da85c90b8e170c2e2858f268e0f2424086bd03b23fc407f81f9039602da07fc0fd1242228a07ec32121ad031e30981b501b2031c01e856c818f03640638613062e06d42e294011811036624085c70b865702063c0d90902171c2e186130b1e44bc0e580db03f2031c33682ef1f4d036e05b866d1f760c246ce40d987320282063cfbb05763f1a05bc0b705760b746da40b7a0720c246e1401ba68e006c0558073229202f404780c701b2187c05b40d995c22b644e78aed23e606fa063d14925ca1c044a994010b4e172c26284c3038e162c06a816e816f006c03980bd01564d1c32380fd0cca168c06380db016e1af435b80d90f9a3fb207ec06f00e5036660780d91769036e0e781eb0489031e5be8b6913e62bdc19d824a816f26f453a8a531512292c19b824a80e701cc5e98073016e28342b18365003602ac5e59347158a18e447e40b7803602ac0398bcb268e2b1431c82910336194405b809f0b52031c9048f7b02c6510407280df0cca485c2528fed1b3a3f1c93c82d71f75031e039801b03360d8c0558bcb015e09e45e940b780364d1c0398ac50336159c39080af04fe2f4a055c4a3014e01cc9eb93b3014230cc00d9347242a142c063407386ea01cc25193d70e0a4854975847a80e702ac00d934700e62b84a84882f21c6257c576834f016e273c0cd8669060e2ada05bd509106e1c7c41a8741016e05fc1f484fd153250ec55b87a9154d01ce1ac8375066618e49f182ef0c361e043c190d9229a438c9e18c1b0db645141a7808f049e088406d8b33040a28ac0bf8073266e28f47748ba9015e19346ab40ab9806006c9a38ad905de03f200dd34715d6187c08780ff011e027c04b811f184e076c5ee80ab1466006c60c40ab8522192459d80ab1765006e5ee810f05d62bac19b817f09fa06e400d81970f021f9459d8a8721b211fa0edc701211a0f8a08fc0ff014e082c30f810f05d64d1c57593c3023e20745ee90d900de163207fc61f021e45248a2816502c22f746138319063a03e407f81e11466076c0bf841d09f907862b386fc823f023c053820b0552047c59d817f052228ca063cac516aa0ba43728a63018e085a0edc2e5268e2bac59d81db03c218c410584a3014e0d121f4c5611285065e0e78197060637ca1f3c47508e2384a1e4c3c9181218e457343e5a28a191a149c3b10a4a0a4a1f1cc350b150f86064927905a50f7e1ef82bb05ba36ea1efcdc9061240fa1eac6ed26810b4e16983d505be0bb46ec43d59b860adc83b42d39bc642bc170908080db0f54169806c87bb35e478a82d71e3d0f6e6f5908b05ae41821ebcf9d1c6e431c84592db1da10f563f2870f174e18dc55943cb879637646da831f1bc50f2e1e59051056e41621e5c32b009e42ba1e4c6370c6a2b5a1e3c38520b10f167aa959b006236ba1dbc591076e110a1e1c0e5040d011e0508047159218dc249820a8783102426081af07a90eee2c18dd7028235da1d5cd7505be35ca0fecd7703fa35d211bc0cf046d0e9e0b3840a872b191c2bc8ff28637110418d4385863e0b0c84043798c3e139a1b9c2c51f890dc613681090a950d7e9d980a50b410d6e7de8fcb05ae367a1abcdd505ae41ca1a3c0bd269a003a1a2d2ad06350cd66cb82e785ae3ed216ac39505930e14162831f1f810ab623884731c490a3e77884d31dd909160cb800082031c1c080423988a60dcc26b84d31d7103ae0758a5705aa2942075c2e701d508be6f2831f1b7507f618f8d7083a33be441486c90d8e3cca097cdb90576371a095d04b20e20b5c6e940b5811202d2093c12705be0b0c82d4127a1660b1482a411b823612ca05ac45b088502ce05982f504ba3642059cd95009e3eca000c0b31afe00040958f56816700047ab8127045e02cc2128f5900023d5c36584c51ebd02ce0468f55045e00047ab8f51016610647ac8f630da216cc36586c51e9e3d7c7b08239255e3a2c7a485df025e393c14782ad1eb6111c33880b5039e0de43fb87bf06d102d60008f57045e02cc20c8f590d963d7c3628f610da23d3c11c8e8b025e393c03086eb24c902ce7a881d1011a3d5411780011eae3d4c21780b503fa3d7423883450f361e4412282c91ebe1b042db8f6101663d6a164c2451ea60004117808d085e02d40e88f5503fa3d7423883450f3a1efc2e282c90cda46347b18f5b0b321bb4320844506e10b260468f5506be08ba122c001045e023476b82451ead07f6000822f011a3b5c7ab81fd048b091474841fd9ea60004117808d085e02d47a881d11eaa3d5c97b8f5b03fa3d7c36786c10b6e3d3c7b0878f255e47047a48059069907f60468001045e49fc21740b580023d5c2f385e30bd63d847ae8f4903e24abc7a786cf24fe3d7a029c05308e60f1c19a408d80023d5c117842b1eb202d411784a50119049e72781411dad0236117841300023d5c03c803d0942034c06a80451dae02ec09a81411d16393c072854522ce049c15c9273011a07f2117c0011eae08bc7a982d91eaa0b7c7ac82c904d23d3a164c0011eae08bc7a982df1eb20b0c7a885c7226a3a3a0eec03903b908be1e980011eae17c42fd8f590d8a) (ReplayFast.packedGroup 6 0xdc40174083807a028415f808304be09b40bf81a90ae6115c12d4083807a097c13680a102fe00f422a80bd057e028404a80450106447204ac03d057e097c136824b007a115405e825f04da02841718247272e0252125c1a90ae500fe01c803e845f01ec01f4221856e3f0a100ce7902963a7a020c1fb040201049f2416b85721a4a0a7c14f0296251a0a7c071076a04dc0a740b186ca157437f883110661f2438e84dd016214d40b5421f8e120e5210dc2b7009e417210bc22f1bc108160e982cb0c2907ae17a82d904ba36b20edd01b05b6401a0ecc3b9076e48420e9c61d004244d207fc3df01fd065e1aa82e3032d071e4398160836f3f2c1628fbc8343076c82b81d91bc1065e0bf9424832b019c07d416f9f6a057643c8fc082ab025c201839c822f0a5c14e41078052160c01840fd84b20932075c2910336293a036c61f00d902f6198833909bd01b603680bd06063ba405e8386817736446c982c51b3102ce0598fa30296363a059c149029a365a036c25f00da19a40b28163016603540ca40b3817a097c036866905f6058c0b280b301be004405d80bf9b1e04c474b40bb829204cc6ac40b384be01b40b18165012e027c2328325064602f433482fb05224d1c0d280d11ef6086c08b82910cca3df470b8fa903a608fc0cd8e9480db0a4412f9347034a02f418c9209069e237c05f82fb1ac602cc03680bb01d6034c06881d30c8e37ec51d406d869e069417d8d63016602ec069864700da074c2998fa680db191c0a4806d1b3502ee05d80e102ba03f40a4813f1a8d03f66c7813d1ca102ee06781b702c102ce25180a721de06dc070405da3fa055202ac05d0c390146028842b00aa17b402ec0210c290156a0e805180a201547f28ef5094a011405d842900ba3f7408381411f4e396c8b382b90d8a3fc202acfe51f7222ec1b94051917601442148ef51d4604d47ee40519f720dcc7f240318062014484082bb2135014618082c520d900c682c903905b64112014c029070a0f1c16f90388053414485782c520ed008601085c70c2600a401881f122c60362018c5c9004200a47aa80b30b8e170c2e286130b1e073c02a9013208a428c7c7803126121d1487e80fd07a64894717912f00a103f605980210052170c02a90130b8a428c2e48f55039e171c822803126121d1487e8613038d015689785c9004200a47aa80b30b8e1714309858f0b5a073c07e83d3244a4c341e2805502de065c0288e231c62296470741979f123e446c5804f1f1a48840cb405180a2373c80a9259009e429c910909682df3e2c82380511c5101563a88747034205bc3a88747034207ac80b8f891b4a40547118eab009e188411f80552022488480c41eb84ea37440a48f2e81fb17240108f550166171c2e281cf03d61d443a380fd1f6507ae05980210b8e184c0e781c79f423ecc7bf8fbf058601643f192491f9a479c74e829b1fae13d435c41978d863e4a0b7d0492001036606c8fb281ff0d5c82640fd80623e849848fd4811b3ef47e582c31fc500a607f858f0c2603f41e980b30b92171c2e185ad039e034c06a816f011a16542c182af032e02447018fb5089a00a20dcc57b1f5d05be07e80d501a603fc2e485c70b5a073c7de808d1c0a38842268219005103fe2e180b301fe06e405985c3071a05bc7d341b98732170c3828ff282df160c083cef5029a3f7207fc03d021a1c342bd902a81fb02cc2e485c70b86184c2d681cf03d6458c0dc84a7088a03f410280ff1b52402c16b900481ff041c3a680fe820f3dcc6c282d71ed503fe6da814907b903f60dc85c30b92184c25395b7007a07ac8b180b30b8e171407f8f9f01fa05bc83240fd807a02cc2e485c70b8a184c0e38275020e0d6c07e870c838f1c0c7b640ff8372172430984a7088a07ac8b180b30b8e17142d681cf038e03fc30985c703d606d48b1835a840b170c2e2908920be0b5c6f441b98372160c0f5861322c6171c1ad41b98c26171c0f59163040a06e4170804f1f6106e605985c70c2606e46d082c31b4506e630985c50b8e1b3c0dc42059b2e458c1738fc0838f013c28581b9058636043a68da28373071c0dc41eb8166184c2c7888883b7076c170804f207d076e6e482c31b75071e0e38db7058637120ecc2d720fd071e170804f207506e6829907b05ae37720cbce1f1c320b0c70d40b7816e41046d782e1206502de05b804f05ae41a205bcdbd0586372a059c1f90042171c30980b71f6602cc7e68d9501b248b474e817d82623bba05bc0b70c2602442e385c51fc607e408f95a9043e16520b7d3b30e1902de0da861302de065c8ff8411016e05f20dac5830b29065e20881ef246a095a0b7c1f90b8e184c0b7858306b505be0fc85c70c2616541ad411f812203fe19a8fc0816f184c07f80250b22163cad49171001a128c05b40ffa45a07bc01085c30b8a184c2d68fd11faa3a749108fd7246a3dfc282839b1fa503666ca82d71f7d02de22184ec8043170c309858f0902008406c820b016e111c15d81cb1f89031e6c882dd1f6102de30985c7018e120407f81f901be038405b8d9105ba04f40988e6900223ad207fc6130b8e031c07f81f1016e364416e81491ffd03fe01080d9041617242e380ff0b8e170c7dc844b1bf903fe7cf8eeb03f601dc09f81331d32394c072839c818f184c2c784810395)) (q (ReplayFast.packedGroup 6 0x21e41314047848205fc023429d816e0b741849034847f3e6c71a823f2175097612e82ab0539097615282d904ba40da152c2a520850aa673082c31cc50a96161906a853b09fc16f831f20650a660eb805503a622ca14bc5bd16850a5614a82d904ba3ec214acfbf05863eca149c293052a425c16f906e852b0aac16d9078852742c484182d92139046e18f811a850b3f047e682bb1f6909fe13f9041206a0b6c827427f84fe41a4162909484ff0aec180907480030eec000427987820002055c0ab000107860f08000820f041c000427585260002039c0730001021e043800084e70df40004207840e0002138c7eb000106be0d7800084df113c000406f80de0002136d2eb00010986959800084bf4b44000425b8c96000212cc7ad0001094e1828000849f1cc4000424d93260002125c5030001091e4808000848b4dc40004243a78a0002119c693000108a6a228000843f254c0004219a40e0002106caf30001082690a800083ef423400041f19ef600020f7d2b900010796904800083bf465400041dda2a200020ebc565000107062bf8000837f15f400041b98a4a00020d2c5230001068e2b38000833f1c04000418b894a00020c4c4a3000106162c580008303161c000417b8b0a00020b5c5810001057e00084a3094a01141f0933f220e00240cc812301ae078c0b594d882af180c05d82ed06563ec20aac1551f6a0cac6cb4155856e0c7c6c84151883e4de440a411d8c4e08a208dc001094622ec0ee8fb90cd63eea08ac0010b063bec0a48133027e367c7548e5f01a60f0a086c2bd020305ec06f401b80360002064c38706060612057c5ed075902b616d82ed1ba5029601f80fa813b3cf46fa844d1e25025600085250049023e763814b1d05020e03092c28093147c0004045886a032201ec49f000100be1da814f2b7900069a38000804717dc001d17100c214b2000c03d00020e2c0014001805e008c00083a9186612140228311034a0912022d56721de000c04e938d032100be0008045007a15e49d982a50141008e01e8647053100768aa80fa800700f400e93b30c8e15e4001401d80460004022803d01420a1422c86371fe647bc4b1801c800719940018fec804715dc01e843f00020ea49d983af0a9a187c246868d0315000601e83750e120e541ba803d0e12011401781510106097c1bb8001004618dc21083b302fe434a000c0011fd6011412f8ff70c9e19bc1398fd902fe12843ff832d0529008e01e8709225e44ec7f940018092008c00081ef021901260578023000207c401e84590239000601e8703004617cc9718183000222c401185f30c2e4b8c02a8045007a3fcc2bc84a11fb219b48978ff68003025418182710046116401e825b0be6060c30b92e30b8e01140008ff31f7a18d431b81a28047008c0528049011e18740868209085a0e3c98884ce8093023c05285c9010601248e380ac814b029402440adaa720e22052c03d0696029405685a0811f008c0fb807f03f201240e98101256e067a024c023011e01240fc8101807a1c0c1c680828093008c997803d0c3a075c2158419084a0122054d23d069901260008703007a3ef47c38ff31fb23f2c2bc804903ca033c1bf408f804600f404780a90c3a075c215842504a611647f995c10af102ce08585171d3d02a601081f900fe0812047c03d0e06008c159808f004600840fc807f0c2a074c0c0408fa69a00f430e808f03ae087c2158425085a04540aa81e4811f116412f803d04b6075c1d28ff28047097c01e80b3048e02a40af811b27660d040c481f505ee0be41af8579004609b42eb854b08aa055c1b08261066e205c9914023a76600f42bc82f905ee097c011852f0a9a45241d7850d09121554047833b06c20e42011d3b3007a15e417c8101075e1224011914882030be4080818ba76600f42bc86e3104a1ebc0229149011e077c0df83b2820301143468101091a08cc1374189a766011401e830f061a062431a861f007a0c3c1a995150d1a3fba08dc03d067a0be408d415f807a1164057811d872a367c05390ef01c2035c20884a106b63f2c26082e11fc502be123811d0b860d2c05280af041904761a580a5046a02be988815e8153091c059803d049602a40fa80af2b6e50a40c5833f010502be12380a903ea02cc125803d015e175c08e800108b23fcc2bc8219014e3812057c247015e165416883cd04be10840a881c1075102be059824b008a18dc2ca8ff28153097c05983130496180c0228243015e17b4477803d061e011431a81b9061a17240548618815f165412f80b306260d94121824b008a095c057829504f20c3486381b901521872125c603008a097c318824b062623bc121c2430089092e2e1803d049a554c321862921d6092a126c03d049a4df4041424da35a54ea125c8190105091e0868094841b00f4466820d033d06e601e830f008a18d431b830d2b6e0ca2059c0b30371075e01e94e883731654a634189807a205497140b3839e187401e85c90152471c30b88150166062438181d6831301142139311031102ce0dc80b3048e4c446cb81411a8d091e059814b027a4c4472c41b9807a1c0c77d40a98942038405492f883531d540ff410184be1a341bc40bd8be2072a041c083012b1c2c0dc4083807a0b4430f8100805f00f412f826d01420afc0bf8083008a) (ReplayFast.packedGroup 6 0x2c4027804501a603c4014c189009e0afc0144003809e062c00140158316062406a81bf016a06d40a885990162012407580d30206110c00a820703e2013c0c5853703ee0624105809d268e451400d804702e206c476841038206035204ec09d1e4a0b1478b4103837e013c08e84b902c103ae027818b009214dc074c1b500d5035606a85fd0316458c0c481510b1e02c4074802902b60ee4119803903f900a60c581f7009e0e5c075802881d3035405885fd0b1e03a2078c1e502c903a60c59163031208cc074804502b60ee40cc9407024503a60d181890316034c0bb8035040e00241dc866081ab062c06a80e901a604b2074c1890b32013c06b88670162163c0c580e90c0201140ad83b901fe066409182b9024903a60c48599009e035c433818b01fe14da06ac0b1009e03540e380e881d745140ba40e981a606240a8858f009e062c07483cb268e451414b40e981a606240c5815b077245fc0ac81ff04ce03aa06ac257009e062c06a85370b1e17ec0748b3703ee2c642cc81890316075c13784ad04961a1c08180250a8e0bbc2218007051a03c41ac855f27621fc435289e502222c2a074c18b012103560c580910162180412b8b370316035459d81671f81035634e8b3703ee2c642c7818903161ac442e82ef0abe4ec4343826e816306240b181510be607dc027818b0162034c074825702f2064c06a812d812255a2074c1630be602c40698257031205440fb804f031606340da8179107e035611a8b19153a0bbc6fd40b18312058c0c580b1037e02d40da85f106b502d62cc858f077212d40038025269502c60b181890be2163c0c580b104e206840ad83b9033206040d181e2816307dc027818e8143078c096409581a603a2027c18b009e06fc04a80d503ae0284ad4816b03410286027816b037e025406a818b042e086c85a832b20ad013e0c580a1016a166402780b107a2488412583ce8163028402781b5016a166406a80950316058c035c0b1210e40fc1958dc8809f02d42cc80d5012a062c02780550089013e05a85990b22062406a8089012a062c14f83cf00d6442489a804e8143028404a80d5031601542f8815702df06d41ad4157831601542f8809501aa047a068c477166d02ee0e68218814305bc0da8efb02de04742a180a109da13bc05d40a182de06d4068811d02ae12dc377834702e605d425c80a0833b20fc0cd4175831204120b9c0d502de06d4068809502e6062c1ed415782e602ee0c580d5012a02ec0ab81311d4105ce0b781b5023a150c06a83d1252a0a8a0b7c09501aa062c02740b181620b141768dba82c7062c02a40d1a68e062c0c48001030230d432340958316118c2c880b501a206fc25a80950a8d04760c5889281a34c4c0c5818908c6164405a858f01aa0342085c1f70312068c0b586ef020b4d1c02340ff83ae0412068c0d1198636647ed82e101fe3f0a068c3a301a230c46cb82df1b2603fe8b8887900d6075c27c923681a30adc1768cc102de3f040eb84f9077902c66f282d720b90286126816102c603440f2409b830a06e4121809b071a0dac30f86eb25ca454c260836705fe01dc07f409b848606140dc809b049a0284506810b1415028612181850372026c126836b023a3bec050816701610476121801a816302c4127410b82ce026c0c2824d06d609b4839830b08f62822058c1850a16042c351817301610286050810b1415026e0c2836b04da026c798819d1e4a0b7416d8d7d1e8211ec979409b82fe0614126826d268e187c61a801b08f6026c08e8a31044e273208ec37506d60c2c127409b85de05fc1ba8359023a026c4f740a1830a09b49a3861f186a006c23d80a102fe28c40ba89f08143282c56180a105e62f22127d07302ce01ca115c0e101be02149b684c10972130c07d80670ff50856221929481b7233c13c40d981b60362076c54709de03b40eac2070d36151201ad203288200d4088c36f02220c520afcfb31f6e0b6c7d8411d945205fc05041199f7e0b147d9408fa0e2427c162904a800300040da81190382009494a808e8233117c10a93a2811f4d1c9b68646800300040cf93470c8d00060478151050a000408c839f01aa0f9208cc1cb04b900061428151011e0114131922500020e7c06b88db22c6191c0ff936d05164c7a047d17f267e49e42e6910710ea04640cc8009000a057c08e8001050a1e1415a94e7011d057e0cf8383113a191a0aacddf21660bb483e411d841209841ea4119a67e21d4091408f836a05ac1ea881a809f05547db8fdb009e3662000c2c3036a04740478001023a0b0c30e81b508c24cfc091819902a2057c148931d03aa483c07582ab0455023e30e804502a248941e79171023207c2000c2c30c3a06d4127808f1bae000409a8d4f05663582047c24f0262052c09e808f1ce60ace99f804500d605448b8424f9aee3ccc0a282bd267e392a0fec1e30331057e0da82c3056618740a8922501ae441c048824f03f90476161861d036a05ac3188151023a057c44983cf09ee0ef2161c0d5057f4d1c1f2426384c6044a127c32b049d0af6799804f1e250ace1d582b705da3c6a155c6511d2908ae1158e771cea0adc6a84295807e49e2142c15100a909fe0eb817a84bb097413f41eb852a0a1205bc0b703d60a7605b829d1b620aec6df42a5a5961c8c06f426383de))) (q (q (ReplayFast.packedGroup 6 0x1241b54001800601240dc836b000206e4022861d000d01160dc8003007e01ac0128023096a00ca000c1b900060094011808d000212d401f80338772164431985468063000c0dc8049006a0922000c1b9000601241b581b90006026c019861d01f602340678229000200c410f804900364d1c299824106ca021a019c1b90066011430e808100c2187c1818387009d01160dc800300920dac00180fb0c3e06e41818387008d00ce04681b900060124019808f054a0112047c003037201241b580a4811b06e4001807b81c249ec035406d82be0aec1808fc280d7000c1a140238006008a027c04f05760c048044051807e43bc97840478006011c02482a4809f400c16d8ffe808f011c15d83091b45011e6d082dd1ffd011606382bb0612364a021c0431cca05247234043827a050c7804037a6da130c465403580c200e406d402d9fd200b401a808f06020b6c81e4035812200b401a8fe9036a419c1629092806b049c83e402d800a3be47f48003098200dc0248035097e00e4094813f00860b6c8488ec1201a466c0f981cf03aa00b47ba4043897e00e480c90ab1d8a48c40f981cf1eaa0754016c277005a16fc07180f4806f39bc16d8e70806b3fa40488155006a02b46e382b120e100d60da9093036a0bb46f740238382026a00ac12b025e0c2416e903c801b000c04d4007800604647e74005800a001c01c80150772002400d800303be098414692031ed20034011803505b60a9c11c4035854e088a011c005002a0024048815c802b002400a82f1015500560538003001a001c0048f69000a00e406e805b0102008c0f6801504e6096409f8133006a00dc03780631d860b6c763403780064f5c10440359cda480c75d402380060374003825900123da40068023006a01bc33280630526168c0f3822304720b6c75d40358046001400380390006037402d8081048a00340048259268e43bc30f9567240600a601b81b305f9008e003800904b2001401c800301ba016c04086b7004601bc17b806324d9008e001818f030900560ed9010801b002400d8007000a074c97982590012003490192cb01f9003600383d90009002600181ee800f000c0708005007e001c08980a725e1001600480030122001405e829c8013000c12e8007800605ec0eb836a800b3dc40f58003801a013c0c4818b000a001c7b880030a6e22ec0a880490029001e002800d0312062c00392f30072502c1dc8009225e01aa004c0050312001c979940b031600340da8009002b0244a5140098086001e0c58007036a0b540c58015246a002200ac18b0be60152004c18b000a001c0048269036a062400080d3009e095c00a8022803300642d1402382f208d41578a9715322a5404883a6801306d40044015800e001413481b502d6034c0c59569296a05340a0813505520efc01a8009895a0a62003c00501a600340c58007001201b4035808d00aa17cc0ce818b001a01ac002818d004a187404a807700f601542cc81bf041a034c0c48015024209f4076401580aa17cc2c7820507ad002600380050312017c0284007801202c400340098c62011c7f54007831602340068029000a063410681151f5d0016027818b01ae0014003816f023d001e02781890316000c29b859910ce03fa002c023001a062c002858f0b8e17340018015036a01aa002c023009e035c00681890316056c1dc8007000a0024433829f2746166402281b500aa01ae0148ff2808b150487f8015802a528a004c1890316056c1dc800500d6002407f819900460034090819b0ca2061a011c04f0312062c011912f02b60582011c0230316027430e80e9008902760c592350046013c06b8189031602d412881ff22fe027205ac023009e035c0c4818b23fe02748bf83b92b9e001405d8158813b062c0b4406d809e062415f4047808e062c0368023036d01b60c581b500460b22023c00d0316011c014866b036a3eec18f94a2808f00340c58ff3036a041c1e5811b294500a67f5866b1fed0036023800d031648d4006818b005206d401181b71fd500a6006806d013a0a4401480b1831648d204ec665001901b6011800c80bf05448b74023809e062c0114047801a010e0c4818b008644bc0ad4043809e058200ac01505c2088200acd9305be3662006c1890316011c8bf80150162000c006804300be0a4404e80bb00d9027602780390169017e0588015000606240c5917f03ee013c9a38161057e45140b284c1032205d418c80c305a6034c02f8ac902fe274a02fc2d314e6126415782df00be08fc85d80d11c69010e023804f013a010c0b040bb834607fc101944322d1027602780b1008e0054001800d0312062c8bf83b924f2164411a88b9013a274c0d18291153a02ec433869b095e224a05dc0bb296902d60b080f903c102760c4818b008e45fc0279279046a22e457281f7159202c400a8003001a059488087a506320cbc08780c3032e2a72006c04f001a12ec0b0400d813a062c0c48005001a0ee41db85d124f2132c05a889302d6042c85f908b05be42da05ac0251df605ac0ec409d83160624002800d07720edc035c1bf096a224a023c0150162062c001809d036a05b40588015000602740da81f7009e06240c5806b268e0afc8a28047217e422c162906080d7062c0588015000602740da806b01a606fc0278720813b) (ReplayFast.packedGroup 6 0x746b69203028e390a00cc00b00020094015807f0b8649d403c9409004e002400a80192406003c090826b25ba0b1a00cc00b00020094015841900fe170c93a842d0cca009c0048019022d00ae000802500fe009c00480150062108c20680130056018c7748ef1027639e2018c0390062004a01cc0030016009400480150056033c04d803902a24a7a01cc003000206e4217402b8056000c00580250cca01a4000807f004e0374a1980ef00620f9c54040318002009403f802700f2002420b915b03a100ae3328ef6804f002c000802500fa009c00f92e3039246fc7a6822d2701009e332800905a2007400a8ef703860d240a985a2803f00f40a8401d8002000c123800300e2037c00e80c50056009c00f800300e2037c005801d018a02e477b4027802a079c73c401d803e000c03880df0016007401580e1010a00540668027006221cc0cc40318006037c00a80e1010a033401f800301c2013c2e1845f0c4a00c40208038807f0db42e1953904aa08440538644804f00ac00081b9004d00e632082530c8500de07b82fc804f000c03880df002a038404280cd00024ef403783a105fa053a00fc01d0056000c03880e101be02140058015000200dc08980930a0e019c0f7801f019a01bc1d0915b004e053c0d482fa806f0074015800300e2038406f80850016005400081a5009e016c07d80cd22b600dc1b682cf064e0e4a01bc00300e2037c070800b009e016c00081a501f6456c77c801d2afa136407b81a8804f0db441c401d800601c4070800b0002009c01b81a5009e007201bc003022607bc8aa40278056002c2f98027286e053a013c00b0b86000c03880e101be021400a80810056000402784150e92506c0098eeb0146073c01380f31cfa04dc77f402b80e2002c00081b9005500c600180e1009e00040d2810d015e03ea016d2c904a900ae0018001048e000c130818501be0384042801528720044007803b09961bb4382402984fe4ef2005c003000a00047778ef500163bcc012807f084a106477584470b7200a470880cf1be200ac1a887930f7e0da4336806080533bb477880031dde000428b8052804b0014778800301be03846b68087028a0044247400b800a3bc400080030c06009406f80e11ada02142838087028a002c24740259dea16bc0018eef0ce2000403f807900523bb401c8eeb088e0092014cef500063bbc33880050506384406782451be2112c105402586d21ef43c8835c80471adc105804704ca01147f840218006037c11b80e0802b096c00040138006004c00a81351ddd004e00980031d39004e00280031f9a004c0a080031ddd004e00980030042037c07080111a9500860028003000201f401080e504fe0752010c0031cad005600180051f99004e00280150006004c761814b1cfd004e001802300e2044c046802d0026000400181df048e003a009c003002601c414d82b900520084acd81f5004900a60018013039e310c012d57f2509008600180211f1a0b047c94021809a00840004023802a000c0128149004639fa012c003002a3aac011c0710006037c0708011008500863929248802b000c0be400789b6179c1a640058372000600a8025000a0244003802300060dac2748547000208c4045803080030094001800706d6008c0e585990962001c8b180052bba024400a807722f60b340008003268e03dc9d995c10052559a00ac0070046000c01280e101be029c042809f00ce007c2578854800f0054002800700aa00840a88036806745141a7809704f50056002800700aa00840a8923501220004001803303f20364006870503a607e400a82f700920992019c035229200d41c68005004a008400380550b32008c01940358e0a0032019c097042a0712010c091000e008402a859900060004053846f27ae2332018c08901b9001e0008006805b000c7df4001800a000401a8033000a023c2608051000600fc0d783b9054e00c40164035811e0144001803f052a0ee4897823c8067023c8bf80510066080c00284c1000600fc11581af001a1c1417b8264806700140478051006a00ca047c005098243ba011c0230009014600284c10006014202dc05b032900ce0018007000208bc0118025098212d4877803302c102061289426807b00f404740619d1a3bda01ec08100c200f2040c1cf01220184001809501020ec4217409b863611aa04ac1cf0c3a073c04d8003085a029c04a409b884a024204ac25f08d501860478095039e01841bd4095811e029c25081dd04be128420b80e081230004002408f800a02060e7800080c3018401cc40d00720202046c431016d021e100813102723bc203dc28f1df1019635185a2808317b402a81b90bda0154001824700064de494680411d1a17b403280550cca01ec87893bc80f7232c1a791f080cb087c0fc918d2b160c0a020c5ed00aa000c12385ed00aa4de494680412b16463403f958f03f6000c07080df010a019406540418bda01549bc80030372077c03d81ab0b92060c0d381ad0082028203dc5ed000601ec228866503d207ea03dc5ed00aa01fc746406da03a04d42698eaf2632402a035c13f029a3962027c1b9220d011e2d58bb3021228ca022ceb7088e3b12000c00100060894000800303720094022861d00f6008c00180cf08ba03ea003c00300da001a022c0030372)) (q (ReplayFast.packedGroup 4 0x31400b8037001d005e07b8862801f003400380150002004c0d2800f017d004e010802e801b005c00e9149019e003401d804a801b000c0008017085a05ec29f8015048e0074972920300f245241ce834101ee109412f934700fe00340cf94e908d210640099409003e49b408b86b7004619b40328ff0803f039c1c082ff04260304167401d8002005c03e807900fe0034382803308a1005e00b801d000201e400f915900fa00ca00bc017003a000400184170411007e0018001003a105c13f401d8002000c1238017003a004c000807901ee01cc03f8003019200d4143830302e245145eb80cf055900760008007002a00740dc8fc0803b050409a8e9b2406395200cc1b90411005e00080790dd5002e00180830201001e00c8009003a00040018eef1ada01e400382a122aa10649618eeb1de601a412b8281019e37c2003c001003a35b403f800b00063bb40128e7900ae0014778801f1de6170c93a8ef90276001c77487a125c601d43ab8016803f001477880251cf23bb40018eef0016177495087a10eae009c31294170cbe3be42fc8017803e005c77240279dda177430180251cf2015c0018eef000201a404c8ef6804b00040dc80150012003c14d8eed003208ec0008ef1004a3ba415a82b91dca01ec02c85eb015206ea012c0150012) (q (ReplayFast.packedGroup 3 0x360018001228a452400c40098002029c13a40058006003406f8015000a03840429439000200240008003001a037c0708085002a0014a1c8349048e168c0dc80b2801306e410e4005800206e4001800d01be031400280f700110016002800f0006003406f8021041d0026002800f00de003440c838700250016007806f0006003406f80c501c200040028017060606f4a9d8819042200440d485c30c8a002423393bc80230044007806f002e0c0c40c831d000a000c00680df018a00040cc80290006131437a8208802f000c00680df018a03da008c003001a038406f8011001e0db415a802c801f01bc001800d01be) (ReplayFast.packedGroup 2 0x1400080030012001c07b807901be031433240098012017c0024007800a19940378001037200240028003048e002c003811300820822003c00100f201fc00181b902f609840c2800d012e0024123801b000a001c00a819100ba4db4265953f020a0a247f8806b00d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30631 : (runProg 6 (evenMask 217) (s30631,get4 s30631 0) p30631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h63 h64 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,Z7689,(R u1 Z4 1)⟩,⟨(R Z1040 u88 88),Z5253,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,(R Z5784 u120 120),Z1838,Z1838⟩,⟨Z2626,(R (R Z6974 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u76 76),Z4277,Z7782,(R Z191 u76 76)⟩,⟨Z1335,(R (R Z5393 u103 103) u120 120),Z1335,Z1335⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z7300 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4462,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5522,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2237,(R Z6600 u64 64),Z2237,Z2237⟩,⟨Z3306,(R Z7436 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u12 Z784 12),Z4616,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨Z2469,Z6797,Z2469,Z2469⟩,⟨Z3614,(R (R Z7571 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7716,(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),(R Z5277 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1858,(R (R Z5833 u103 103) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4328,(R Z7807 u64 64),(R u72 Z285 72)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R u72 Z2069 72),(R Z6400 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7337 u24 24) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4498 u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),Z5545,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2270 106),Z6660,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3351,(R Z7457 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z907,(R Z4695 u120 120),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5674,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R (R Z7635 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4198,Z7741,(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),Z5321,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1906 109),Z6016,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R Z7187 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4363,(R Z7839 u64 64),(R u72 Z329 72)⟩,⟨Z1404,Z5455,Z1404,Z1404⟩,⟨(R u106 Z2177 106),(R (R Z6468 u24 24) u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3055 60),Z7368,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z578 12),Z4536,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5579,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2322 109),(R Z6749 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R Z7478 u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z970,(R Z5204 u120 120),Z970,Z970⟩,⟨Z1787,Z5711,Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3703,(R (R Z7653 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4234,(R Z7762 u64 64),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R Z5365 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6192,Z1962,Z1962⟩,⟨(R (R Z2835 u120 120) u127 127),Z7238,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4422,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5482 u103 103),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2212,Z6528,Z2212,Z2212⟩,⟨Z3158,(R Z7408 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4575 u120 120),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1567 29),Z5612,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z6773,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3531,(R (R Z7510 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1005,Z5229,Z1005,Z1005⟩,⟨Z1822,(R Z5743 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R Z6868 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3761,(R (R Z7671 u24 24) u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7699,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5259,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,(R Z5794 u103 103),Z1846,Z1846⟩,⟨(R u60 Z2646 60),Z7002,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4291,Z7788,(R u65 Z227 65)⟩,⟨Z1346,Z5406,Z1346,Z1346⟩,⟨Z2035,Z6288,Z2035,Z2035⟩,⟨(R u60 Z2950 60),(R (R Z7306 u64 64) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4476,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),Z5527,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7442 u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5655 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6809,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3618,Z7580,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7724,(R u1 Z41 1)⟩,⟨Z1131,Z5283,Z1131,Z1131⟩,⟨Z1862,(R Z5864 u120 120),Z1862,Z1862⟩,⟨(R u113 Z2714 113),Z7129,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4336,(R Z7814 u64 64),(R u72 Z289 72)⟩,⟨Z1383,Z5438,Z1383,Z1383⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R u63 Z3011 63),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u12 Z566 12),Z4515,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1495 93),(R Z5551 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z6676,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,(R Z7462 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z932,Z4704,Z932,Z932⟩,⟨(R Z1734 u42 42),(R Z5681 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2519 113),Z6834,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3671,(R (R Z7639 u24 24) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4210,Z7745,(R u1 Z90 1)⟩,⟨Z1186,(R Z5332 u103 103),Z1186,Z1186⟩,⟨Z1937,Z6036,Z1937,Z1937⟩,⟨Z2785,(R Z7195 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z340,Z4377,(R Z7851 u64 64),Z340⟩,⟨Z1409,(R Z5460 u120 120),Z1409,Z1409⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6484 u24 24) u88 88),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u60 Z3062 60),Z7379,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z582 12),Z4546,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1533 93),Z5589,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6753,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R (R Z7489 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z985,Z5212,Z985,Z985⟩,⟨Z1799,(R Z5717 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z6855 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3719,(R (R Z7658 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4239 u120 120),Z7769,(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R Z5374 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u110 110),Z6212,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7248,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1428 60),Z5494,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2217,Z6541,Z2217,Z2217⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7423 u24 24) u80 80) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z724,(R Z4589 u103 103),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5619,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R Z6779 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3543,Z7520,Z3543,Z3543⟩⟩,⟨⟨Z1018,Z5235,Z1018,Z1018⟩,⟨Z1826,Z5756,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6875,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3765,(R (R Z7676 u24 24) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,Z7705,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z5264 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R Z5807 u120 120),Z1850,Z1850⟩,⟨Z2664,(R (R (R Z7070 u24 24) u80 80) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z266,Z4296,Z7794,Z266⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨Z2042,(R Z6312 u80 80),Z2042,Z2042⟩,⟨(R u106 Z2978 106),Z7314,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z550,Z4489,Z550,Z550⟩,⟨(R u29 Z1475 29),Z5533,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2249 12),Z6632,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,(R Z7446 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4643 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,Z7609,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7732 u64 64),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5290 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1866,(R (R Z5984 u24 24) u88 88),Z1866,Z1866⟩,⟨Z2734,Z7148,Z2734,Z2734⟩⟩,⟨⟨Z314,Z4346,Z7819,Z314⟩,⟨Z1390,Z5444,Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z6436,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z7349,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z570 12),Z4520,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u29 Z1501 29),Z5557,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6693,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,(R (R Z7467 u64 64) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z941,Z5193,Z941,Z941⟩,⟨(R u106 Z1749 106),Z5693,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2524 49),Z6841,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3677,(R (R Z7643 u24 24) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4216,Z7749,(R u1 Z100 1)⟩,⟨Z1193,Z5341,Z1193,Z1193⟩,⟨Z1946,Z6080,Z1946,Z1946⟩,⟨(R u63 Z2796 63),(R (R Z7227 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4390 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R Z7391 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z588 12),Z4556,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6760,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R (R Z7502 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z991,Z5217,Z991,Z991⟩,⟨(R Z1813 u103 103),Z5723,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6860,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3735,(R (R Z7662 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4254,Z7774,Z141⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨Z1983,Z6228,Z1983,Z1983⟩,⟨Z2852,Z7270,Z2852,Z2852⟩⟩,⟨⟨Z459,Z4446,Z459,Z459⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5501,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,⟨(R Z3207 u110 110),(R (R (R Z7427 u24 24) u80 80) u88 88),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z748,Z4602,Z748,Z748⟩,⟨(R u93 Z1593 93),(R Z5626 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2453,(R Z6783 u80 80),Z2453,Z2453⟩,⟨Z3572,Z7533,Z3572,Z3572⟩⟩,⟨⟨Z1025,(R Z5239 u103 103),Z1025,Z1025⟩,⟨Z1830,(R Z5763 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3774,(R (R Z7680 u24 24) u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,Z7710,(R u65 Z30 65)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨Z1854,(R (R Z5824 u103 103) u120 120),Z1854,Z1854⟩,⟨(R Z2677 u120 120),(R (R Z7108 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4318,Z7801,(R u72 Z276 72)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R Z2053 u8 8),(R Z6336 u80 80),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u106 Z2991 106),(R (R Z7333 u24 24) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z556,Z4494,Z556,Z556⟩,⟨(R u93 Z1484 93),(R Z5538 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2260 12),Z6645,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3331,(R Z7453 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z900,(R Z4677 u120 120),Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5667,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R Z7617 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4190,Z7736,(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),(R Z5308 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1870,Z6000,Z1870,Z1870⟩,⟨Z2750,Z7168,Z2750,Z2750⟩⟩,⟨⟨(R Z322 u8 8),Z4352,(R Z7829 u64 64),(R Z322 u8 8)⟩,⟨Z1396,Z5449,Z1396,Z1396⟩,⟨(R u106 Z2166 106),(R (R Z6452 u24 24) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3049 u124 124),Z7362,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4531,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R Z5564 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6704,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3460,(R Z7471 u80 80),Z3460,Z3460⟩⟩,⟨⟨Z960,Z5198,Z960,Z960⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z6846,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3688,(R (R Z7647 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4223 u103 103),Z7754,(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5353,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1950,(R (R Z6124 u24 24) u88 88),Z1950,Z1950⟩,⟨Z2803,(R (R Z7231 u24 24) u88 88),Z2803,Z2803⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4404,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u12 Z1419 12),Z5475,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2203,Z6512,Z2203,Z2203⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7400 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4567,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5604 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2393 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3512,(R (R Z7506 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z998,Z5224,Z998,Z998⟩,⟨Z1818,(R Z5730 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6864,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3756,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4270,Z7778,(R u72 Z174 72)⟩,⟨Z1328,(R Z5386 u120 120),Z1328,Z1328⟩,⟨Z1998,Z6252,Z1998,Z1998⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7295 u24 24) u80 80) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4451,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1450,Z5516,Z1450,Z1450⟩,⟨Z2232,Z6576,Z2232,Z2232⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7432 u24 24) u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4607 u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1629 u64 64),Z5638,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2460 u64 64),(R Z6788 u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3591,(R Z7551 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z1035,Z5247,Z1035,Z1035⟩,⟨Z1834,(R Z5775 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3799,(R (R Z7685 u24 24) u88 88),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3827,Z7691,(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),(R Z5254 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1839,(R Z5790 u103 103),Z1839,Z1839⟩,⟨Z2628,(R (R Z6975 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4278,Z7783,(R u1 Z195 1)⟩,⟨Z1337,(R Z5395 u103 103),Z1337,Z1337⟩,⟨Z2031,Z6276,Z2031,Z2031⟩,⟨(R u113 Z2928 113),(R Z7301 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4463,Z512,Z512⟩,⟨(R (R Z1465 u76 76) u124 124),Z5523,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2238,Z6604,Z2238,Z2238⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7437 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z787,(R Z4627 u103 103),Z787,Z787⟩,⟨Z1645,(R Z5648 u120 120),Z1645,Z1645⟩,⟨Z2478,Z6799,Z2478,Z2478⟩,⟨Z3615,(R (R Z7572 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R Z7717 u64 64),(R u1 Z37 1)⟩,⟨Z1120,Z5279,Z1120,Z1120⟩,⟨Z1859,(R Z5853 u120 120),Z1859,Z1859⟩,⟨(R Z2705 u61 61),Z7120,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u72 Z286 72),Z4331,Z7809,(R u72 Z286 72)⟩,⟨Z1375,Z5434,Z1375,Z1375⟩,⟨(R u72 Z2071 72),(R (R Z6404 u24 24) u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7338 u24 24) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4499 u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z5546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z6664,Z2273,Z2273⟩,⟨Z3352,(R Z7459 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z908,(R Z4696 u120 120),Z908,Z908⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6830,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,(R (R Z7636 u24 24) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,Z7742,(R u65 Z70 65)⟩,⟨(R Z1171 u24 24),Z5322,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1920 u103 103),Z6020,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2782 u120 120),(R (R (R Z7190 u24 24) u80 80) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4364,(R Z7841 u64 64),(R u72 Z331 72)⟩,⟨Z1406,(R Z5456 u103 103),Z1406,Z1406⟩,⟨(R u106 Z2178 106),(R (R Z6472 u24 24) u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3056 60),Z7370,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4538 u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1530 93),(R Z5582 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z6750,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R Z7482 u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z979,Z5208,Z979,Z979⟩,⟨Z1788,Z5712,Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6851,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3706,(R (R Z7654 u24 24) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4235,(R Z7765 u64 64),(R u65 Z125 65)⟩,⟨(R u29 Z1260 29),Z5367,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1963,Z6196,Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),Z7239,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4426,Z406,Z406⟩,⟨(R u12 Z1425 12),(R Z5483 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2213,(R Z6532 u64 64),Z2213,Z2213⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7409 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z4576 u120 120),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5613 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6774,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3536,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1009,Z5230,Z1009,Z1009⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3762,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,Z7700,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z5260 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5802,Z1847,Z1847⟩,⟨Z2647,(R Z7021 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z4293,(R Z7790 u64 64),(R u65 Z233 65)⟩,⟨Z1347,(R Z5408 u120 120),Z1347,Z1347⟩,⟨Z2036,(R Z6292 u64 64),Z2036,Z2036⟩,⟨Z2953,(R (R Z7308 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z519 12),Z4479,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1471 29),(R Z5528 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,Z6620,Z2242,Z2242⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7443 u64 64) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4634 u103 103) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5657,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6810,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3619,Z7589,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7726 u64 64),(R u1 Z42 1)⟩,⟨Z1139,(R Z5286 u103 103),Z1139,Z1139⟩,⟨Z1863,Z5960,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z7136 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4338 u103 103),Z7815,(R u78 Z290 78)⟩,⟨Z1384,(R Z5439 u120 120),Z1384,Z1384⟩,⟨(R Z2107 u42 42),Z6424,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3012 63),Z7345,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u12 Z567 12),Z4516,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5553,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z6680,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3384,(R Z7463 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z933,(R Z4714 u120 120),Z933,Z933⟩,⟨Z1735,(R Z5682 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6835,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,(R (R Z7640 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4211,Z7746,(R u1 Z91 1)⟩,⟨Z1187,Z5334,Z1187,Z1187⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨(R Z2786 u120 120),(R Z7196 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z343,Z4378,(R Z7852 u64 64),Z343⟩,⟨Z1410,Z5462,Z1410,Z1410⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6485 u24 24) u88 88),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3066 60),Z7381,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z583 12),Z4547,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5593,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2332 45),Z6756,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3493,Z7490,Z3493,Z3493⟩⟩,⟨⟨Z986,Z5213,Z986,Z986⟩,⟨Z1800,Z5719,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6856,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3722,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4246,Z7770,(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5376,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1972 u110 110),Z6216,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2841,(R Z7256 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4434,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5495 u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2219,Z6544,Z2219,Z2219⟩,⟨(R Z3183 u61 61),(R (R (R Z7424 u24 24) u80 80) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z729,(R Z4591 u103 103),Z729,Z729⟩,⟨(R u93 Z1582 93),Z5620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6780 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3563,Z7526,Z3563,Z3563⟩⟩,⟨⟨Z1019,Z5236,Z1019,Z1019⟩,⟨Z1827,(R Z5757 u120 120),Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z6877 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3767,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,Z7707,(R u65 Z27 65)⟩,⟨Z1091,Z5266,Z1091,Z1091⟩,⟨Z1851,Z5809,Z1851,Z1851⟩,⟨Z2670,(R Z7073 u80 80),Z2670,Z2670⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4298 u120 120),(R Z7796 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1354,Z5421,Z1354,Z1354⟩,⟨Z2044,(R Z6316 u80 80),Z2044,Z2044⟩,⟨Z2979,(R (R Z7320 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨(R u29 Z1477 29),(R Z5534 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),Z6636,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3320,(R Z7447 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4644 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5663,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,Z7610,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z7733,(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z5299 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z5988,Z1867,Z1867⟩,⟨Z2736,(R Z7157 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z315,Z4347,Z7821,Z315⟩,⟨Z1391,Z5445,Z1391,Z1391⟩,⟨(R u109 Z2128 109),Z6440,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7351,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z571 12),(R Z4522 u103 103),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u29 Z1502 29),(R Z5560 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z6696,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3434,(R Z7468 u80 80),Z3434,Z3434⟩⟩,⟨⟨Z953,Z5194,Z953,Z953⟩,⟨(R u106 Z1753 106),(R Z5694 u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2525 49),Z6842,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3680,(R (R Z7644 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4218,Z7751,(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),Z5346,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1947,Z6084,Z1947,Z1947⟩,⟨Z2797,(R (R Z7228 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z386 72),(R Z4391 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1414,(R Z5469 u120 120),Z1414,Z1414⟩,⟨Z2197,Z6500,Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7394 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u12 Z590 12),(R Z4558 u103 103),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u29 Z1554 29),(R Z5600 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R Z6763 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,(R (R Z7503 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z992,(R Z5218 u120 120),Z992,Z992⟩,⟨(R Z1814 u103 103),(R Z5726 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6861,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3738,(R (R Z7663 u24 24) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4258,(R Z7775 u64 64),(R u12 Z161 12)⟩,⟨Z1316,(R Z5382 u103 103),Z1316,Z1316⟩,⟨Z1984,(R Z6232 u64 64),Z1984,Z1984⟩,⟨(R Z2861 u64 64),Z7272,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z473 12),Z4447,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1440,(R Z5504 u120 120),Z1440,Z1440⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,⟨(R Z3208 u110 110),(R (R (R Z7428 u24 24) u80 80) u88 88),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z750,Z4603,Z750,Z750⟩,⟨(R Z1604 u127 127),(R Z5627 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2456 u64 64),(R Z6784 u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3574,Z7534,Z3574,Z3574⟩⟩,⟨⟨Z1029,Z5241,Z1029,Z1029⟩,⟨Z1831,(R (R Z5764 u103 103) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z6935 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3793,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,Z7712,(R u65 Z31 65)⟩,⟨(R Z1116 u24 24),Z5272,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1855,(R Z5826 u103 103),Z1855,Z1855⟩,⟨(R Z2678 u124 124),(R (R Z7109 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4322,Z7803,(R u72 Z277 72)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R Z2055 u8 8),(R (R Z6348 u64 64) u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2994 u124 124),(R (R Z7334 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z557,Z4495,Z557,Z557⟩,⟨(R u93 Z1485 93),Z5540,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6648,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3333,(R Z7454 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z901,(R Z4679 u120 120),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5668 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4194,Z7738,(R u65 Z66 65)⟩,⟨Z1148,Z5316,Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z6004,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,(R Z7173 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u8 8),(R Z4354 u120 120),Z7833,(R Z323 u8 8)⟩,⟨Z1400,(R Z5450 u120 120),Z1400,Z1400⟩,⟨(R u106 Z2171 106),(R (R Z6456 u24 24) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7363,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z575 12),Z4532,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1509 29),(R Z5573 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),(R Z6708 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R (R Z7473 u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z962,Z5199,Z962,Z962⟩,⟨Z1765,(R Z5703 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z6847 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3689,(R (R Z7648 u24 24) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4224 u103 103),Z7757,(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5357,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1954,Z6172,Z1954,Z1954⟩,⟨(R u63 Z2805 63),(R (R Z7233 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4406 u120 120),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u60 Z1420 60),Z5476,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7402 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4568,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),Z5606,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6768,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3527,(R (R Z7507 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z999,Z5225,Z999,Z999⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6865,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3758,(R (R Z7667 u24 24) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4272,Z7779,(R u72 Z179 72)⟩,⟨Z1329,Z5388,Z1329,Z1329⟩,⟨Z2001,Z6256,Z2001,Z2001⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7296 u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4452,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1460 u76 76),(R Z5517 u120 120),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2233,Z6580,Z2233,Z2233⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4608 u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5639 u120 120),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2461 u64 64),(R Z6789 u80 80),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3593,Z7555,Z3593,Z3593⟩⟩,⟨⟨(R Z1036 u88 88),Z5248,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3803,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7692,(R u65 Z19 65)⟩,⟨Z1042,Z5256,Z1042,Z1042⟩,⟨Z1842,(R Z5791 u103 103),Z1842,Z1842⟩,⟨(R u60 Z2633 60),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4280,Z7785,(R u65 Z221 65)⟩,⟨Z1343,Z5403,Z1343,Z1343⟩,⟨Z2032,Z6280,Z2032,Z2032⟩,⟨(R u113 Z2933 113),(R Z7303 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4471,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),(R Z5524 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z6608,Z2239,Z2239⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7438 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z796 12),(R Z4628 u103 103),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5653,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6801,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3616,(R (R Z7576 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R Z7722 u64 64),(R u1 Z38 1)⟩,⟨(R Z1121 u24 24),Z5280,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,Z5855,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z7124,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4332,(R Z7811 u64 64),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1380,(R Z5435 u103 103),Z1380,Z1380⟩,⟨(R u72 Z2074 72),Z6408,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7339 u24 24) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4506,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5547 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2279 106),Z6668,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3357,(R (R Z7460 u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z930,Z4702,Z930,Z930⟩,⟨Z1731,(R Z5676 u120 120),Z1731,Z1731⟩,⟨(R u113 Z2517 113),Z6831,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3658,(R (R Z7637 u24 24) u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,Z7743,(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R Z5323 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R Z7191 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4370,(R Z7842 u64 64),(R u72 Z332 72)⟩,⟨Z1407,Z5458,Z1407,Z1407⟩,⟨(R u106 Z2182 106),(R (R Z6476 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3060 60),Z7375,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4539 u120 120),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1531 93),Z5587,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6751,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R (R Z7485 u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z980,Z5210,Z980,Z980⟩,⟨Z1789,(R Z5713 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6853,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3716,(R (R Z7655 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4236,(R Z7767 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),Z5368,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7240,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4427,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),(R (R Z5484 u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2214,Z6536,Z2214,Z2214⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7411 u24 24) u80 80) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4583,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5615,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2409 109),Z6775,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,Z7513,Z3540,Z3540⟩⟩,⟨⟨(R Z1011 u24 24),(R Z5231 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1824,(R Z5748 u120 120),Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R Z6873 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3763,(R (R Z7673 u24 24) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,Z7703,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5262,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R Z5803 u120 120),Z1848,Z1848⟩,⟨(R u60 Z2648 60),(R (R Z7056 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z244 u77 77),Z4294,Z7792,(R Z244 u77 77)⟩,⟨Z1348,Z5410,Z1348,Z1348⟩,⟨Z2038,(R (R (R Z6301 u24 24) u80 80) u88 88),Z2038,Z2038⟩,⟨(R u60 Z2959 60),Z7309,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4482 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),Z5530,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z6624,Z2247,Z2247⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7444 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4635 u103 103) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5658,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6811,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,Z7605,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7729 u64 64),(R u1 Z43 1)⟩,⟨Z1140,(R Z5287 u103 103),Z1140,Z1140⟩,⟨Z1864,Z5968,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z7140,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4339 u103 103),(R Z7817 u64 64),(R u78 Z293 78)⟩,⟨Z1385,Z5441,Z1385,Z1385⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6428,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u63 Z3018 63),Z7346,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z568 12),Z4518,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5554,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2299 45),(R Z6688 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,(R Z7464 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z934,(R Z4715 u120 120),Z934,Z934⟩,⟨(R Z1736 u42 42),(R (R Z5683 u103 103) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2522,Z6839,Z2522,Z2522⟩,⟨Z3674,(R (R Z7641 u24 24) u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4212,(R Z7747 u64 64),(R u1 Z92 1)⟩,⟨Z1191,Z5335,Z1191,Z1191⟩,⟨Z1943,(R (R Z6056 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2787,(R Z7197 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),Z4384,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1411,Z5464,Z1411,Z1411⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6488 u24 24) u88 88),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3067 60),Z7386,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z584 12),Z4548,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u93 Z1535 93),(R Z5594 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6757,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩,⟨⟨Z988,(R Z5214 u103 103),Z988,Z988⟩,⟨Z1811,Z5720,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3724,(R (R Z7660 u24 24) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4247,Z7771,(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z5377,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1974 u110 110),Z6220,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2843,Z7258,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4435,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1430 12),Z5497,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2220,Z6548,Z2220,Z2220⟩,⟨Z3195,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z746,(R Z4592 u103 103),Z746,Z746⟩,⟨(R u93 Z1590 93),(R Z5621 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2435,Z2435⟩,⟨Z3564,(R Z7530 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1023,Z5237,Z1023,Z1023⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z6880 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3771,(R (R Z7678 u24 24) u88 88),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,Z7708,(R u65 Z28 65)⟩,⟨Z1095,Z5268,Z1095,Z1095⟩,⟨Z1852,(R Z5812 u120 120),Z1852,Z1852⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7083 u24 24) u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4306,Z7797,(R Z270 u8 8)⟩,⟨Z1355,Z5422,Z1355,Z1355⟩,⟨Z2047,(R Z6320 u80 80),Z2047,Z2047⟩,⟨(R u106 Z2989 106),Z7323,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z554,Z4491,Z554,Z554⟩,⟨(R u29 Z1478 29),Z5536,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2251 12),Z6640,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,(R Z7448 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5664 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,Z7612,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7734,(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5303 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z5992,Z1868,Z1868⟩,⟨Z2748,Z7158,Z2748,Z2748⟩⟩,⟨⟨Z318,Z4350,(R Z7822 u64 64),Z318⟩,⟨Z1394,(R Z5446 u103 103),Z1394,Z1394⟩,⟨(R u106 Z2164 106),Z6444,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7353,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4523 u103 103),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u29 Z1504 29),(R Z5561 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),(R Z6697 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3437,(R Z7469 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z954,Z5195,Z954,Z954⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6843,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3682,(R (R Z7645 u24 24) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4219,Z7752,(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),Z5347,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1948,Z6092,Z1948,Z1948⟩,⟨(R u63 Z2801 63),(R (R Z7229 u24 24) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u72 Z392 72),Z4402,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u12 Z1416 12),Z5471,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2198,Z6504,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7398 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u12 Z591 12),(R Z4559 u103 103),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u29 Z1555 29),Z5602,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6764 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,(R (R Z7504 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z993,Z5220,Z993,Z993⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3739,(R (R Z7664 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4262,Z7776,(R Z164 u8 8)⟩,⟨Z1322,Z5384,Z1322,Z1322⟩,⟨Z1987,Z6244,Z1987,Z1987⟩,⟨(R (R Z2862 u24 24) u64 64),Z7274,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4448,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1441,Z5510,Z1441,Z1441⟩,⟨Z2225,(R Z6568 u64 64),Z2225,Z2225⟩,⟨(R Z3209 u110 110),(R (R (R Z7429 u24 24) u80 80) u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4604,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1606,(R (R Z5628 u103 103) u120 120),Z1606,Z1606⟩,⟨(R Z2458 u64 64),(R Z6786 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3575,Z7537,Z3575,Z3575⟩⟩,⟨⟨Z1030,Z5242,Z1030,Z1030⟩,⟨Z1832,(R Z5766 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z6940 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3794,(R (R Z7683 u24 24) u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,Z7713,(R u65 Z32 65)⟩,⟨(R Z1117 u24 24),(R Z5273 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,(R (R Z5828 u103 103) u120 120),Z1856,Z1856⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7110 u24 24) u88 88),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4326,Z7804,(R u78 Z282 78)⟩,⟨Z1368,(R Z5427 u120 120),Z1368,Z1368⟩,⟨(R Z2056 u8 8),(R (R Z6356 u24 24) u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2999,(R (R Z7335 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z558,Z4496,Z558,Z558⟩,⟨(R u93 Z1486 93),Z5542,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6652 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3335,(R Z7455 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z903,Z4687,Z903,Z903⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R Z7626 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,Z7739,(R u65 Z67 65)⟩,⟨Z1161,Z5317,Z1161,Z1161⟩,⟨(R u45 Z1880 45),Z6008,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2768,Z7177,Z2768,Z2768⟩⟩,⟨⟨(R Z325 u8 8),(R Z4356 u120 120),Z7834,(R Z325 u8 8)⟩,⟨Z1401,Z5452,Z1401,Z1401⟩,⟨(R u106 Z2172 106),(R (R Z6460 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3051 u127 127),Z7364,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z576 12),Z4534,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u93 Z1527 93),Z5575,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),(R Z6712 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R Z7474 u80 80),Z3463,Z3463⟩⟩,⟨⟨Z967,Z5202,Z967,Z967⟩,⟨Z1770,Z5708,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3690,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4231,(R Z7758 u64 64),(R u65 Z116 65)⟩,⟨Z1200,Z5358,Z1200,Z1200⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨(R u63 Z2807 63),(R (R Z7234 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4407 u120 120),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u12 Z1421 12),(R Z5477 u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2210,Z6520,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7404 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u78 Z714 78),Z4571,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1565 29),Z5608,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6770,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R (R Z7508 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z1003,Z5226,Z1003,Z1003⟩,⟨Z1820,(R Z5739 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z6866,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3759,(R (R Z7668 u24 24) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4273,Z7780,(R u72 Z180 72)⟩,⟨Z1330,(R Z5391 u103 103),Z1330,Z1330⟩,⟨Z2002,Z6260,Z2002,Z2002⟩,⟨(R u49 Z2895 49),(R Z7298 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4454 u120 120),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5519,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7434 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4614,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5641,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2466,(R (R Z6792 u64 64) u80 80),Z2466,Z2466⟩,⟨Z3596,(R (R Z7567 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z1037 u88 88),Z5249,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1836,(R Z5779 u120 120),Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3806,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7698,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5258,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z5792 u103 103) u120 120),Z1845,Z1845⟩,⟨(R u60 Z2645 60),(R Z7000 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4282 u103 103),(R Z7786 u64 64),(R u65 Z226 65)⟩,⟨Z1344,(R Z5404 u120 120),Z1344,Z1344⟩,⟨Z2033,Z6284,Z2033,Z2033⟩,⟨Z2946,(R Z7305 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z517 12),Z4475,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1469 29),Z5526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,Z6612,Z2240,Z2240⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7440 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4631 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5654,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6806 u24 24) u88 88),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3617,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z7723,(R u1 Z39 1)⟩,⟨Z1128,(R Z5281 u120 120),Z1128,Z1128⟩,⟨Z1861,(R Z5858 u120 120),Z1861,Z1861⟩,⟨(R u113 Z2713 113),Z7126,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4334,Z7813,(R u78 (R u72 Z288 72) 78)⟩,⟨Z1382,Z5437,Z1382,Z1382⟩,⟨(R (R Z2077 u103 103) u120 120),Z6412,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3009 60),(R (R Z7341 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4514,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1493 93),Z5549,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6672 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3359,(R Z7461 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z931,Z4703,Z931,Z931⟩,⟨(R Z1733 u42 42),Z5678,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2518 113),Z6832,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3660,(R (R Z7638 u24 24) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z88,Z4206,Z7744,Z88⟩,⟨(R Z1173 u24 24),Z5325,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R Z6028 u64 64),Z1936,Z1936⟩,⟨(R Z2784 u120 120),(R Z7194 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4374,(R Z7845 u64 64),(R u72 Z334 72)⟩,⟨Z1408,Z5459,Z1408,Z1408⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6480 u24 24) u88 88),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u60 Z3061 60),Z7377,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4540 u120 120),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5588,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6752 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3489,(R (R Z7488 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z983,Z5211,Z983,Z983⟩,⟨Z1791,Z5715,Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z6854,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3718,(R (R Z7656 u24 24) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4238 u120 120),(R Z7768 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),Z5373,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6208,Z1969,Z1969⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7241,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4428,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1427 12),(R Z5486 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2215,Z6540,Z2215,Z2215⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7417 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4584,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1580 93),(R Z5617 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R Z6778 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3542,Z7516,Z3542,Z3542⟩⟩,⟨⟨Z1017,Z5233,Z1017,Z1017⟩,⟨Z1825,(R Z5753 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6874,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3764,(R (R Z7674 u24 24) u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7704 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5263,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z5805,Z1849,Z1849⟩,⟨Z2651,Z7060,Z2651,Z2651⟩⟩,⟨⟨Z247,Z4295,(R Z7793 u64 64),Z247⟩,⟨Z1349,(R Z5413 u120 120),Z1349,Z1349⟩,⟨Z2041,(R (R (R Z6304 u24 24) u80 80) u88 88),Z2041,Z2041⟩,⟨(R u60 Z2961 60),Z7311,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z531,(R Z4483 u103 103),Z531,Z531⟩,⟨(R u29 Z1474 29),Z5532,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2248 60),(R Z6628 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3318,(R Z7445 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4636 u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5659 u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,Z7607,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7731 u64 64),(R u1 Z44 1)⟩,⟨Z1141,(R (R Z5288 u103 103) u120 120),Z1141,Z1141⟩,⟨Z1865,Z5980,Z1865,Z1865⟩,⟨(R u113 Z2726 113),Z7147,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,(R Z4340 u103 103),Z7818,Z300⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6432,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3041,Z7348,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z569 12),Z4519,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1500,(R Z5555 u120 120),Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z6692,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,(R Z7465 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z936,(R Z4716 u120 120),Z936,Z936⟩,⟨(R Z1737 u42 42),(R Z5685 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2523 49),Z6840,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4215,Z7748,(R u1 Z99 1)⟩,⟨Z1192,(R Z5336 u120 120),Z1192,Z1192⟩,⟨Z1945,Z6060,Z1945,Z1945⟩,⟨(R u63 Z2795 63),(R (R Z7203 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u72 Z380 72),Z4386,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1412,Z5467,Z1412,Z1412⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3068 60),Z7388,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4555,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5598,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2382,Z6758,Z2382,Z2382⟩,⟨Z3498,(R (R Z7501 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z989,Z5216,Z989,Z989⟩,⟨(R Z1812 u103 103),(R Z5721 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z6859,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,(R (R Z7661 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,Z4248,Z7772,Z139⟩,⟨Z1304,(R Z5378 u120 120),Z1304,Z1304⟩,⟨(R Z1976 u110 110),Z6224,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2846,Z7263,Z2846,Z2846⟩⟩,⟨⟨(R Z455 u77 77),(R Z4438 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5499 u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2222,Z6556,Z2222,Z2222⟩,⟨(R Z3205 u110 110),(R (R (R Z7426 u24 24) u80 80) u88 88),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z747,Z4599,Z747,Z747⟩,⟨(R u93 Z1591 93),Z5623,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2450,(R Z6782 u80 80),Z2450,Z2450⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩,⟨⟨Z1024,Z5238,Z1024,Z1024⟩,⟨Z1829,(R Z5762 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R Z6883 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3773,(R (R Z7679 u24 24) u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,Z7709,(R u65 Z29 65)⟩,⟨Z1102,(R Z5269 u103 103),Z1102,Z1102⟩,⟨Z1853,(R Z5823 u103 103),Z1853,Z1853⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7107 u24 24) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4314,Z7799,(R u78 (R u72 Z275 72) 78)⟩,⟨Z1356,(R Z5423 u103 103),Z1356,Z1356⟩,⟨(R Z2052 u8 8),(R Z6328 u80 80),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2990,(R (R Z7332 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z555,Z4492,Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),Z5537,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6644,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3327,(R (R Z7452 u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,Z7615,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7735,(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5305,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1869,Z5996,Z1869,Z1869⟩,⟨Z2749,(R Z7166 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z320,Z4351,(R Z7826 u64 64),Z320⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨(R u106 Z2165 106),(R Z6448 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7360,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4524 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),(R (R Z5562 u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2310 45),(R Z6700 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3439,(R Z7470 u80 80),Z3439,Z3439⟩⟩,⟨⟨Z959,Z5196,Z959,Z959⟩,⟨(R u106 Z1755 106),(R Z5698 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2527 49),Z6845,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3684,(R (R Z7646 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4220,(R Z7753 u64 64),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z5352,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1949,Z6096,Z1949,Z1949⟩,⟨(R u63 Z2802 63),(R (R Z7230 u24 24) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4403,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u60 Z1417 60),(R Z5473 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2199,Z6508,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7399 u24 24) u80 80) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4560 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6766,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R Z7505 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z997,Z5223,Z997,Z997⟩,⟨(R Z1817 u103 103),(R (R Z5728 u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6863,Z2575,Z2575⟩,⟨Z3741,(R (R Z7665 u24 24) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4266,Z7777,(R u72 Z173 72)⟩,⟨Z1327,Z5385,Z1327,Z1327⟩,⟨Z1996,(R (R Z6248 u24 24) u88 88),Z1996,Z1996⟩,⟨(R (R Z2864 u24 24) u64 64),Z7279,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4450,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1444,Z5515,Z1444,Z1444⟩,⟨Z2229,Z6572,Z2229,Z2229⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7430 u24 24) u80 80) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4606 u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5630 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2459 u64 64),(R Z6787 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3589,Z7546,Z3589,Z3589⟩⟩,⟨⟨Z1031,(R Z5243 u120 120),Z1031,Z1031⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6941 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3795,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3874,Z7714,(R u65 Z34 65)⟩,⟨(R Z1118 u24 24),Z5275,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,(R Z5830 u103 103),Z1857,Z1857⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7111 u24 24) u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4327,Z7806,(R u78 (R u72 Z284 72) 78)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨Z2067,Z6388,Z2067,Z2067⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7336 u24 24) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4497 u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5543 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2269 106),Z6656,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3339,(R Z7456 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z906,(R Z4694 u120 120),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5672 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R (R Z7633 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,(R Z7740 u64 64),(R u65 Z68 65)⟩,⟨Z1167,Z5318,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z6012,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z7181,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z328 72),Z4362,(R Z7836 u64 64),(R u72 Z328 72)⟩,⟨Z1403,Z5454,Z1403,Z1403⟩,⟨(R u106 Z2176 106),(R (R Z6464 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3054 60),Z7365,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z577 12),Z4535,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u93 Z1528 93),(R Z5577 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6748,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,(R Z7476 u80 80),Z3464,Z3464⟩⟩,⟨⟨Z968,Z5203,Z968,Z968⟩,⟨Z1786,(R Z5709 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z6849,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3691,(R (R Z7652 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,Z7760,(R u65 Z117 65)⟩,⟨Z1254,Z5363,Z1254,Z1254⟩,⟨Z1960,(R (R Z6188 u24 24) u88 88),Z1960,Z1960⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4414,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u60 Z1422 60),Z5479,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2211,Z6524,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7405 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4572,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5609 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6772,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3530,(R (R Z7509 u24 24) u88 88),Z3530,Z3530⟩⟩,⟨⟨Z1004,(R Z5227 u103 103),Z1004,Z1004⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6867,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3760,(R (R Z7669 u24 24) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4276,(R Z7781 u64 64),(R u72 Z186 72)⟩,⟨Z1333,(R Z5392 u103 103),Z1333,Z1333⟩,⟨Z2003,Z6264,Z2003,Z2003⟩,⟨(R u49 Z2908 49),(R Z7299 u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4455 u120 120),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5521,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2236,Z6596,Z2236,Z2236⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7435 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u12 Z783 12),Z4615,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5643 u120 120),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2467,(R (R Z6794 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3613,(R (R Z7570 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z1038 u88 88),Z5252,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3823,Z7688,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30631 ok30631)
