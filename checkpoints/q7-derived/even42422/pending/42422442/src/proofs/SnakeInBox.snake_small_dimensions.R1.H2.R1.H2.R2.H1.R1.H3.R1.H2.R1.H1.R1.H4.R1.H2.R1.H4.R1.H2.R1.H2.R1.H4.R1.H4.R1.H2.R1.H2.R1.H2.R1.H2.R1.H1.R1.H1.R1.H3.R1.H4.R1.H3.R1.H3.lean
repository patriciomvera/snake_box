import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s30402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (node (lf 10478164998020038606860) (lf 8855401004873196158992) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047669808) (lf 8855355985369596788782) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 107761669537806) (lf 16040927463) (lf 16040927463))) (node (node (lf 13355901063) (lf 94568469520412) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 8265060162915189489688) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044945627757707400) (lf 747682759421771784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 127556503011396) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093893) (lf 900815593925050414) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 8855193846986918133790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839052823) (lf 12349300792) (lf 5839052823) (lf 5839052823)) (lf 210014103650366)) (node (node (lf 86321931657363) (lf 7084234350616960499728) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 8855337967672552390696) (lf 3825639465) (lf 3825639465)) (node (lf 778327) (lf 140753461534830) (lf 778327) (lf 778327)) (lf 3244337))) (node (node (node (lf 1597575) (lf 734170311808974864) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 7895918115857467949080) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 918833285667848244) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 8707601874500905631764) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110510650499207) (lf 1008913529384468508) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601103884) (lf 747682759690207244) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194349) (lf 17181884534) (lf 16175194349) (lf 16175194349))) (node (node (lf 87420906365067) (lf 1080962877555081268) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717953587) (lf 7084360459103108497438) (lf 7717953587) (lf 7717953587)) (node (lf 5839167513) (lf 1062939682415673380) (lf 5839167513) (lf 5839167513)) (lf 3449251)) (node (node (lf 10256777031044749778962) (lf 7379409277394614468624) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 864792845361676440) (lf 1080959579624177710) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 876647) (lf 108860778528776) (lf 876647) (lf 876647)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 79170474893328) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 900814493675225112) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 7896125303430559924288) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 11006246948) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454313395251101828) (lf 1080953531370700830) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736874783047434250) (lf 7379481341585722294300) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040681615) (lf 85221681004558) (lf 16040681615) (lf 16040681615)) (node (lf 7852679221) (lf 891820483057057840) (lf 7852679221) (lf 7852679221))) (node (node (lf 6420178585566483398790) (lf 109956800512067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 8265060166213724373022) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 108862053597232) (lf 778333) (lf 778333)) (lf 3408145)) (node (node (lf 14429642887) (lf 918828891647868944) (lf 14429642887) (lf 14429642887)) (node (lf 855787295240175770) (lf 1008916279237279816) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 1107960283043069960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211609))) (node (node (node (lf 2617319431) (lf 810737553325326360) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 7896017195049270280216) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528713) (lf 8855401035659521736776) (lf 4899528713) (lf 4899528713)) (node (lf 16175177933) (lf 13288128560) (lf 16175177933) (lf 16175177933))) (node (node (lf 42332338626565) (lf 98967589773364) (lf 42332338626565) (lf 42332338626565)) (node (lf 1433647) (lf 7896107269240841109532) (lf 1433647) (lf 1433647)) (node (lf 16174915729) (lf 891797948303196180) (lf 16174915729) (lf 16174915729)) (node (lf 974905) (lf 8781532985775163473976) (lf 974905) (lf 974905))) (node (node (lf 1543675923) (lf 117653516222531) (lf 1543675923) (lf 1543675923)) (node (lf 16577405095) (lf 1080958479844114472) (lf 16577405095) (lf 16577405095)) (node (lf 6510321749) (lf 140750642962500) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 828746454143238280) (lf 864770298930003984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 7896017207143898185774) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933)) (lf 3342691)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 990878240020267148) (lf 7379400274593406222360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 8265105211006091182126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 828740400520232974) (lf 16577847527) (lf 16577847527))) (node (node (lf 13745036271621) (lf 810737553593761820) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128485) (lf 1080947480969510936) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328511995280900106) (lf 891797947497889800) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911023) (lf 135253084520516) (lf 16040911023) (lf 16040911023))) (node (node (lf 7526974222789667537028) (lf 963865988708352046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695688745) (lf 918828892587393054) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 15570526312) (lf 118211661586583) (lf 118211661586583)) (lf 17248821441)) (node (node (lf 99516339658901) (lf 7895891089861657165840) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 963862685006069800) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 9002641686692668473352) (lf 1843423) (lf 1843423)) (lf 3359035))) (node (node (node (lf 1335443) (lf 711647910458277904) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 6420223625954293252120) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 963869282075836468) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388457) (lf 1044916484390125588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84122371432581) (lf 810737553727979550) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 7895963154052764991516) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931085) (lf 891797947766325260) (lf 13758931085) (lf 13758931085)) (node (lf 141303419347177) (lf 828753594659766310) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387271) (lf 900827140743299136) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 8264952079822667284510) (lf 16308936883) (lf 16308936883)) (node (lf 712729) (lf 140748495478820) (lf 712729) (lf 712729)) (lf 3178761)) (node (node (lf 10268893331) (lf 8855148803294062952464) (lf 10268893331) (lf 10268893331)) (node (lf 417835) (lf 98967589912628) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 135249057988616) (lf 1990885) (lf 1990885)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 1008885487811190800) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 1008900884732313624) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1008911876090396736) (lf 15503794375) (lf 15503794375)) (node (lf 62129722712141) (lf 135250937036836) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1138699) (lf 900812289282998307) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 8264925057125391384604) (lf 11745452171) (lf 11745452171)) (node (lf 1679561) (lf 1044920335231418382) (lf 1679561) (lf 1679561)) (node (lf 16443547829) (lf 140750642249776) (lf 16443547829) (lf 16443547829))) (node (node (lf 26939175854089) (lf 1008916280780783688) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 1080950779504394270) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 17181138992) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 31337759301653) (lf 1080958478233501712) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 1008918478260535372) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181)) (lf 3490139))) (node (node (node (lf 4764852231) (lf 918823944382414872) (lf 4764852231) (lf 4764852231)) (node (lf 127004935774343) (lf 7527136356769936703512) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 8265105227498765598796) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 16375513136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797105876965343236) (lf 112161729380387) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026184060943) (lf 7896125283639350624284) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 1107970730417373204) (lf 1728595) (lf 1728595)) (node (lf 860217) (lf 1153051259327840312) (lf 860217) (lf 860217))) (node (node (lf 14161207443) (lf 131948912214083) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 8264925063722461151272) (lf 16577257623) (lf 16577257623)) (node (lf 6241820701) (lf 1098987171132375110) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 101165338640520) (lf 900799095949033488) (lf 101165338640520) (lf 101165338640520)) (node (lf 516127) (lf 7527136368864564609070) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 828739301008605196) (lf 15369543845) (lf 15369543845)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 8855139800492854706200) (lf 1302559) (lf 1302559)) (node (lf 140750441906360) (lf 7896071253637961613364) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781927) (lf 9932505108) (lf 16577781927) (lf 16577781927))) (node (node (lf 79790579942186610048679940) (lf 918823944650850332) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 6198817663272125448220) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925323) (lf 1098963530357309448) (lf 1925323) (lf 1925323)) (node (lf 62129856913457) (lf 17181491270) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980976582788) (lf 1080959579020197934) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416572945) (lf 1080958479173025822) (lf 35737416572945) (lf 35737416572945)) (node (lf 999917328870719638) (lf 16510050422) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 702645114753925252) (lf 6641530507245635469328) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416622745) (lf 8855446054063609479208) (lf 12416622745) (lf 12416622745)) (node (lf 1826975) (lf 7305550239107557474312) (lf 1826975) (lf 1826975)) (lf 3375425))) (node (node (node (lf 872488965) (lf 783715955024183312) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 7527028270378879615000) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8855401024664405458996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110461608) (lf 9003074038853966594068) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110511187370117) (lf 900827138461597726) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 864785696924631068) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854107422429315212) (lf 1098963530625744908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1153022670817132582) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 107215269298240) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 7896071241543333707806) (lf 31339638464533) (lf 31339638464533)) (node (lf 696393) (lf 891803996086911014) (lf 696393) (lf 696393)) (lf 3326217)) (node (node (lf 118208171548823) (lf 756683907872915472) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 900825490133680192) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 7379481339386699038744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 8855446067257749012544) (lf 15503909063) (lf 15503909063)) (node (lf 1639371844329750604) (lf 107763280150566) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 11476770955) (lf 1008898686447255592) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843401) (lf 1107970730014720014) (lf 1843401) (lf 1843401)) (node (lf 974951) (lf 1107994367903711280) (lf 974951) (lf 974951))) (node (node (lf 1225005488064806924) (lf 112155823800387) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9002839869819446395028) (lf 783720904437121064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 1071957876786708536) (lf 1827027) (lf 1827027)) (lf 3440925)) (node (node (lf 31337759285257) (lf 8264925050528321617936) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 131952938975316) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 1008889885857439768) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 8855301930079440338968) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1080987063388209236) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211051) (lf 108863999754296) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479093899) (lf 117659288232022) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 1080949679992766492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089988771729391762) (lf 85222217875478) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16443613373)) (node (node (lf 29139004465171) (lf 1080987066810892384) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 8264952085320225423400) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101304989) (lf 1071984265065775208) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 1286299) (lf 918813494458548240) (lf 1286299) (lf 1286299)) (node (lf 1564847) (lf 7527172397661583638574) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 140746883989516) (lf 7047274567) (lf 7047274567)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 7084261376612771282968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 680003) (lf 900818887158333492) (lf 680003) (lf 680003)) (node (lf 7584161893) (lf 134150351650836) (lf 7584161893) (lf 7584161893))) (node (node (lf 79791760605869320014209030) (lf 963856087935901724) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 89464347826477860678582308) (lf 7084261378811794538524) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12249124504285601153092) (lf 698139315498287116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792662138928) (lf 135255768875116) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 25840603766799) (lf 918833290969448500) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215908654132681310224) (lf 783713202218582046) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9076798001593970114710) (lf 828752501791981604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 810733705035423876) (lf 8264843985735028801552) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106115288703145) (lf 918829993038544942) (lf 106115288703145) (lf 106115288703145)) (node (lf 17248821469) (lf 91268592222216) (lf 17248821469) (lf 17248821469)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 900809545336029200) (lf 1409392645) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 8855193843688383250456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 127553416003606) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261177481) (lf 963859941058854942) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 963864888726962204) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1958087) (lf 698140415144149006) (lf 1958087) (lf 1958087)) (node (lf 16443662515) (lf 1071957873766367280) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 1080969474624847936) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 8265042151815214858270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510157849) (lf 1098969578946330662) (lf 6510157849) (lf 6510157849)) (lf 3293453)) (node (node (lf 10671546515) (lf 783720902826508304) (lf 10671546515) (lf 10671546515)) (node (lf 1564827) (lf 1008911881190768704) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 1044909887320358920) (lf 1925315) (lf 1925315)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 94568939978776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794660253730) (lf 8264925054926368129048) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 4899528773) (lf 963880277192114248) (lf 4899528773) (lf 4899528773)) (node (lf 15906726061) (lf 135251071254566) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 1080971124227833896) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 7896071240443822080028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843345) (lf 747682760227078164) (lf 1843345) (lf 1843345)) (node (lf 135805928259798) (lf 1071986461069115440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731956877) (lf 1008918473160097859) (lf 9731956877) (lf 9731956877)) (node (lf 16577405107) (lf 918828893258481704) (lf 16577405107) (lf 16577405107)) (node (lf 1728667) (lf 1062957274601717828) (lf 1728667) (lf 1728667)) (lf 3408159)) (node (node (lf 84122774184073) (lf 7896017190651223769104) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548461) (lf 7084360467899201519662) (lf 1548461) (lf 1548461)) (node (lf 16443580645) (lf 91268860657676) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 10134610055) (lf 1080953530968047640) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 8265042148516679974936) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 698139315229851656) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 134152767569976) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 131952939393136) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 7379454321087469649950) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1098963531296833558) (lf 64327135043605) (lf 64327135043605)) (lf 140753327849660)) (node (node (lf 46732801155093) (lf 6198790635077291409424) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542185) (lf 8265006128515753967656) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 1071986464089030764) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 1286173) (lf 963849490866536464) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 8855337970971087274030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 81373390077966) (lf 7449927719) (lf 7449927719)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 103914386137229) (lf 8855446040869469945872) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187618913452080) (lf 963865983540953134) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 127552879132686) (lf 16577798375) (lf 16577798375))) (node (node (lf 13356032135) (lf 107213927710748) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 8855355973274968883224) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 85221278351368) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 129755526299716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 900827139535339566) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 810742501530304542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667543) (lf 13153894427) (lf 7986667543) (lf 7986667543)) (lf 1720439936224313406)) (node (node (lf 99516071190675) (lf 7379382255796850196496) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 7896125290236420390952) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 140753998405750) (lf 6376054815) (lf 6376054815)) (lf 3309873))) (node (node (node (lf 1204363) (lf 878285499884830736) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 9002749779680795328532) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 92919001325703) (lf 1080953531236483100) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980237) (lf 85221546786828) (lf 13758980237) (lf 13758980237)) (node (lf 141303419363561) (lf 140748494602276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387275) (lf 900825483422728227) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289920812058490978322) (lf 7379508364282998194206) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 794711) (lf 1071946881670430756) (lf 794711) (lf 794711)) (lf 3482023)) (node (node (lf 10256777027746147745798) (lf 711647911599128592) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516157) (lf 864790096044884020) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 963849490866135056) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 918828892184739864) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 8265060184905422045248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 101166076067876) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793297612932) (lf 94569275613224) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745468587) (lf 7527055294175667142684) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 828747553117241358) (lf 14966907023) (lf 14966907023)) (node (lf 7852564533) (lf 1044942872669356080) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 109964249694280) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 8855355976573503766558) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 127553751547952) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 7895918115861830975622) (lf 94567664353296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 1080973873275338824) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 140746615554056) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 864780748853870616) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 8264952076524132401176) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 963882476215369804) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 15570108464) (lf 16175177901) (lf 16175177901))) (node (node (lf 42333143965709) (lf 105564660326464) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349391) (lf 8265042150715703230492) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101141137) (lf 1044920335634071572) (lf 15101141137) (lf 15101141137)) (node (lf 958569) (lf 1153029269094957112) (lf 958569) (lf 958569))) (node (node (lf 10134659219) (lf 117660831105108) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 7379481348182792060968) (lf 16577405079) (lf 16577405079)) (node (lf 6510321741) (lf 1044943975603830854) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 84122707067016) (lf 7896071233846752313360) (lf 84122707067016) (lf 84122707067016)) (node (lf 532543) (lf 8264952088618760306734) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901)) (lf 3178857)))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 990895282651873428) (lf 7526974227183351070744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 8855401021365870575662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 882783596853985294) (lf 16040911047) (lf 16040911047))) (node (node (lf 22541666230281) (lf 864780749122306076) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 8265105198911463276568) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679563) (lf 1044920334828765192) (lf 1679563) (lf 1679563)) (node (lf 1080995317913796782) (lf 17181474884) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7527046280383705464964) (lf 1008901980485435427) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 94568603877406) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804653068487) (lf 15838961772) (lf 135804653068487) (lf 135804653068487)) (lf 141303419248833)) (node (node (lf 99516071190661) (lf 8264825971336519286800) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 1008898681950863400) (lf 3825541145) (lf 3825541145)) (node (lf 15101321375) (lf 1152998479547695112) (lf 15101321375) (lf 15101321375)) (lf 3391803))) (node (node (node (lf 1597587) (lf 878294295977984016) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 1008905279020630068) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108474212521) (lf 1098959680723877908) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92918464454789) (lf 864780749256523806) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 8264898035527627112476) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 1044920335097200652) (lf 14832738445) (lf 14832738445)) (node (lf 16175177961) (lf 882796790993518630) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 918839888039215168) (lf 9731956871) (lf 9731956871)) (node (lf 1466515) (lf 8855247890182446678046) (lf 1466515) (lf 1466515)) (node (lf 6510256201) (lf 91269867372582) (lf 6510256201) (lf 6510256201)) (lf 3211529)) (node (node (lf 118207768879251) (lf 774711504548462608) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455200006170) (lf 963869287847215156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876163) (lf 17180983304) (lf 1876163) (lf 1876163)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 1080958478770372632) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 1080969471202066496) (lf 13490512007) (lf 13490512007)) (node (lf 62129722662989) (lf 17181212708) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1006739467) (lf 900812295390167080) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 7379508363183486566428) (lf 15772016811) (lf 15772016811)) (node (lf 1843405) (lf 1062934733740933134) (lf 1843405) (lf 1843405)) (node (lf 134706416615604) (lf 1044943972181000240) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 26939175837705) (lf 1080973869248479299) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 882806692436803640) (lf 1810643) (lf 1810643)) (lf 3293463)) (node (node (lf 1677910037) (lf 7379481334988652527632) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 1080976072298594380) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 8781541966586139164680) (lf 7047258149) (lf 7047258149)) (lf 3539291))) (node (node (node (lf 2617434119) (lf 89620398899224) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 864774696976515096) (lf 11745419399) (lf 11745419399)) (node (lf 7047028745) (lf 8855401037858544992332) (lf 7047028745) (lf 7047028745)) (node (lf 15906480301) (lf 16509747248) (lf 15906480301) (lf 15906480301))) (node (node (lf 86321394720907) (lf 112161730093132) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810447) (lf 8265060165114212745244) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 10403102742) (lf 5839167571) (lf 5839167571)) (node (lf 1693418338862825528) (lf 1153052358839484472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7748434236364146507923) (lf 1008923970718318659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 8855220874082240544808) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6241755165) (lf 1107994370387132486) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 101165338624136) (lf 7896107262643771342864) (lf 101165338624136) (lf 101165338624136)) (node (lf 1581247) (lf 864786791604420654) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399830) (lf 6198817661073102192664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 101165002326036) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760533807327459983364) (lf 918820090991370268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 774706007795548188) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663115) (lf 1107970729612066824) (lf 1663115) (lf 1663115)) (node (lf 62129722695729) (lf 134155988795496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 864790095440904244) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 6641611579735509680158) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 2097307) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139)) (node (node (lf 810733705035423890) (lf 7379400270195359711248) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526441) (lf 810743601981456430) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 783705504496336912) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 756688305919426584) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649893058) (lf 8855446060660679245876) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 10066722838) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261111941) (lf 918823944785068062) (lf 110512261111941) (lf 110512261111941)) (node (lf 828755251310133384) (lf 900814493943660572) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663175) (lf 1107970729880502284) (lf 1663175) (lf 1663175)) (node (lf 7986913395) (lf 882806686598234160) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 1008911880586788928) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 8265006123018195828766) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704851481) (lf 1044926383417786406) (lf 5704851481) (lf 5704851481)) (lf 3178765)) (node (node (lf 10268893319) (lf 7895963147455695224848) (lf 10268893319) (lf 10268893319)) (node (lf 1548443) (lf 918839888643194944) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 7305658325498614562824) (lf 1892547) (lf 1892547)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 734173610880778264) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 7527055291976643887128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 918844280784126024) (lf 14430036103) (lf 14430036103)) (node (lf 1639371844329701452) (lf 127554489745446) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 13624254603) (lf 1008898681950724136) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 8855247889082935050268) (lf 130304812884109) (lf 130304812884109)) (node (lf 1974473) (lf 698140415546802196) (lf 1974473) (lf 1974473)) (node (lf 974935) (lf 140750776483888) (lf 974935) (lf 974935))) (node (node (lf 1225005488064806920) (lf 112163272949836) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 9002857884217955877012) (lf 810742502201393192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1098979474550980664) (lf 1827019) (lf 1827019)) (lf 3473693)) (node (node (lf 1677893641) (lf 8855220860888101011472) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 1008923975818674262) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 81373255860236) (lf 7852564517) (lf 7852564517)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 1008889885857701912) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 7527172385566955733016) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012103) (lf 8855446079352376918102) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 127555697705016) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835723) (lf 123156845821987) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 8265105201110486532124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433477) (lf 882790749182656534) (lf 7852433477) (lf 7852433477)) (lf 140753864851676)) (node (node (lf 46731190509587) (lf 1080987063388209219) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287171734) (lf 8855247895680004816936) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810637) (lf 1099005862830047336) (lf 1810637) (lf 1810637)) (lf 3326247)) (node (node (lf 1302683) (lf 7896125277042280857616) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 900815588623450158) (lf 1564831) (lf 1564831)) (node (lf 7047274535) (lf 7305739392490930634764) (lf 7047274535) (lf 7047274535)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 7379409281792660979736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 7896107282434980642868) (lf 1614019) (lf 1614019)) (node (lf 7584161865) (lf 135249863294996) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760605869320014209028) (lf 963859940924637212) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 89464347826477860678582280) (lf 7379409283991684235292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12249052438445024641036) (lf 698140415009931276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792527921200) (lf 135255903092846) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 25840603750411) (lf 98966985932852) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124826914795094032) (lf 7895990176750040891422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510272597) (lf 882795697320525860) (lf 6510272597) (lf 6510272597)) (lf 3293443)) (node (node (lf 1237015) (lf 8855139796094808195088) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 95669055029294) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668572) (lf 9127198728) (lf 140752589668572) (lf 140752589668572)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 900799095143686160) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 783720903363379224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 8265042170506912530496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 135249997512726) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 1008895937332641822) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 1008900885000749084) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1630351) (lf 10403037198) (lf 1630351) (lf 1630351)) (node (lf 16577880275) (lf 1098979471933243440) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 918844280247222307) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 8855337962174994251806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794649) (lf 140748629696550) (lf 794649) (lf 794649)) (lf 3162383)) (node (node (lf 14429642899) (lf 810742500590780432) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 1080969475228827712) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1062924286098276360) (lf 1925283) (lf 1925283)) (lf 3457357))) (node (node (node (lf 1105927) (lf 107213927677976) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 8855220865286147522584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1008916274136907848) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 17181229094) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944059559947) (lf 95669055676462) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763674252) (lf 8265006121918684200988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1974417) (lf 85222083657748) (lf 1974417) (lf 1974417)) (node (lf 7986913385) (lf 1099009158747635760) (lf 7986913385) (lf 7986913385))) (node (node (lf 9731956873) (lf 1008918479804039244) (lf 9731956873) (lf 9731956873)) (node (lf 12819308711) (lf 94569274966056) (lf 12819308711) (lf 12819308711)) (node (lf 1663131) (lf 1071964473856475204) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 101715094462613) (lf 8264952072126085890064) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548445) (lf 7379508373079091216430) (lf 1548445) (lf 1548445)) (node (lf 15638241477) (lf 9395634188) (lf 15638241477) (lf 15638241477)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 734173611149213724) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 8855337958876459368472) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490495625) (lf 698140414741495816) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143666995246) (lf 135252279214136) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479126669) (lf 131954482970736) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 756691604454309918) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726246480931749908) (lf 11007123492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 134156258083004)) (node (node (lf 29139004465157) (lf 774702708455309328) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 7527172394363048755240) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 1099008061853302892) (lf 6510338135) (lf 6510338135)) (lf 3457327)) (node (node (lf 10478020865789331144716) (lf 1008885487811330064) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 918829987132964910) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 90169483231246) (lf 7986798663) (lf 7986798663)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 121506572181645) (lf 774704908015468568) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744825) (lf 1008901980485746734) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863))) (node (node (lf 7305658333200028598407) (lf 783715955829489692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 963853888913047576) (lf 31339370061861) (lf 31339370061861)) (node (lf 7181279307) (lf 828747552714588168) (lf 7181279307) (lf 7181279307)) (node (lf 16175194287) (lf 130855037943876) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552966797) (lf 918829992434565166) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 864785697058848798) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 13154607172) (lf 65426780905495) (lf 65426780905495)) (lf 17248952545)) (node (node (lf 99516339626131) (lf 7526956208386795044880) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953443865) (lf 8265060171711282511912) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 76974940848136) (lf 778271) (lf 778271)) (lf 3309875))) (node (node (node (lf 1335435) (lf 734172510832263184) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 8855148807692109463576) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 8560036929110215540756) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110511187370119) (lf 94568940027934) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 774711505353768988) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738501) (lf 828747552983023628) (lf 14832738501) (lf 14832738501)) (node (lf 16175194345) (lf 1153022670682914852) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 900825489529700416) (lf 9731956875) (lf 9731956875)) (node (lf 1482931) (lf 810734799982854174) (lf 1482931) (lf 1482931)) (node (lf 712777) (lf 1098968479434702884) (lf 712777) (lf 712777)) (lf 3514795)) (node (node (lf 10256777031044749778950) (lf 7895918111459421437968) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 499755) (lf 900818893063913524) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1008885487810928656) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 94568201224216) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 8855355995265201438784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071986469458493610) (lf 127554355527716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7379454317793767399558) (lf 107213927809064) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234443) (lf 783712102706954268) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 882790748645785614) (lf 16040648847) (lf 16040648847)) (node (lf 7852433461) (lf 1098986069003108400) (lf 7852433461) (lf 7852433461))) (node (node (lf 9346855575561) (lf 963880277192015939) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 963857187447930910) (lf 134702591025317) (lf 134702591025317)) (node (lf 778315) (lf 129752774836272) (lf 778315) (lf 778315)) (lf 3490065)) (node (node (lf 1253401) (lf 963864887921655824) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 112161729445964) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 1153022668803866632) (lf 7315726437) (lf 7315726437)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 900803493190197272) (lf 1543626759) (lf 1543626759)) (node (lf 11342766215) (lf 8855247886883911794712) (lf 11342766215) (lf 11342766215)) (node (lf 7047028805) (lf 1008918473160163404) (lf 7047028805) (lf 7047028805)) (node (lf 132507057627309) (lf 15838576688) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143932933) (lf 109962706837576) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 8855337961075482624028) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174882961) (lf 1062934734143586324) (lf 16174882961) (lf 16174882961)) (node (lf 7852597305) (lf 1153030368606601272) (lf 7852597305) (lf 7852597305))) (node (node (lf 12013707411) (lf 123151745450051) (lf 12013707411) (lf 12013707411)) (node (lf 16577355943) (lf 783718699776720936) (lf 16577355943) (lf 16577355943)) (node (lf 6510321693) (lf 1062958374113345606) (lf 6510321693) (lf 6510321693)) (lf 3227941)) (node (node (lf 101165338640532) (lf 8265006115321614434320) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228243487) (lf 8855247898978539700270) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 135249326424076) (lf 16443547845) (lf 16443547845)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 990895282651873420) (lf 7895909108658213191704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 8855446057362144362542) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911015) (lf 140747018207246) (lf 16040911015) (lf 16040911015))) (node (node (lf 40133852274697) (lf 900805692213452828) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 8855401009271242670104) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582794) (lf 1008901980485607470) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446959) (lf 963864888861179934) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116066455) (lf 15973179502) (lf 135804116066455) (lf 135804116066455)) (lf 141303352131776)) (node (node (lf 99516339626117) (lf 8855121781696298680336) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 8265105207707556298792) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 78074452492296) (lf 1827031) (lf 1827031)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 94568939913232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7084306412609045069848) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1080962874132299828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 8707691946493453205524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110510650499205) (lf 900809546275553310) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160357) (lf 783720903631814684) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906480269) (lf 1062934733606715404) (lf 15906480269) (lf 15906480269)) (node (lf 17248952557) (lf 891803990382477350) (lf 17248952557) (lf 17248952557))) (node (node (lf 96217938927759) (lf 105564055699520) (lf 96217938927759) (lf 96217938927759)) (node (lf 1990835) (lf 7379562407478526738462) (lf 1990835) (lf 1990835)) (node (lf 794709) (lf 828753601303609382) (lf 794709) (lf 794709)) (lf 3227913)) (node (node (lf 87421443301511) (lf 6420223621556246741008) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 1008905284121002036) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 7305649318299359805448) (lf 1876131) (lf 1876131)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 1080943082922598416) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 6641611576436974796824) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 8265105220901695832128) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639371844329750628) (lf 11140464678) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885804043) (lf 900827139132686376) (lf 2885804043) (lf 2885804043)) (node (lf 15771984011) (lf 7527082315773431414812) (lf 15771984011) (lf 15771984011)) (node (lf 1974477) (lf 1071941932995690510) (lf 1974477) (lf 1974477)) (node (lf 2023543) (lf 1062958370958917680) (lf 2023543) (lf 2023543))) (node (node (lf 10035244958226898321416) (lf 1080973874818842696) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759972) (lf 8855401012569777553438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 891813891691561016) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 31337759301641) (lf 783705505637187600) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 117659287601236) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 9002902895471056437256) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 83568521404440) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 7896071238244798824472) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 8855446073854818779212) (lf 13490512069) (lf 13490512069)) (node (lf 8855504637150434525356) (lf 2097200) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95117487743115) (lf 112163273670732) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 8855355975473992138780) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 738675561106538518) (lf 16309215443) (lf 16309215443)) (node (lf 17248985325) (lf 9002902928456405270596) (lf 17248985325) (lf 17248985325))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 7084360464600666636328) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305037) (lf 140750777180230) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 237595) (lf 8265042144118633463824) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 1044912086343614476) (lf 7449944167) (lf 7449944167)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399822) (lf 774706007527112728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 8855301945472603127860) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 107762072190996) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605864921497911300) (lf 89620667334684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 6420178592157042720796) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 140747891343368) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 135255500439656) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 17043571204107) (lf 900818886352986164) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695639569) (lf 7084333437505344225310) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108003719927611542) (lf 747687708499165220) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847)) (node (node (lf 810731505810817156) (lf 702640712344371216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526425) (lf 864786797510000686) (lf 12953526425) (lf 12953526425)) (node (lf 193520556818524) (lf 1153002877594271752) (lf 193520556818524) (lf 193520556818524)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 810737552788455440) (lf 2483101701) (lf 2483101701)) (node (lf 10773132748219717271556) (lf 7895963151853741735960) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 918844288368394372) (lf 7527172407557188288576) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 107762206408726) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001391241) (lf 89620801552414) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468516) (lf 918828892453175324) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663119) (lf 140747891376140) (lf 1663119) (lf 1663119)) (node (lf 16577896691) (lf 891813885987192880) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 1008911876090257472) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 7527172388865490616350) (lf 64325255864341) (lf 64325255864341)) (node (lf 696345) (lf 1062940781927301158) (lf 696345) (lf 696345)) (lf 3195149)) (node (node (lf 118207768879239) (lf 8264898028930557345808) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 105564659679296) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 882780298319101960) (lf 1892515) (lf 1892515)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 878294296514854936) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 783709903683698712) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873069) (lf 130853024677926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 7379562406379015110684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1646737) (lf 10403086356) (lf 1646737) (lf 1646737)) (node (lf 16577880279) (lf 1108013059601662000) (lf 16577880279) (lf 16577880279))) (node (node (lf 1225005488064790536) (lf 963882476215304227) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 9002857885867424645268) (lf 864785697729937448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 891820488761327684) (lf 1826971) (lf 1826971)) (lf 3490077)) (node (node (lf 3825410069) (lf 7379508356586416799760) (lf 3825410069) (lf 3825410069)) (node (lf 1548469) (lf 1080981569856733270) (lf 1548469) (lf 1548469)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 900803493995544600) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 698134917183275016) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 129754720993336) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321394720901) (lf 123156846370912) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704818709) (lf 891797948437413910) (lf 5704818709) (lf 5704818709)) (lf 140753864851644)) (node (node (lf 29139004497941) (lf 1080987068958376032) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989973884518550) (lf 7379562412976084877352) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832738461) (lf 1108013062084804712) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 1269907) (lf 8265060158517142978576) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 7896107279136445759534) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 8707691942095406694412) (lf 7986864231) (lf 7986864231)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 7526983234382605828120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 17181081620) (lf 7584161833) (lf 7584161833))) (node (node (lf 84122371432583) (lf 963856087936163868) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678565896) (lf 7526983236581629083676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249124496039062568972) (lf 10403020812) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192107241) (lf 17181818990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603750407) (lf 1008905279020490804) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 891802896575283236) (lf 5839167561) (lf 5839167561)) (lf 3326211)) (node (node (lf 17044108140563) (lf 6198817656675055681552) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973658265) (lf 963865989312331822) (lf 101716973658265) (lf 101716973658265)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 900827137522073616) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 810742501127651352) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 17181098006) (lf 7449960523) (lf 7449960523))) (node (node (lf 6198790635083801870468) (lf 1008893184392585246) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 1080958479038808092) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1958031) (lf 738675560569667598) (lf 1958031) (lf 1958031)) (node (lf 1108019665060905138) (lf 1107986671322202160) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 11745222791) (lf 918844280247222339) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 918821191039942686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 598041) (lf 101165472088112) (lf 598041) (lf 598041)) (lf 3211535)) (node (node (lf 10671546503) (lf 864785696119324688) (lf 10671546503) (lf 10671546503)) (node (lf 1466523) (lf 918844286689706056) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 1071931485487235080) (lf 1990851) (lf 1990851)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 783709901133471768) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 7084360455804573614104) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 1080973869248577608) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 12348489776) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143932939) (lf 107214062059566) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 8855301932278463594524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174915785) (lf 828747553519894548) (lf 16174915785) (lf 16174915785)) (node (lf 974965) (lf 140753461166128) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 1080976071694614604) (lf 9731940489) (lf 9731940489)) (node (lf 16577454265) (lf 963864889532268584) (lf 16577454265) (lf 16577454265)) (node (lf 999920077649821850) (lf 1098986071620747332) (lf 999920077649821850) (lf 999920077649821850)) (lf 3490079)) (node (node (lf 101715094462601) (lf 8855247882485865283600) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 101164465455116) (lf 15638241445) (lf 15638241445)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 756690503801831452) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 918817892505059352) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 10402988040) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 17181376568) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552868493) (lf 810743601377476654) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 7895963155152276619294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 11141341222) (lf 1761367) (lf 1761367)) (lf 210014640652350)) (node (node (lf 46731190509573) (lf 6420151563962208682000) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543157) (lf 7896107275837910876200) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 1099009161364930670) (lf 794719) (lf 794719)) (lf 3178801)) (node (node (lf 10478164980977407000588) (lf 1080943082922999824) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 9529851918) (lf 7986798631) (lf 7986798631)) (lf 3342703))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 846763051944411276) (lf 6420169582758764707864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 1080959575597416494) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 135249460641806) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122313) (lf 783712101566103580) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 1008889885857841176) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996939) (lf 882790748243132424) (lf 5167996939) (lf 5167996939)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 95668451049518) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189333009) (lf 900814494077878302) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116164807) (lf 13288824902) (lf 135804116164807) (lf 135804116164807)) (lf 17248952513)) (node (node (lf 86321931657349) (lf 684626313834856464) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543145) (lf 8855355982071061905448) (lf 4362543145) (lf 4362543145)) (node (lf 15101321431) (lf 630578717843881992) (lf 15101321431) (lf 15101321431)) (lf 3424565))) (node (node (node (lf 1597579) (lf 734173610343907344) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 774711505085333528) (lf 417827) (lf 417827)) (node (lf 42336097181701) (lf 8855355988668131672116) (lf 42336097181701) (lf 42336097181701)) (node (lf 128108608430249) (lf 9002758786880050085908) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261111943) (lf 783715955963707422) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 7379454319987958022172) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480325) (lf 882790748511567884) (lf 15906480325) (lf 15906480325)) (node (lf 17248952559) (lf 1153049058962374692) (lf 17248952559) (lf 17248952559))) (node (node (lf 87420906365063) (lf 900825483422752832) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 7896017198347805163550) (lf 12148170899) (lf 12148170899)) (node (lf 5839069209) (lf 1107975678689460260) (lf 5839069209) (lf 5839069209)) (lf 3547567)) (node (node (lf 87421443301523) (lf 8264852992934283558928) (lf 87421443301523) (lf 87421443301523)) (node (lf 516147) (lf 918833291573428276) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1008895936393117712) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 963864888458526744) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 963875879145603136) (lf 14430052551) (lf 14430052551)) (node (lf 1941613) (lf 134151425392676) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399556) (lf 878307491728326696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770662473870) (lf 891797947900542990) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662517) (lf 1107993268392067120) (lf 16443662517) (lf 16443662517))) (node (node (lf 26939175854093) (lf 1008916274136809539) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 1008893184392724510) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765570287955020955674) (lf 130852286480432) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3162391)) (node (node (lf 13745439023113) (lf 1008900884195442704) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 963882481986748492) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (lf 3473755))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 7379562404179991855128) (lf 15503532199) (lf 15503532199)) (node (lf 4899512329) (lf 1080976068271833164) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 15972810800) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887580933094851559428) (lf 109964250415176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026184060967) (lf 918820091528314908) (lf 61026184060967) (lf 61026184060967)) (node (lf 1080987069563076752) (lf 1071941933398343700) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 958521) (lf 9003074058645175894072) (lf 958521) (lf 958521))) (node (node (lf 14161191059) (lf 123158389325908) (lf 14161191059) (lf 14161191059)) (node (lf 16577454247) (lf 7895990182247599030312) (lf 16577454247) (lf 16577454247)) (node (lf 6241820749) (lf 1071965573368102982) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 828746454143238280) (lf 8855301925681393827856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 7379562416274619760686) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 17181016076) (lf 16443547813) (lf 16443547813)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 7379562419573154644020) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781959) (lf 1153022669206519822) (lf 16577781959) (lf 16577781959))) (node (node (lf 40134926016521) (lf 900827138327379996) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 8855446045267516456984) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 1071941932593037320) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946225) (lf 135253218738246) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7527046286980775231620) (lf 1008913530592428078) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695688721) (lf 1008900885134966814) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553951430) (lf 16375832692) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 774704907478597648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 8855401018067335692328) (lf 12416622761) (lf 12416622761)) (node (lf 14967038111) (lf 639585917098639368) (lf 14967038111) (lf 14967038111)) (lf 3350935))) (node (node (node (lf 1089541) (lf 107213927612432) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7379454317788934766616) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 8265105214304626065460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 8781478922788425629716) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92919001325701) (lf 900806791725080606) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 810742501396086812) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 1071941932861472780) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952553) (lf 140748628820006) (lf 17248952553) (lf 17248952553))) (node (node (lf 10671497359) (lf 105558753960000) (lf 10671497359) (lf 10671497359)) (node (lf 1482805) (lf 864777995511398430) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 882796796832153638) (lf 6510256153) (lf 6510256153)) (lf 3293449)) (node (node (lf 10671562903) (lf 7379454313390888255504) (lf 10671562903) (lf 10671562903)) (node (lf 1548467) (lf 1080962878159061044) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1153011673687425032) (lf 1925351) (lf 1925351)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 1080953530431176720) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 7084333434206809341976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 8855401031261475225664) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429734148749317144652) (lf 101166210285606) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722763) (lf 107213658685480) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679505) (lf 1098963530759962638) (lf 1679505) (lf 1679505)) (node (lf 974963) (lf 1098987168514752560) (lf 974963) (lf 974963))) (node (node (lf 1224988445433233416) (lf 112161125466188) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759956) (lf 8855446048566051340318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 1044936279022436408) (lf 1810587) (lf 1810587)) (lf 3391773)) (node (node (lf 1677910025) (lf 7895990169053459496976) (lf 1677910025) (lf 1677910025)) (node (lf 1581245) (lf 123156845822036) (lf 1581245) (lf 1581245)) (node (lf 7315693605) (lf 1153049057083326472) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 107212584943640) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 8265006119719660945432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 1008923970718318676) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 107764488110136) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 11543412803) (lf 95118293049483) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 1008892084881096732) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 747682760361295894) (lf 14430134419) (lf 14430134419)) (lf 17248985309)) (node (node (lf 15944596496403) (lf 1080987063388209187) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974287270038) (lf 7379508369780556333096) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1843421) (lf 1062977065811017832) (lf 1843421) (lf 1843421)) (lf 3227943)) (node (node (lf 253979) (lf 8855337954478412857360) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1098955282677366796) (lf 7986815079) (lf 7986815079)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 6420178589958019465240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 7527172400960118521908) (lf 614467) (lf 614467)) (node (lf 7584161895) (lf 127553281785876) (lf 7584161895) (lf 7584161895))) (node (node (lf 79791760605869319544422404) (lf 85767544659996) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 6641539521041959993372) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 698136016963354636) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171696) (lf 17181769832) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 17043571204103) (lf 900827139937992756) (lf 17043571204103) (lf 17043571204103)) (node (lf 62126769446929) (lf 7379481342685233922078) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553853078) (lf 90170355744804) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227907)) (node (node (lf 810733704834072708) (lf 7895909104260166680592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416524441) (lf 900815594529030190) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 90169080578056) (lf 17248821471) (lf 17248821471)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599102173218) (lf 8264898033328603856920) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412634141899923931268) (lf 900825484228100160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110232232) (lf 108861718052886) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110511187435657) (lf 86867056287774) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 94568469659676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1827015) (lf 698139315632504846) (lf 1827015) (lf 1827015)) (node (lf 16443662547) (lf 1044936275599491120) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 7896107270340352737310) (lf 64324987297813) (lf 64324987297813)) (node (lf 794697) (lf 1071947981182058534) (lf 794697) (lf 794697)) (lf 3244301)) (node (node (lf 14429659287) (lf 8855193839290336739344) (lf 14429659287) (lf 14429659287)) (node (lf 1564843) (lf 963875884916981824) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 891787497708060680) (lf 1990891) (lf 1990891)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 94568200822808) (lf 13221798021) (lf 13221798021)) (node (lf 10846892702916925472774) (lf 7895990173451506008088) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 134151559610406) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 7527136358968959959068) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1974497) (lf 738675560972320788) (lf 1974497) (lf 1974497)) (node (lf 16577781975) (lf 140753058463792) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 1008918477656555596) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416606375) (lf 900814494748966952) (lf 12416606375) (lf 12416606375)) (node (lf 1728715) (lf 1044942876092203076) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 3825410057) (lf 810727103401459728) (lf 3825410057) (lf 3825410057)) (node (lf 12684992669) (lf 1080987067414872160) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 90169349013516) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1080947480969109528) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 7896107267041817853976) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 698136016694919176) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 130854232637496) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743109) (lf 123158389948512) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 8855446047466539712540) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 1044920335768289302) (lf 7852433429) (lf 7852433429)) (lf 140753864720572)) (node (node (lf 46731190542357) (lf 5829855753602429288464) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 7896071247040891846696) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 140753058881640) (lf 1810589) (lf 1810589)) (lf 3244331)) (node (node (lf 1269899) (lf 8855355968876922372112) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 9002893890470824935436) (lf 7449927751) (lf 7449927751)) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 95668450910254) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 711652309645639704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 7047028777) (lf 8560027921910960783380) (lf 7047028777) (lf 7047028777))) (node (node (lf 92918464454791) (lf 1008892084880957468) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 711654508668895260) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153036) (lf 738675560435449868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 141303419363565) (lf 135256305746036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 1008913530995081268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187603) (lf 8855220868584682405918) (lf 3557187603) (lf 3557187603)) (node (lf 712789) (lf 1044925283906158628) (lf 712789) (lf 712789)) (lf 3350935)) (node (node (lf 47830836387863) (lf 774706006990241808) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288604825) (lf 1008901985586118702) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 107761266884616) (lf 876645) (lf 876645)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 89619862028304) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 864785696656195608) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 918839882737614912) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449960491) (lf 91270471270436) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 1008913529518686238) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 747682759824424974) (lf 13624729743) (lf 13624729743)) (node (lf 2007157) (lf 140749836845104) (lf 2007157) (lf 2007157))) (node (node (lf 11745353871) (lf 109962102210632) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 7896125284738862252062) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792315561036808216) (lf 107762541953072) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3244303)) (node (node (lf 14429708439) (lf 900814493138354192) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 109962706190408) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 1098953083654111240) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 1543577607) (lf 783715955561054232) (lf 1543577607) (lf 1543577607)) (node (lf 11745435815) (lf 7379508360984463310872) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 8265105225299742343240) (lf 7047028807) (lf 7047028807)) (node (lf 132507057823917) (lf 13153894448) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944059559941) (lf 98967590559796) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763625100) (lf 900805693018800156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758963857) (lf 882790749048438804) (lf 13758963857) (lf 13758963857)) (node (lf 974953) (lf 8560172056890246201400) (lf 974953) (lf 974953))) (node (node (lf 79724123619464) (lf 117653516222499) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416508055) (lf 1008900885806055464) (lf 12416508055) (lf 12416508055)) (node (lf 1810525) (lf 1107993270875504708) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 101715094446217) (lf 7379562399781945344016) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 810743596075876398) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 107761535320076) (lf 16443613413) (lf 16443613413)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 94568940011548) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 7896125281440327368728) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012041) (lf 738675560167014408) (lf 15638012041) (lf 15638012041)) (node (lf 132507192090799) (lf 108864805060676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293049477) (lf 864786796906020910) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 8264898036627138740254) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 1269808) (lf 7986667591) (lf 7986667591)) (lf 210014640521278)) (node (node (lf 46732801187861) (lf 6641512492847125954576) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 8265042157312772997160) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338079) (lf 1108016360619688046) (lf 6510338079) (lf 6510338079)) (lf 3211569)) (node (node (lf 10478164998020038606868) (lf 8265105194513416765456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702576) (lf 8265060175009817395246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 101164599672846) (lf 6912794663) (lf 6912794663)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p30402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc03784150a5240748088442a08f047c39f87aca08b17643d0c6030c611df631885c1059619fc17f409b8f42203c037809a8ed71df43b5504387620be2820c3eb06d60ebc203502d8c0e0aa423e902c8e8f010427a8161085e068c3cf880d0e8d40fe2ab850ea053106c0289028a033406404b503d8c76193a81dc3470325086e10d8fdea07316cc2da802ca06f1054803901d202340443d85029895e10da3fcc5db20511ebe283855c8e931d243fc87aea06b17dc33d50338bee1102818c1b703d10d9e031844086cb0d941b383c0a05f1814237902d8bb618d2815c3470d95026e3d58fc88133190433640018132000404d502988de18ba813c7450eb1409616583c09f6f3edc3d050238406065a810c0371f59407e11185fd04b9407611185ff04b93f0611181cd1f82026280dc2e504b5406639890178f1e1ecc7e45015809a3e4a2fdc4150bf613fc22150139eae1eaa808c7cd0ee1403e2db868aa01b0b9c12d4fad88261744279842e8f5f10543d7843e8a2f10742388fac8a2b14542a88516a0171ad42f285c0a01313d42174f1d88363c72803c5fb0a0a110a802c0970e5f1f3439743738c1e01dc22a437186e20ed41b95003808a055c7ed50018bb218d27cac2211f293ffe3b7873f900e1cfa7fec01103850d563fc874886a30d541d783509ff707bc2be83e90dfe3c0c1094ff98b1a111c2874ff788f2176c3174ff583ae074c7094e459fea3fdc722828b1ce53fde14782971c853fd66d18d9d051a365a52ec38b070e29727f9c163031d3fc61b4836305693fbe320868a9fdb04d40164feb86ba0d641e04fe987e20daa7f3c5bf00593f962d28f0f8b4e1a2a179cf0f05e51fa63c787e88e231c443f14239844200ec11c4fe382c606527f0c6e31bdd3f7e06781409fbb16342ae4fdb819e042a7ecc6b50d953f5e1f68f5e8437164410d4fd585ae0b7c1628108843b0fd410e4fd38db20da4288420d83e208327e8c0cf02113af60fb81f102113ade75e8eb69f9f08b4162802c9f67018c7d94fcd87da101a3d4c7290e231c443d484409f97007c2e04fc98bfe110620a84408867106c2194fc7864a0f027e2c3b3077e0b527e1c22b0c1a17027e0c25d1f7f3c643944fbd854a183403a826e9f7701c406a4fb9812a1d8e3b18fb7901e1caa3c0c8070f013ed6310825b1e321f8a3bec80d0ef93ece20a8441012a3ec63d4880d0e513ebe16182f88f7f202c3df4fad809610e27d5c6010c613ea61ef83fa90130f141fe47218e422022216c41308593e9e3b08fa5901a1ea27d1cfa31f4a394c1398e449f4b0a2413f8e3e9f47390473182791c993e8618a8e109f3f088411c4f9d8c0218ba7cdcd110dbe34227ccc7370ec93e5e35b855c9f2b0cc42e5803f0475035616180d502813e4e0b18190822306c42c7821e821b043400981109e3f0fcc78f45438b2a0ffc3ea87d70f3112860f9821a893b12742a184a0882315cc37c41998dee1be435a85df0b81064e0c980150331103e11480490bce0d141558250818f10441d6840e818b031c00880c48e2b015421a4713801e1c543894f9181a63e3e251810a9f1b16543808ed59e021f3a75bceb70dc23b5275ec6e90dbe3af27c5c5db08653e262e582389f0f052c031805d1eb93e161b78325032d0bd606a82f502813e0e2ec86309f030cb41e04f7f864a0db27bdc41b1ef53df620d822900ae00b27bdc43b099210e27bcc2c305a91fd640687f49eef12cc7bac4b70a1215727b9cccd0ab93dc67b687e49edf17a402b84368f4b1f343d24f6d901e1d8a7b5c4f514e91da6029834903291c7e38f876881af07dc06b4f6981c62af27b3c24100593d8625d84b905fd1c9e3af85950e4e1f623abcf610ead3d9633782fe9deb15c477a4f63827e0bfa7b0c8150f9d3d7e16182fe873f0e7c79f4f5d9bfa12ec730421d8b2207cc09f821c8f471e8c39bc8070e6d3d6e1e7840c9ea707c47a947ef900e1fba7acc6610cd62f5a7abc80f0f413d563a287d09e8f07c47a34f53879a08327a8c7a50f9a1d9a7a7c57309613d361e58f348f831e8440787c09def15d477b4f4b8f0e202c3a84f478aee3d1a7a4c317061a272a7a3c3db04193d161f183e717cd3d0e40986969e830b0c17d46698c0618ba31cc2c30cd2090c16b46378c6e169431c4813902620543ff4803862a022c6cd47238e46200a79fc3cb080d3cf61cd8efe9e770dd479cc3bb06053cde116822f07813cd616182da9e670f6433586fa9e63187434c474f8f261d16408874e8e4b1c943a24f2f847e0f4416a4f2d883e10842ae4839907a20e40164f2b862e0ffa794c3251e4f0b0c1e883c09e4b0f4c0c4820a9e47083410483d303293c861cb81e89e3f07cc0d7821a9e3b179421c4f1b8ec23c66406876a9e2f3be42004f15823237f2789c81d07f61e6e393879a8fb71c443ed85a29e1f3c3c3804f11872e028c0d981e89e1f20643bdc8050ef53c360b1802c9e1707cc10e4f0983de0c5c1f083ff042a3c1e3c88f05902a1d5a781c81b0ebb1f5c3ae4f01902a204a77fc3c9080d3bf61e882d69df70ffc77cc813102a1e4277bc1f1020a3bd61eb820c8eab1c943aa47418e9e20443a044038b6e169c1ed857704161bec0c486ca841707c4105440188060e8c2004ef383da15941e281fe9de307bc2bf83e104253bbe32283bf0ab9) (ReplayFast.packedGroup 6 0x431a896c46d087144ae2ed8479087144a602b84c2a24f015478e478d8f761e327c5c4951f15438e237904889870a8c87144bf897e130a806c5f92019449615685dd22470d0c12851218bf21f3288ec3332239447e2ec862ea22717e40188145222544762e9823aa23711e4319448d891a191288cc32506dd445e0b184a0a22b17e412d511385da02547df825aa223184c137510f8062051402e910e8c6b115c31a510fa0663ec4049510d80ea030a885c0671f81442602083310475441e035825c9f83032c0a38fc0a20b179c1285103864a0fc41b751018a92144a87fc3d11e6943f62ee84770c0a18d287dc1ab02d543e60d48fcea1ef09fc1728b62a1eb01cc0ee80c2a1e70abc024807521c543c67b687e50c41145e2ed8516a1df010c2ea90eb066243b63d3871f0475439627a90e4a1d713d421750e99f921d82873c28908ca439284dc601213543962ea8f9f1ea210ba871c6070bba438613782511e52093a86fc5e904a143764f58983033e268286dc3b705b5436602584348e27058406580390e25435e03981dd01791c4e20a871320e943562c6850ea1a73db411d50d180ee11dc06050cf809611f406050cd86ee0dc2865c18907a643262ba820aa18f12a421a508d8086423411d50c58be60a0c12d50c38b261c327dac5ff00de0b9c7da4f8985ee3e2283ac06d20e943061ca8406a167190c85950bf87d6102285ec06920660ba482350bb864a0d2a85cc61104dd42de7ab842ca16b0b2c2e050b381a20b3a858c3ef08191e8e2e680cb007a03a43d1842ca15f18042eb869d0c6142b629689f8a15715bc37950a98bc210ea7e4cfa51f911f2e32087ca8ba317442174815900a1dbc2cf8814a14f28bc5be819f15f142962e48804a1470b9412d47178e2e047a850c04b0bb610da7e0c2e51f81427e3018634a13b0f34105509b8d4618ba84cc2a900ea030238bc73f0e2d425e8098442901f01dc407508f8096176c824448f891e035a841cd1d0ab93cee1f88f3aa0e7164410c5069a036172402087e51eae10ba82fc5230a7629da81bc06705ca17cc12d501b8b921882803c069200d3ed67da8fc8a023178421b500b81d600b2803cfc90bfe0b947da4fff8b163c2a7e9c57104113f0608f8fff04b53ed63d9877304b53e26306826e9e470fcc2c88f0a902b1fdc33d48118c261152407c60508a91d1e0e5874682d33cb40b4480d8c223f4a405c2811f81201e0f88f22900b17cc7da47e18b8a41a23efc60921051f7629e90108faf017483947d58d1e417a3e6c06120351f2e20d900a8f9301bc81b47c7882a401a3e2c2211f1107fe0f681fe842b07bc10a4237844208da11ec221047908d611082348477088411d420183da08020fdc1ed03f507f60f681fc8863104c218421383de084a12bc22304ad110e20a844284b7088c12d425984460962222c41508891e76232908e8ebf1e743af47858fae1e123c7c7d70fa91c763c7871c8e631e3c39844898f9a122238dc7cd0e351ec63e687b08e971f343a547398f9a1ce23ddc8050f751dd640287748e8720143a1478790161e1a3bcc8110ef11dde40887768f7320443dc478b902a1e2a38cc8070e311cd640787348e1f203438745a38fc2168a3e1c7df0b451ed63ee85a28a8f1f2c2a3478d8f8e151a3c5c7c30a8d1e163e485468ef31f142a344898f6a12221d5c78d07551dde3c583aa86471e1419142c18ef20b0238cc7770581003e38c800e8e2f1c5c007470f8e1e003a38dc71b001d1c7638e800ea06701a4819501d80de40721b9c41d06e53ef61158fbca0c7173c11c4fc980de3f22088c1f302213e561468f948e2b106c38a4f3f87da3cfa7c5c41b1f150bd603d82f49deb07c477a416b83ea05aa167c22d059d09be115826e840f07c4103420983e20822107c1f1041d094e114825284a308a4128424d84520932127c229049d10d620d84348877106c21d4455883a1152278c42109e108660f98218843f07cc10f421783e6085a21bc41b086d183e30790629edf106c7b74f338ae63cca84ac3bb076e0db216fc1a700590b6616c83b105bd424e2f28516a013119480450918196047a847c04120113ed613f8fb4a05317848144f2987e23ca2846c32f03291dce3c78772a0d30a4c834508b86ae0f027dac22305ce1a447da4f8d8afa3e32389c7130f5542262ab8518a10f163428950098826172480450858e9e0fe283ac41520e905a67cb855d02d213c20b3c1670ab9420e80786d8a103088c176825a885f104c217425d8446097283fc3d5078141f60a28094a0f717c422050798066074c04b5077826e00b283ac50108854036111900ca0e717cc80d50718b9217b43488620a0df052c04a506d8d6a179481547e98e621fa4310506b8fd21cc2834c6930c41419e0b081cb0345416e0ef905a8f5f3efc048450b8a161eba832c7730b461e3c3f044c389861572831c41d0102143422a47ed901e1fb2830c733023e1cee406873a8fef201c3fb505f8b9a125c81e505d8ed60c6a82dc04701851ff633d87730f1e1ff221cc41b00a210e23c4c8150f120eaa3fcc6050ff1406e111827d203541660828190a0af1ad436c50558bae190434e866ca0a71cc43c787b3087f105421f505187aa0d2a80bc06f202e4072827c1d90185405e80b8772a09b1764825c6a31f55412620d8438a023)) (q (ReplayFast.packedGroup 6 0x34d420e8d650bfe106c6ac803d0b56093c129827119ca35bc1578c8d029611747d94ce584e234d420e8d6500de17fc20d8d5908b6339492d87b10881496e03785ff03ee07cc3b8903704b6332c1708d7b82b60502672c41b1ab210746b2845b0c2a09c469a806f007a323415d814b06860d1404a8ce51af61cac7ab85d0a4a7156c0fa854f03ee08ac016841b083a16ac2589253195a35646b2803d24b63484127827105420a8c6468d6f029611a492ec5f11f65496e20d8d59007a16ac30681f111da220c07192571ade1a9492a8271050e18cc23f8c8ca4ab106c6ac85d5007a10746b288c50552323422e9254a4af20bc20e8d650836356422d82890f8a239c462876701721cbc64680630129494e2a7855b083612c420e92510b9e23b49298ca71952010c92b8cab0d2617c422d828924b343c43e252578a9e156c20d84b111da494c6538043083a32a42e785ab0c1a0ecc3528cb50df64534825911f194a09c415484571f3e31d43b3806303ae4012929c5cf0b56107420d860d0766153c01d84971aaa494c6ab86a51ac21bec825911f04e20aa422b8c8724ab018c8b6525388361a4c47d86a71ac149462d5841d083607c492888ed1106125c0718d1b1aaa20bc12782a10546321c6ab84630d26239c27288faa4a307d40f88ca71952327c2e6824f04e20a7c15082a3194a31d4655803708d2018c34985f10c421f9c3978097038a07440c88c98a4970ecc1df82db249632bc1d983bf05b6328c1dc8ca105f60b9c46ec1f503ee237446d802ca49707d40fb822b005a106c9258ca6a49f07dc0fa8f7d194e00bc024805318ea326423490690c4213e43f38cb10e5e179c92781d1194a0a7c126524f812e45d40318c97249b12ec654524b883a32a422d84d311cd45263098083229109361a2824ca493097c1cb82baa48f273429589caa48b08b411582f8a48715948ca52419e8e0134907523f8afa07b42b28778a43b0d2490e523d85920bfa91dc6c70d92170291cc08b02a948de1f9858f037e128291ac5b10b4a1b2a919c3f3035e085a10cc58f03620862918c58f03621282917c3f3037a085a916c661096148ae7aa8594a453179489390490202083a913c5570aa6144a912cf011e0a0fa48fe82150cde044c26350898b1a42242634ffb8d9a066c7fd40998d420262911c25f05f948861328370a43f0f6c37b51e18aee4782907c577241d48762f38252a43715dc7925219872e099415943018b1a114c26342fd86020edc17e51f787a647da90bc25f06e1485684a82faa42706d40f452118ae23c92907c3db041548361ed8f47095a1042905cef90dfd47ce2b791f2a41313bc0b55207808e0302902c3cf0e1245ea901c3cf0df148061e4839b081547fe33b91fd87d2161438051fb87d60f028fcc49301ad47de0c48206a3eb0fb479e51618bbe458433651f38e121be2807c5b1201d1aee35d84f0a3e314b453a51ef8792102a7b2c1131ec947b62f1824ca3d70f248bd51e98cee1bf28f3c25f05f5479638380c6a3c7179c2f186faa3c30f6c37c4125892604928efc26b1fd1195632f86550b8147761f191c78b02471a860c3e30dfd20061bc8fa88d2f0fac860454582620be224fc7b90d2e151424f8800a3b70e4c20351bf87ae03e41038181030e027405a8fcf237d468e1ec91a281db03dc07651d9847e0d2a8ebc6070c5d475633b870081db03b40164125824a035a8e9c23f056547462f09048a39f1b340cd8370a39b09941b551cb8ae23bd4105804d01de060401651a38ade468a8e2c3d72389472634282faa3471c148d151c78da61bfa8e2c5712315470e2968adea37f03e410382db05aa061c8df51c185b60b548dfc5e304a146f630e83150d3546ee11f91b723731bb416b51b7847e0d328dac7230d3146ce1e59192a36303e47a351af8b0e166a8d6c07b005946ae33b87b8a353028c15e51a788a606d428a51a58b12166a8d1c6630df13d0e07e82da8f733d0c380449f8f72127a8d0c58b1e3d467e3bd82f0a33b0f3c8c9519b87d21bfc8cccf030429465e7cb86caa32b05d40ff519387da10328c8c57121391e363c68498a31f126c3dd8752a31b179c126518b81f208328c4c3eb1dff0e3477f518783364616366836ea307097c17c51818bba09328bfc5711ea545f62b8820ca2f70fac1ca840aa2f305443a1875a9f63018423085ff012e3ec422151778baa08e2407c477101d45d602e8149012145ce0e891090ec600028b8c04d032e07c4102855c9e1b01e4786516f8bfe096a83fc6cb064a41fa3dec7bd09f545b611c814b1f7145ae01a814b1f72450a8b4c0971f0e000285bd0b70e55459e30085dd22cb1a943195163806641e47db90088ba313e42e84f8980f63e22811c04d2046065c79b900aa2c316dc365515f8be60174394915d9e3209728adc03308ce43aa8acc04f049d455e1988234a2ab1a947fb5153850e174c19b809122a31d8c11d512580a64492846c5d52119453e2c78f0aa29b17641538faaa297115c3175023809a408a8a4c5e900ae43828a3cf2904dd451602985e7069209428a1c5cb047145062f48057087544fe1f58f3ca27b17c423180352277172c898513980623eca89bc5b70b4e1b2a89ac5cb0bda1a448788238a0fb00c402e907ca267058c1a18194a2631fa404a512f8bd2015c82450c780a2) (ReplayFast.packedGroup 6 0x321c0248d1a8f070efc1dc867905f60bfc1708883005e1e0c47685cf1f3e1d843b287f50f02348418d868f195e12ec6b3806308c245b2690c3bf07720b840a58caf1ec218ec347867b0bee32a23c1c3bf077219e417d82ff05c2220c1d982db0ab607d42a781f71efa12c43c1814b195e35bc7b0863b0d1e32a42fb80630cf611043d8c7b10ff51e0e02981f703ea3df4170802f1a4234d43478d451ade0c6c3bf87830fda1cbc3ea809119be071c0e88d7999e60d7c6a54d6f994e11749264d458d1e02543968781063534d66578d5b092e097c5ac4d2183ee07d47be8063249a348425d8d669a431a3c18d877f0fda1f54672c4bb1aa923b6017855b0aaa153c2ac8c9f1a46052c347831b0efe1e0c3f6872f0faa346c02a8cd70fc223b404847e183a2071c68c835f19d919e63f0867919f5332e0a5802f0ab615542a7855903ae45d40488cbd11db018c25d90828cf323b43f0867904e23594143828904de181c645467991da31f433c8d0d0d1e418c3b28781195a23b40a583b3077e0b6c0fb81f319ca332c65d4ce59392057c26a84bb1a0e11845e1467991da0ecc1df82db11061f84686868f0a9e15542ad85591dde00bc64f8c750b9e0a1c7cf87611e32339433c8ca100c2403233cc63b0d1e327c2e7802f050e3e7c7b687e50ece1cbc3b08221002e00641d983bd1a4232ac30382a7194a19e465384131a6a1f6c35885c10bb218a4658834d06662eba69ac5f7195212ec64b88e183ae45d233ccca5193e088400b801907660ef402a85db19320d2c2e083310d6223845c986790fb534862f6846b0c4133961d983bf05b607dc0f98b5116c20ba464b8ccb89b60502476c8ed193932360fb81f31af523b62a7855b1106012c25883b3077e0b6c3f08d0d0d1e07dc0f988ed191a418c3b287ef0f021f546568d7b198932b617481470635323602581f703e6346c24b8b9916b20ba40558141197923b6025868f191a346c24b88ec991b09c4025828904e6323424b8d570ffa34ba646c68f11db2e644768bca91f7125c5ac48eb815e339c0bb8a428fc31f8468647fd8c0e09ba3f0c54f0ab607dc0fa8f7d0962220c02483b3077e0b6c31d868f0fc223ac6538c750b9a1ff4650826f0bd6181c6558295249d1ff613e87fc91d71a3c475849717322f2c5ac88ed860e136c4e048eb8d1e321c0a588eb1a5e09bc30986071aaa355c231829516ae2d8427289aa91d70b9c13e8b508fc31a3c029804903ee07d47be802f04e2091447588ed190e337c0a587e11a5e0b9c2fc806106361dac12d47e184e207dc0fa8f7d053e0a8c6a58d5703a217b423587e120d645a2476c1f1092e17343ea8b99156a2e9c3f882e70f4a10b4218817f19b231e4151846919c523ae138868f0c7601240fb81f51efa329c63a85cd0ffa32841518cab0bda493a3fec2e70bf201843fe825a9107342c1d983bf05b6153c2ad81f703ea220c7be84b1045200b4476823119ca0ee492882fb24ce4992441cce507660efc16d81f5077207dc6a2926311d6332c17f82fb045600b44418c8d195e1a3c47d924b19561abc65a4c8d8836125c682488383e2220c6568d2101c6039441792571ade056c92a82871919332e0fa81f703e6237493292671af2348417382e9007634d4665822b028200b40a185b324ae09bc6b7827124a9499e46e88eb092e499c2ad81f50aaa07dc929822b005a49a620e84c6a4cf07d40fb81f30282136c26a9269005a16b447c843724cd49a620d88fb24cf1a3c6ad526591ba07d40fb81f3195a32bc34782e705d2328464b822b028200b426d88faa4c7351467283b3077e0b6c2ad81f50772153c0fb84b1083600b411582fb2236498646e9253a4a60ba41728d36a4a7156c2aa854f0ab232fc1738f72a23707dc0f9911a9a8b33941d983bf05b6156c0fa83b90a9e07dc0f98d451946351c92984b1083600b411582fb1a5623741768cc12237133c0a04ce587660efc16d855b03ea153c0fb8ce51a8a328c4768d1724a612c420d802d045634ac88d82710972418c6a087610bfe01bc78c825b03e6229425e84cf19820464416511b845634ac2da85ad118609e46a186a52235494e68b81f503ee23ac24b8d3f083600b411585ad1a5610dc23d847919060adc13b88c291db328c6a283b3077e0b6c2ad81f50a9e07dc1148f7d005a12c469f849711d933961dc83b3077e0b6c92984bd05f233942ad81f50a9e07dc931926111ba00b420d84b111d6125c69782e51989498e6508c9705ca2372930c3b907660efc16d9253097a0be467288dd24c2498c26784cd105a0c3c47c526383e221fc2d688eb092e038c41684d509b610dc47c86931aad498646e85b50b5a1a9447c830f105a1354317525f83ea07dc12782290b5600b292dc3e107f923ae0fa81f711d623b40164d659aca09cc1438c809acb345413e8c7e9ab33564144827f1a29356668f82731a6533961d983bf05b6494c0fa81f71a6a339401682291a4209cc92d8d59097235942ff8cad0452348446181f110fe00ec2d6925f11d610dc0718457105a3ecc05c8c8ca4bf32b426784bd105a051c665525b9a6a08a46908273195a45dc3b08f1924b612e46b2525b8bfe01bc92d4ce587660efc16d92531a6a32b420d841d1ab2359401e85ff00de339469085d504e63e7c3b08f1924b7428c25e8cca99cb))) (q (q (ReplayFast.packedGroup 6 0x7d40fb903886a70d4c31845058d5618da1a9c6a91a9108e611c9062800f001c67f416f937e2acc0718bbc800f001c68540ad80be071c048400791060ecc1df82db0ab6153c282800702de0d4c02584b10cf202b405986a511da11fc23a8d570c6a3552352c49713822d64183831517321a145e546798a9e012c023855b096205bc33c8497178a13d435284b919c119e60258d048c6b173c34982890be2117c33c435387660efc16d88830a0a001c0b7802f0c6a12e46448783092e23b464385cf00aa31e41a98f6d0fca1df46458693051217c422f86208f07001c282888307660efc16d816f0c6a12e4644802f0d4a23b4643805518f20d4c3b287370e1e12f463b470f8196051c07446a58ab6153c211845909622ef231ac8830a0a001c1d983bf05b605bc2ad854f0d4a108c24b84b10c691a9622b88ed190e173c23c846d1916322434982890be219e687890628c6b220c282800707660efc16d816f097a31dc0a3815f13810d4e2e7823120c608f41388d6505120cdc3068c8b2002324218ccd0708b634220b7c02f18ea012c0248047194e327c0b78cab0632180423f86a5223d0c6664c8c9f194e0ecc1de835282df173434982890f8a3db43f284b91952116c2f88620800f32742828883005e0ecc1df82db0296001c18c816f0c6a12f4664463580c61a4c2e2829508c617c4898416f80c610540a5802f019618d433c8d5700ae015468f8ce304420a1c83187610eca1d9c38787370e5e039c0b780908cf3052c22e86788c6b1a4c2e2829508c617c43f4907c863300bc25c814b1ac61a4c14a83190e561db431a805519c212f4663903722ea34c40e381d119ea193e1af8d4c8c6b156c2a784b11aaa125c23489c1179613945de43198b8a156c0fa85550a9e15640fb8f571eda418c8418f7d1aaa125c234842c84731d9c3979168800f0c6428288830c9e0a1c2e782390eca1cdc300814b005e176431a80e9000e45b422b86a50c5d18d6017863508f23e2a3bec60122a918d624b85d90b9e1804352862f050e115c239916d00c6355218cc5050296220c01783b3077e0b6c2ad81f50a9e07dc18c863504e21df47be80530bba091415684b10c9e1e0c24b8d4b1a5e337c0e8806101221ca478c901f1fb2357a3c1c2710c020ecc2a78ba70df21a8c88f84570f06336466f8cdd00c217341c190b701211e0e0f88ab502fe2f123bec02f0766153c68a80610df609c40a585d90efa18043528ff70c5e346c22b85cd085a3edc04a477d8c02125c8aa8d1a8c6b0c6428286350c9e17648258d288c9f0ecc2a786fa8c6b14141d983bf05b6156c0fa854f03ee3df42ee84b10c6a193c12686fa8c9f34b46a5827d11f518d6148877c8633141444183b3077e0b6c2ad81f50a9e07dc31a82910c9e0c647be85dd09621df65ac904b092e358218cc60104de0b84148837702960ecc1de8ccb1a521cb48268781069a0c641be8b528c9f18d428286010296220c01782a3097a32f406586a50c9e1cac39a80e9092e3fdc68d464f852200bc47046358c6a0a8c1538d188c6b1414300814b1106005c00c83b3077e0b6c1dc8f8904de193c2ee86350b6e1df233cc4970f45193e68c83611a4e1a948a686dd1a4918d67c48601003207d40fb8f7d0bba3f0c3278cc31a96125c31a87a28c9f0ef42ac836111d51416441801700320ecc1df82db0ab615541dc854f077a1564777867905f61e0c138864f050e0a5414887eb0a0a348c6b887db1aa11fae1de8559193e32ac65287db8bba181c1b08ce88a0b153c2ad88830aaa156477783bf077219e417d878304e2193c143829505221fcc25882ff005e005c00c83b305b6052c28287db092e33923edc131138114162828d570b9a1f5424b845d0d631fc43d2842c8a0b17dc20a863b0c0e141468c8d4b0bba17343ea84970b821fac47486b10fb5141630383bd0ab20d7c1b085050bba33a62e088eb849a1af2282c555087a156428c8d1b19da349c24b8505178d1fce00b8019077a156402b8d1f11d63462327c78304e20efc1dc867905f6153c2aa855b0ab23bbc441801700320ef432787f3084623b4144828519163214475c6070bb60d842e086bd08f240023f9c64f18ea19e4686868f0c760b8464387d50fd61fd481a8d208c9f0efc1dc867905fe04c4441854f0ab6012c25883b3077e0b6c1dc867905f61e0c68681f10aaa156432788ed194e0a146a5836106be357c67985130a062ae45e380e31389193e1df83b90cf2220c024854f0ab6012c25880470d1e18ec3c182fb05c200bc1d982db0aaa15643278c9f0faa1fac3fa867b0bee3d84841464f8d1e09c41d983bd05120a1432784971956326423f860720020d4e658835309f20cdc5d4464f8b9a18ec0f88ab50c9e1fac3f887f30fea1e9438f867b086208f42fa817f19ba0d8467447838cf2220c017878311d623b42e78f9f0ec21fd46a28c8f0096356a6a2c2e1077e0ee431d868f0cf617dc690804b1ec23552690c3bf07723d8464448eb87660efc16d82e107720bfc2ad854f084612c44758d210c761a3c69a8c750faa1fac7b087f5206a322269ac04919f5348664780491a4523ae2e6802f03e23e7c3b087650ece1fd43f787a51a4232bc6478497008e2ad45ac88eb0861348631d868f0cf61f542fb924c8eff3db43bf48ed91da015c0258c7e91db) (ReplayFast.packedGroup 6 0x175c355805905aa08a41b38c75191e31e46488c890c620904151802d19020bec173914b11da240c6938c7698f3323c0fb81f51efa0efc1dc86070c0a180c31a8c8105f6014c1738c791926322464385550ab2143c27a84ff18050d9e1b38ccb0ab6155463d8605098d31ee1b383bf19960ecc02c82d5000e1aac2eb8c9118f5327e6508d371a6223b465f4c91845207d40fb841d08e600b4120863286cf0ecc1df805905aa001c35585d706ce115c31b82410c6a18ba642c031006e329a1b3c4bb03ee07d41d983bf00b20b547be80070d56175c6658cff1a0a341c64e803700c6052c1b387b30e62025413e829119fa340463fc6071a710d9e68684bb1a0e17dc1b340599996001c02c84c90d56175c1df83b918fe475c17d4c7f9996001c02c84c90d56175c88d8c7b0c0a18ba63dc55b0aaa131a441c9b9137a093618689c880b3001c35585d71996156c1df8555077219b42d780590c6218bc153847305f6349c26340599922001c63d824d19fe01641388c7f1aa5016600386ab192207dc0fa85d70cda16e42dd802d005e16bc63d824d199633fc1df83b900b2220c17d862f08ae11cc6938ce5190a327c39587291eae3e9465a9021198532d66b48d7d2066333a64fc0951a76018c6a64c8580021cac7ab8c85194e40846584c85990a40846ad8d55221e3312642cd691afa443c6674059800e1aac1d98c9103ee07d42eb866d0b7216ec016802f18f6093467f81f1077a01641a68c850326071422b8cb5193e346c69291691f6e408265accf908e6346469d872b1eda44746ae9177196132460fb81f5000e1aac2eb866d0b7216ec016802f0b5e31ec1268ccb19fe0efc1dc86ed190a115c2398c911a4e0bec4418d391aa634646a58cf9196a34ea6a5cc9f1a4634740a585f71f6534ee0eb8000996b32d43958f6d1a76358268ccd53194a35346a58d1900c617548b64d53850e0a4468c4d39854e18c2693c1f703e613540a04c91990a11cc2aa8ccb0ab6131a642c0070d56175c33685af0c5d31ee35585d7094e19b42d78ff6849b332c63a8007049a33fa19acf9901d109366438c8f0d56175c1df83b918f6220c64082fb05ce0cd4156824d224a324463c84f917350cd62eb86ab110632041738c950dda32146438c9118fe2374029824518f213e419a8bde98ff0ecc1de918124be014c1a748838c0e220a63dcc8f0d56175c69c8c7f1a4e31ec6a98c9498f715542ac82a706c20d7c6498c7b0a26140c5ae4d53990a1bb43738c9098ff31fc6478c811aca0b9c2fc91770ec2351678c82589a7331fc2f586070c0a32046b28c8905ce01bc8bb8f1b04b5332e00386a11996351469c4d5188c2119c6aa4d49806a00c464f4d458bae026430084c90c5d34ee14391769a73182c6844d2d80a64872665c60b19963422693c2710c61322e1df83b91915332e30080070c821a841d983bf05aa178c1dc86310546322e25e8b6b85f21a2a441c2a30c61182e00383bf03ea0ecc0fb860b11062dac7be82d519152dae25c8b6b08d2118c6654b6b9912116c64348838c16115c67f800716d6349c23484631a5a220c6534d2d9a5a34e44418d5a9a7312ec14a88830d22346c66291430efe32b2696c8831aa9349e5b5860b08ae33fc0038c75191e31fc348828922861d943c08cad18ee12ec644845b190e220e2f0888296d7182c67f83bf03ea0ee40fb8f7d08d631d46478c870d22116c64484bb18ee0bfc0a382e916d609c413f911119012dae0fb81f5045210740168d2716d609045d04d2783ee07d4114841d005a136c4d682411371322e2f08c8a9a4335546748d1a99f3052c64e4ce980c644f2672c1490296325a668c06f100923b606581472179203614491428c17001c30588ed0dc62032665c4b91aa9330e0e281d31996337a645c4a7013123b667f8295000e07d40fb86e90dc61b7c4768f7d1986322c6588d531a4a45ac03083611a71330e14a8cb31a4e45ac89a806300ba35fc6b584c519a1322e0fb81f51efa106c14a86ed196a34a48b5913500c2322a476cd5d0dda3582305ccff000e1b8c40682950c15203664886ed1929182e0038cff0dbe1b8c37480370c1633943cf8f571e323e943f2907111da406c6618ce9101a018c6798529012d20364068d689987018412d830f012923b667f80070dd2182c6728f570fca41c437185f111d920362aa85591ad634c435a880c91db001c67488ec8c1700dc36f86e30b921cac3978f570fce10bc838851f0c1617c42f988ed083a330a305c72f0fce41c467c87291f4a406c679868d0c1623b267ccd810dda35f2305c60b0c82107439787e720e21ca478c872b1eae330c030825b05c21a2a679c063088533a625c84bb195e41f46664ce5852a00dc3ce8fad1a0233a40a59169012a0714672806103e234e481d8cd899cb3394674c1f1193232c41a38193038a076c04b805f193533960f89169038a073c672835f03260d1c67c4ce586be334a665c1f503e2014c0c84cc3a04223b466184b91af9330e64586ed1b05322e2ef86b50dda360469d88fb8c823f0a476cd6d0dda35a2475c2791a2d23860fa81f10321220e25384328fe7091c16a47eb80c2017c695835f19e11fa61388297051e34f48918d168fb707d40fb85bd1fcd1e8e25384368f07115c824467980c60a2c33c46a5850219e60eb80968c6b)) (q (ReplayFast.packedGroup 6 0xd841b18f9a8a0b12b475e43638bae09e630380aa8397072c0ee82710aaa156413c876b0bae11dc63a880e84f31dac1b1827911c209c423f850491c3055c00345058a0a030213cc27104f10d8e138807100ea01dc13cc76b0aaa156c47541cb84e2156c2aa81cb04f201c403a807700e633bc678827f122d09e60e5827103ea07cc00380450186322413c8ceb03860d8c470427984f20d7c6768cf1051233da644c2d1199d245e67b88eba15e131a470c5550ab211dc28741cb83961c4e0088505808a001a13ccd591a8623ac69541cb8396057400380a100ea09c4282876a83971e8c0cd82710aaa156406280bd08ae11fc23a805b00e201d428888e1122e09e42f1824f05a21c4c6ab8ce30396358a389c2230be609fc6608ca31a821c4c66d42798ab215540cd8511191232340e58d6304f23472646cd1b04f2355a644cce304f2335a48bc5590aaa066c2888d311a5e33640e5c50109ea072c54249039f6e41e2473cf1b1f3d236602884a91d7923361df83b303e207dc084810d009e0b5a463c45d088123160f881f7020e133c087486782ba0114060485583ea07dc1158083005920e62ea80431f723e7a415c58504291f6e2e282830c41196e3ed865b105520be78383fc90570efc1dc800700f60bec0388c7d0d561a7c41184d3194e2d8a411c46b1a111f766a184631a811f6e32d86ab0d5a134c3ed80070fba31f42358d768fbb1e8c03b88ce8fb70efc1dc82ff19fe32ec64e8d0d1a1243dc4768cfd1a0e1dfe04191108ed733fc684827f19f91a7e34f8d2b052a34ca34fc27d0506350a32dc69f1a2518d640685a78efe0c6a18cc2e720ba4032059c1cf0a023ec2055c6ab0c6101660038cff193a051c0a58cbb00e231f2003c00719fe01643d1882b0156115c23f8475063202cc1508c9d1a0a34246838cfd028e17246688cbb097a3432059c0590156001c3d1882b017602cc22b827111c232746828cfb19aa00f48724319800e01643d1882b015602e405983bf03ea0ecc0fb8319005a08a416a882c863301640558475000e1e8c41580bb01720efc1d988231a0e0c6416a882e863309c415087dd19f902ae00380590f4620ac1df83b3077202ac18c82d50486090411f865b04520abc15586350fb6170420e85a7080e233c0fa81f71072245c4948d01016a0dec43345a7800e01643d1882b07660efc18c82d5048218d412182290fb602ac32d85c1083a0aac157866519fe0ee420388cf129a0c5c4944319800e01643d1882b03ea07dc18c822900920abc016841d119e239a18cc00700b21e8c6828cff00b2001c3d1882b04e202ac64e85a7092a0efc1dc803d19f645dc3b287370e1e0c622d3c49519f6341402185d519ba45da18cccbb191a12f425d82fb05520c62055c00707660efc02c876b00920b5405580990f4620ac1388cff0772327468685a705fe0bec25d82a9119e21522d3cc8d1976051c1748c908157001c02c87a310561dac024827119fe175c05586a10b4e21566848c9d19f644d468645a7800e02ac35083b300b21dac02485d7077e0b543d1882b04e233fc1dc88cf09763d8464e8d0d1976051c1748cb48157001c2ef85d70b4e16941d983bf00b21dac02482d50f4620ac0558cff0a9e139c37b8709193a02ac023804904e20efc1dc88551ec2231c4628c8a918f011c0248271077e0ee417d88c5854a342467d8d0719aa3414680845b21dd21566468883028e32ea3b5c1f503ee1dac2d585ad00591dae00380590f4620ac1df81f5076607dc42a802d0b721dac35582af19111dae0fb81f510aa00b42dc80070ed619b43568d128ed732740fb81f510aa00b420e800700b21e8c415827119fe156c1df83b30aaa0ee416a82a1055623143b58d551a5e17c40378ce50f4634bc25e8fc11989231620e8d331ac617fc03788c5097a3f0466448c5883a156c1df8555077233923b5c41d077e0ee446282fb191a494c481845b1a62331c6b390370d221dac65648c5883a0efc1dc86a1097a0be4462845b1a62331c2f9910a918b0ecc1dc894d12060c34203892890ab001c02c8cff077e0ecc1dc822904560b5404c82fb191a49823d1c5e1009611ec3d1482b99f233fc1df83b3105608a411582d51ab2230a415c0591056011c0178d1919fe34d464e8d0519aa20343b387a5201120ae68c805919fe07d40fb802d10560a4c14488c5017a16ac42a48c59a3233fc0fb81f5005a20ac14985ab00b2001c1df83b3118a349416a8d01081e1b8c68748c585120a4c061885599f634041c88250905716ac20e8cf900b2231412888c71056215446688cf8632341242ac4e3016e235442a852f119d231e02c8cff0772050c06080bd09a6236418b88c6918b0efc1d982d5118934962dc85ab09ca137c3364d199a1233e602c80070ab60efc2aa83b90bae1aac23f86330c02181c3028ce585f632342634cdd9ea210b2667c04924bd332e3548630998733ec1428d00996b324446e4ca799fe33f41738d0c992734541728cbc992326e40558b50991f0efc1dc81f703e6050426282fa918f3cf446348c583ea07dc46188c50059322616a866c990f0e741594c818bae1a747ce4c7b8c0e18c263cc585233531de0eb8cdc98eb427c28947af812a3efc806460b80c21ebc80643678522353a02cc60b1a12332c67f8007077e07d41d983b903ee) (ReplayFast.packedGroup 6 0x43143f5464f997e193c030880486cf056464740018006107412d8855009a000467f814906ce12ec65b4367897202ac0a4864f0bda1a4427a90688003096c001841d10aa013c02685c901560d9c0008cdb20e212e46734001815600043958f570f3900060e980008c9f156c2aa854f0ab212ec7b943678fca1f9c7ab8f6d0e5e10bc04a800100be0d9c669835f18ed0d9e1b387e08bdf346c66f85cb1ab617b431087e50fce3db43978f95015a35e21b3c17904750bde68d8cdf0bc6093c168825306860aea001c25b1a16000c17b802f006e00d41b384af895e34121b3c1f103ee043c16890a91a350bde68582f706ce050c282436785ee0d9c0558d0b03e207dc256850502b2043c66382d100ba347404a87630f89171e257843a85ef342c32082f7095a171a17bc04f002202ac07b82f71eda1f1467d42f785ee1eac83d8d0685ef07dc0f9806300c201746988cc705ee05022e3c04f009a014405581f1021a050c2e3872b012a018c030805f1aaa338468e8d3119ea17248b9864e8b8f02ac6858f6d0b8e337c6908d1b0d1a172c11d866d066e177c6ae45c79eda3d5c0558d0b0b9210bc1b38ce11a3a174411d8d69065e05e42ef80010d9619b439786b50d1a1f9c6b585ef2035000e12d8d0b0006050c2e38d4100c6141401785f10156013c34f8d168b8f050c0558d0b0b8e018c2f8865b0a0a00bc0278d230d3f1f147d384408cb717c40558d0b0d22196c2568ebd005e01440278d1b0b96496232dc5f100c602ac38890708b8f02ac6858d670a0a2364017804f1aaa34748388f710f89000e12d80ab03e2171c115865b00060d9c6b385ed0d221a7c83887e70e5e0254000805f038a33d41af8d4d03a24054670469f8156342c0fa81f71aaa106c028802d0e76016c89d436781564972001c22b0156342c0fa81f103ee00bc0018037006a1a84348873b217a1a7c03d802d0836348416883668e77156c0f885550a9e15640fb90830e763552350c1f103ee356c39d8d228d3f07c40fb8cc50e7632f232dc25b0156342c0f881f70d3e00bc3d445c784b602ac68581f103ee171c2f9865b1a821a847d987a9806e00d469f8d170e7712bc168810e8cb7196c2e346a1805e3eca32dcd0d0be6018405582e70d22205480645c784b602ac68581f103ee34ac6988d370d2233a468a82d1009e0d9e256810e84b702ac003805900b6096c1b3807b00f21a84411873b0b8e32846988cef006217c404a87291f4a41d22e3c0ab000e0d9c03d86a104b6208c39d807900b601642f987a9190a00c40198ca31952326c32d8caf1932334440585c7194a41b465847a98be6001c02d8059015602543948f19218a1ea41738fb31a811ea605585f300b23ecc6b3473b800e016c02c8d43195634cc6b880310f5d1a8625e83668cb732ac64d8ca11966118c3e4436784b6001c02d80590156342c32d83671ac635046638ca901961ea483e87291e321cec81b8d31023e0b841748d671a16178c00380210c823f0c350900e8f53115c23481cb1aa90d9e003805b00b202ac3e384630be244e42f884630156325c3d483668f8f001c02d80590156350c6558cc90062118404a87291e321f1c67b807f1a6617fc3e647c79a16350c6648cab000e11844768d7100b2096c043819b010a18343e382e10d423fba3e3c46100b602ac01880950e521cec848465b84b6001c02d80590156352441180950e563db432d87c68f9709ac17c47c79ac61f1468e465b8cb601640558d49104649740038087056e09a403f805900b602ac6a48d0b104602543948fa50e563db400f8d431a3e32ac6648cf722ee45b447687c71aae174c6b88d750f9635ca3eeccbd2066348a34fc7dd1a82350c6a385ed1f65196e0558fc500b2021c0af89aa84b7021c00380830d3e0adc1dc807d077e0be402d80110156342c25c87d704b634cc68a8d2b1942196c69747d788da474212dc00700b6096c6a38d711a4632bc6ad865b88d245aa12dcd491f8a001c02d805904b61dc439780950cb60bb45a8425b8bf2403412d82ed19811a7e003807d0106016c0558d0b09721fa434f8d471a7e34ac6608d43194611a4889469f81561a7c3eb8ccd199232fc8528cc48faf0d9c394872f1e321f9c3f587d7224235c23f5cd331a6e41c469747e988da072a34fcd0b08ae072c23584671aad196e664846919890d9e83e8c9c8397129c7b740ab9a1609c40558c750d3e245c1278007010609c40558c75122e093c003869f00f631d42ad8555098e19040558271077a156434f81cb06be0d9c14a82871a3e178c1278007004200447e18251068a0d8435e43678156072c13887dd19e235046a187eb051e17c468b84410bc6093c3d9800700b2328c39880110062024c3f481c719b5072e0e58297052a34f20e5c3671a8502ae05582710bae072c127865b0f4102ae05582710396093c85780070102156c2aa8079098d0d4e64f8d2a815702ac1de83b90c0e0dd2055c2710bae02aa127c04f049d072e0e582711906181c1a98c8919290d4e0e58c8304e20d4c3038d291913175c66543538c0e175c138828706a5320e6b28d2b1a2e09dc6414c75839631f248bccfb051e3422475c5e108651dae0db81e486c7076405e424f8bc60b4412741cb86c633f403a81cb04e233fc0038c8919850d8e0e58d0104f633fa0e5c2710396)))) (q (q (q (ReplayFast.packedGroup 6 0x346e1c48a589a330c2c18b8c0c9a2f013482c4d1587760ec41a64d07826600b267dc41f24d11af619486bc91eb23d447b85c092e325c44ba85c0892312443224cf9864e00b267bd1b50f2d33d61888b5e8e4b1c943cc4cf39e6e42d41e04cf186162e7a677c20d041601347ed4ced82320852675caef0cca3192674c3c11e6e0b1c2e0433f87a20cfa673cb850cca2aaa672c31106162da2670c0d902a9337e18b8bd699bb344c794433f85ae0cfc1e04cdb87a20c2c18b8cd9181a08fc65e4cd986220c5c5c84cd7871239f2669c25f01760aea667c79b07f933362c1821499971e4c3a2866499930f5c08282da998f0f5c0828f34998b0fcc1e04cc3847e1f1c1a54681864a32a233ec67d0d021702660c3d3041532fe11f82bc997b0b0c16b4683888e145233fc67f0d06170265cc28722d926764ce91be996f00fc8a9442f88b610ba32dc4670cb5182e13e860a8fb717cc3ed46a580c21a9233cc4610cf108e601d8238996b0a248b54cb38086439a5b5c5e516d532c61f391d4849b0c2c12648c780c6231a657c0a3243102b601980ac995b15cc9164cab878e4652654c3d1236d329e01f9156994b01048754ca38a6e417a650c06721450c8e1138322858308941604719844a1c62244c417091132062c28c8086cf01dc1b34c9f88ce40822e8c0410ba1326e1eb918a993309fc81b4c978d1e17dc174863b0cf527ae2c889ea85a317941684855883a215264ac3cf23e5324e2bb921e992311f4850481181062042646c3e91e0a3c046464c8f87de48c2646c5851902084c366819b0a25322e1318f4099133dbc81482d4990b0834920810a99030fa437f4c7784be3fa263ac58107c61b4c905891696d710cc2ba92288ccb15ac33249eb87ea04fc10f49ad87ae472a3d7c3270f5d267607c91f6922f0e2420048e1837e41ca46cc583033e084a462c30d1f51208e2bf85951f1a1f3c3378f051fae205608982149017122c799866b1e9e0b642f280571ef51fae3838f5a8fd316443f0c12f1e151f7676a86fe8faf0fc48c147cd87c619dc18687b88f9306bc1f9836a8f8f0eec1d7823f05ad1ebe17d82ff019e46b23d4cad501c630d239dc57504191c4e33584108e231c9c10a466581c608022e3c52d186d156e2b185948a4f0c3418589ee885f00dc2e485f10a4e025c39587291eae3e94217851f19e5149e2f880370b9214d42949097085d141603090c486cf11d443342f79eda4232168c0550875028602185d5085d027e2ed90e280b707d40fb805a8003000463e82d1013e01c4470409f9a16027c17b80770f46028217bc71305ed028668284591a0d027e16887130156342c17b83bf0aaa0ee42ac81f300ee028403a8073013e027417c851116c6429c28242d18e26342c16882f786ce001a168c2d10e2602ac68585550ab201dc03a80a7014a01c4039851105ee0ee41df82f903e626b44bc899d1366067c282c5c719e10b4668585550ab21414003805900ee01cc28882d10a4e3504678855b0a0227aa293c0ab0a0a001c02c83b900ea0efc03882f90a4e0b4403b85550ab201cc2888d0b03e6156c2e389af014643722e3ccef05ca32e22adc7a3119d149e03b85550ab201cc28889cb135a273c051852712f90b4628280071a16320403b82d08a0b342c3898504895f175402185d1066e43b21b3c15d0a090d4e02185d51f3d0b462ad855500e2131a017c66502110006685802f05a20d9c00087111aa10bde0a1850500b10b4668580010bae1aac168860505ed0b46683802f000207d40f88353006200cc1688d4919324494652819706921b9c65842d19a1600040178353006a00dc2eb82d10b8e346a168cd0b005e0d4c01b81f103ee0b44257810e8b3b0a8c1274353805e0d4c685850500c602ac0a180950e563db46858fb30b3a23141688f9f19f519060108fca86a7342c00080070f520d4c320869d0c021cec03d8c8a8e771804320869d077e0ee45b590af05463f14264905486a7018c0558059012a1ca47d28f1919fe342c00085d70e760d4c3038fb30b3a17dc657916d0fba0a8c31886a91b011ea668580011902018c0558059012a1ca478c8cff0bae1aac39d91d706a710f41a9925322dd1cee0318059012a1ca478c800700f634348068cfc8e2311e48e846a18bde07448028766805f00440038051009a0d9c350804f005e02ac66a8cfb21ca3412350c011000e01446a84367800218141b38d0a8cb7074c7b5464f8baa45ca2f7c5d52211108e30283678bae1aac17bc4730c5d0006411800084b700d478d87c480b708a4027802c8003000468440038bc201442e3400184b6021c6858003083a00040178037006a00cc42a864f05ed000600184b904b6000c000841d0156016c42a8051009a013c69f8d5b0d2217bc0a484bb1989016e12d80030002016c0558d0b0c9e34bc1b380611a7e33140a484230129193e2f0912c884734fc929865a80b7342c25680ab0022016c041807d1d7a050c3eb80951a5e457c66240018006096c0558d0b03e207dc21180010c9e004402d807d095a12e4282810f02860b4404a88391a2e324c32d464f800612e400085c90846000c20e825b0156193c69580610d4201348b18cda8d43342c05581f503ee14140168143045220e468b464f86ce494c327805d0cb61a7e0a480948cb71ca43978f190fce) (ReplayFast.packedGroup 6 0x4126038807505f13df681d828d2312044449b89331ef940ee1f8828c9efb0c947be84118366477a146d18919ca10441468e5d0222347a1a0c3bb06820b5a208d18919ca397420890399a3e2de41c58a6e882346246728e5d07e60f741e8811124362de45f78b3315b6046467687590eb61d143a1877b0822310c81bc713206b133438644118cca038c1d2841099cb33945bc830717dd0cfe1e8833f05ae153c1a286faa04f0f4438991e10dea0d147ea5021803a064280fcea905da3ae280dc3d10d92199c37a50158b0a0fa4192836d1fce355e366819b1aad402638390bea00b038c0fe4553860e0c5460640d78aa603bc06b4fed827641ca6e7c6d318f1124632a84910b8135561f485851aaa47f26d7cdcf051236ba3f9c3d11f721fca75ec3e91d791fce3f980bc9fcf0c941b5402f805e0b527ecc4a100f23c2a7e5c3d1031a03fc1034fc59c9a366c7208e1104ee074c51b4fc19c9a37f41768e66843707cc10d82169f73011405e4fb78276085a7d9c5490a9a131a669c30f060e2e4206ac0d51fbe0b6a146c8d107a2101c5f7893702862de41838cff064a0f04146836f0c2209bc03d922f1bfa0464599428d9cba0c9403f826f0c0e398c14682971c82366c12390f919a534e614b8e6291a30f442038bef126624dc69c823f05660ad4192836d06d632a41a5860311a201cc35a85d9008e00b42e081f71a793ec602280be9a730f44203893702862de41838e5d19fe3934140832506d6366c0398cd3035234e27d6c0710182004c0a04e3f9f5a0a2c1408e3e9f5b366413a8d969f530f9c8e34cd387a201cc66980bc9f3b0c947cdc1af0f920dbc308826f00f6085a669c24719a53e661e88247031a0d2a7cac3e51e053e2e02282d49efb050c7948d3103ee000402c802d0c8e040c4664d3987a20f0469c818b1f9d3dee03c80d49d7b0b0c17c8f41022619bc75e882a9ee709b417d4f7187de101a7b1c6851ebd3c9e16183f51ec53c0e33b8ced1d7b3c0c8fe4d81837a47326bbc5811961349e1618d269adf0fd47934d2787ea349a6b6c0ff05a93586366819b06e9354e91b8a8a99a7011c1a548d1864e058c1a54111a43604423d7cb0f19da2e7a32bc2c307aa198c37d834505ad10460a6828105dd0446088841119be33c467a839d064a334c63b8bc1036e2f3c28e8bd288230e4408883e30822358c3d74411822223446b08d6307c60ffc3c88f051e02104419283f11a4a354c55144118222358c1f188d107fe1e4c3a287911e0235841ea8d77064a0d3c36386c90e1a104432b88f5238e09b45e981b71fd135866b183e307fe1e447828f0117ae0c945cf8ced0cee2c3c37e81af07e64612693c6851ec5234608884cd1ac60f8c3d7c3ff0f26358455d421f8d9a3202088c3d507c60444188821f06ee0e746728cd915560b0c33183c505ae0ff41a287931e661d14673421f8222087c68c8cdb091b191c0008f28843f044410f8cdd1ad9087e33183d5028612346b58ce5058643fc16b804f043d1236331830b07aa3ccc246823f0f8e3d6c16b834b1b02040c079822d058e060c487923b005a18948d4448d9e661b24363866306220f541f18ce511aa2aac4688b8b058643fc33f83c50ad2123416b80d9009e1ebc100923b0e9a3c048e38b8d036e09b47f4465382763c2a088c391022219463868e6c8223194c0c583d50286198c08882c305ae43fc1a48f33043f3af479441118cc6194c0c5818302da0f541f18111047e3d6c65782d701b23f3c69388a08223194c192866302da0f5426681110ca207cc0d787c907e60dbc11583c10c220b1c8a3802100f648ec10f85490df5044619283e308021e443c98f051e021d1408883c51592471c6768af31546163c0d887c907e6087c1b7807b0dae09ba088c32507aa34bc67691c702221b1c3648d6f168219945514111864a0f541a686fb0492157c0ff8aa315e61f241f98d6f022201ec2d8826e9a4f0f1469381fa9af715a40ff46539a860f54192834b047e0d3c36486c71ade194c38687130ca23972329ce5d099a19461c383e315562da457f8b85078a35ec676459f8ca6167c3284f6b8e1a39f23e3c6630f8d07960d881e49ecb16344084f5b847e0b627a8c3910ed53cf637d923b05970b2c2484eef8fda19326c1c387155536061618d7f87aa46ea6becd270cc935ee81386649af309141a54d618e8a35826bbc16d03fe15a45e74d758c3a398a6b9c56919d535c612f87c89adf07cc0d787c907e60f041b78611058e19041374d6d8286339467883d11abe35ae1ea823f0cc635a67ea87c71acf062c1a54d6587f2358e1e28aba9ac30f143328bc89abf19842084d5d878a19926adcb6902322bfa667cccf103935660da844f0a291ebe1da83bb0f5d355e6408d559e06084a6a9c5851aa332048c382129a9f152c2ab84b09a9b0e1c2004d4b8f260ffa67cc22f19f135268fe8f651055351e0d889ea9a8733fc7944d419a3239b269ec2c7078133b62c28cec85bf06b416f4d3b80e2030269cc3d107820d2c1238fce827704ec7f64d37863a1e2269ac3e5042934ce09e90769a6307d41938f269a0f04e46834ccd82320f946664d2f959219945ff4d2b830a06340164d2987760bea693c74f07fd34960d789ea9a473c1c1ff4cd38c5a334a690cf070429347e1c38389146d34761ef83e11639)) (q (ReplayFast.packedGroup 6 0x44412f83f1202a3f1610e8b0e8223044411b8815059e46247bed0391cb904468c4811098df013c026834a902b09a411b909f20420e3c82f9027046e09a484f9021071e417c85183f1064a0f540a1810d20fa31bc68d86c70d920d1c1a2881503e633cc1368fc4902b40841ea8143046e043468d86c90d8e0e3c8518c6f20fa09a484f905f06ee0fc41928f7d19fe366c2008f3719e642443c8867f04da0f842c28f05102a0bf2810c4cd046e09a4851909f07e2408481c825f149208741c4906aa14709a484f8111846e04445dc50a18e1a35e473e4ceb99d61e4284fc3ed0fd5425e263844709cd1f1e1ce87c6a123288c0458afea11b006c008810aa10715742848168a0fb009c00c81069acf09146b350778b0a0fa4109482b87d220aa7e1c3d31f8541b62239088a0d740545994fc383123f0c8fb5069a0d214f429a8c5aa0d32a1c2988a78a043050c08690211bb93f361e48fcc891f0b24078848e99bf337c5dc505f99ea2ee282ec66f02260bf282ccccf0e01415616491f8a09b08b411582fa8db734cc36d46958e461a52825d1fd07d216148cc41bd8d0e1a242e041b9837a06e40164d71821a47e23e3c3251ae11b6e17e923d04d600b2167cb5f062a2f5a134c237059e09a4192838d19fe0f543e38577241e3d1c6bc83470df639a485983c106ba1c3473586a90db6398a3e3c2cf071a1f1a2a6c54d2077124c64247c7846e1f1c55d50279bb61334810cabb01c62f226bcc625192531be7dc80450036041a468c6dd1cd509a6134839919e1189e29a8c6e859f189c468857707a607c411b920f1e8e49040c2832507e648dc79b83c12166034437d82cf0d8e16e42d7802d0db206f41b747af89de15720c6c3d3031a35e2329c5911e5a194a313d02107ce08dc3138cf117721ebc0888f0514921e4448b5021846e2e7a804c3eb080d255e4ab895b00593f0e7b89159069535462c283e91e0a3c046a84f718696179c1a745198d9a14626c0c3f306d935ae1f98d80998b0c946624cf199e235ac5f74f6b823231e2468c23711a22aea68dc5731a3535ae1858bb89a37198437d4d1790361d7446c4ceb9e02320266dc3e307fd234631387c7846e2e7c5dc8bcf02220f1467883df14920ffc3a787f28f7745743b0462787923dc431346818b223c7a313c237161e2e7c31383c92011189e7ca8bd689bb0f9c7828cec84d32e7c1838b5e846f09a411b8c9323120f442bb86fb093b198c3864237846e09a4146c1f11e5108de11b9189051a3464328448d871221d2146c48d2312137211bc28d047e198c13491e10d1a09c4197849d1cca39042e782370eca1fbc326863b0d4e399a24ec48d093a0c2c52c853518091276134849d0c4b0d1c907449d8cc6189a246d21b04d30a341c782690d020a32194c3171cd909a6134848d065109a619486ed0cc646241348d4115b509a6194866b0cc609a48c484dd1a32127226eca6f0a6a3122194c28d071e0f44146823f197a0ca43898143231209a4386823f07a21f1c7ad834b05ae040c68b822d058e00ac00e923b0c4a0af426e80be8c4f4624499893707a20a3411f8cbd05ae0edc16388d104ce48ea194c28d071e0ca2224c74f07f90ca62248143231209a4146832919b6127450783891ed5127613483c519d61d143c9840107fe0f7c68d444982864624134828d14de2b6c624902118862fbc2b4900501c61d4c3a18521089231441c78328889331341878151023248dc5994329847e0f443e38f5b069601347ea4269851a08fc8c48111073a24dc4998adb04d23ccc654835118860ca40b6856b01c6401462487530f76112432386670cb212742e08425187602ec31382bc889346241348f33051a0e740a18d6b07a23f0a134d18902222b6c4998937051a0e7411f814304d2198c32c866b2476112413182b50c4e139a224d189022219ac62180e30cc6314449989370cb248ec3238c490ad20a345f7830f204e05b416890050ea61d0c3dd8155093a021c2128c3b0c4e1122813c28d073a35a611f83d1217509a6146823f07a235a465e83d10e2646243869189022224cc49b828d073a08fc1e887c71eb60d2c16b810303060edc1638fcf11a209a491d4d69851a050c1ce823f07a235a224fc30f07ce19dc24f444988921202810ca6f20762b6a7e1c70d0de91fce2b487f29ae748dc5794ceb878a35cc675459f9fbe00447e8428d8b3e12341464cd999b23f0a146c59f05860a341f8833e9f872de418a8c508b3f167c33191890e1a46246728e6c9efb29bc8258ada8b3f0a341e8859f0b4315dc90783470df5167e8c48ce51efa0a341bb83d12042167c79986fb0abe10043c9874519d62bbc29a8a0e8b3f4624672828d1cca0f441978143068e1b1c36483451c22390416c803f0b9e08f43b087650ece3c643f787a50b3e1a342d0870d204d168602280511b36456c72f459f9cca39042e782d7058e0b642cf864d092a168431d8fd51cce00640228fc31b36393413b806104b940867be828d2312050c5bc8a6f15b6022c6cd904b1e66310c0718c491bb605dc7dc804520423842825c3471c2240ee0bb8c489efb0e441464d43835a41ca68fd0d71f7201d41ba4ceb878a33ac0ff866502ee2a0263ec569078a1fce0bb81fe851b46240a1828d20763df43f98f291a86340463e82911a3e2de23f9c2c30fe6) (ReplayFast.packedGroup 6 0x43dc873513d9bb6366c0a28dfca237008c00e8140a1f30ccc1988e2aa1cb04f417e50a183da07bc55150658aea061c83241a983524282670c39923dd33660da807103d10b3e6708f46846f064c8728e1c834308dc0d08cd91cd908de16781a11cda46cc11b46f5a15e3eac2ec86f499db0f9c67650e5a152439450750a982ea446a167c1a1059e39b26a0c3951cf90ca68c691ed0de9068613890a9034243e46a082c323c2324c2ef83db03e241641f88f3707820cb41948975037935066a090a8a1f342a41fb90f8a0cb040410449eb87862eb20dfc1bf13d5088e111906504b144c67a39241190a3f6c91e4d438276350c01650a9a15244c40d091e10cc62ee2854d0a9226231445998f9517de42945dc5131a25a068268bc3e91a2e471a84bc58d212d442e0098023032942c69079241032942a60d090b1226204448f08c930bbe0f6c0f883f322160b0c85483c0a21731448858beea26306848588bb8a01f403c3654d5787e2097c1f4858518ee355c1b6512d879a1b0a858c3cd21611c4e1ec8712a2470f641e050ed84be0e5c3e44d2d8bca1b2a673c3c71a5a3fc233ac025003e050230bc6750c2d337e118864705b10ce61e38175067232aa31cc04d031d068666f81a10586044431c8aab16e20f1c10e8aff1176339c3a683f11ab535ce6ad874c91770f6433585531e6518e60d08cdf224635cc1ec82c302221f5c82c90a50cde2a8c59488bb117e2ccc1e383e321da0ff43c887931e021d1438086650af22d0409e8638a14b097c1f88ebca0b3097c1f88f40a06f0f8c82c4d73843a06823efc023002a042231cc6390cd63ccc2b9848b037a3cd43ef8cbc9ab73c147808d488fbf016c7cb41a1822206843ef8aab16e22da46ad8aff078e0f9c4158f050f2235cc5bc8ce507fd35ce555811116e20f1c57f8d5b10561d643a28ce716d2337c1e587130e0e3c0c5c84151861e05423efccdf07b2068408887df15a22b2455183e71f2a33b457b8f050f22429456d8d2f878643c23efccdf07b204443ef8be3078e35cc5f790f10f261d1481b8d2e8fbf337c08883e70fbe33b478287911ae644b48988c13061644ee1e283fea26333b478287910eb21d141e38665099a43c4621512d99da1d643a283d902221c343898f03225a314461983c30cc944b67ca8c6c8fbf06840888b29078e448c59990f10f261d143ef512399be35ce1ec81a48fbf3fc45a341a587d6476a0d0c7df022206845648be317de0f1487883e30f223c048e39237181106863ef912d0e1a0f9c891830b022213340d08ad11afa30920d0c30b07860ffc3c887931e021d147d48d730cca44c2004c1a500120682891c11115b6304c1e384cd224544b63ef8cdf02220f64389912d15922f8c5f78bff22730f1c665cccb21e144b63ef8cdf225a448456d512d87ce0f643898111225a304c6129135861635f61e28d7ca25b0f9c1ec8713078e44b418583ff0f221e4c78087450cca3ea4898d23718d144b61e383d90e26448e62186650e9a3c047d49237189944861858e6ca23705e4577511386f611246555111845208ac15a510b87e619dc74e8591097a3c2a3efd10b16d20fbc8888707172208dc91b8677171a399c36987df1cd544466b28cde9a5b05fc696510b99be0fbc1e591da9acb0f2c2064cdf95762d7c6b2910b043a2c3c0888bad078e2ee40888bad04be337c342922321e2044c810d0210f2143c61f190a299bf2ee45eb8cdf21e1443e3c88f01238d442e5af90b71ac94426640882b23fa084c36681130cde066c85a50ef9e0a3c0441591fd022643ba87cccdf1cd943de1be838314dd43c61f185851e120ffc08987911e0a3c041098c8123fa066c366866f1e7543be3378302a1db0df459950eb902e471a86ec3cf080d42de1f683cf23b542a635c86ca9eb3191c9014d659aca2aec5878b9f07ca04445d683c719da1d6478287450f2219945e485731f2a2f5c7ac90a919e21c1c90150a9a16e1c1c85450b7a40642a61ff8bb8a14b1c1c361c3eb21b9185e30b86988d831b0436185a29acb42dc0888bad214a42dc6788b9f17720f7c0888bad157635943c987452151439e609838914c543960ba90df82fe2a1a85bd0b716bd43761c98408a18b05d485ec1931c2142de1e783ef23b542d612f8f3aa1670fc412f839321661d7440d8c8123fa1b343379214a1670e4c1f485851056084c089819b214f429c3eb50a99fe22f3a853c3bb18ed40561f89014a14b0df45dc50a386fa0ff2850c32b18ed42461c980c6a0fb0954178471d82e205ec38e506b86560f0282fc2c31e6a0b5c813c04f204b177412850219e0a20aa80acf051e0235441dd8d489fe30f1c2b4817f03fd35261f48d489efb011c0c74f4b80ae437a19cc7510f0e0ce2696cf4b0675334e00a801d017920567ca8c328aa70b6c16b8269809e441211bccd30aa62da2088c143046e09a41ea832507e204440f88577241e0f041648c85102a0ddc1c683471a36428240ac143046e0f54088857704d20fc419281f107820b24642920f204a3cdc40a8c7704be46241b68f7d1a5a346c3864d2d87e20c9412f836d18ee34b438686af1fe13df690781852482486c2bb83d5192634b47be8937091a39f27bec199005a180c03982b8902b08dc088921b2312417c7be4111846e2054088838d19be1942088c23704d2))) (q (q (ReplayFast.packedGroup 6 0x10ba33cc0350cf106a61cb81a88eaf176463f4687878e490a1dfc13720a90b2e34382ca87670efc000864707660b6a3a3c3e910451af62c292248d4f066c866451188261d1a1a3c3c5068d143629d8a148103136c040444b87ba0f021b4c0fd10150d1e2248200864f060c193424987c22362122c3e110110506174882a827f046469a40818e0e1a9c0a0808107a23c8c09f84cd09a61ab4732824503d607a40c581891faa466c124834903361d5c8e6858d0a963ecc67d84510a1a1af2122c08109a61abc0a08cbf1a710506353838d0102050409f86ad127e3ecc35784d3239a195c1a383450d920b6421c839122b209142c6850f0a220da415b414187220e3426986af010204fc33184cd071e45643f6844b22ee28bc228854d062223348a38140859b16342884081859a02040f58189099a0434269813f0a9a27a249fc55122b91d5e8cc916907d21d5c2ca465b8afe48aa322c7d10b291686086854da27a2d946c6814b1ba10b3635382cc896f423410644338aee483c1a491cc859b3c8c643857f099a134c3f682cd233604342ca87cf1e0a20ac5de8b651bb50b3626986ad027e45642c684cd127e0f4c2a684c708a20f4c7ae8577059902063538f23027e020426684d30d5a1abc3838fb307aa47341a383450d9210cc2d0810d22da12dc1ce87ed16ca196a25bc4b716ca45aa25bcd9b1cc626c45ad40818d5a3c8c26984cd0d5e1c1c25984b70c8a1bbc1c786c908660d1c1ea85a1021a328c0f18081000e420a651c3d5083a328c228893f1e7a0912322d1cd0aee0434322839d0fda45b45b28d9b028a37b2322c3910b8e28bc3f6831123950b3664282cd0c891af635e84918b820b1c24851d58afa0f8c1e285429e4704fc79151cd87aa1bea8a5d14b10351f763ee8594a36b15f48605195876a0eb41a6503fa07e131a8c6c57d07c6150a87fc023002a042a732c2291cc90916122865aa17315dc37d4f5da31a15dc2109194827f1a9c09f4cc587c63e32519c07b21711fb629b87ec93630a3c72047ed8a76260a1a1cd9b1cc60a0c72642f583e63312122cb750a7214ac5198987060e295209fc707099a091433182f5243604fc1a183d1026e0b0c3f690fe86870f4406a801300f20d0c7ea47ed85ae013c0844441878a080217ac2450cc6134c089813f08820bd48cd91b485eb198c1e88577241e168437d834905ae0b0c17a82b3136104fe12286630fda04fc269811308821abc65f89b09ccb08b416b47ed848a0f4433185a123360ddc09f84d3022611044f485c713620c2c7ad91bf01b20f14100864d8e8a1e4c2e2c3e307f911063468d9b1cce3d7473280630bee1184220863b0d5e1eac73187ed0b8a193261fc5630ac230fa8e5ce690dc6398a122c4cd0489470e3238000848b134c122868124361c1c089916da336171c8c1916c864f13bc1934fe186162e625ded1c301c614dc5de4ded9fc237b28e1c537156546fe29b8ac0a17342e488c51a98ac615844f85173836e3f9a122d1a909a6044c26686af237646fc13882bd048a3f6c3838f47233627a42e39183190e04fc8b98ddb1eba366c7318e5f1f0e10ba8dfc6af2352134c3838d39945e27a42e383111cba34e46cd51bb9ede10cc38a85e506a133be2bb8ceea36f15f42ca51a98e0e46a232dce111b36196c72f51a989a6044c8d484cd0d5a46b48cd9237236b171c8c18c86a35b0f542d051a989a6328a8cdc5650ac6158457351998a4614b45a2434187a20d024a9c5630ac2254a8cad23b0df534ae2b28561132933e61e98cf9069e0d341148d2aa31b07c42bb855c9b0b08a46c25173861645ca87dc82d0616236a193c32721f505067318d9b1c9a0a0c5174013802600440a04b7596ea4634188830717cd46364ef830513952dd64d78b6306162dd2674c3d119d124fe29b852d127d462e29b91c29b0b08ac1594d4d860a35325b2c149028e36124d8c5c716ca491c29683051361456629d915880ef01dc02480c08eaf1d5c1094d2187c234828acc52322b10d0e0f1834303d1461e0c58183027528be29d8537145d115622a85b109e146160d88510a12301e403d8fe696a32d448484e5585d20b9472a514b8f1e16525b2c30b062214b45b249e98a5a14dc4f45091972a42445aa4b5196a2452a225c44b08a6328a643c53b0a5a287a39dc23f190d03ee07d873aa30715fc1f08710a30314b44d151778a7629aa8b9cb970a7228ea8b7c82f042945b658385311615171e29b85c6a2d714b44e14b5b96ae14c45ad51698afe15ec8b1cb370a622d128afc52d167929ae2968a6aa2bb155c26351598a5a2a128a5d14b13712d46185831116a1452e18289aaa1230c1c4de4d499e023c1416183f11a913eae09782189eb3007400881969e2704bc9194edd87c63c4c8e346f58b7a16ac365469587e61fa2204c695103108de11b83cd1a8108de7d5909107d608dc6198b71079e3b74204861d0dea2f8c7ac8bac846f08dc1bb80c69eb304c48a54edd8a9e3d6405546f58cee0c2476e86f51dad35061f5840c846f350411b4faba12246740d08a0313a219dc4da83090c3a3b7476b8f0f9f56180478751578d8a339a3f0c59107de1f828aac56b1955454e12f8544a29b06cc1358370a2970b0c1abc3c106ae0be2350c0370d41450e04b87631f3d35b61208d6ca1ef03fc0c38206a1cf) (ReplayFast.packedGroup 6 0x16e00c805b000d005600a8ffc919f310c612908b18d10d0e1a188cf1b4609f472948cf852a09fc6cc4555864a106e0c491d88033155400c841b119e14b44a149538722440a27cc38708430c44200441b883613242aa89530031106e2aa8019083615f42ca87cf1e0246d436684210aaa13e400c4931825a48ca20dc41b12621554296801892c71e4492d495b8e1a1c4a4abc3c312ad20f67828f011de220f4860495786f60ff22e2c3c50b891a8614586a091eb044c47a494d861e0f9c8d5484b8aca24da20dc5550032212c20d48bf87d622fa4a4c57d196124de1f38ed490972d94425491f87da3d02487ce591d360bb470348f59caa3f0246ac0f905a9212e2aa801910de212a45fc38d223122861f488d890eb04c417e486f879e1a5a42dc3cd0d2d212e29d885a8d63173435847c7872a3cfa39dc3c9217d1bd6089904a8b7300042dc8cfe8c9b0f7c1ff45bd86123cc22dcc6931a1116ce0b680d903f912c61e68406883f0f841e28f2a84930924783925a883b15941e28dec883714ec296886e846f19848f040fd87e606bc88c402b81f646c48c240278aee0f6c8f08d5f0b55008632681fe803303f42d9801907b603f40138d5f0041009e07e80270e0e24da013c9630032443c4a64021a3c2198c25840198056008400c8027114208dc49b83c50b72258c425841b1996255a20dc963114208dc49b83c501fa107420f841b195a03640fd87450f2643c22dcc0fd0b67233c27289488b57198c64244b187b615dc0138c8481fb03f445084b112da41bc2d586d32436259c48f86f522d916ae07e88a1129a164443a84b112da345c45f44b181fa22842c6894c891b19dc73340fd92ea10742dc85b30b56107c2de841b046e24dc1e2848d01fa258c425837d19821e4c3a281ff03f619942af80d912b612c433588f481fb08dc49b83c5083a16e42d985ab0056008400c85bd004e1f1c1868313121e235447a80b501fa255c2b581ff0e8a1e4c660837d04be1cec48f47c7846e24dc1e2897108020ffc1c3837d07be0f8446a891f121e1f1c45f4971846e24dc1e2841d0f261d140ff856912cd12364ba8237126e0f1443a848d19821e4c3a28970998316e42d985ab0b7a23141fe925b0802243c1ee88bf062e0c4c42588d511ea04b412f8fae92e308dc49b83c50fe6259a11bd18903f200ac00c819712e208dc8c4891f083a16cc2d5802100320e4c46a825104de330437a8e2b1c4e09cc7114e1f8e0e338e331920299831b144b34971a3ca16f42d585b30b7225c41e78237121e462448f81f9083a00ac00c868b0cee1a5c43a818f070638ba447c2c306b508de44783ed23121fac11b48f78cc632f2447d189216e07e446a85ab003209442dc85b30b7a0f3c38389710c62223c79f88f6911f187420e802b00320e540c788f71c3e338c71482c304e60d6c712441d883a223c2bb816d083a21d44b381791981461633691e0a1170f8c845488f911e228285fc38d217d3306660891e92530f24494517b84fa39aa8b9c45d1b4545b63628e9ea2d71b1473451658c3e368a887c591221e0f8445f510f8b1a25b4845c3c3221e43c27a7c70d03413cb6383917a81fb107c20d866b01fa3d3a20ec16d12ce107448f817f241e228220ec8cf129216cc2d5841d0836486c8459165073a3cb28b4c58f230945968b288a0a1172284467894902da422c8b2c96302fe259a845c0b703d53cb627280b70c6212024a6c1f10aee3cb2494c325071a0d3a458c325071a0fac1b5488f92ce05dc43a483d83361b3428a4555919e453c268892907c6135c4a684d9107a0c5c20e841f211607cc2aa81f11162223c1e283ff0d7a1e42845c56f2115453e384914aa2870fbc8a7513387da3eba467d165083a106c89988cf228544ce22b913322c9450e8a185370a62259a8b2c41d08363a4422c8e8aa2bb173c7cf50d584e20d4a2a4c5490415108620e842121a9452e2b791a486930d2416c51478b1215728a1c41f0842165c89ec5990ab944ce2d985ab0d5e18ba866c39122e5428e11282270eed422e2c48f2ca107038c8c7506f8b6616f436c505b870e0d1a4b1c84b0222247a27cc52d0a46258a218c4f908611dbe2e7876e86b70d6c84545af8b4a16bc336505580ea416a0e6c1450121017e02f81cc9e3b172c31041cd806a073414580969c6f0f348c94e1580963c7201ec5cd007913fe27f8e370a063a3a27fc50109fe38ea279d0551c2a13cc70c505589ee13d474342858b9e0a12651c56f19450a161428f9e885b015c42a91488633018413e831886c701cc1b1403d807a10b2829c0630066074404b409b81361742827c60122c940863558632a00b414c04b4fd580a644ca18cc68f063110b624b842c9f6717fc1398ca11ebb3c6c1a94ca3879e328a79ec075054a0302791c07500920a840604ed58cee3e326f6c3e10afe150a11ec03f0ba608f23b7c287228509a61a28268877b01cc023904e87730ef41dc836a8e6f328438787370edd34e6018827d20dd0256030827d01291ac624b803d0d621f523d8c7b1192d11167d284449a6b452c8604cfb8afe165476a8c80997f3d6490347dd8afa1f72651c7090ded31fe1e7840d8e1210325ded02108012d961e5869696b70f3c3838d5e945f0fa48e349b18786428a411c61d1ce520261e381fe8fdb15ac802442f80c6)) (q (ReplayFast.packedGroup 6 0x34867168e3106663882687c017003e00940f88107000d3406116822f079639948e183c099f319ac679c3d91cc933861f783cf1e6d2426430817f10a100be1e58017045a08a4012802f1cc922560ba8894838708ac00f8029045e36040e14901862e23e245ccf77207d22d605a8d84915b213c08c89108de30fc487746ef82ee05e4444460f86163f0212cc8a3104a3c0c4424203878e444a05ec22f0452183c10186bf017a0f541a640bd91be1bbc101860f017a09640a18017005208a4012832f115a02ec45a810710fe0eb40ca86f0916b375c1998ddc915b050c00f860f045608bc3778017017e1f241018cf9036e22b41f88ce0915b08a40a1867519e6240408c88ad1172147445a49019202242428e890699f31bbc0a18017003e02fc114860f040608ac11787c902863fa433a8cf30d8a241c08c88b499e737fc1998dfa8ddf02f43078d848407183c05e8259040633cc1f583f307e21bba378c017004a041c864810a8ddf050c33a83ad0de216b41158017003e16fc01286cb19f2361405f8189020e37646e886ef1bb533e61158229056611fc88846f1828619d400b822f045200941a5920f020e375c6ee8dd11ba60cc43784cf3840609640a185ad002e08b42df802510fe041c64e907e90ff07c4116822f07b60f02101c60f04b2050c00b822d003e08bc11480251bc6343c73c8e47020e140467c8e6910fe0f041018e190662237a43fc22b1cae0fcc1f886750dde3812378c8a9023223f2377d0fb05ca23fa307c143002e009412c80bd071e0e5c3078107005242c2307cf47002e00a40c78dd304eb237c42c817510fd02f612c8143118609d41bb80bc84eb230c13a9185002e0094083810b118608ac00f82291c7e183c7dc88e321960de446f460f87d612c213ac22b0452375c6ec82751bb914060f8850086db348420042598dde433c4618259071e0e4c46f88e307860db4307821d114a258c115822d21dd183e37790cf118609641c988e3071e237c1e1814311b643ec1ef83f90f223c143079237211623c2307c8db19da22921b6c14307e60fc445288db21f604645de42598dde050c12c88db06da0fcc4528675023237fa1b6c25911b608ac3778e4f0452390c68090cf118608bc1b6836b1e6e1bc43b08f6d1e321f9480e8e710c1e33cc47c830f1cb933ce22b868d0c5a34ec73946f180761bc212cc2290dde390c01d822b1c9e340486788c30b6a16b42df822f05c20fc463b8cf306da09643b68f6d0de3418c7cf8e750ba61bc473c4259a03a096412b8e710be63e1c3078e7308ee3672670c36d0b6a16fc36c46ef86ee050c115822f0dde1f244528ce106da0fac1f888e311b619d487d8f1499c30ddc37785b50b7e1b64366822b045e1f2445281b71fd23dac46d46efa19e230c42c837701b2005c014822f0452435c1f5838311be0f24670834b069a1bbc1068190a1af21641c488e2a1a30eb41b550cfa2da02f2280c3eb079a3cda05ec143230a461c035c22b1c9a08a4720822b1f4609c400b801f04ee366c86b80c1017a43448678e3308ae077c7308e5f00d6140470885d50a21461e115822d06220c1c18a88e311b623e41f691c8a30b08ac1148e431c9e09cc72e516d84e2050c1158017003e08a471f80c108fe3e8a181c3f1060523ee1f882c305fe07c41eb83c106560cb447d80ef01fe00b288cc0af04820aca887c25f1efd3b9e37086dd1dcd42fe08889ec8037006c0088108a16f0fbc63f482f905e084a848c32523bd0d3e1928391069d41be2b580e3068d33263358cc89a470f841858d23027d408e17491fca04304bc8394ded8ac637b200cc3f50031402e1f18389238e3be42e24ffd8afe04fa663c66b198d23ee16188fa9fdb0b0c7af88fb85f23cd447d82d4826f0b0c077813723f100861e280208e4b1c940aa40198b163ffc00c84a09fb715bc2cd4fcf878a0e24473c4490fe5097601a827700c2239c12e4fbf816202940164fb784fa40327d7c0cf009a00627b3c56f0b160f6c105917d24823ffc25080cf00311a7e02e869e839b32647df91748063017401881cc9e63483c5544f2b8bae4082786c6af0c6d05660ac8fda9e0f0144001843b0bca1bea00cc0191e1933e600c8cf899d3006467444918032124276ac019230d06e600c81b89a8700646a142df80320b7a72ac0191fd91b6e00c86da837b00640de467d803219f2729c0191f6d34ce00c8d328277006409d4d078032341a679c01919e526b600c89ac8cab006432a467f803219fa717c019247538ae00c902281db0064076499d80322672714c0191f9d066600c81988b8300642e0402d803200b2713c5f300c20a2c12e80610b960a2c01a876d0ee23db4397823b0706025a69dc5f31e39056e0ad8d3a9c4b014c26149039206456a711ce231b4211646cf4e2388ce118473f42f782c6076402382f69a6317c478e4445888a1d82696c6030db120e60a48838999705747d84635828e18d2039c04700e6076405f4cc18b4a1b6232dc3c50aca196c100424986f60922656c17703f931be7838cec96db0c5c2a14a2b80320b6c16b80cf1ecd25d600c83f105860c947948d3103ee0ecc637802d21221f2a4b8c451211125b61dd83b1069518d6144863481eb006407a900a92cf259c516837d1455259e1c1838916d9250e0018d2d0df523ee00c85e311f5) (ReplayFast.packedGroup 6 0x137c47180b91186070c182882d11b604b405e43dd9212496a05ec8a5045608b41f882fb05f219bc37a40b9817216b4115822d017a39f48888e4f11ca115c84d8e7705ce236c1f882fa817b08b405e882d07ba0fc48a943dd871e237c26f88e310d602e446d83df07fa1e447828f01211623c491b88a5066b408c41540b986ee02e442c80bd116a20b205cc38909be238a035c03b066a3e7a015c02b060601ac26c870c80570f741d6806b00561404736844b01720fc41158e5b0b7616d400b80290d163a741c7888505ce063c47e885f02ea3872305c56b068d14061ee806b005e07142da85ad045608a472d8e4b1cda112c05a82b71b5618bc03080350122115c30587291d3a3f2425c8e90889716d42d688d70c623a5c30d84d511950f76114822b04e234ec7d1430387d60c0a05cc5b50b5a44446c280b90c5d0c0e68084de805701ac2dd85ad005501ae017806b104a0f7441b83c50896213c1f1850107fe1e447828f010f9a0fcc413882b23fe044c18188308a0300bc42783dd106e0f8c0358825078a112c1ff87911e021f34280848d10611406115822d21de14023e6c5bb0b6a19bc34591fd0a03087441343dd805e0f74423852d107d0f7638483cf045a08bc68991fa80d71404017887f10f200bc427883700d600bc41b884f07ba209c43f87cd104248444308835107e1b14434887987e220c2434c02f106e213c2dd85b505c20c3433b868b1db51f361c483f110620f961868f1723fd0f761f9887e80d7211c0358647020f1c348f0406b8afa1f32017c10707b621fc017814300d60fcc1f8888907c901ae43c806b07ba00bc7a743dd820e21fc1ee822b10d20c2c18b88791202244477b83f512ba23042b1918320ba3e32444c87b017921a64348879820e0f6c2bb8143004a21e4642887b8cc6399243cc1071dee02f2434ce6d005e01ac38647278afe1c9c7fe43e592720f9447f48538aca4752083c143005e041c2258e6d00d600bc083870c8ceb15ac6ae857d24550bb61ec88f6820f050c00b8025020e02f4116822907b2198c16e402f828600941768675005e137a33ac70716b60f3c2bb8ce319090bb617684df07da3402176c3eb19c2050c33a83cf0b7616d41158017003e3cdc34582ed1a022372176ccfd19760bb4686481f8ac60f0c5b64625861638c2307c30f1c610d761f18d7c84b30f1c3324223845e08a482841c391860c44471406b828600942b7825907b601ac8d187051abe3212035c25910fe0fc412c887f07e621a443d825910fe0f7411183890c1e0c5c20087911e0201ac3668c8123d2229a035c87b04b216ec2da868b03e215bc115806b06e20d740e1460f828623044888585115a0c2c1b6435d8b0e050c33a88b8844721e442f8f0310a501ae12c806b0c4a3604035c5bb0b6a0964345886910f60f6c43f8143045608bc11483f30cea01ac366835d069a1bc411188a711fa32041e18d0e84470c2c80f8e0880d7050c12c887f07e619d4434887b07b615bc37d86470b7616d434583dd045608a430788a710be244440f858507120c5c3dc8e5d1cd639a47208e4d0ce219cc03586cf0ba6088a43dd1a104b2484443d8889124223f47ca88a8911321a412c886110f616ec2da868b028619d4115860f1222241c18b916a90f709641f8887e90d3452c384870504b221fc1f983dd02860fc449c48618b5a16fc90886ca87cb0f94455485187aa1b2a378c38906fa2182225c017004a390c67c8c8284b3096422584cb1121112e12c88b322961c24265886912560e241f188e7129d0966459914b0e12050c71f84d71c8616d42d68017092a22241ea825901c6112c268862f086e395c4924259845608b44458851122e0f8c3c882f510f61bc412c4889802e00a40c781431c8608b411480bd07b20b74376888901c6112c6eb8de31ba60cdc4894889913648dc444444b845a08bc0718d7d193a112a459d14b0e12050c71f84d71c8608b41148e21234202f41ec82dd0cd6222445948a387c235f2444c22d045202f416e8647028608bc444888b1156038c1f48c9d12720fc41e0488982860f8c6be88a3111221ec1be8bbd0b0a09643dc81130cde0c0a459c22b045a2464495895d11660f0c87883e31e061e4437889049137222c444908b1135395e6ef84651bc138868a58e3f07aa08b41178229017a0e4471082dc860708ac11683029c8708b41148e4319060f6416a4e43845a08a41e782d509bd33860f98ce09c7f050c00b8025020f041c67cccf9021124e647f883712723c0c4554ded878637b2718cffd023245e2716c11906d92216442867711453886376834c9bf707742894ddd878a15ac0ff4409881247f26ecc56902ee00826e8c5690041246e8e18e6491f30e3c8874545845608b447c8545190524263c88f051e022252473c3c511cd2256415905d23f904b6115822d07ea04b2435c3c311bd1bbe377890910d51bbe37788951235343e77c90f091cb3614888847f11c908262bb82089907238c480882c91f3236c471830d11f1137e1f58017045a007c1178025079e21fc1e0854f0002001c6878647021e1bec5ad8dd11bb2320c20384df07320e6c0614c83845608a464182b7118537662da85ad0c62447c1cc80b91b093746116822f079e0f042a780010c8e1bec6c0c5ad0b7e1b2a69dc5b50b5a18c2096c12d05f1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e4893406b850e39aa02bc5d3006a19e4199828b22a100fe008803f05a201aa01fc05108ae004425484a71bca3a6401f8e49051e08e40e281cf016638ea01fc057007e396202bc05108ae00442f9828300ae025439587291eda3e940e5846d0952129c7478de51d3241d48318e3b066e39220e5d141023d025604a811f8dca3922059c16300aa12a425288071f25025602884571cd61bd46f284a92281015e735805108ae39ec30a8087002202cc6f2811f00a2115c04a8e8f00c632d402b411f9cb20aec7138e49228a096a073ce3b1f5e381a059ce7b002212a4168825a815b3ebc6f2409588da0146008912700d500ce3728e58802339ac0288e95002200cc7248095081e01aa04ac8351d2901ae3718e9e8023004470385051b52014474a846300d6396403082951c3602b474c8693012a1f6a056c0511d2a027e3718078812b1f9c397907880f3213c750406b80a23a5401980579c9200fe02b86e30dd23a7c73d829f068900ce0088e0700a23a5470d803f006601e474c806b0fca3db440680031bc901ae6d48e95051212ec747806b0d2220fa03ccda91d2a0a2401f869322ba3db43f2850500d7118c69840339d2a0a242e580330eca3db43f787e50f463a64349806b012a3a3a035ce99009613142388e9b207a125421a403385121f12008c011006611ec6d440338022115c0198e4900a23a5402e8cb500d6217c6f240118066392411d8e5900a23a541448e1b007e01e417082e91d36004474c869322ba3db43f2809f00d636a204fc0511d2a3ef473d80951d1e424c12d40958be2117c78e406b80a23a540198e490512386c01f915d0ece1cbc235869e802300cc724823b1cb2014474a8e1b007e01e41748e9b0c1a0b8414485cb0bc240a46f28147019620340358767092a1cbc21b8011009609bc6d482bd015a02461af8e3a80f301e46d4805d0292024474c90291bca18d465a869108c63a6c25c8e8e81230a2434985a722b901e6025809100f23792048c2890b96051c065863500d61a4c24a90111d3101e6025823b1cb20a248148e990d2645743b287810636050c21c8f3d0bca09ca019ce1b0bd201e401c80331bca36a423d843880f317a402b80511d2a344403c8da901220a8403a842d21c23a3c30680691d36025422b907b11da1eb46f287f7049e325c74c40959ede133c791409180f236a42f480511d2a396464c876d0e6a11ec7b78439092a1c3c6f240798bd2015c0288e951c36052403c81d1038e39ec71d835f1cb232643b8872f0f06025203cc2951a22073472c80791d1e452414f883480f344bc22b829522ea1ca47d2805d20f5014670d80791c0e39ac0488e8f00a2396411d846f1c91014628b8da9029200cc02e809f08de01447248de5050e032c059811f05c21dfc1538e7b03ae329c3b191748167032c019873d0e7e1cd47b6872d01ce08d40ba8030812339ac03c8e071c3644ac23c8de5007202cc72c81cb19223dbc6d480911c91072e0598e5922563794065814708f2176c24a84a71d3203a439987390fea1d9c64b8e9b209e09c415190631c9102ce8958de50196051c23c85db0bfe08ec72481cb1ede3a6424a80e90e6e1ccc13887f5209e325c74d40799c36074c03c807100fa01ec71d8da91d1e3964735803304fa02ca0e9c8611c9211bc74781d31cd511be237912e83a7218472488691b5234448948e5904fa386c0e9803300c2118480c486988fa44ba430ce1b0dca3964735912b097611e46f28e8f012236a4154804b02b5024601f82870296074c0318461196e024411c8e9f0e563a647b686ab194e1d5c73d485f80063a62372c23b1cd509ce73d825b8dca3a7a11dc25b1b5208ec74782731d12145c74a85cb09721e8c74d8e990d2218ec42f8e0719323bbc3b6427384e6217c703427380ce08ec747827309723a6c7ae900c84b700d411d8e8f04b6108a402c8050f3d217e11d850589763a3a211c4bb1c0d096e172823b1d1e09cc42f915d1d32096c2118e9484b709cc12d8504884708ec2118e8e90bf01843b08f19201a1e7e25c8e9a84771e7c11d84611b5108ee2ff806f04e608ec7448f5d201a328474d84bd1c0d08ee3cf8457211e08ea41fc4bd1d351e7e21e883e84773a543cf823b21d220323cfc45f1d2908ee74a8de50476115c22d90c71d1108ee139823b1b523f2401a85cb0ec23e7a11dc5cb0bfe09cc7e487610f3e1f8c31086931d323a843d18e890086028411d86c5109f1bb474f483f907e3a3a423c51509fe2df241fc273202d20de25d82fc906b1ba473d483187b642e21a2c345220907260b081c90345209e024910c904b07d407683b290430fc492283f105860be413583d9104203b40fa906a90430f641f882c307663e047f645b587e216d2124c3c304911fae2b48cac8f9b07cc6b74431808210c237ac0611a711b6e0308fb686c7011c1b146a790fe3d9a329c2a520a90cde0ed8fd4847b0cdc11e464f808a347a1abc3f106ad16ee0f986528b6b413436d450184aa1a9a248c67d092100ee01d8cb889bf0a2c327444b873a359a169c3eb0fd508b61ec866b1e8504b611683d9123604b2116c3d910f504b6116822f0056448a05cc0b9025a33ca0e1c37d068d04b605c81c305a6191c000822d045e198c09641c3817208b411482d507b202e2096c02b078102f61eb88d48173) (ReplayFast.packedGroup 6 0x392201dc0331d2a39ac14a8289052636a47248e7b081e3a7c01986e31d2900d601f8e8f00a2004474480331d2a172402080351b52017474f803b1eae017c74c803d1bca018431087e70e5e00dc02b406180663a541388297051e39ec1348e4880bf01e402ec0351b520044744803b1eae327a02bc4bb1cd61a7c703405180663a542f6879e808300cc74a803f1d1e12e474d86911cd500fe73580331d2a004474480351b520a54217403b9cd61f9439580111d1200d46d4803700663a5414a90710d3e3a6c70384c5085e3a3a01ac0331d2a00d472c803b054a20d201dce6b007601040198e95007e211c87a8834808300cc74a80411c920a24735404184e200fc01a8e5900663a5400880491cd60a4c73d840f21ea194c27f84f30a2a316201fc03f006a39641528e7b00661ba474a403f9cd600ec01a8e59102213f47b280750456004474480331d2a1724688877f07e2030c06081b712a604c471d85131c0e01942778511005a386c71583be807700cc74a80111d12011c0248e1b1c9213d4659403580663a5401a827f1cd500d673580351d1e00ec8038e06807700cc74a80111d12172473580351d1e334441f40359cd600ec01a8e068077004474480331d2a17240338804806b39ac0198e950be6004474484c51d3641c41738d450fc500ce01a8e59023e01043008e9b007636a401f90fd1d1e0124019847f02b618dc7038e6b0d5640cc3d88e98808300ec6d4803f21fa3a3c01980351cb200447448041224a103c0288e1a8083010473d405181363a7a020c03b1b5200fc87e8e8f0bba00cc01a8e590c623a843518e9b1cd609ec7da4033807e00ec6d480111d12115c22c8e8f0c0a00cc72485dd00ee136c319403f807636a401a80511cb100ee0088e8908ce00d472c917b007639ec0088e89006a396402b8e1b00ba3924156803f00c2240c2e6804080bb01842ea82771205015e01d8e7b006a3964892811e808342bc74c403f806a39648bd8e9b007639ec01a8e5900c200cc72491251c3641e43948f19008100ee01a8e5900223a2401b803f00761dc439786a4807f00442338e88807700d472c80610502015c01f8e8f097200ea02bc03f1d1e00d472c84c51d36010636d8e6a807f00d472c8281203900ee72c8e9b121e4452019c033006b00447448035055236a4233803f1c3600447448035054639242ea82a91b520a9c73d8e6b04e208ac0208e8f00c600ec6f2805d0e563db402b405d80223a2401b869f00be039a02bc0111d1200d415190d51c9101060088e89006a0aa46d48037054e39ec73582a31c9209c4020872b1eda0a1488e80791d3101060088e89006a0aa46d480371cd609c434f8422807f00447448035055236a401b82a71cf639ac1518e4904e2074403487670e5e45d4703850508ba414a01ace6b00d6392402e8057007e36a40088e89006a386c0208149050e381c25d8e8f08ba018c3b786a1095e3a6473d8e9f0d561d5a035c05d007e36a46888e6b029605246f28e07009e01ec2614069851617ba02ec057007e36a40088e89006a386c0208e6b00d6381c02e80690f4e1cc4233809280d339ac0358057007e36a401a8e1b0c0e004474480831d323cac03484571cf607ac26f829112f239242ce815e810700fc6d480351c36004474485cd22b501ae02b803f1b52004474480351c360104688807b1f1212ec74d8e8f08ba018c049872b1eae174474f806b1d321dbc3588e491bca013c261406b8bb209e202bc03f1b5200d470d81d1038e024473d403f806a386c3038d1121e6392401f8de500ae381c23f8f2b1d3239ac0088e89092e010438787390ece400411e8e9e80af00fc6f280111d1234448798e490baa181c01a8e1b1f1239ac74d847f1e563a6424b87d50fe21e9480084311d3d00fe03a847f10cd00d601a80111d12344401f8da9006e01ac22b84731d1e13fc031835f00fe39ec712805703ae392404b872b1eda020a035c03f1b520044744803509fa2044747845d0c0e3cac74c822b1a2213fc1af807f1cf63894035805703ae39247038239015900fe01a84fd08fe203c1de84fe806b00d48928e49007e36a423f8652807f00fc3d3871f010700447448e6b050e0d4a01fc03f0d5e3a8201fc011007e3a22034c0111d121aac01fc757193e3a7a01ac0691c0e00fc01a8da900d739ec0088e891a22015c0358e8f01063894724846700ba004474488391cd501ae73580111d12117401b869f0e561ca47b68fa506a640cc72491671d3501a601a8da91cf600447448d1100f63e247128e9b00ae392425d8e8f08ba018c2fb83531f4e110a01fc03f08e63a3a01fc0351b52018c22b8e7b00223a2421f87ab0f663d5c3988c9f0cf23a7c8a28e48806b08ac03a80470ffa0b8401a83bd02c60d8c22b8477005a050c0918e8f0192381c0349047087d00d603a87fd07e2440c1b7847f008e08ac03a832b005a0eec3fe83f11a2242647158124802300d46d4803f1d2a00448168e58802339ac008803f1d2a00d46d4847d00d60ef471d823b1c9244942808e7a80d700fc74a80351b520146157811e807f00d46d4847b00a100d601f8e95006a392423c912e80af0a447354035802200fc74a85db00aa00d48718e8e806b01ac2308063087a00d402b8e3b09fe073c80240578dca3964008803f1d2a0d7c73d80571d3e)) (q (ReplayFast.packedGroup 6 0x25ac90781b1030e060404d40e983de03a20e8c0af0352028c015407d80fa14b444b407d85020a0c03e827303a2104c20a920f1e8e0604078844f095239fa0e8c413082a000c9078f471cfe060422980f080fb08d40018413082a483c7a392410302074410c80cf005601f473f41d18afa0a140f781d10fa246da11ac3db0aee104c20a8f472436111c11a828522d213b44a18e7e846b15f40f783e9046a07440cd8817043e1452148c603051618c202ac4a90479000e1ed805516d6000c1044101836a0402052c0a502033d1c078c0f1020200aa145c5d90bae20c2144c45305990a0629d8280850b14b445b42838a4614b44b042818a5a21b202ac055224e4744418427f88a64222001c003106109f63358f3484f7163c8a183ef1e8e483c08784a084f30df448e4273800a09cc4b2856712b109ce2b0856312a1085e1fa806b042d049e093922e847b0f6c2bb8f0704120154168843b0bc220c2002c273047a001428e827309a222bc29091a110c9001611e858104e609ec2b481ed03a21d6413a874d04f2001426883e911b209f44328ff123d6245213ec23d0a3a09ca13dc4cb04f608f42c0800504e613442098419082e325432388eb0a3a24f4681878c84f708f4139856704f2134428e888d241a24f211ec273047a1344298894484f31c2400242758832105c2c0878a84e708f44b084d10a4a2502074c419082e03a211ec23d000b001426889270a6224ba11ec587003315bc384859a800b001426580190a62254200cc4d1000a006211dc3d901d90066265893c80170f5c77a80ef041603fc00c4005801614c4268800509ae252a005c005001503a62c2878a801725a48d188ee800b002c24a800501d2159c2688413248210d426c8841062e397a074c413082e1064005858503de1e2c3db849b01b2074440b91fd047647fc3c883e107fe10041e28f47070e08f2005c0e900161344139888d043a221c18686770c361a643ff8f011aee48dc44e427381d209be1f986a6849f060405640e989a222bc29888b68017093c00584d91051002e1e2824f09a2136441d83e30c360874419830d0cee33dc1ff4005800a1614268800b111a14c444b400d862e35f2005c56b078a0f840f78419082e1e143c5881b0f321edc1ff823b23f900161f081ef001a002c0028419082e224c1e2826f0b0a1e143c5877910361e643a687591962107c100821520c203a2137c56912a109a61c4906e84b71de487542578e163592127c413082e35742b59082847b220444390a510f908ee20984170d1e126211cc2550c3a022c14d423583de106420b85470ebe084a117c3c91f8d08ae189840084530b0c1d7832b05ae3cd4027802a84470fc412f82fb07ba0eec1bb8d56841b3c14780833483af0c3420e41d383223d5412c41d1882e10643bc41cf889207ea0e6c3db0aee44c20e5c097006d071e34c881323f906f62b786fa8193060406440a180de11642fd9013014106e62c580b30941066635586688323158c8db418f8cc602048f0417987b633ba0b1d0bf1839055e1eb820c82970ed479c413b8276052c504817f14e9052e0ba817915bd04ee5658a5f02ee3062022c15d008a01c47e88057199504b6172806704ad047e1508826802f005c412410f802e3eba07dc0171f7d006600b801881eb005c47d40ed802e25d2073c0171455032600b80f48187005c24840b9802e3b52059c017037102b600b8d42813f005c16f409b802e395204bc0170379025600b867c8127005c7294091802e16ea041c0171a6501e600b813a80d7005c6834069802e1952031c0170cfd018600b8e2e80bf005c0764057802e26b2017c017033100b600b85c0805700b400bc061002e09c401586af1a7500ae00b822b04523e8a014c563004b0f0c8c6401f87ce0bca00bc02f002e00ac43f401780be00bc012822b005208a4858801705660adc8d686a91af1005e01480252162483c7a383db025a0c0c1158017003e08bc114838f056a0d343169127017e13840ab805723c21a7417e806319ae2162031c22b125a24ac49288ff084a23d47004057845608a415a812d0d460bf446d822b01723f02012c3db0aee04b42d6822b0b7e08a4012921b0d9620c46498d1b0d52321405a82b6805f0c0c031805f005e01a402b86f080d302e40968017005201a405c838f1cb9018e0178063126614ec4314063802e00a4012812d00c6043c035802b0a8a33fc79b83d5031e1bbc708406b8ade16b42df87050cc2357c42886f280c7018c00f8007025a005c014802b1e6e15141ea8069831e09d470840638e0a0182017c05f072e22d4017812d1059018605c8e6c80bf04b4461405d87a603ea02bc01700520e3c0c8822280a3058401c8032807b3c047828585007a084a020c19b0a3100f68e78c808077090c65e403784c2439201ac5730df500ce03280cb0e2d00460198e9500223a242328e6b00223a2401e8da9006e00ec0198e95006a1f8c3f38fa50e5e1a7c70384bd09763a6c74785ed118d00fe2a484a0806b00ec0198e9500223a248388e9b0066004401e80350972120201ec03500663a5401e85f108ea3a3a01ece6b00663a5401e8693013e3a6201ec03b00223a240198e950b9218840088e8900663a542e487e51eae1f8c7d2803b006a11d474786e3194a41d474f8e1b1c76076417b81630ed2) (ReplayFast.packedGroup 6 0x10fe3338659005910f602891591e9d10de8de8b7685eb0e3c11f8325086e0bd221dca8d141a003453f44398a76298221bc96d1ad63e641628185005510c630c864b0d350c0e1818b77062a313a216c42d16ee0c2c5b3442d86220c1c5f6442395b20c2c563441f847e2f8220cc41916ce0c546054419861e0c1c5c740d7973a0c2c5db406b87ea0b0c1eb8363007e085c035809f01ae3c2a01fc1a7030200fa20bcbb7062e2f5220ac41517da0c5c605441586160c3c62744138c36071a100c3c704010efe2bf855a877b15b42cb855c8737416457e4399843a2a820e8c62903a249221b1c3d721ed0d7e15b82e2868b1d1c55043378e320ba218dc31b15e90cd65e380e315710c6e5798937158d0c0e18b8311171d09a611f8efc84732cfc1348aa0806708e45c1400b8ae2002a002c00500650bde00286c085e7001438e400f800a003a174c0050f690b8e00287c285bf00142d142b7800a1c6a159c3e107be2c6a156c0c50c6e4592152cc0b06164632151c06b091d0a865f68937189d0a7e2be85950fa21d141508937053d0a86618868715e90a7e563868717c10a5e32d841d028e460a149cb1b126e2d320dcc61d038d033e2b8917d041601341f981b9019e3ffa087d20f021e3d1a146c06904510a0e077824e82030fac1c984b0814b15dc70f4051814a01444d2857d13fe0a0c052857d13fe01444d2826f132e04044f183e31f9e27e2080c0a500a2269485b857d13fd029602889a5215a27fc052826f132d029602889a5215a27fc85b89e3078a040450080a5050b0f8c1868efb19610a0e8d0898884f30c341ef854284e716540a0c7d90f3634ba052c21d139d01461f4858500a2273c0a089c5020228048ff881b103a1e3c3cd80a51dee27cc2ad89ff04e6278c1ff83c313b2484448b898884e71c2473640a580a2273c0808a0123fe20743cd814107d2265c052913b13c5029602889cf0202280433b91ff10361e3c4e281410b0a0fa405289f30ab627fc64a86470f71029638987090149040608089c4828327140a089d900a2273c106879104e634bc4f142738282276402889cf041a1f3c3a6858507d207bc1398a01061247fc33b89b3102e206c6aa875d033620ac1718279132e44b442d8709131214ec4ff427987960f1c3bb831d07d60e4c361836f06d61c2430886d913fe1ad42ad8f3313e509ce331870723c209cc4cb4141938a01444e7810114020c2418686771366278c6aa819b07320c941f58fe7117e32a413390568203468c052405180a2271413c8141050a280408083ed050631fc4ff428587b6198c176883104a33cd402785e7214a094213cc9c5051a050211ac325071e355a0a0c1411389070e7828f0104be22520a0c23513b205044f1899707d20f6413c8a012346198c79a89ff01b215940e142798282040608089e2846b27141ea814113c6265c1f490a513660c4c50091a30cc63cd44ff80d90aca416a0a0c9970282276413c89c480a308d4028828513c616141f489d907860ffc3c88f010e0219bc782882b022641dc0cd86ff0d9a3cec13580f513890a160288e37138a1c244ff828387da16141618cc91ab627cc3e7855a85031c2c71b4051800a08d44ec82e107d2210c4cb83c700a227fc14089e307fe1e443c98f050e8a41dc41584cb13e615ac6ee844102e205ec019428180a227fc4e282758e1246ca028c23513b2265c1e382e107d2210c2b2827513c60ffc3c887931e0a1d1483b882b00a2110213ac23513b2265c29d898907da42cc1ca89b3070209d46a8831d22ae27e213cc3ed0586356c13ac74d04e73fc44fc4235846a07c479489c4846b265c00282e107d2210c0a089e3078a0ffc3c887931e0a1d1483b882b046a01444ff84cb13e6377407281610065014600280511de508d6220856913f105061c68fcc82030c4c4d990a5138903a63ac8817190241dc366819b117d029685689fe80fb1c1c39d4005800a15f403e85650832105c91f8644800b001405288730a6a2592052c005014a24d403e80e90b0a160445e896b1f56351c424890d1e9e026c266895881d303a41bb8005014a24d4080807c81d30014052893500fa03a44698387020304043c885c48203001403e81ed0832105c11a40e9800a01f4074890d04e6212405a8275117a040403e8005014a24d41e283e303da106420b878b0f0a151c3c8881b0ebe0ffc0a0870084eb06bc0f44273800a029449a807d078a0f8c0f68419082e0c2c1ff8791046b1e2c080c56912c903a600280a5126a01f41e283f104be04044248111123a03a41be88bd206e43b43378d28820300140748931117903a612f8005014a24d403e83c51aae0f741928278814b00144b28005014a14d443940a5800a029445e8c8f0a3e25aa052c00500fa15a4052874d1fe224741cd91f5121a07b420c84170b0a1e1440d80c723fe1c1c4b940a5800a01f40f680e9117a09d4647896a81370f7c89a407d800a01f404d88bd113e259429a851f10e625ac907921b014a05b40c0891d02021b141398234814b01f400289650a62251c28f896b0a6a21cc04d88bd113e3d1c907921b02da060448e86c5046a09cc07880a5089e145436a800500fa259448e86c50a62251c44f83db0aee104c20a894309023bb414586ca846b104c20c80e90f79026e03e8005113e259429a851f10e6))) (q (q (ReplayFast.packedGroup 6 0x254c85a8f3b18462e0c12a837d0c3a0a6c14c8145046607ec17982de80672ba41e2831707c60ffc3cb87750f223c047828389043a08e42c2882f105632048fe819b022600ca01bc051005201ac06b818901c20f8c0068899062e0b8421d821d154207bc01b87910f2e3c147808723105641dc6408431022e04540cd86cd0d9e254c2488acf23fa1b4433882e305d21d2c06181a2806f100455c8387006d038602883e3001a226418b80e1073106260c484d102d2063c1288a77166e306c2c283c306fa483c9209037030219bc2da42518a62186c0b483e3062e2d146148585038e0f0c1be8d2f0cde3d1c784882f0f221e5c06c811303363c043a18c8102aa1b3404790b51711063e9088a770a622a120c4c169062e062459f85850712245c1b687910f2e044c7828f010eea41dc8fe8c81033600ce33786cd1e7642d4019418982d20f8c29a8317168a257c070416987ea1a9a06bc06b0052014420a80d718d6302c1ef81691afa2bd20b4c0fd080209bc3c884dd169903f61be83891862484454640d780a21054035802901ae03f457483c517fa0f7c1ff847b0f261d148d08a7f18fa318a07ec0d700a200a4137847a81af014420a806b0052035c1f1800d158e3e5455080fd2342283207ec3e3001a2b1c33b89170f2e1c8c34c861b09a22b8206bc02900a2035c7ca84d1180614c45fa40e18b0a0e2448b8bbd0f221e5c08b81151e0a3c043a1872320ee1c046408431033a19cc33886cf05c60adc04480e102a9035e13784d122c501ae035802881871c6418f878880d713446238531187100a613e84cd005231a40288111185e3134035913915e502ce3a287931a5d01ae0148c4d00a209f40358b4b17a615dc1ed8111185e0f0c33186fb0b0a348c604825105d901ae10e8bd30b223d1c07f80ef07e602cc7ec821a805309f42668028806f42945544029854a09f402880d7006e00a422e8335178e06443e8874508822ae2014c05100d6030c0148563178d00a6342802906222c345ae91830226488a014c57d0b2a1f3c3ec8029161a3c14780879b1de246d4200819b0d9a11b2061cbc70ac611e4586406b8aee07c49078591030e093c7a3817920e6034c0b48c930d5a20c201bc27d054a035c01b866307b2014417f806b0616108c33a8bfc80d71174159857d0b2a46343e787d909223c043cd91b508021b341bb80fc806f014417a8051091e0624188868507b2198c79a80ef10620bb42f3804f058601ac2be85950f9e3c14780839b1ab63bc444a83b50336063c882803704c600ac06181810d6e05aa0c7c2ed031e134c7914189891e0f64035857d231a16541e187cf0fb21e6c2008377202a062217ac3d9069e123c17a434f861610b45fe81910fb21e6c6978be10722155217ac2830cc620c41ec83e30afa46342ca83c30f9e1f64782879b08020ddc0c48ced17c20e1c36486c7007a2d9c13380c283130ddc0fc8b2703120e1c192834b047e3cc2159c45d08ee0acc1858bfd1636038c32d40d785ea0a94028841f07c61f3c3ec8f010f3646d4366834f01ae0c445238b5d12ae0fc447c8baa869f10041c48a4680532f1c0148baa85eb0a9413e82f50cc60f64028834f05ff0bb41618f350d0a013c7e883f105fd0d3e22e841f0fa21f643a2879b069e036422084338a76283217ac27d0cc620c4152805105ea3d1c92080d9086e0bb4342843320b2441221ec38908730c2c71644378a7628843128a5685eb0bd420fc191074714ec53f42f59a4e198c1ec87d30fb21d0c3cd834f01b234bc1d1830b085a0bd45f043a388720554043818e869f34bc1a7830b085a107c16c434f8a76100421c83871eb628d2152c27d054a133462042a584fa11bc1528ad900a206440e987cf0fa230445db8f050e8a0f5433287ed074605b41c88325069e3dc41a586c7018608fc18d8b3119da00f41368bec86370c941c887cd246606bc1f98a330f910a96266805118822edc1ed8663106206443e78f051e020a0c598882b20ee33b48fe8c810226066c5f6866f0d9a254c85a82c30aa509f613e8448854303fc015427d80a210dc1508c4f15ea2f541ec8565078a15f415285950fa21d146ae844118d6036413e42a1886e10f402882a1062e11c418d895b08f912461e283c3159d11f618b845d0afa0f8c8c68595078a0f0c3e78acf1e0246d436683991e0a084c0cd89528637256c18d42a1976e0a844ad8c40854310dc56c856500a22edc15081d31822110e3868cdc886f1c34906870d192647842ef847d086e07c433685b70c860fc483f443788fa07c421e805100d6331c21b8f29169a313c22190a5060510de23e8cc7086e123e2b0856318c510de028843d08fa331c21b849100d60f8c2be81f11e52123a248c051062e0f8c2be85950f9e1f64782879b026e33ec10984010d9a066c1bb914d07e23d1c1b780ff065600aa247cb27103e2cfa21bc43d08fa01ac2be8cc700a22cc4620855b0fa61c8c38691e10c8e429421b447d80a21054328447b967e3e545fe4283a41e061c1418f46883b14b45e642b38566117423b841d1afa2cfa23bcac708ee2a8223cd18302322e7223bc119230511d60d1847386aa003a238c853157111be29d8a6c88db0ddc881445d8aca158c574431b86362ff44258ae886370f8c2b1800d063511267a7805088872d346358ded1861) (ReplayFast.packedGroup 6 0x4267fa8d9303aa367207fc2c3209203040248f8a81db446c009819481030b6c2f182d4804734f401640098012008c26985c68047008c0c88cdd0322008c1e880ff218603b41e8813505da08fc1238fd10212034c2c680810d0a0d9c26341d780da020a0c8c1d7032208e626489e883af075c269819113d1075e18d8191076a008c07f823905ea460429689cd03ae27f218dc19106690a5e1e88cc28323008c1e88191052e0c6c076c5730cae03b218dc19100460f4414b81350cc6233479442978b2606442218022832348dc18d8565052e0f140c8841b0a5a2c620c8c34f246e0c6c2b282970f321e3c2668190869f48dc18d8565052e0f141a78cdb0b261c342b282970f321e3c3898190883f181428a431b883e134c2c980ff246e108c3e78f0500461c346898f290a5a2a7c7fe8ac485eb111c0f983d1036245a42a5832511c20c6c22582f4884703fc20f91b70992466a20fc0ff2315106e185864c84e715f413944198aca0a5a20bc17f00410a662be8d3483a730dc56a8ff1181d055e1ec854b09da1bdc0ab86f880470024266800909a627a400484d3004500960278fd08047171c14c80ff246e0f6400486630b1a009434282ed1e6a013c7e8810905fa008c2498f23032e131c0e981e2853345dc004866307b203fc91b8c8723360a6427780250d0a0bb479a804f0b6900968cd85370afa16543e88745004a0c2c5f891bf04b22f6a012d18d004a0f1456541d38a12074a20ac4ed087d0a7e14f841508b645ca20ace8d08d2368214fce7f1d02118c6cf40098012430c3894263875a436a036c1f50f5d002614f81c501fe13f48cd83b508ae111c86181b71d2238f4131800900da1d22205c24b05ad074e8cd81d30a5615f42ca87cf0fa21d146468b3d165e357454f41d38afa16543e78c8d15362c8c0e98b34853f164c4ad80ff246e466c8bb829f190d0ed62c984e687370f844d8420f89a627a20c3c3d7005607340c3820e84fb15fc38841ab836a06ac13e43998cb244dc418435186160c5c52d434f862e0c2c58f427d839a3d1a07fcef701fe46a44f48335050646040db827c868b152c88043358a5a14ec4c343038dae1b5432042ffa04a3d2c24042f580f213bc25f82cc85d30b0c1eb8d6c856724fc1664243836e254a0e5c2c305aa090c0e542a589da3fe2150c7d90f3626c210cc1b504310a7e2c68593236e33148c187cf0cde044c6468557212d09f62238262839b03bc15041578cce1b2a09ac6631e6903fe09a8ef702ae09f407f81cd0ac2158c128c53b14f907367e581cd04a103fe77b80ff0ac2158c2bf8c21078634bc69187911a922fea07fc0ff05331634646825085270b0c1f890b104ff0cac891427d82ae45da105c58d059a3fec2874157a4360d8c1eb81350afe3bdc149827d0abe15842b1815704163084077818107860df4697802b206e1e440da866f1e0a3c044158c8102261b3413f427d826a0d8c13e41cd8b1a15fc646883d0a9613bc22981cc85270d8c77b8c3f04fb483c7a3818101de00ac0da845304c7163416685570d7a09463e791b681ff0f5c2a584ef02ae082c07f8194826b48dc09a8c86849f324c24e8830826b04d4127921b0a5a2c92127cef7049e34bc3cc878f032314b40c88b3c849f14b459742398a5a2652119c26b010644ca10cc1ab005503ee01580fb2425073601580ef02ad04d61b180ada4620ed410c81b1026a02b41279208831f0f5c20d4189818600a40a2c3eb1ac9030e014870901862f4c20e80c380521c24061814503121f1c545418980521c240a2870718e6030c1618f3f00a204441c98b8d11760c5430e808b1cc6366c23f84e6828b00a406187c700a200a4061918905863cfc1c988bb031200a4061918900d608740c740c380521c1c384806b00a205140e686810185073601487090e0e0144035814518e630241878af3151604448628c2e828b2d943839189028a10ca0c7c2c315420d1485288bb08b9062629d8a6103a629fa0a2c565053e2a3449b8a56820b25b48dc835081fb08fc79782d90dda345206bd20d22c101ae014885b00d502461968d2c80d715dc0f88029079e3d4c907806b0e0e009c9018c9301a219741f58f812056102a035c029079e350403580290e1245645e9406b80520f3c6a080d70052490490785771ea601ac0f883cf00a21c2404883ed1e7e0b0c1ab83c102ca020a048c0c30832024206bc1010051024606c809101ae04145868e311739035e20f80d70fa638c43a1923914ad0386337893e81af2cfc2b18292818731cc6048f95169502465c78afd1f2a2d9a035c57700520fbc84e9241006500de8ac8627151500ce2c89117012100a601484d70066132c014403380d6014406b803318d60f8c01b8af51afa41bc20b837706fa0f640768c30806f00cc01480d700a205a45a680370606429420b4037806600a406b8169169a01ac02880fd08022ef43c881131e0a3c0483b8c8123fa066c366866f1e760fc41358037151a015c0e6403781fa05a45a68bbd022610043c88f0119021b347829077033647f433790b5171e3cec12a87970eea022c14d861f09a23182019c02901ae01ac0288189006e2ba4061803314fd030e1e2831707c60ffc3cb87750f261d143c88f011e0a255410e8b3f105641dc64091fd0226045c08a819b0d9a1b3c368866f0ce2)) (q (ReplayFast.packedGroup 6 0x13641ae83d90586075c040804900363ec420c8e2280930f6416182d50b62075c20c8e23018a047c0e582af05560122040c3d90586075c040801b1f6210a4711408187b20b0c0eb80810c5e0b0c205842987e23d82205c2c3053e031482c84bd0fad0d765338a091306102c1ae4423859a0e8220cc6890c2620da13fc2c307e209fa205ca67062e260a1e8c4f51c210ed61da8a50877f36e42338ec2876b260c533809b14110dfe52783e306fd0d861b08a290626293a1d9d1071c790dfe527897d001a281a1a8c37f149e0d444be437f861a0c3c4c04361861a0c24516435f92f6038c502415181c605443a0825886b30fbc019434f8d0a16d209cc3f307ae07cc1618138849b0934441433f85920b32114c385084104e609c8f810cbe01a40318f7282730b0c1f983d703e23cd416b80ef00b60f0417c8139045100ce2bb92410066483a098d241069d02561f882c3012a08ea004c2990a760cfc29d8299001204c44108a4286930f1455a433f8046290a195c4e90f150bfe1e189ba8533002410e8298858f017c09a4299853214ec163802314290b1e00482510a1a0a6629d8563058e0a6418d80230656008c2c983e91f1a0f6c2bb8f4702f219bc17f8c848637135413e42998b2614ec16382990ac615fc2ca831b0f9d0cd603690b085330efc3e780090fa21d141f68d5b05860b247808f05105641dc0a18335248215dc782907703360104229829900550cd62b182e119021b340cd8857140a22fc51e8201101205ec0b88004858f14ec16384db0046002419583db0aee32141648f4721fe07c416690b0865725ec5028419147d0ae612f82b886370a5427342ff81a6425a166c3f11f8d0b1e84f800885770e8473e896706fe297214cc4ef0b1a01b425982cc84a304c441040958cc60cfa030c58d017e3e5c2ae8061012a114449f400980120944011853b14850946004825114a6135429c8bf084a30a642b0800904a10a6626d80090a7624dc5414295888e010213dc77f00810026004827c8497017c21f82db05b20b1c714824b0059002626984470ac615f42ca87cf0082002464342538a76094a020cf011e0a163435e90771902155c02040098ac615f42ca87d10e8a1354011800904f60aec51d829505310aee26a8023001209ec2b1857d0b2a1f443a2893713923da455e8a4b0fd62f4214ccaad0fd62e6a14ac9b901c62ab213ec53b0a6e47c2129c52d1489029e053831a808b0114801424d84a6050c126418f873a063a117c3eb045d06662eb819884570e1c115413587b204d20c4c023031109ce16187d680b3050c02c420987c220ba05ec023138101861ea80610ded002629d82ff04fa0aec1f0857f017a164c529856304e616548c18cc5053229343e781130cde1b34782821303360a5451d8593001203e4127866304110a563868c9323c228ec363829485ff13f405e827d057614ec1f0857f14a6217450385630b2a460c3e787d10fb23c143a2879b04263bcc22085c502c201940e4803901ba11ca15dc0bd246e285c2978b1884fb02f491b8be9162a0fa42b18a4f0afa16543e78f050426066c1f485630fba1b347c6866f04fa044c84484470a722f9a14ac971087d02f629d80bc851f10ac214835e84130d2410440bd852a48dc17f80bd0e4e0a3c26d897a817b0aec91b82ff0afe16543e78f010fb21e6c1ef89b11a9a0d8405e893714c902f619583d901790cae49b8a4a817b0c941c7857f0b2a1f443a287cf001208fc1a5816d1de624dc50880bd1aa10bfe50e8563126e28941478a14857748dc5348a190ac624dc3938a7109b6260214ac5630ac229f2147c4db001102f61db80bc851b1e6c4624253972a0c3c5dd424d862e09345d040f384a6014c0278208817f16348cb4049856a0aec02480be80b70b0c02d407981c24162000c00101e60eca011c07900450a1e0c98e1c848f0a3c751402380460cd2120c563126d075e7b78c8905ad045e145862e822b0a541438ea680ff01fc318410f87d63e02011c00900460512081c117022a0ada070c58d0982075a02dc26b01c2016c1e040f5a26609ac07a402585860f2c01240238012008c1f682c307963cfc087866b1e9a040c12083c10656020c1ab42418cd63d3408183cb05860b5c0fa823300b5043e01180091e7e0fb416183cb00b2448c7c0835706b60cac041891f0d12025c21f840a80b3000402c80f38c8e2332070c32d04da0a32011c02300f32d94004402380f2134c01180790992111c1238009079648dc8c480132236038428a90b10daa1b5c120859f087e3eec17f82d881c3043c7bd82408047002403c844707960fac86e80e1059a0acc28a855909da18247f28359004503860049143088e066c070407f889a180c28a40798012091c07983b50b26163425a870709ce202c2b9810300da01e403f43619472252451440f380120f2c12380f30d2e0312079c2470012450c2a6870700ff03642c680090796164c31b84e70916040c07984ab095201b40158453053e0f441a1807f07d614541b0840687a32e045b1860f15f10ed67d68c8f01890d3e7f1920e848f002412383cb2011082e4b68f2e81c3321c10580e11aa9041611f8104810b113c042431b889e099404241498292380217ace051cd205246d3424787260022012cf4d004a0b5a120c59f002647020c8c2411ef1) (ReplayFast.packedGroup 6 0x84400580b505b646c419083c505ba25bc60681c1006601246ee8c3301b205b410542dd83de02d40a182dd042a0ddc1be8be305be060e132826703050c8657b82dd15910b6e38682ab05b5072e1e28b9117ae0e1c0e54215878a0f8c2e2879321460852179cb5f11e60bca09ac3c50269092e2c2824b078a0a144858b6905e70e1c10a424b9b060f9456442158b0a0f142b583e30b8a0d1c10480210f2203940b08f05000a08520c1c39707b208fc1928ca906961b1c0c1824a85bf0f8c01e91d30f2234bc5f142dd8b0a0f8c33b830d050a47fc1f283a5078a0f0c40c837715a21dec83e91d285b72e7c5eb8d63050a161458742c9a46a3e0a157c25f035209cc1cb82ae857f0c947e142af8252048c88c802a8317060c0c5802a855715dc792828da3c24584649420b847e0e74105426186260c345b4425b858a0492119c74f0489089e1c38b70844b08941138788838f19dc18781c6809f159c0274201a3fe0f0c1be820082cb0b0c1f691231e8e4904907816504660732100c28d1039075e2c281ef065632320e5cd4912c507061f1874d0e8a08346a541bb8ad60f8c30580e501ba171401087911e0a3c040c2cfa9030905461d882c91909013e275825a8017013c26b800a826b3fc41bc9084809f013c0058a490e0e0512027c1510016136c005898b0d0a2924176813500b2013c13f85b482a329bc00584db1316044453183c314b20f7c1be830b07f21e447828ced14463c047d48d52820b333c86040338ad60f7c1be908b1a5e182c010879101ca037478281848017002c54081bb020a262c0e0803314b200040a8821d144505461f682c30222298c6ad8ebd0e9a096450782c3079e09fc087826d04d6073421f8f4c8067002c0dd8105131604445318a81151e3e5451183ef0b2200cc7858a0f022605420e0c00b149104160dd87e1001606ec1e78a81151e288c0e08a0f149204141f68f3f05863af41ad854f002e16e4130808118f504165478a4907d216140f783cf14b247fc40b881910361c8c3ae882b023a046c0828309034a28da082ca8f14b2072c8c48a6281fb03f42d9810483971d1433b856b10e20f1c404820105e603643dc86470c96192416d8617057e0b7c19087768383002c8d88a488377002c0dd8f4f131506ee00581bb149246c450781c12036298c86f8286838329bc26a8a8f14f2186c74b862f0c02181c736830d10ea29620ddc70d0017453c005401f8e124672005c00b1496007c51f4169929a150424f401f803e28ec0b4830d07be28141e283ff0f223c048e391ff148e48dc50a4169803e0f6c51d84d912f63e540678a14803f28fc00f84d902d228541f181bb0f223c147809077238e32040cd80290d9a1a0c5228531148106ee697822b147a08d4513401f94861364086801f09b20d7c6ed40498ad6110200fc31712f5002e005801f009228e45388a5b15060f646a687911e0a06ec50891c5131a33b40e041bb94b629c451c8d4d0f223c041ef91c7151a1e4c3a28f05070e21dc3058ddd01ca03740c292371449061683b882b02c2047423a4049803e002c1b08049149e28b433b861d014f399c7878e62809301248e2801f00160f6405382af14a5029e8e2836107b2029c0c282ab070e033c509418584220f947ca837703ad01260c2804914d1061600f800b06c201245188a5314160e1c1e283e51dba061200fc00b003e296c5388a8307b2072c8e2898d068206ec0e0c0cf144906ee18583df07b233b42c281190eb6348c63c8bbd0ef60e941e186cd0da60ddc1778a65151a095411f90951efe0dc48ca81bb03821bb40e682dc86834714890898c839729c452d8a11013613644c6401f80160f6400f8a5303964714157c9851f2a033c50e41cb94d20f7c1868a0b078a0ffc3c88f0123fe35dc0c2ca1d246e29fa00fc00b07b2452c00f8a4f009247144c08f95019e286200fc049238a0d4400f818505560f640e5867707c6186c34c87ff1e021b8437e42ab8cee0f6420087970e461a6430d81cb89a2033c50d418587b2033c50b401f809247141a8801f1f2a029e2688a510a62295200fc58507c60f644be867723fe0f941428d5510320ddc1be83a503361dec4bf82f1003e08fc192825502260d344c3834b06d61bb40c283b70a3e0b7401481cd014e104c4c1408f84aa474a005c4d90396023c4c68a3914e20c441ec83e315060b0c27c838700b235f43c8842314223c14780800b238e289454690771902066c3668683151208f431b8a7b084a187c76f408f839613641558a69146226141f184f90c3a1e4478091c714fe06fc50e8a6907c6261451884f90f223c048e38a7f0082111c31b8a73018a023c6d142ab80920a4e0f88f290525075e1f1897712f20e1c115861d0f223c147809077238e32040cd80290d9a1a0c31b8983047a261c2128ede8397136400081cb150629c44c683d907c60b0c0eb906f1422002c8528a2483af0df41668a6483970aac00581cb214a28620e5c4d90556002c16183d909a2075c852897714360c5c72f81cb08b2045c20c8e60855713640248a691416261418b83e3078a0ffc3c88f01238e29fc85281bf143901262688048823f0d042a9408187b2199c2ec86fa8093012408f84d906a20dfc30d8e630102180424641cb9cc6119472f411f89b20ed2040c3d90c5e447c33381bc8093)))) (q (q (q (ReplayFast.packedGroup 6 0x26004807d02ae002401180bd227e04a40c483690745083e3a280e8825314ec1208a8c817b1074011c0090046125489f82988047002409482970046133c26a827a80bb14dc5df40238252008c0ab921b00ba466c393893713ed0176011812902ae486c02e85650ac234ac7ca8af080bb1c9c11c40238012055c04980bd0046133c8af402380462c245ad805d168624dc90d85651539017601190cb00b902f60498c8680bb2c444258a928013002402e84db00510026133815700ba00242b1872709b6083a004c26704c2055c125805d0012136c05e427b8a5a14dc62940bd8afe008c1a48d2301790986125815704ce017461f82610e4e136c4de42678126017426d8023047d098626d81888013486c004424b899a017205cc6770811017605c805d049614b429b84d518b9092e0ab84cf233624da0fec0e502fa07f211fc52d1615017602e921b22b1017690d805d001102e62c98029004602e20e5c0b523a5055e0ab852d0a6e13545f941578a4614b40c48b9a82470e440db86d706e2184c28a40b9849a1942049c0b90fc202e40e5809302463eac2918c108243038c5d340b98d0206440ab8093839604840e5809307de480464785230185024e09a8327036208fc1ce83f32466024c05c80af03d508fe0d883f324660e4451990cc8397049c091853b0fc229aa093d1590046094a091c1231e26049c0e580090a76148c53041cb899e048a093c123063604861f9832524660e440d78f9b024e0482095c00922b1048e095812303222e4a091c12b024614b44e6412382560644091921b0a7628ea091caad0afa0f8c0918ba1099a19d45cc412b825606440b5c52d1751055e29d8a3c825704ac0b5802302ad05ae1fb820f049a05aa095c12b0323148c0c4412b8256064490d81cb040f14b455b41cb813606b62968bc483231334185816b87ee164c328415787ee04d6291802882574564094c009099209f2091c565078a2db207bcd371aa103361f0813480bf0ebc0b5403383960da402f8033246e00da02fc05f0396005c8c480cc802f20847948129002d033626d8033038a04ac155805f0396050c07b90390246055c736819107c6239c066419197de31441848b7882af2b6c575824b15ed03de689901b064a0f64138823f071e392c85d834d0d8e0b4474583530ec23c6407b83b719d2099c84a8603056903de13883d905ae0b5421f80f70bd6099c7c983b31cb504ae26d870c82472ccc5518dd9168d03361308c7080bf017c12881ca80bf072c02f83eb019a1c1c6b24037838a00da066c05f0fc200cc06684d50a7a3072066c0330706072c02f91b1214200cc09581571682048c15780cc82af00cc0ab8535168d029e18480a682af072c02f91b1025600cc2b590a102ae0336655874d1e023c141f5907723fa0fa44158c8103361b34066831d1aa20dd41c9827a819b17d465587510f0e1d540ba83c706720cec1d582210ba61acc066863f05d60cda0abc56b19561d347808f050b0a22846048cb118e504ae01984d515c614cc57741238a5231a202fc1cb02560afc09581cb006607141ec8821024604a43868017057609fc02f8191005504ae26d812b02ae1a545994157840e04ae01981cb028604ac6288bef1826310c8ff88170e8a0aac8aa8ada82570714873815707d204ac1f28bff042a2b22095cc6d186604ac57b41578e1a0714873824f23c2199c16383e517c606b4697858d02ae32343c842c78aee07c46198d2f21161e446398041096602fa103c2ab006607148738207246e2c7455182db168d081e01981c521ce0b74163820685bb2b446158be305b70f7c47342c78066071487382c70ad6080c1d383df22ae3012163c0330a522bca162c3b707760e5c1b542bf904204a4163801704fd00ce26d8032855f15a4632403383960da40e583d900661a5c00542aba362072a14bc70723d50a3636882e284d30ebc868425b99d61712113c5311875082e2b48416816702cc7f8420798ca147c63441e187d23c1478091088067133c01941cb89aa2f042988bce837705dc70841ad9a2e302201bc529006d057e8cf8818825f0df411340f387b615dc8f180f2825715ac1014125872209a411f8297195e0b140c54121824202d40c581e081f30e4415f40338066002c07c8b41179202a6092812f01ee02a40af40f98066310c6368585179246c457583c5050a09445ff404981f20f5c103818106c626740af825b025600aa019c00b006601245dc8251035a3c4c59941ad96f22fbc62891ff10321c8c33b85bc809300cc00580b5072e135461d852520623132019c00b006601240d68b9103960e1c0dd41cb809246c40d68af7043a072c5a741bba3622bdc60681bb0d2a2d3a0ddc96f037506b60248251041504963f49021076e069c0d6809f00be0492105c0492362050c146837706fa092c1c38aff04162dc2146c04923620a3413082ab1e2609841f18b1d154619dc1e283fb0f2e1c8c2de42ab95fe2aac91b83c51dba2e32146d1b10286092a105c3f31f3901260248fc500920b840a1820b05e6360c1708143157608560f782148417486c386828c8067002c01982af041624c4587420b828607bc170870d05562aec10a837d046a2eb2019c00b00661c34736820b1e262d3a105c30d1e262c72024c70d05b60aac5cf8d6317ae0a142bc8f1e8067) (ReplayFast.packedGroup 6 0x2792027c85b004501260048d188047008c02b8363003a012404180490586008c02b83f10f9501260118399007e01ac02b81b50ae20f5c77b91a31dea3c1c144855708a6469c268830305163f94180807b00e2336414f839716ea397c1a18e611cc610bc6cd4023809201a4024870d23c2199c011404980120214024920f03023d1c0e6803f00d606ac1418f4f09a6013c5fb85311809013e0048f4f09a6013c5a385311671013e1858453023201045de879106ee013a042c00918922fbc024920f03023d1c0e6803f00d60a0c5998119001231e436685311ab230ea024c00913a200244ed89fb13ca483c0c08f47039a0e6401f806b03560a0c4d3824f010a01244da8caf072e09942f3809e810b00243c88f01190214c43668d5913d9013e00484f9073604d45b88119010a31e201fc03f0122013c0c480f8812300fc1e9804f058602a201fc04f0162035c04c8ef7009e00fc09e8b0301323bdc093810501e602c47a3813d145e20743cd809109f22d4a082c13d137502660a88105016215c427e81f107b6483c7a38179190a060484680d30b12157422a84f1127e16a435b80990379054626880b0827b04f402780b101af0a043848c95194646cc06b413da116049e082851f1769024602784fd03520e5c09380f1014610448a68091034d049e02781a907b60fc42b884fd03e205446428f8101a613c48a341058162013c02b826b07e20b0c09e82f8816302c4004851f185502c642d908b0012013c4f28f4f241e49040c0834e80fb0f8c082404f831a481409380b1031a484403e8f47241e06045ec8b1303de2f7c1f1858109fa1b4c00886bb0b12132c8b88bdd0906013a03ec18d229e01f4093d1a1031901f60c680b10346071c093818d242202c403e8b02824f0634058805703664844093851f1649049e18583df0b0604640938ccd06da0e943ad875d06ee1dec40d82ef04aa087c1b841c7a4222e8c9088b2123463e5460a41a3831a4844058851f13ad06460048814831b0024058818d026a04444e8418d8d0202c490d800913b601f45944111801204420c3c00913f5060e0048c4882af0024615414b8012486c60940b18d0202c209bc0091e9d049e2c18d228163422c09380b1026d050600489c6826f049c8a78127001204dc0a0851f1809050600481410a3e2d1a0a0c51f001231c40e3861d02022e2a09bc0090a3e27ea095c0091771049e09384d70253002428f8c48824f049c28f8b2e824f049c0948f950a3e2faa094c51f1895049e28f89e0807b05441ab4009807a0022072c3cf0586069445d40dd89163f72054c1f1059901a61eb81f100d1016e16183f11f02018c02d4069826e1a1402dc2c307e23e047a0826d00b601a416b4023826e15dc16183d703e20fc40ac8f812246061c04b826b027a052a004c12700120644011405d8c0e0dc201ec4cf0256002626a8008802f13f40d14009804609440118b650a6e3d1426d85930e1a005c011814300ba148c00480a90e2615942918009007a24dc5f38bf106fa0852054cc3d183e02a43898c5680bb136c2c9870d0a6e008c06e86950e26017206ec695167502a62b28523078a15f40f6837d1a5e0d1c010820922de1e4406e80e502e20194833822508e5005e26d801681270e4411d404987860c14400401780462d9400b80490045005e00b809315322b7401180a9157e09041b48ad68153008c2bf82c3045a2b5c2ad8d490f9d024e00b8931157e2b7412084cf15ad005e00b852d15e1005e00b80a9004615fc1e1809306d204a40a0855a82530a1456140a98152158c0948695153902a600b8093078615f4011827901522a52049c2510045005e0498ad3002e148c00440938306024c12081568127024c0c185632306044c41080228307008c1b48acd002e002428d8ae68127024c54b801702ae00242bd802306d22a742ad87d90f36353454881830319005e00b8022835b0f841fc411f8776047a0c6c39d039505ae2b381fc82cf09f4834415983ea09fa09ac15717c50026197800882530da401140939262024a075cee71d31032678281ef07d220ac0fb878881630f34796409f86060dc2042c6cd2441017659a8241162d00f660b81570482307a011c86f0252021404f857f0ac6059c2b1805d013e0f842bf802313761c9c2ca81570f9e1f643cd84f916a60e5c12f803c810b04d40d6405d82d604d4058808500b902760db8f20810b483c7a380c9013a49040758219030208f46ac84e501f6113c240815905220a9c0424135899a008c0b58593031a133c09a418d87b6122c2ba81f10319081e31e867b09121fea0d3c3970571062e8fe866f0445059e0b3859482d704a404f82070316008c0b5418b8aca062c0b3c3e10541027e340823e80bf065c0fa8166807f419401f81a70546027a01fc3f5042e12840c0803f0aa2017a125c397242d091e91b8028831b1c3437b86f90bbe02fa03ec1191b9d008e197802300f906261ce83d3064a06a40c48411031a00aa0c5c57f0b29008e01180b18a461072011c05d07aa008c1938325072210440c58189036e02c401542398e86055202ec52d00b907de08182c083170c94208818b031307dc19f40b18162079a094c52d1769008e129832f0046005c0934115846a2a9205ec0bd022a36ba05eced7048e370a03ec5230011008e00484fd22b1)) (q (ReplayFast.packedGroup 6 0x161411a82a5050a0a5c0a086630249020e14881330222020a099c291026e085c11e83770506052c031c3f104be06bc87690a7058a0cb409991e703a2018a0a5c14b03460a440888219049e16140f0874d04ed0a0e10b823d0522052c08882190506085c340823c850702fc0d18291049e33b43ac874504ef3fc40c1414b804e0cbc0a5421787120e0c10c803302220a4203fc4650f3a1f0414140139b36050c726834304ee390481390250026153200cc21700322cac01f90b7182900fe10b8019165600fc8d08a64807f00fc618807f20162b4a03fc019165609bc10b403f803248dc5954019985a00f401f8c1507c20064569807f1f9e2992004c0091a390aee00490a8825f0024097400b8012002a0b1c00902c50ae600488ce834300240d042b580123392157c00914450ab60048a488557002442242a580122742151c009173d0a860048b1c8533002452c42978012280a148c00913c90a2600489f48507002429f42818012316a13fc00918c909f60048b4684f70024543427980123012135c00918bd099e0048af284cb002459c426180122a8a129c009168109460048b28849f0024599424180122d3a11fc009134d08f60048a6e847700246214239801230ea11bc009175908b60048c24844f00244ed42238012298a10fc009185d08660048c12842f0024619420580122a2a0fec009151d07de0048a0e83eb002453c41ef80122f220edc00917ad07660048bce839b002451b41cb80122dc20e3c00916d106d60048b5e8367002457f41ab80122de20d3c0091575068e0048ada831b0024571418980122baa0c0c00915a105e60048aee827b00244cc411780122e2a085c009155503ee0048b8481f300245c840f3801226d2078c00916fd0386004898a81a700245ff40d180122b22060c009181902fe0048bee8177002463640b180122bda056c00918e102a60048c54813f00244f6408d80123072035c00917ed00fe0048c33007e4814532403f8a6a30b200cc00918660064532806b13ba00fc04f8c15079a134460f808d0d860ab45b9409f803229941c48d171862027c2008791052a14f460f409f80d627742c2801914ca0e2421c80ba807f02a404f4019801230cc00c8c3109b200fa00cc0091866161c00c809e815300243848c32813f00240568c33015230b460a8ad307c23f3c04f8a64815b30544ee8585015a0e1c1c48b7314ca009c56983c51a4602c45f240ad8b0a30544ee8439015a02ee5f2831116e602c68528bae815b305420087911e0228bc618809f001229941f48c2d0712239c5698c330b0e15bc2c283351e8e490485880d3015a277421c8be502b23e3a056c009186602a62b78c9b175d027e035807f801230541f48585186627740138ad3078a348c5f28baf214a2dcc1c3906f0996309a035c009185a30cc2718531183d006e00d886680c315c4792802680ab0f148428c7c80670024019403d80121364019402f8a3e2ae2013c03f00d6490405680030996013c01f806b0006161c26b920f005e07640ef81791e8e423492080270ae213440608055010e07c47c880d91d6e1b3428584c70cde00f403f83e300c21bf203fc06119022c12030c239103100f6027800309ae483c01781d903be05e47a3908d2482009c26880c100aa3e4401e4055a14e093201ec03f00d600f41f1804f05fe15c42c381f11d6e1b3428584c70cde3bec37e403d93be14c44f0402f807e01ac0f880030b0e15c40278f4724823e442ae84ed09ae0f6c01e802f05161b2c0de84ad0b5e134408b403da342000a017c0031e8e15c41ed804f007a06f42568c8501a205e401781f1072e3fac1ab8060807b000c017804f246a44dc90781db007e01ac920818109ae0f6c1cb803d099649047a3920f0b6a0154030cb51017500f62b881f10d16132c070803c805f00fc818806a804f00fc035920f03b202fc14580270d5202c44184027851601fc07c40038006013c01f806b03e215dc7a3828b005e01846499235226e009c08b40618006018441886a90e190186001802f246a1abc08b402f80060a2c1ed8577007e01ac0308c93246a44dc0174061807e01ac001828b0e1a1aa43118403106200b427686b51ff101560f88205211a3f7c08582b301a6142a001d20f013e077c1bb805500063d1c06c804f072e04f2013c237004e05e40698060813f3d1c06c804f0312021c04f812b07c603ea04fd20f031207640c09241009e03cc7a383db03e2028c078802b02f20344054804f01e6027c72e418980aa000c02780f30aee00fc03581f103d20af40c48f77053d06260048e4516fd00be01782a50d95015601f806b241e3d1c0c680548177398c36f801080ab013c01f806b00aa02ec0418189025503ee041808507fa1e5c0a0874302a2055202acf472482483c0c080fb01a615dc0f881e91eea01520c6c1df088e015602a8480831305040a88e5c817f0a2c64983db0aee00fc03581f1246a44dc0179227017d04f6082808507c60ff43cb8743024e050409e8151801233d209ec3bf08d60552093c009178104160048227189103e608b8669083d035e0048c130d8a3122058c6cb09da1ad4843407f817601fa054c083214e0ad404c83651d6d027e04c825f056902660a0800919e102460048b0e810b00244f54083801204bc609838116f1015e00489db06fa) (ReplayFast.packedGroup 6 0x23e07e80e91536063407983e90b0a1c14572870915aa0e440878235158247fc14286771f2a0c3440c83a513261dec1788ab3016a023a087c18d01e61c14572870915aa2a9c31b8387104503ce0798ad5031a481439d810e81e703cc0c6856f1596422c8d78ae0821f04ec14340f381e639f41c880fd95be14d450440f381d22a6c0c6856f070e0df45538acb235e08d45708ac10da631e408c84d9132503a60c691a1031a00f485b8ad513262824074870515ca0c5c63a923715c103a60c6858b1fb5029e26c818c804747149088022812b00cc04f40598796417c85785d705b9009600780ab05860fac75e826d04e20f2c45d8059021e10fc0128fd70cde0c540dc400f828202540078144812b061c0018291027a17143c98745001e39f463e827707220382007c15f047e003c14883e1000604f41e28095054a0ff43c987450f223c0478282ab206a20ac1448187042a046c0b58c7d030902560538227001e1c3404a8140814f003c001815f047e0a441f0813d078a0ff40748792801f04f40af800f054a462411f8707015642cc07980fd01c2029c0a040fd844e0e5480a874d0455003e09e815f047e003c113870701561614658881701d31d14115401782f605c40ba8474801f003c3838038801f04f40af823f01fa0aac33b80e9209635543a2811d0236061c1c683eb064a066c1b5836f0c2215a43f981ff02da05f40b08929001e415c1aa801681fb0c941c683c907d60e940a085850cee03a46aa874503360dac1b782550d9a054418480f3030e15a407e41bb8626398a0afc15f034f14d40c3415f8d0203820a8c3e702be1c0a097c1c51bfe380470181df00fe37e208fc569040503e607c8219078a060207cc3c3078e068a07bc581034d03060a8812a816302441ac802e815700cc01c81a10e1a00cc05540ad858622ea055c039034202b405880aa8173366c0978e10816302c429a81fc816300e40888019070203041f380f7017202c207bc70d0072044400c81ed078e147c8ab8ff101860ea43a68c8f07d603da060c70d0072044400c838101820fb405c80b103da0f1c28f91571fe2030c1d483a70e9a323c07bc39501ee090205cc0390222013c0ed40ab81f20fac29a81fd073e076a053c709038a00cc30e80a7015620c408f82270302064c0ab8315037502ae333861d014e1c240e281cd00661c1c17180ab1cba3cfc18482a481571c2401986470156199c38383cf080a0b7c11f80b906120a944478ebc8173191c73180b9215e31ec48f82a485c7187418a8e631cd21e84468411f8e1200cc0e2883103260aec70c86c51f42061a053c70900661c1c1e786ed038a0734053811f0aa6022c18a83b71b36398c72e840f208a193c16c40a7807203cc30e855305860a9433b80a685bf00cc91b852901850966088825904310b7663d891e85b716a466041cd85b60e0c1c081cc85b7072c1c58222803f007c01942d78ade00ca16ac17f03050b462fc9080858f14d45f942c195ca30f404d8bf8857f0f8c1f380be857b07d4046837b04710a5e09a830b04310a0e0bb815684ff038c01742778522061c10a813d02fe089a122c56918a501fe27a807e84573fc40c3421d899a082e105856904fd0856001813d1ba2061a105c3c51aba07fc116817f04fd079e15a8291054a0c14079404b8e2a10d402581e681f7042c07180fa83c30f9410a40818ade020205dc0bb001614d463341d187c602ec0058fcf18cd02ee05d81e109b207420f0d2050175074601c81e118d6311405d81d10032484457683c507c6471c40e879b08362f2c0498c0083c300e405d8c4503c246845a141e18176074400c921115da0f142c28d23036e0c941c88c01220631dc3668b8703ab0e1c03e41d1865e074405d92051889074600c80bb09b202ec1fb806115da34bc3c987451fe2319a01cc0390a3e27f201cc0391352069e91b80508073074401c89e7034e266c1be820b13f9069e0d3898d00720cbc013419589de06520e8d14f052d00e601c89e707d63bfc00c41c18e121cea01cc3e9003221340e8899b038226dc1c3824504b61e4436686d31e0a3c04028882b13fa3f3c2b4898d068e00841218039019606144e941c1939200640e8899b078a0e3c11a8d6913a605b40e08d7b13f9074614b8019242226340d3c53513f9052e4f78bf9061630f208acb57046a097c5d283c306f60f72017c115152648dc0178ab6822b07440d3822b043a263c13b8abd03a20c5c0ea8a05022a2ef420081130f223c048fe8c810cde052c0f08ab2822b08744c78277157a3e54556837d070e045213bc1d10e0a069a115c7091561087626c81a683a3069c0e882178b0e3f6a08ac115155d07862988ab683a3069c55c81d109b2263a0e8c1d1157a078455883e1042e2abc8e38f95103a2ab43cd823504562a9210bc1e121162ac20f0c1d5140a48140d341d58a6a2ada0e8c4d7034d06be10e825082971b3436980c3036e41b2099c17f04f104be6698f7c824b37540ea8df481070c3c0ed40638a3e09ea02bc0330007020c10b800301c20df408882228007020c1bb812500ae04bc001813702660f141be823702961e4420d813504be0fc40318ebd04a1052e1be83e3025e015c7828f01238e00a491b8251214a33b41be813482670df40c04125a436020c088813d078a0e1c0798681047e))) (q (q (ReplayFast.packedGroup 6 0xffc3c9874518fa055a020c1110432402c91b821e807f05d40bb8ba8804740dc0d140218302422c0d1401f853e000200ec111001d004e2128000801f004c00781a701c1003e90d800e8027007c05580210282004c0078027026242c47a38139003a0fcc10d401f80260a44113800f004e03841bd83c307c60ff401080f700260a441f181410f223c04380801f0cde3c9c1524021844e004c0078291004e03840c3837b078608fc124925b00521e4429982950001007e65891ff01ee08fa009c187002614d4070401390b6003a000c01f000230dc009851f1871004e00f8001002648dc5964013803e000411c84cb0002007c11c84d7003e0004009808f0042277c61e8f9517ce1ea40118c39186e00fc0e987eb1762024c533403f8002007c61a8013011e00844ef8c3d1f2a2f9c11c858712461d343a88f05191a01043df882b0ab2141c0328113181e08d41218f29018a1682011c01f000230dc011852114cd008e0118817145d008e00f8001002600844ef874503a62ec43698c790232024c5f34021803e000426c8238803f00fc010802300d6007c009808f021e15ac655805513a90086010870900d6007c4378013011e040c3f6810f0e262efc7f88ba4804721bc0358a5f10de004c047801f1fe229d200fc0210046007c85b8b2300d70704010401f879e0084651870900461d347808f0510de01ac00f820f14be20ac83b8c8123fa2284089819b0d9a19bc60d90b51fae25c45b78329018a400405e406b80461d347828055041e27546768bda80ab1364010403f89960082011c0210e120cbc4378013032600840818e1c8043008c39d8023004221bc0fa8013011e02340ba83cf00662d6c361809f015203c406280e30116362c6ca87df0c71008e3838021812a02ac1e7814310de07d40d280f1018a200a009c0130042008c384920c8047004c77b81268043000400984cb0471004e0098001004230f426b80228027008c26b802100462f0c009827517f1004e1e681a506b2008459d803f13de008c676875b0e860464170917f01b22e041838dfd029a3f7c038808b00f629ec9088012807f1364011c0210156049c00080a504710086010868d0066139a010c0210e1200045d891c513be008c5f38f9504de2cb2011c023052500862b891a4802f0e2402a4001802e00fc010811b16763174000853514f5000603580cb07ee0184000403f80d609bc0f980cb00d6008401f810d02de02243828de68113005c5e1403f80d6023c00b80cb07ee468c4f781d105823ca401f4017802e0c4c138868d0c6e35d200bc0cb07c601ac00b89af062e00845bd8d7d0112023c1378af8802f005c010c4cb00d5005e03580a70ade032c1fb801707e2008404780610d4e002c4d0831718ea00a4583807985d201e41394021814e032c1f180211342003459a4021819601ac1fb91a10016402c0df8028802f029c06583f71e9204740058c750052005c91b89a0802f0f8c03580cb1e92029c08e800b122e1e4478087970e461e4c3a28017011e0f6c0678b170cee1a6436f86fc802f0f8c0fc8d7d0042005a08ec0cb07c601ac1fb80612342023c4d08d7d1669029e0658585014e04747ca83e5050a08044ea8389078a0c94005808f031e26fa08ec9cb01122fc2053d0a50b0a0f8c1f8823504be029c3c88f051e0243bc1098c810776358208dc4d700d5032e26c806a8193132c005406b8066058c035908b019101ae019816307ee027c08880cb004e07d41f189570f223c0478282bd04ca33b483b882b23fa3204035819b022619bc36690b501e2031404583a11b39032e047803302c6032c697411587ee04da065c7930e8a3fc414040c9a46e09aa053cd2f17490196782882b20ee0194780817f0d8a159c2c283e9191a075c37f84e9090e121436886cf09f60a3c370831f19cd00fe1e286650e8a1e4c1f1800d1a5e023401f91a31749005e1f18143078a07e46ae8441015205bc8d1811b002e0ffa010c245011d005e3c98745011e35740a1844102de468c05d80db01be0f140ff893b0f223c041fb91c70052001491b8b34800b3c0478283c5105641dc64091fd1f2a01940b086cf0ce2005c15b80a68003023c2c283c503da07141f183f70ad202cc00085c5068e096c0108209206e1e4436986cf02fa05cc7828f01044a00a4415858703ae0194065863d056e061400280a786460322000c08f016615a41e283e306ee04541ff80a70e9a11040b791a30002149c08d89d51e52272a08dc31701c60742053c20d202a272c0538bf0822b15a41e281ed07c61e443c98f051e0208943a2882b20ee471c22081ff019601940b0817d08e60722087cc171fe2314a081c16d232204ea07ec99104fe2b32079c121137503a613f8bc4816b02d40fb822302fe09ea05ac2bb05060602044c3170d1a0f841fb8143001a023c09b806100160e2420087911e0a41dc04483e10d1a0034047831707ee050c09b806100160e2420087911e0a20ac0898f95058e09c4139811481130c5c1c484010f2e1c8c21887430f223c0478283e1001a023c0ce82cf011602244648585105643048fe86710d9e040c14640a787ee050c04d806b11463d240a591a3172d023e0c680e9153603cc384870515aa2b942c280fd011e2b2c1e1837d0402082403e8ac103361b34053824b13262a9c31b83111ae9) (ReplayFast.packedGroup 6 0x284041824f0306035c10c8ff102fe1d343a88787067a08c409b82ed03860302041c0a1028600740418311010e072a041c317015602840a1801d1e2206a4041823701660762041c2c3010609ca050c143003a027c0d18317062202ac017810b05861f5c788815901070f6433180e680ff042c859826080f30f64376855280930124055830f017d01be04182a28087010c18883151775010e5b0831716a900c67208031008609c415882a700fe01bc0798ed100f23ab42fe8ed30dda3b342e7825c80df04246d88db71b82028436e8db51b8636fc8958d8700de1bb46dd406f8bfe01bc3dd906280ff03dc720819900fe36c46db8dbb00de17fc0708db52256361c222906280ff180c07980011d823fdc3578ed28087040c31b8043004e0314270800a8087010c0798f0d1da501e676786dd1da100c60188637205e01e402180011e1a3b2203cc02709b60312021cf0d1b8500c63028e4104e20ac415380311b6201e46da80430baa12ec6c7807f0c5e175c2ec8dbb1b7e029425c8dbc814b08842fc80670c761db43b982f721a501fe15886af1b8501e63fc912b09761df43558d871b1e36f46dd90631e36019a018c2a704e2000403c803100fe3aaa018c271054e01e400086050206390403f84bb0d5e382c31785d7014a37ac25c8030814b1814357911f1d8a1b747638d3f0212040c07b83970016059c54284a30a0e0ef203fc6af0ff101e600081031c823b2475787f9225612ec3be86ab1be23834018c0310e561ca47b68f1920c6019c76c4011800a00f4007811500ca08b401e800f07ee0f8c0088189014e002c4ab82b90f223c1491b806904a633b4069401180ca08b401e800f1a5e1e4c3a2820a800b01fc0058005007a27041fb81ef014a0d241f18d2f07fe13e45d380a916b2468403c4005978a0fdc01e89c103de01fc00580a5005e15a41a488e90f221e4c780874523ba3fc422081ff178e2e9c06f80db02da161c0028b090362079426b81e3073a0042002cf0123ba16146918c8123fa00140eb86d1040d01fe29a8bc480f308d4584406b878a073a006c00d019e2cba006c27d00fe01ac54f8571016e287c01e89a316920c5c63a8b45071210043cb8723001a2c2c03c8b190cee1a6426880ca816f0fdc01e89a3016e09f2006c00d00ff09f48d18b0a801b00f44d18afb019e2cbc188827d16922c2c00680a5143e022c1c282290f2e1dd4391861d00fe46f414e80d919bd003658580cf001a2cba05bc0a5016d033e58580cf169200f44d1827d0ade325438487130c8e46cc59e8b1902d203640718f53153d033e13e83eb04ad02de54f806b961607e4006c3e304fa468c01e84cb0019009e035914f004d01ae01384d7002302dc08b806b0022077c0678e17019e03a45978b4903762bea074c4f709ea3a4c70a8e80817b0d148d7400d953e268c5a4800d167901fe21083110e4901ae23f86368023045c008802709964362008c0110236045c31b401180d6045c01381dd09b201dc1b9801100520414281810f1c6901de0788e8d01c23a02035c121028607140ef84fd0236045c31b80270996436408e8587017a0ddc2b7801b024e03c42288077096612ec2ae812f09da04c40358dd300fe377a035c14700d603a2098c43f05b1049e0a1801b1c2e3a046f084f501c203a4746845100ee12cc16c84150ab904860ef8027022e132c86c811b0c6e02f41bb84d90072032c70b8e8109ea26544f081e113e1047666a8d0500fe3422078c0f1021e39fa08dc4d7004d045e2688026820b140c71c40cf819e032c58040ff9d86038476540cd81e23b0205ec02700c2077c0ae8fd2816f4684013407d80fa0862013c027016e0e5400784d3026d021e0598116804f0e541c883770066009c07c811b246e021c0d5810b03660f8405e87450f260fe40da81e707b20fc407f40bd83963fc408b408787220e54019800f004e046c91b80cf06ee021c06680bd062213e43c887930f2e1d143a18775053609540828261005e054c08c80d107e20b0c87741059aba082a05ec00f034608ec07180bd02561d4c3a18155029e079c18a811307e23d8c05540cd872a04141c883950066009c066810902f1033608d9237019a042413e40cd872203340848156819b0ddc1c883950066003c013811b019e0c4407c83e107f21e54390858d03ba03340ec8f330cd61afc37586cd0a2a37ec84983671a9d046e1ca803300520e44013812906ee03e403ec5810da601f2000c4670001043e2328000821314c400041038a7a000207ec427000103de292800081e7118400040f188be0002070c4590001033e30f80008197186c00040bd9aba0962054cfe11381029e1fb802680cf019c16840a58286018204fc143004d015602a91cc812b07c40b24015802a3fca049cef70015023e2998000811b0684007408985860f2c1f683c080f703cc07e407183d60424005406b87a2397a032c0330039015616b856f00390106019800e804b0c540da40178222005c12892370a52087a00bc02505a6005a012c111046e005c08881f90286064409a90b3004a072a00bc1110432005c18881cb046e07e407c805500820944032868520b1005e088804104a208641f0801702ad01960a181110432000c09a829718de06b202ac111043201541ef83e1035e04d202ac111043202ac18b81f901f2)) (q (ReplayFast.packedGroup 6 0x6c0ad800508a601d484882b3116243347f7826316a2020a000c00f099600b40db800103d21dac65f92070ae2018400c83cd096d0006007802d036e0e5401381e309ae00142658715003e12cc228800109ae01847ac858d0ade46bc02f8053009a001c89e84ed0262010c011402d89b2003e4378033001d001631b8397000a00b402e862e805b18dc0028668801f003c00181368003366c0008e5e8047003c0118051005a26f4018803512f60184017803f1386003c91b899f0b0a02cc4dd803713720a143828038806f48dc4cf8585046a090c4d586cd03a900d629a89c28063008c0288217001d00b61f583cf081a003a011c51f13850066908804e8023002c33582ac80131a0491b80188007004400e80230012088c001800f0432026491b802900fa31d40428069052d008e0168023002100b6008908b048d00260088009004704a41234009803a003c004809f01f2008c00182bf005a0082011cd250023007401180f90042003c0018011001200c410c8183049e035c0bf8ff10e9a1d447828787025633b419e80bf04620bb2018c3e3005b0fe43c987451aba0872008c021016a064c70983a1005a0f8c008800d055e047c1284011846635742668010805b08640c1824f1fe216143a68f05038604fc05f4023801e027c01181830a6a08f2011c00f013e483c001910b006200b401182510446161421e402387c60f0c1fe87911e0a33b4011403187b615dc33085aa8047003429a82ae803300dc0314017802e0082002c0050062031c002801900ae175c2ec90aa803318ac00280310bba176c2eb8ee31dd23afc752827106a61d843fa8019055200046e240199d62016c77584b9097a01e2002c01900aa040402a85d7000a342c01885dd0bb200d402a83eb00aa00c420384d9099601542ec85d7000a00c42ee83af0796008c02280310bae17642d285a90db203aa011c00b0326043409280231a4201ea02ac0050062175c2ec86290c561c340de83af075a132c07582db008a0126081800a808b02740db82a906d500162eb85d90c52001400c84d90996015414581bd01021c24086804500f60164024824d0dce37ba02cc4cb008a136403d810d0bb6176431586e71bee00046c4404985520162022c6290bb2177426c84cb07620eb42ed862b008a019c1268f610091019e72083331b7e000476240458c5217642ee8031008a0eb41d7862b055201cc1b5405987620eb402c404587620eb403882a9008a093402cc05905f5011687c8e40806b345411740198bae1764314862b003100162eb85d90c5218ac00280198e1a0f3c01a40058032132c26c80310bb6175c2ec86290c560a2c0de914f0102043403583b1075a132c26c82a9000a0114759868f049a3b8402cc4bd00dd011624b80451bd20be41264019803218a431580310bba176c2ec827100d60aa405584cb017639bc009849701fa011402c8e4f1bfe03841728e7109720bf460340598b86390402c8ebb1d52382425c80a51d71011625d804501c237ca00cc6290bae176400c862b0c5217642ed80ab09b200e403f86e700ce12ec17a407f8dce17642ee8e47055218a431585d90bb600c474383310156132c26c80bb0bb2004c70c807306fa4104625401980aa006203ccee51d623a947d98e0e8093012400080f31cfd01ae6ce80011cdd019e0338dc701c23732033c0f300023bb202cceb301c23ad2018c0310c56000402c806b00620a9c15885dd04e2365c6cc83530ec23c6403384b91b4901ae02c84bb0562363431580010063016425d80310bb601ac0a4806b00b200c415385db0bae3a0c728831909723a12035c2b10bb6367a02cc06b0bb6016473f406b8bb601641588d9f0c5603ca02cc62b000200c415382b10bba175c13880591b5a36cc6e483530ec23c643fa805b1b9612f40968d9080b71a3c31d82e70bf219ea02cc62b01c100d6019803509cd00c62ee862b006100160028bb2807f0f140174023807e00ba00bc175002d00860198059001e04440118261246e008413340238b0a0164007811101f2060401781a31a46034485283f102160c441bc8bbd0046044c3378f5e80b3016c130803305a6003c05580591f2a01fc068405980b60b4c019800f01561874032831504e209847ca80d11cc60164017405ba46e099c340852903ed00b6007806523c200b402d80790e0e000c04f806b025602141f183fd0f223c040c5809080d70e840358e5c80f3041c012c05b005a20c4055806503f2003c05890b3004a06d430e82c91cc5016e151802d90620f6c2bb806503e2013c0168e1f00ae3d1c77b80ef0016016c09a82a1017e0f0c92d82490f2200a414a808f04f1016e17685e700b500b60838065009e00b414c803b8a6a09e2016d1e110620f6c0f882cb058601941f6808900f21ae401d8097191600b204cc0170301021e064806380c60812041c0ff021e0332037c3ad20850046008823a80d7010c26b80c0809336840708d9e801301240048b650d0202ac037802521660242024c2d30013050c00e8083013e0a5c004804905aa068a024c0090286007404f8083052e0c2c09980d08013020c15a83970d02050c00e809f1e22026402480870616034400483d90cc6000c06a8dff028e01aa043c143049e02fc08c83d90cc63c441cb800301aa37fa041c14300061a0400e809f01f2) (q (ReplayFast.packedGroup 4 0x3c07281c6802304440e28007013200841e38017028602343868007022202ac00690bd001f050c046870d079e0fac01080ab062a0c3c0d280fb038e06d40fd82c31ae500361e78111217a0c5418781a5038e02b40da4007828602343868005879a35040028095000d0016384835902860014003920f00ca013c076400582861c243838359000a009405582e1106219dc1878e6700ca3f9480740058e121c1c0a1800d16ca0012006c70900220d6400785350019003e38487070156001c0088f950e1203d401d400782861c1c3848005a48215dc84e808d06b20f6c03281f110b60ab40488d17018606542c680dd20761572000c00f240a004c000800f013a02bc1cb81b709ae001400d80190b32001c74b401b801e06dc2658001072e012c03b40198966142c42a83b88027003c01680610002027405783970ed6028c265858d036e02f428a9227068a12ec036801900bd001e0078007000206dc26583970096004a00cc02b1f0a0c941db8d7f1ae1004e3748e6e800f06dc0008397002609a416283b9001e0274057876b099600b400c869700c2001c0d482cd032d006626b800e8027000400784cb005a097c902806109ae001e06580390176004c5788c4b0136301a000c00f099600b40db8001072248440918f51237607a426b8047240e) (ReplayFast.packedGroup 3 0x2800300920014000803d038a001c00280f6800f00a443780868007132c001400589a2000e020800505a600140a18002800b04dc002839507d6437409b4005826e0014004800b000e0cbc05580b50019002600480050125002600282ac800f045400281110432088c5b28236800b04dc00281110012001a002c0050286084404680110186067c088809900420f1c00b80ab079e004c18a830f001e06940da4013838a38cc00a8e108023050c00e8011246e04dc003c1c50156050c0038017079e06940d9808b062a02e2007c3cf034a001c08880ab062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30402 : (runProg 6 (evenMask 217) (s30402,get4 s30402 0) p30402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  intro h16 h22 h44 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z4890,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5555,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z129 65),(R Z4131 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,Z5024,Z997,Z997⟩,⟨(R Z1868 u108 108),Z5978,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2819 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z291,Z4382,Z291,Z291⟩,⟨(R Z1199 u88 88),Z5204,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2198 44),(R (R Z6306 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z486,Z4740,Z486,Z486⟩,⟨(R u60 Z1428 60),Z5378,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6698 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,Z7210,Z2651,Z2651⟩⟩,⟨⟨Z174,Z4172,Z174,Z174⟩,⟨Z1018,Z5067,Z1018,Z1018⟩,⟨(R Z1950 u40 40),Z6050,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2869 104),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z328,Z4454,Z328,Z328⟩,⟨(R u29 Z1261 29),Z5236,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2246 44),Z6382,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3333⟩,⟨⟨(R Z535 u27 27),Z4774,(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R Z1465 u124 124),(R Z5427 u22 22),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2495 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4023 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R Z4956 u22 22),Z921,Z921⟩,⟨(R Z1788 u39 39),Z5719,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2708 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z190,Z4238,Z190,Z190⟩,⟨(R Z1065 u22 22),Z5105,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u103 Z2019 103),(R Z6122 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2950 60),(R Z7643 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z347,(R Z4563 u106 106),Z347,Z347⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨(R u45 Z2297 45),(R Z6458 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3393⟩,⟨⟨(R u91 Z558 91),(R Z4804 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5468 u22 22),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),(R Z6827 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z968,Z4985,Z968,Z968⟩,⟨(R u44 Z1827 44),Z5775,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z2774 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z260,(R Z4319 u22 22),Z260,Z260⟩,⟨Z1148,Z5151,Z1148,Z1148⟩,⟨(R u104 Z2072 104),Z6198,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7693,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4651 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1395 91),(R Z5323 u22 22),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2330 45),(R Z6566 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨(R Z612 u80 80),(R Z4852 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),Z5515,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z719 u80 80),Z4911,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u88 88),Z5572,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2612 113),(R Z7107 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z152,Z4138,Z152,Z152⟩,⟨Z1002,(R Z5038 u106 106),Z1002,Z1002⟩,⟨(R Z1894 u39 39),Z5994,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z295,Z4398,Z295,Z295⟩,⟨Z1208,(R Z5213 u22 22),Z1208,Z1208⟩,⟨Z2230,(R (R Z6326 u16 16) u80 80),Z2230,Z2230⟩,(R u126 Z3306 126)⟩,⟨⟨Z497,Z4745,Z497,Z497⟩,⟨(R u60 Z1432 60),(R Z5397 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6728,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4938,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,(R Z5632 u106 106),Z1729,Z1729⟩,⟨Z2667,(R Z7232 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z178,Z4202,Z178,Z178⟩,⟨Z1025,Z5082,Z1025,Z1025⟩,⟨(R u104 Z1963 104),Z6066,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2877,(R Z7567 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z332,Z4516,Z332,Z332⟩,⟨(R u93 Z1287 93),Z5242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6398 u64 64),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3351⟩,⟨⟨(R u91 Z541 91),Z4780,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1477 29),(R (R Z5436 u22 22) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R Z4961 u22 22),Z927,Z927⟩,⟨(R u103 Z1797 103),(R Z5733 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2737,(R (R Z7409 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z194,Z4273,Z194,Z194⟩,⟨(R u93 Z1082 93),Z5110,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6146,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u126 Z2990 126),(R (R Z7651 u64 64) u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z359,Z4572,Z359,Z359⟩,⟨Z1353,(R Z5294 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨Z568,(R Z4809 u22 22),Z568,Z568⟩,⟨(R u93 Z1527 93),(R Z5476 u22 22),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4086,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,Z5003,Z972,Z972⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨Z2779,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z270 u22 22),(R Z4333 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1158,Z5159,Z1158,Z1158⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7726 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4659 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1406 91),Z5335,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2336 45),Z6590,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4861 u106 106),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5533,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R Z6971 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4917,Z724,Z724⟩,⟨(R (R Z1658 u80 80) u88 88),Z5602,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z162,Z4154,Z162,Z162⟩,⟨Z1006,Z5057,Z1006,Z1006⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6018,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2847,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z299,Z4406,Z299,Z299⟩,⟨Z1218,(R Z5218 u22 22),Z1218,Z1218⟩,⟨(R Z2237 u108 108),(R (R Z6342 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨(R Z507 u106 106),Z4755,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u91 Z1442 91),Z5408,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6739,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z4943,Z883,Z883⟩,⟨Z1737,Z5639,Z1737,Z1737⟩,⟨(R Z2676 u124 124),Z7284,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z182,Z4216,Z182,Z182⟩,⟨Z1035,(R Z5091 u22 22),Z1035,Z1035⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨Z2893,(R Z7587 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z336 103),(R Z4528 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z5262,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6414,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3359⟩,⟨⟨Z545,(R Z4792 u106 106),Z545,Z545⟩,⟨(R u93 Z1486 93),(R Z5454 u22 22),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z6806 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z933,Z4969,Z933,Z933⟩,⟨(R u103 Z1808 103),Z5743,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2758 u22 22) u62 62),(R (R Z7413 u16 16) u80 80),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4294,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6162,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7658 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4595 u106 106),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1357,(R Z5313 u22 22),Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z6518,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩,⟨⟨Z579,Z4821,Z579,Z579⟩,⟨(R u93 Z1531 93),(R (R Z5490 u22 22) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5008,Z989,Z989⟩,⟨Z1848,(R Z5843 u106 106),Z1848,Z1848⟩,⟨(R u63 Z2789 63),(R (R Z7435 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z282,(R Z4346 u22 22),Z282,Z282⟩,⟨Z1170,(R Z5174 u106 106),Z1170,Z1170⟩,⟨(R Z2133 u106 106),(R Z6246 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u126 Z3202 126)⟩,⟨⟨Z465,Z4694,Z465,Z465⟩,⟨(R u91 Z1410 91),Z5347,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2359 109),Z6658,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4869 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5542,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2578 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4926,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2639 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z166,Z4165,Z166,Z166⟩,⟨Z1011,Z5062,Z1011,Z1011⟩,⟨(R Z1945 u40 40),Z6034,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7481 u16 16) u80 80),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z308,Z4434,Z308,Z308⟩,⟨(R Z1222 u22 22),(R Z5228 u106 106),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2241,Z6358,Z2241,Z2241⟩,Z3323⟩,⟨⟨(R Z511 u106 106),Z4763,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1450,(R Z5422 u22 22),Z1450,Z1450⟩,⟨(R u104 Z2475 104),(R (R Z6780 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u22 22),Z4948,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1762 u106 106),Z5711,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2680 u124 124),(R (R Z7301 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z186,Z4230,Z186,Z186⟩,⟨Z1039,(R Z5096 u22 22),Z1039,Z1039⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6106,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2928 113),(R Z7639 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4538,Z343,Z343⟩,⟨Z1328,Z5272,Z1328,Z1328⟩,⟨(R u44 Z2260 44),Z6438,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3378⟩,⟨⟨(R u91 Z550 91),(R Z4799 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1491 93),(R Z5459 u22 22),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R Z6823 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R Z4062 u22 22),Z87,Z87⟩,⟨(R Z958 u27 27),Z4974,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u44 Z1820 44),(R Z5768 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u126 Z2769 126),(R (R Z7421 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z247,Z4300,Z247,Z247⟩,⟨(R Z1144 u88 88),Z5142,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6182,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7678 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4603,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1390 91),(R Z5318 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2324 109),Z6550,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩,⟨⟨Z593,Z4832,Z593,Z593⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5510,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2550 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5016,Z993,Z993⟩,⟨(R u104 Z1856 104),Z5962,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2805 63),(R (R Z7441 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z287,(R Z4354 u22 22),Z287,Z287⟩,⟨(R Z1195 u88 88),Z5198,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z475,Z4735,Z475,Z475⟩,⟨Z1424,Z5368,Z1424,Z1424⟩,⟨Z2382,Z6674,Z2382,Z2382⟩,Z3524⟩,⟨⟨Z671,(R Z4883 u106 106),Z671,Z671⟩,⟨(R Z1627 u16 16),Z5547,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2588 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z714,Z4894,Z714,Z714⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5566 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4132 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z5025,Z999,Z999⟩,⟨Z1871,(R Z5982 u88 88),Z1871,Z1871⟩,⟨Z2820,(R (R Z7448 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z292,Z4384,Z292,Z292⟩,⟨Z1200,(R Z5209 u22 22),Z1200,Z1200⟩,⟨(R u44 Z2199 44),(R (R Z6309 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z488,Z4741,Z488,Z488⟩,⟨(R u60 Z1429 60),Z5384,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2395 45),(R Z6710 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨Z2660,Z7212,Z2660,Z2660⟩⟩,⟨⟨Z175,Z4174,Z175,Z175⟩,⟨Z1019,Z5068,Z1019,Z1019⟩,⟨(R u104 Z1954 104),(R Z6054 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2871,(R (R Z7511 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z329,Z4513,Z329,Z329⟩,⟨(R Z1278 u27 27),Z5237,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6386,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3335⟩,⟨⟨(R Z536 u27 27),(R Z4777 u106 106),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1468 29),(R Z5432 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z4957 u22 22),Z922,Z922⟩,⟨Z1789,Z5720,Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z191,(R Z4254 u22 22),Z191,Z191⟩,⟨(R u93 Z1070 93),Z5106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),Z6126,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2961 60),(R Z7646 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z353,(R Z4564 u106 106),Z353,Z353⟩,⟨Z1347,Z5281,Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R Z6470 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨Z560,(R (R Z4806 u22 22) u106 106),Z560,Z560⟩,⟨(R u29 Z1501 29),(R Z5469 u22 22),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R (R Z6828 u64 64) u88 88),Z2522,Z2522⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨Z1828,(R Z5796 u106 106),Z1828,Z1828⟩,⟨(R u126 Z2775 126),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z262,(R Z4326 u22 22),Z262,Z262⟩,⟨Z1151,Z5152,Z1151,Z1151⟩,⟨(R u104 Z2074 104),Z6210,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7696 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4652 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1396 91),Z5330,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2331 45),Z6578,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4853,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5516,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z720 u80 80),Z4912,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),Z5573,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),(R Z7108 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z158,Z4146,Z158,Z158⟩,⟨Z1003,Z5042,Z1003,Z1003⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6006,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2835 u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z296,Z4401,Z296,Z296⟩,⟨Z1209,(R (R Z5215 u22 22) u106 106),Z1209,Z1209⟩,⟨Z2232,(R (R Z6330 u16 16) u80 80),Z2232,Z2232⟩,Z3310⟩,⟨⟨Z499,Z4746,Z499,Z499⟩,⟨(R u60 Z1433 60),(R Z5398 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2412 109),(R Z6730 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,(R Z5633 u106 106),Z1730,Z1730⟩,⟨Z2670,(R Z7235 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z179,Z4210,Z179,Z179⟩,⟨Z1029,Z5083,Z1029,Z1029⟩,⟨(R u104 Z1965 104),Z6078,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2878 104),(R Z7568 u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u103 Z333 103),Z4518,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5243,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u44 Z2253 44),(R Z6402 u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3352⟩,⟨⟨Z542,(R Z4784 u22 22),Z542,Z542⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5437 u22 22),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2509 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R Z4962 u22 22),Z928,Z928⟩,⟨(R u103 Z1798 103),(R Z5734 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2746,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z195 1),Z4274,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z5117,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6150,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7654 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z365,Z4575,Z365,Z365⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨(R u109 Z2314 109),Z6494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3428⟩,⟨⟨(R u44 Z569 44),Z4816,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1528 93),(R Z5477 u22 22),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),Z6852,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4094 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u91 Z979 91),(R Z5005 u106 106),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z1838 44),Z5803,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u126 Z2780 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z275,(R Z4334 u22 22),Z275,Z275⟩,⟨Z1164,Z5160,Z1164,Z1164⟩,⟨(R u45 Z2084 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7729 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z455,Z4675,Z455,Z455⟩,⟨(R u91 Z1407 91),Z5336,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2338 45),Z6594,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4862,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5535 u106 106),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2575,(R Z6972 u88 88),Z2575,Z2575⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4921,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z163,Z4155,Z163,Z163⟩,⟨Z1007,(R Z5058 u22 22),Z1007,Z1007⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6022,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2853,(R (R Z7476 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨Z1219,Z5222,Z1219,Z1219⟩,⟨(R Z2238 u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319⟩,⟨⟨(R Z508 u106 106),Z4758,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u91 Z1444 91),(R Z5418 u22 22),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2435,(R (R Z6749 u16 16) u80 80),Z2435,Z2435⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3995,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,(R Z4945 u106 106),Z898,Z898⟩,⟨(R Z1759 u106 106),Z5643,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2677,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z183,Z4218,Z183,Z183⟩,⟨(R Z1036 u88 88),(R Z5092 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6094,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u49 Z2895 49),(R Z7633 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4534,Z340,Z340⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨(R u44 Z2257 44),Z6426,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3372⟩,⟨⟨(R u91 Z546 91),Z4793,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1487 93),(R Z5455 u22 22),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6809,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4054,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z4970,Z934,Z934⟩,⟨(R u103 Z1809 103),(R Z5754 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R Z7417 u16 16) u80 80),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4295,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,Z5123,Z1141,Z1141⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6170,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7659 u64 64) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4596 u106 106),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1358,(R Z5314 u22 22),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6522,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩,⟨⟨(R u44 Z580 44),Z4822,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1532 93),(R Z5494 u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4103,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z5012,Z990,Z990⟩,⟨(R u104 Z1850 104),Z5853,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2792 63),(R (R Z7438 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z283,(R Z4349 u22 22),Z283,Z283⟩,⟨Z1172,Z5178,Z1172,Z1172⟩,⟨(R u44 Z2150 44),Z6254,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z466,Z4695,Z466,Z466⟩,⟨(R u91 Z1411 91),Z5348,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6662,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4870,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5544 u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2579 49),Z6983,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4927,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5611,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2645 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z167,Z4166,Z167,Z167⟩,⟨Z1014,Z5063,Z1014,Z1014⟩,⟨(R Z1946 u40 40),Z6038,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7484 u16 16) u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z314,(R Z4442 u106 106),Z314,Z314⟩,⟨(R Z1224 u22 22),Z5229,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R u44 Z2243 44),Z6362,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3325⟩,⟨⟨Z512,Z4764,Z512,Z512⟩,⟨Z1451,(R (R Z5424 u22 22) u106 106),Z1451,Z1451⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4011,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z4952 u22 22),Z907,Z907⟩,⟨(R Z1763 u106 106),Z5712,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2682 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,Z4234,Z187,Z187⟩,⟨(R Z1040 u88 88),(R Z5097 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6110 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2933 113),(R Z7640 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4553,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,Z5273,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6446 u64 64),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3382⟩,⟨⟨(R u91 Z554 91),(R Z4800 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1493 93),(R Z5460 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z6824 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4064 u22 22),Z88,Z88⟩,⟨Z959,Z4975,Z959,Z959⟩,⟨Z1821,(R Z5769 u106 106),Z1821,Z1821⟩,⟨Z2770,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z249,(R Z4314 u22 22),Z249,Z249⟩,⟨(R Z1145 u88 88),Z5143,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z6186 u88 88),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u60 Z3054 60),(R Z7682 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u104 Z386 104),Z4604,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1391 91),(R (R Z5320 u22 22) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨Z594,Z4833,Z594,Z594⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5511,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2551 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,Z5017,Z994,Z994⟩,⟨(R u104 Z1857 104),Z5966,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2810 u39 39),(R (R Z7442 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z288,(R Z4356 u22 22),Z288,Z288⟩,⟨(R Z1196 u88 88),(R Z5201 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2161,(R (R Z6294 u16 16) u80 80),Z2161,Z2161⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z476,(R Z4736 u22 22),Z476,Z476⟩,⟨Z1425,Z5373,Z1425,Z1425⟩,⟨(R u45 Z2383 45),Z6678,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3540⟩,⟨⟨(R Z692 u16 16),(R Z4884 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1628 u64 64),(R Z5552 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z715,(R Z4906 u22 22),Z715,Z715⟩,⟨Z1639,(R Z5567 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2604 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z139,Z4134,Z139,Z139⟩,⟨Z1000,(R Z5036 u106 106),Z1000,Z1000⟩,⟨(R u45 Z1879 45),Z5986,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2823 103),(R (R Z7449 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z293,Z4386,Z293,Z293⟩,⟨Z1206,(R Z5211 u22 22),Z1206,Z1206⟩,⟨Z2209,(R (R Z6310 u16 16) u80 80),Z2209,Z2209⟩,(R u126 Z3304 126)⟩,⟨⟨Z491,Z4742,Z491,Z491⟩,⟨Z1430,Z5385,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6716 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4933,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,Z5620,Z1723,Z1723⟩,⟨Z2661,Z7221,Z2661,Z2661⟩⟩,⟨⟨Z176,(R Z4194 u22 22),Z176,Z176⟩,⟨Z1023,(R Z5073 u22 22),Z1023,Z1023⟩,⟨(R u104 Z1961 104),Z6058,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2872 104),(R Z7521 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u103 Z330 103),Z4514,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5240 u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6390,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3337⟩,⟨⟨(R Z537 u27 27),Z4778,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u29 Z1470 29),(R Z5433 u22 22),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,(R (R Z4959 u22 22) u106 106),Z923,Z923⟩,⟨(R Z1791 u39 39),Z5721,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2731 u125 125),(R (R Z7405 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z192,(R Z4256 u22 22),Z192,Z192⟩,⟨(R u93 Z1076 93),(R Z5108 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),Z6130,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2962 60),(R Z7649 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z354,Z4567,Z354,Z354⟩,⟨Z1348,(R Z5292 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2303 45),(R Z6474 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3397⟩,⟨⟨Z565,(R Z4807 u22 22),Z565,Z565⟩,⟨(R u29 Z1503 29),(R (R Z5474 u22 22) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R Z6838 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),Z4987,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z1832 44),(R Z5797 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2776,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z265,(R Z4330 u22 22),Z265,Z265⟩,⟨Z1154,Z5153,Z1154,Z1154⟩,⟨(R u104 Z2075 104),Z6214,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u60 Z3067 60),(R Z7704 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4655 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1401 91),(R Z5333 u106 106),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2333 45),Z6582,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4854,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),Z5517,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z721 u80 80),Z4915,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5577,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z159,Z4151,Z159,Z159⟩,⟨Z1004,Z5043,Z1004,Z1004⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2840,(R (R Z7455 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z297,Z4403,Z297,Z297⟩,⟨Z1210,(R Z5216 u22 22),Z1210,Z1210⟩,⟨Z2235,(R (R Z6334 u16 16) u80 80),Z2235,Z2235⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z502,Z4747,Z502,Z502⟩,⟨(R u91 Z1440 91),Z5403,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4941,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5634 u106 106),Z1735,Z1735⟩,⟨Z2673,Z7243,Z2673,Z2673⟩⟩,⟨⟨Z180,Z4214,Z180,Z180⟩,⟨Z1030,(R Z5088 u22 22),Z1030,Z1030⟩,⟨(R u104 Z1966 104),Z6082,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2880 104),(R Z7569 u88 88),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z334,(R Z4526 u106 106),Z334,Z334⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5258,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6406,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3353⟩,⟨⟨Z543,Z4785,Z543,Z543⟩,⟨(R u93 Z1484 93),(R Z5438 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6797,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4033,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z931,Z4966,Z931,Z931⟩,⟨Z1799,Z5738,Z1799,Z1799⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4276,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1088 93),Z5118,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6154,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2999,(R Z7655 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z374 u16 16),Z4576,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z6498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨Z573,(R Z4819 u106 106),Z573,Z573⟩,⟨(R u93 Z1529 93),(R (R Z5488 u22 22) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),Z6853,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4095 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z980 91),Z5006,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1845 104),Z5807,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2783,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z276,(R Z4336 u22 22),Z276,Z276⟩,⟨Z1167,Z5161,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6238,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z3195 126),Z7738,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R u91 Z1408 91),Z5341,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2357 109),(R Z6598 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4863,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z6976 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R Z4922 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5604,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R (R Z7192 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z164,(R Z4162 u106 106),Z164,Z164⟩,⟨Z1008,Z5059,Z1008,Z1008⟩,⟨Z1924,(R Z6026 u64 64),Z1924,Z1924⟩,⟨(R Z2862 u64 64),(R (R Z7477 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z302,Z4431,Z302,Z302⟩,⟨Z1220,Z5224,Z1220,Z1220⟩,⟨(R Z2239 u108 108),Z6350,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3320⟩,⟨⟨(R Z509 u106 106),(R Z4761 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u91 Z1445 91),(R Z5420 u22 22),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6763 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u22 22),Z4946,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1760 u106 106),Z5708,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2678 u124 124),(R (R Z7297 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z184,(R Z4226 u106 106),Z184,Z184⟩,⟨(R Z1037 u88 88),(R Z5093 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6098 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2921 113),(R Z7634 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4535,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,Z5268,Z1323,Z1323⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6430,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3373⟩,⟨⟨Z547,Z4794,Z547,Z547⟩,⟨(R u93 Z1489 93),(R (R Z5457 u22 22) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R Z6819 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R Z4972 u106 106),Z936,Z936⟩,⟨Z1815,Z5756,Z1815,Z1815⟩,⟨Z2764,(R (R Z7419 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),Z5138,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6174 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u91 Z3041 91),(R Z7676 u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4597,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1359,(R Z5316 u22 22),Z1359,Z1359⟩,⟨(R u109 Z2321 109),Z6534,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456⟩,⟨⟨(R u44 Z581 44),Z4828,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5495 u22 22),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2532 49),Z6912,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R Z5014 u106 106),Z991,Z991⟩,⟨(R u104 Z1851 104),Z5954,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2794,(R (R Z7439 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z284,(R Z4350 u22 22),Z284,Z284⟩,⟨Z1186,Z5179,Z1186,Z1186⟩,⟨(R u44 Z2151 44),Z6258,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z471,Z4696,Z471,Z471⟩,⟨(R u91 Z1412 91),Z5363,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2364 109),Z6666,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3512⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4871,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5545,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z6987,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z4928,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2646 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z172,Z4167,Z172,Z172⟩,⟨Z1015,Z5064,Z1015,Z1015⟩,⟨(R Z1947 u40 40),(R (R Z6042 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2867,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z317,Z4451,Z317,Z317⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u44 Z2244 44),Z6366,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3327⟩,⟨⟨Z513,Z4768,Z513,Z513⟩,⟨Z1453,(R Z5425 u22 22),Z1453,Z1453⟩,⟨(R u49 Z2490 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z908 u22 22),(R Z4953 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨(R u49 Z2693 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z188,Z4235,Z188,Z188⟩,⟨(R Z1041 u88 88),(R Z5098 u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6114,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2942 u125 125),(R Z7641 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u103 Z345 103),Z4555,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1333,(R Z5278 u106 106),Z1333,Z1333⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6450 u88 88),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3384⟩,⟨⟨(R u91 Z555 91),(R Z4802 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1494 93),(R Z5464 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z6825 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4065,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u27 27),Z4980,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1822,(R Z5770 u106 106),Z1822,Z1822⟩,⟨(R u126 Z2771 126),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z256,(R Z4316 u22 22),Z256,Z256⟩,⟨Z1146,Z5144,Z1146,Z1146⟩,⟨(R u104 Z2068 104),Z6190,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7684 u64 64) u88 88),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u104 Z392 104),Z4606,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1393 91),(R Z5321 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6558,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3465⟩,⟨⟨Z599,Z4834,Z599,Z599⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R Z5022 u106 106),Z995,Z995⟩,⟨Z1860,(R (R Z5970 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u103 Z2816 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z289,Z4370,Z289,Z289⟩,⟨(R Z1197 u88 88),Z5202,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R (R Z6298 u16 16) u80 80),Z2189,Z2189⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z477,Z4737,Z477,Z477⟩,⟨(R u60 Z1426 60),Z5376,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6690,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3545⟩,⟨⟨(R Z693 u16 16),(R Z4885 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5553,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),Z4907,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5568 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z141,Z4135,Z141,Z141⟩,⟨Z1001,(R Z5037 u106 106),Z1001,Z1001⟩,⟨(R u45 Z1880 45),Z5990,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2829 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z294,(R Z4394 u106 106),Z294,Z294⟩,⟨Z1207,(R Z5212 u22 22),Z1207,Z1207⟩,⟨Z2229,(R (R Z6314 u16 16) u80 80),Z2229,Z2229⟩,(R u126 Z3305 126)⟩,⟨⟨Z496,(R Z4744 u106 106),Z496,Z496⟩,⟨(R u60 Z1431 60),Z5386,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2409 109),(R Z6719 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4937 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1725,Z5621,Z1725,Z1725⟩,⟨Z2664,Z7224,Z2664,Z2664⟩⟩,⟨⟨Z177,Z4198,Z177,Z177⟩,⟨Z1024,Z5078,Z1024,Z1024⟩,⟨(R u104 Z1962 104),Z6062,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2874 104),(R Z7556 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z331,Z4515,Z331,Z331⟩,⟨(R u93 Z1286 93),Z5241,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2251 44),Z6394,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3339⟩,⟨⟨Z539,Z4779,Z539,Z539⟩,⟨(R u29 Z1473 29),(R Z5434 u22 22),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z4960 u22 22),Z926,Z926⟩,⟨(R u103 Z1796 103),(R Z5732 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2734,(R (R Z7408 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z193,Z4272,Z193,Z193⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2029 103),Z6134,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 Z2979 126),(R Z7650 u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z356,Z4571,Z356,Z356⟩,⟨Z1349,(R Z5293 u106 106),Z1349,Z1349⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6478 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3422⟩,⟨⟨Z567,(R Z4808 u22 22),Z567,Z567⟩,⟨(R u29 Z1506 29),(R Z5475 u22 22),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),Z6845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),Z5002,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z1833 44),(R Z5798 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2778 126),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4332 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1155,(R Z5158 u106 106),Z1155,Z1155⟩,⟨(R u104 Z2082 104),Z6218,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7724,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4656 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1404 91),Z5334,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2334 45),Z6586,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3495⟩,⟨⟨(R Z615 u108 108),Z4855,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5532,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,Z4916,Z722,Z722⟩,⟨(R (R Z1657 u80 80) u88 88),Z5598,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z7127 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z160,Z4152,Z160,Z160⟩,⟨Z1005,Z5047,Z1005,Z1005⟩,⟨(R u109 Z1906 109),Z6014,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2844,(R (R Z7459 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z298,Z4404,Z298,Z298⟩,⟨Z1211,(R Z5217 u22 22),Z1211,Z1211⟩,⟨(R Z2236 u108 108),(R (R Z6338 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317⟩,⟨⟨Z506,(R Z4753 u22 22),Z506,Z506⟩,⟨(R u91 Z1441 91),Z5404,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2421 109),(R Z6736 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R Z3992 u22 22),Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4942,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5638,Z1736,Z1736⟩,⟨(R Z2675 u124 124),Z7244,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z181,Z4215,Z181,Z181⟩,⟨Z1031,(R Z5089 u22 22),Z1031,Z1031⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨(R u104 Z2883 104),(R (R Z7577 u64 64) u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4527 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1307,(R Z5261 u106 106),Z1307,Z1307⟩,⟨(R u44 Z2255 44),Z6410,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3357⟩,⟨⟨(R u91 Z544 91),Z4789,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1485 93),(R Z5439 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z6805 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4968,Z932,Z932⟩,⟨Z1800,Z5739,Z1800,Z1800⟩,⟨(R Z2757 u22 22),(R (R Z7412 u16 16) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4288 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z5121,Z1091,Z1091⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6158,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7657 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4594 u106 106),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1356,Z5303,Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z6510,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩,⟨⟨(R u44 Z574 44),Z4820,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5489 u22 22) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2529 49),(R Z6873 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4096 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z5007,Z985,Z985⟩,⟨Z1847,(R Z5838 u106 106),Z1847,Z1847⟩,⟨Z2787,(R (R Z7434 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z281,(R (R Z4343 u22 22) u106 106),Z281,Z281⟩,⟨Z1169,(R Z5173 u106 106),Z1169,Z1169⟩,⟨(R u109 Z2122 109),Z6242,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3196 126)⟩,⟨⟨Z460,Z4693,Z460,Z460⟩,⟨(R u91 Z1409 91),Z5342,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6654,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3501⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4864,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R Z6979 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z4923,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5608,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2633 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z165,(R Z4163 u106 106),Z165,Z165⟩,⟨Z1009,Z5060,Z1009,Z1009⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z305,Z4432,Z305,Z305⟩,⟨Z1221,Z5225,Z1221,Z1221⟩,⟨(R Z2240 u108 108),(R Z6354 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3321⟩,⟨⟨(R Z510 u106 106),Z4762,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u91 Z1447 91),(R Z5421 u22 22),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u104 Z2469 104),(R (R Z6779 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u22 22),Z4947,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1761,(R Z5710 u106 106),Z1761,Z1761⟩,⟨(R Z2679 u124 124),(R (R Z7298 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z185,(R Z4227 u106 106),Z185,Z185⟩,⟨(R Z1038 u88 88),(R (R Z5095 u22 22) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6102,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2927 113),(R Z7637 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4536,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z5271,Z1327,Z1327⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6434,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3375⟩,⟨⟨(R u91 Z548 91),Z4795,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1490 93),(R Z5458 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R Z6820 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4061 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z957 u27 27),Z4973,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨(R u126 Z2768 126),(R (R Z7420 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z244,Z4298,Z244,Z244⟩,⟨(R Z1143 u88 88),Z5139,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6178,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u91 Z3045 91),(R (R Z7677 u64 64) u88 88),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z380,Z4602,Z380,Z380⟩,⟨(R u91 Z1388 91),(R Z5317 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2322 109),Z6546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨(R u44 Z585 44),(R Z4831 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1534 93),(R Z5499 u22 22),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5015,Z992,Z992⟩,⟨Z1854,Z5958,Z1854,Z1854⟩,⟨(R u63 Z2796 63),(R (R Z7440 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z285,(R Z4352 u22 22),Z285,Z285⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R u44 Z2152 44),Z6270,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z472,Z4734,Z472,Z472⟩,⟨Z1413,Z5367,Z1413,Z1413⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6670 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3521⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4872,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5546,Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6998,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,(R Z4930 u106 106),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5613,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2648 60),Z7209,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z173,Z4171,Z173,Z173⟩,⟨Z1017,(R Z5066 u106 106),Z1017,Z1017⟩,⟨(R Z1948 u40 40),Z6046,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2868,(R (R Z7486 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z323 u39 39),Z4452,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1260 29),Z5231,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6378,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3328⟩,⟨⟨Z519,(R Z4769 u22 22),Z519,Z519⟩,⟨Z1456,(R Z5426 u22 22),Z1456,Z1456⟩,⟨(R u49 Z2491 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,(R Z4955 u22 22),Z920,Z920⟩,⟨(R Z1787 u39 39),(R Z5718 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2694 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,Z4236,Z189,Z189⟩,⟨Z1042,Z5104,Z1042,Z1042⟩,⟨(R u103 Z2016 103),Z6118,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2946,(R (R Z7642 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z346 103),(R Z4562 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,Z5279,Z1335,Z1335⟩,⟨(R u44 Z2264 44),(R Z6454 u88 88),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3385⟩,⟨⟨(R u91 Z557 91),(R Z4803 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1496 93),(R (R Z5466 u22 22) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6826 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z967 91),Z4981,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z1826 44),Z5774,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2773,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z258,(R Z4318 u22 22),Z258,Z258⟩,⟨(R Z1147 u88 88),(R Z5150 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2069 104),Z6194,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7691,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4649 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1394 91),(R Z5322 u22 22),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2329,Z6562,Z2329,Z2329⟩,Z3467⟩,⟨⟨Z605,Z4849,Z605,Z605⟩,⟨(R u29 Z1555 29),(R Z5514 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,Z5023,Z996,Z996⟩,⟨(R u104 Z1863 104),Z5974,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2817,(R (R Z7444 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z290,Z4378,Z290,Z290⟩,⟨(R Z1198 u88 88),Z5203,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2197 44),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z478,Z4738,Z478,Z478⟩,⟨Z1427,Z5377,Z1427,Z1427⟩,⟨(R u45 Z2386 45),Z6694,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3546⟩,⟨⟨(R Z694 u16 16),Z4889,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5554,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30402 ok30402)
