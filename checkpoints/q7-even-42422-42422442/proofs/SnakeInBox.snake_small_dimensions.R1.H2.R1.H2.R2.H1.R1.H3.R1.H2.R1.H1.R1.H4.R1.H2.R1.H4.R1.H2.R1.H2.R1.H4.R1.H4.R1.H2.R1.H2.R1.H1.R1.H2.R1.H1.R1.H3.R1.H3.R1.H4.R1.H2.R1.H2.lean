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
private def s27023 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878296496611885096) (lf 90117) (lf 90117)) (node (lf 11745468587) (lf 7896026213243641315372) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 1130522267685158992) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484269) (lf 130855037943876) (lf 16980484269) (lf 16980484269))) (node (node (lf 13490266249) (lf 1008905283517022260) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843409) (lf 7969885227341442498568) (lf 1843409) (lf 1843409)) (node (lf 7986683961) (lf 1153051260938453072) (lf 7986683961) (lf 7986683961))) (node (node (lf 5838725143) (lf 1135019269370642508) (lf 5838725143) (lf 5838725143)) (node (lf 11584834534455200006170) (lf 963882476215320652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778323) (lf 7305739397988488773654) (lf 778323) (lf 778323)) (lf 3440941)) (node (node (lf 1368227) (lf 9298059819944828796958) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 2056224) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1044949469739221024) (lf 7852597349) (lf 7852597349)) (lf 3195235))) (node (node (node (lf 1597587) (lf 1008913530189774888) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 963864884029276204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053954476615417994) (lf 1130534364192292972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960209) (lf 17181638744) (lf 16040960209) (lf 16040960209))) (node (node (lf 1417357) (lf 1008906383028650038) (lf 1417357) (lf 1417357)) (node (lf 135802102669491) (lf 1135006070466002996) (lf 135802102669491) (lf 135802102669491)) (node (lf 118761350267028) (lf 91268994875406) (lf 118761350267028) (lf 118761350267028)) (lf 14020088509751603462204)) (node (node (lf 1543675913) (lf 7379454321087469649950) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 1130504670667014152) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 11006148640) (lf 6510338127) (lf 6510338127)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 8264925063722461151272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1130522264866586662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 1008900885470511148) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 7896026214343152943150) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 7305586267904576503816) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 9076689898154307928120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 963875879145463872) (lf 11745353871) (lf 11745353871)) (node (lf 3825655861) (lf 8265060179407863906358) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 972858889278324756) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 5972959241) (lf 7084333437505344225310) (lf 5972959241) (lf 5972959241)) (node (lf 4362592287) (lf 1130533258238197772) (lf 4362592287) (lf 4362592287)) (node (lf 106389051217826615441096736) (lf 14496235552) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3457353)) (node (node (lf 8486285992611741450374) (lf 900812289685913640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 16509747227) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560181053094384680996) (lf 16577847527) (lf 16577847527)) (lf 3441023))) (node (node (node (lf 13355786375) (lf 1008913530592428078) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 8265060175009817395246) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 108860778528776) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 8560226106682844512324) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 466985) (lf 9298077853035035983936) (lf 466985) (lf 466985)) (node (lf 6510288983) (lf 936831191234117654) (lf 6510288983) (lf 6510288983)) (lf 3375385)) (node (node (lf 86441664369572614550798358) (lf 7379517371482252951582) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238779568160) (lf 1130522263658627092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 140749836845088) (lf 1925349) (lf 1925349)) (lf 3424599)) (node (node (lf 92919941079177) (lf 7527055302971760164908) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 1130522266879852612) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 9076734924254977064998) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 900806791725080606)))) (node (node (node (node (lf 1106053) (lf 864783498371137576) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 7527136367765052981292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1130537660848177232) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 1135006070465912884) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 9298023803242437673012) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 8560226073697495678984) (lf 1728659) (lf 1728659)) (lf 7047159865)) (node (node (lf 118208171532435) (lf 123158389325902) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 9298122895628379537484) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 9076626829067826954262) (lf 1827027) (lf 1827027)) (lf 3375413)) (node (node (lf 29140078370853) (lf 9298077834343338311710) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 138002668584992) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1044953867785797664) (lf 7315693637) (lf 7315693637)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 810742501865848876) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 9298122878036193493036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 1130538762775740532) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919785) (lf 17181802604) (lf 17248919785) (lf 17248919785))) (node (node (lf 13758734477) (lf 1135014320695902262) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 135249460641806) (lf 65426915254343) (lf 65426915254343)) (lf 1153060609606910140)) (node (node (lf 3825475607) (lf 6420241643651337650206) (lf 3825475607) (lf 3825475607)) (node (lf 12953559213) (lf 1130522262853320712) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1044925280483049504) (lf 6376054815) (lf 6376054815)) (lf 3473729)) (node (node (lf 88859811120682653817520134) (lf 7379508369780556333096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 1130537658029604902) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 114360215797796) (lf 7047274567) (lf 7047274567)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 1135014320024813612) (lf 1006706695) (lf 1006706695)) (node (lf 3557187603) (lf 7527136368864564609070) (lf 3557187603) (lf 3557187603)) (node (lf 1062963875027697804) (lf 882780298318970888) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7852564533) (lf 9076734934150581715000) (lf 7852564533) (lf 7852564533))) (node (node (lf 9597722761) (lf 1008913531800387648) (lf 9597722761) (lf 9597722761)) (node (lf 4362543159) (lf 1135007169977630774) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 118757188632596) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)) (node (node (lf 10330573028833030750228) (lf 7895990176750040891422) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 516151) (lf 140754333827084) (lf 516151) (lf 516151)) (node (lf 12986944727638820388896) (lf 16375513120) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457357)) (node (node (lf 31338833174565) (lf 918826688195428392) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1130512370469748792) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1153040262869221412) (lf 16577781927) (lf 16577781927)) (lf 756694358199435294))) (node (node (node (lf 11208417415) (lf 864790088998453300) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 1135002771931119662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513254010252525640) (lf 130851011411976) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 135805189939383) (lf 1153055658179723332) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220629) (lf 112155421147171) (lf 1220629) (lf 1220629)) (node (lf 106115288703145) (lf 8265105220901695832128) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288969) (lf 6125057705276382412822) (lf 6510288969) (lf 6510288969)) (lf 3359007)) (node (node (lf 122056462221454) (lf 8264961087021922041886) (lf 122056462221454) (lf 122056462221454)) (node (lf 1441187619047669792) (lf 1130538756333289492) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925351) (lf 1044942872669356064) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 128104447402121) (lf 6715425585324827770924) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 1130537660042870852) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 118759604551736) (lf 15906726059) (lf 15906726059)) (lf 86866653634590)))) (node (node (node (node (lf 1597573) (lf 918826693899681832) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 9298023798844391161900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443769540) (lf 1130533263338471512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 118761215164496) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797121270128132100) (lf 900827140072210486) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424633258023) (lf 8265042163909842763828) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564352197) (lf 828739301008474124) (lf 14564352197) (lf 14564352197)) (lf 2072827)) (node (node (lf 118209782210711) (lf 138551552344142) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 9298167937122211463254) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 8560181045397803286550) (lf 2056403) (lf 2056403)) (lf 3522869)) (node (node (lf 55528894275589) (lf 8265105202209998159902) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940561512800755778) (lf 17181925408) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443580645) (lf 1108004263508508704) (lf 16443580645) (lf 16443580645)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 864785690951942188) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 7527082325669036064814) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 6789068426640514777096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723298000) (lf 17181884534) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 25840603750407) (lf 918839888039215168) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 8781478919489890746382) (lf 65426780905495) (lf 65426780905495)) (lf 210014640521278)) (node (node (lf 5973155863) (lf 7379472335485979164702) (lf 5973155863) (lf 5973155863)) (node (lf 1548469) (lf 1130537656016338952) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 1107975676205760544) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 127005338443943) (lf 7379517376979811090472) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 16845930564) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 130852890460196) (lf 7449927719) (lf 7449927719)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 864786796906020910) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 9298023799943902789678) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 1071931485487104008) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 1153040264211398712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9530605704) (lf 918844280247222339) (lf 9530605704) (lf 9530605704)) (node (lf 4362543157) (lf 7527172407557188288576) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 7305793440084505690132) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 12684796045) (lf 7084360459103108497438) (lf 12684796045) (lf 12684796045)) (node (lf 12953575607) (lf 1130534357884059662) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 891813885987192864) (lf 141302345441489) (lf 141302345441489)) (lf 3178833)) (node (node (lf 57728185999399) (lf 963862685006020648) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 1130533261190987832) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 108862791794726) (lf 7047258185) (lf 7047258185)) (lf 878296495940796446))) (node (node (node (lf 1122313) (lf 918833290969448500) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 7084369478396991160372) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 7969822176946659196936) (lf 14027432137) (lf 14027432137)) (node (lf 1112522164304265398) (lf 1153035867104346182) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925139) (lf 963882481382768716) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897448) (lf 8265060189303468556360) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272279) (lf 7969732112650693017622) (lf 15101272279) (lf 15101272279)) (lf 3490079)) (node (node (lf 4362346527) (lf 864777995108745246) (lf 4362346527) (lf 4362346527)) (node (lf 106115624304824) (lf 1130512368188047382) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 936857579513495584) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 128105521160329) (lf 810742496161595436) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 1130517868967493702) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 134152767569976) (lf 68726792429613) (lf 68726792429613)) (lf 963877533244899358)))) (node (node (node (node (lf 1204363) (lf 963862685005930536) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 918828887218683948) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 1130534363923857512) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911023) (lf 127557845188696) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 963870386754863158) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 8265060178308352278580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 891790796242812942) (lf 14564237461) (lf 14564237461)) (lf 1711436585663037532)) (node (node (lf 963870386419851410) (lf 1135024762163740739) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548349) (lf 1130485978969063432) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 8560262110191096102934) (lf 8389402717) (lf 8389402717)) (lf 3506487)) (node (node (lf 6641602578041397330052) (lf 7379472340983537303592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512599404548) (lf 16845684774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 1071986461069115424) (lf 15906676933) (lf 15906676933)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 107213927071788) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 7084369475098456277038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 7969660047360073564168) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 7674737348549831868472) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 105564055650368) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 9076870019049658892302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249050817)) (node (node (lf 3825377289) (lf 8264916051025648255006) (lf 3825377289) (lf 3825377289)) (node (lf 2072765) (lf 1130494775330652172) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 12348489760) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 100617059360903) (lf 864783492666884136) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 16846225512) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 7305739405685070168100) (lf 16040927463) (lf 16040927463)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 918829992434565166) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 8265042160611307880494) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 8707601867903835865096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974963) (lf 7969885260326791331908) (lf 974963) (lf 974963))) (node (node (lf 13959807112) (lf 963880277192015939) (lf 13959807112) (lf 13959807112)) (node (lf 466997) (lf 9298059838636526469184) (lf 466997) (lf 466997)) (node (lf 9076770979996205891734) (lf 738672804677025814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449)) (node (node (lf 1540236) (lf 7896017198347805163550) (lf 1540236) (lf 1540236)) (node (lf 12819292319) (lf 16845537300) (lf 12819292319) (lf 12819292319)) (node (lf 140752589619408) (lf 1062950674377408544) (lf 140752589619408) (lf 140752589619408)) (lf 3293523)) (node (node (lf 57727112224777) (lf 9298122875837170237480) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 140754334187576) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 134151559610406) (lf 15638257833) (lf 15638257833)) (lf 819744752982736926))) (node (node (node (lf 11342520455) (lf 963869287243235380) (lf 11342520455) (lf 11342520455)) (node (lf 103915996881045) (lf 7896026217641687826484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712333) (lf 7969876220142187741192) (lf 1712333) (lf 1712333)) (node (lf 7986913369) (lf 9076843028238220197958) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 1008918473160097859) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 1135017065582280776) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 114359276273686) (lf 123159866687688) (lf 123159866687688)) (lf 3309863)) (node (node (lf 303139) (lf 7527172388865490616350) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 1130537656955863062) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 1098987168514752544) (lf 1990819) (lf 1990819)) (lf 3490145)) (node (node (lf 1044936279962468488) (lf 7084369473998944649260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906183) (lf 1130534361642156102) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726061) (lf 114362363281476) (lf 15906726061) (lf 15906726061)) (lf 1134996726899245086))))) (node (node (node (node (node (lf 548869) (lf 783718705078321192) (lf 548869) (lf 548869)) (node (lf 15772000427) (lf 8264961094718503436332) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1130531063778312272) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 17181474884) (lf 15906480301) (lf 15906480301))) (node (node (lf 900812293645844612) (lf 1008905279020490804) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002839869819446395028) (lf 864790089736650804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12470512451469747699730) (lf 8560181037701221892104) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852597337) (lf 1153055658985029712) (lf 7852597337) (lf 7852597337))) (node (node (lf 5838921751) (lf 117653516173379) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 1008918473160114252) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 7674674279463350894614) (lf 778267) (lf 778267)) (lf 3457325)) (node (node (lf 1400995) (lf 918821190637289502) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 138001057775648) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1071971067906097184) (lf 7047258181) (lf 7047258181)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 1134999476013858856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 1008900880974069804) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 1130537662727225452) (lf 1679437) (lf 1679437)) (node (lf 17248936169) (lf 129757942218856) (lf 17248936169) (lf 17248936169))) (node (node (lf 1679501) (lf 1008906378532118582) (lf 1679501) (lf 1679501)) (node (lf 105015777091751) (lf 8265105214304626065460) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154915823764) (lf 108861181181966) (lf 134154915823764) (lf 134154915823764)) (lf 141304224719085)) (node (node (lf 3825393685) (lf 756691604051656734) (lf 3825393685) (lf 3825393685)) (node (lf 8389107765) (lf 1130511267736879112) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 828752495148040224) (lf 794719) (lf 794719)) (lf 3375425)) (node (node (lf 1368103) (lf 9297942731852075089960) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1130531060959739942) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 101166076067876) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1008900880973979692) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 8264961095818015064110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 8781325793804024987656) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 1153030368606601272) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 963877535526600768) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 9298077847537477845046) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 90169885884436) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 5973155873) (lf 7379481342685233922078) (lf 5973155873) (lf 5973155873)) (node (lf 532543) (lf 1130534357749841932) (lf 532543) (lf 532543)) (node (lf 12986944728738600517664) (lf 15570108448) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490121)) (node (node (lf 8486322021408760414342) (lf 7896107275837910876200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 16846340214) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 8781541981979301953572) (lf 16040911047) (lf 16040911047)) (lf 3473791))) (node (node (node (lf 10134610055) (lf 1135002774548742190) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 9298077843139431333934) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 114358336749576) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896983) (lf 1153035866970128452) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 1135017068199903304) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 963875879145553984) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 972859988789952534) (lf 6510288983) (lf 6510288983)) (lf 3424537)) (node (node (lf 86441664369572614550798350) (lf 7527091324072197799966) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1441187619047702584) (lf 1130531059751780372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 891820483057057824) (lf 1990885) (lf 1990885)) (lf 3490135)) (node (node (lf 128104447402149) (lf 783720898397323308) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333810761) (lf 1130531062973005892) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939)) (lf 900827138461597726)))) (node (node (node (node (lf 1138821) (lf 900812289282998307) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 864785691690139692) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 1130538760359821392) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960527) (lf 129755660517446) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 7527172400960118521908) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1153035862943596552) (lf 16309215443) (lf 16309215443)) (lf 1693418338862694456)) (node (node (lf 118209782145171) (lf 138546787237923) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 9298167931624653324364) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1153022669743390742) (lf 1827019) (lf 1827019)) (lf 3391797)) (node (node (lf 55528357437477) (lf 963857187447881758) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 138004279394336) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1062968266563715104) (lf 7315693605) (lf 7315693605)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 878300894926897196) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 140754334695542) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906709713) (lf 135255903092846) (lf 15906709713) (lf 15906709713))) (node (node (lf 1171471) (lf 900825489529700416) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 7527136373262611120182) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 7305739393590442262542) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 5972959255) (lf 6641602572536254922782) (lf 5972959255) (lf 5972959255)) (node (lf 1581245) (lf 1130531058946473992) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 1062939679260966944) (lf 778319) (lf 778319)) (lf 3506497)) (node (node (lf 88859811120685952352403462) (lf 8264952085320225423400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 1130538757541249062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 118758262374436) (lf 7047274535) (lf 7047274535)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 810743601377476654) (lf 2617319431) (lf 2617319431)) (node (lf 7717953587) (lf 864786791201767470) (lf 7717953587) (lf 7717953587)) (node (lf 1062963875027648652) (lf 891787497707929608) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980549875) (lf 1153035866164822072) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026924173) (lf 1135012670153392192) (lf 14026924173) (lf 14026924173)) (node (lf 3825655849) (lf 8265105215404137693238) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 134150351650836) (lf 135804116164807) (lf 135804116164807)) (lf 3416479)) (node (node (lf 10330573028832359645192) (lf 8264925058224903012382) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4228243487) (lf 16845488142) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 16509747232) (lf 123710025179345) (lf 123710025179345)) (lf 3490125)) (node (node (lf 22542605918217) (lf 7896125290236420390952) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 1130517868027969592) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 9076843009546522525732) (lf 15503777959) (lf 15503777959)) (lf 878294296917508126))) (node (node (node (lf 13355901063) (lf 878307492533633076) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593222676) (lf 8265105211006091182126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256791076936) (lf 17180983304) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 135805928259798) (lf 7969930297422576746566) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3556941829) (lf 112161125417036) (lf 3556941829) (lf 3556941829)) (node (lf 864792845495992488) (lf 9298122889031309770816) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288969) (lf 90170020102166) (lf 6510288969) (lf 6510288969)) (lf 3408159)) (node (node (lf 122058542669974) (lf 9297978755151535980574) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441187618913452064) (lf 16845553686) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990887) (lf 1071964470836232224) (lf 1990887) (lf 1990887)) (lf 3490139)) (node (node (lf 101716168319113) (lf 7084360466799689891884) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 1130538759554515012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 127555697705016) (lf 16040943819) (lf 16040943819)) (lf 107212987547678)))) (node (node (node (node (lf 1204359) (lf 918841537642201128) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059428) (lf 7896107278036934131756) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 1130537661385048152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449731119) (lf 127557308317776) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155211) (lf 918834384642531382) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 9298059832039456702516) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352149) (lf 140746883858444) (lf 14564352149) (lf 14564352149)) (lf 2056435)) (node (node (lf 118209782145159) (lf 1008923970718318659) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 7969930271034297679894) (lf 2056395) (lf 2056395)) (lf 3359031)) (node (node (lf 99517413531813) (lf 9298122870339612098590) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 16845668388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241477) (lf 140751984590880) (lf 15638241477) (lf 15638241477)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 878307491996762156) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 7896017207143898185774) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 7231790284410349322248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753462198480) (lf 7305793459875714990136) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 43433863667727) (lf 918839882200670272) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 7969885230639977381902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014103650366)) (node (node (lf 2214764553) (lf 7527046288075924013086) (lf 2214764553) (lf 2214764553)) (node (lf 16980091061) (lf 1130538755527983112) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 140748494503968) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 100616656707719) (lf 819747496393097256) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 16845946950) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 134151425392676) (lf 7986798663) (lf 7986798663)) (lf 3441021))) (node (node (node (lf 4764852231) (lf 900815587817930787) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 7527172397661583638574) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 1098953083653980168) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549813) (lf 1153055657374416952) (lf 16980549813) (lf 16980549813))) (node (node (lf 114358739894408) (lf 918844288233209928) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543157) (lf 900825483825446976) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 7674728321559367811092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3383707)) (node (node (lf 12617678988) (lf 7379508364282998194206) (lf 12617678988) (lf 12617678988)) (node (lf 12953575599) (lf 1130485979774369812) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 936849882931986464) (lf 123709958062288) (lf 123709958062288)) (lf 3211601)) (node (node (lf 57727112241161) (lf 1008898681950814248) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1130534360702631992) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047028777) (lf 114360350015526) (lf 7047028777) (lf 7047028777)) (lf 783715955963707422))) (node (node (node (lf 4899020805) (lf 918833285130903604) (lf 4899020805) (lf 4899020805)) (node (lf 101716973625493) (lf 7379517383576880857140) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 8781478916191355863048) (lf 14027432137) (lf 14027432137)) (node (lf 135805122822326) (lf 8560262136579375169606) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12147925125) (lf 963882476215304259) (lf 12147925125) (lf 12147925125)) (node (lf 105565532881064) (lf 9298077857433082495048) (lf 105565532881064) (lf 105565532881064)) (node (lf 14564384969) (lf 8560027923010472411158) (lf 14564384969) (lf 14564384969)) (lf 3522847)) (node (node (lf 6509830175) (lf 7896071241543333707806) (lf 6509830175) (lf 6509830175)) (node (lf 1153027620231151800) (lf 1130517865746268182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 972886377069330464) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 828755251310133384) (lf 7896017206044386557996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 1130522267014070342) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 135252279214136) (lf 68726792233005) (lf 68726792233005)) (lf 1008895937332641822)))) (node (node (node (node (lf 1335435) (lf 963877533915988008) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 7896125292435443646508) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1130537662458789992) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877742) (lf 129756868477016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155205) (lf 963870381587324982) (lf 1155205) (lf 1155205)) (node (lf 93696104703966975552176150) (lf 9298077846437966217268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449493) (lf 1071934784021987342) (lf 16443449493) (lf 16443449493)) (lf 1711436585663037500)) (node (node (lf 963870385950048390) (lf 1135030262339436640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 137997836353544) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9076770944255903072278) (lf 8389369933) (lf 8389369933)) (lf 3359035)) (node (node (lf 8412526040113757855906) (lf 7895981175048344272936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758963909) (lf 1130504672680280102) (lf 13758963909) (lf 13758963909)) (node (lf 15906676901) (lf 140753326932000) (lf 15906676901) (lf 15906676901)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 7379517380278345973806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 6051207670890045292552) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 7969885253729721565240) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 105558351306816) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 9298059833138968330294) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9932374036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224555201)) (node (node (lf 5972860937) (lf 9297933719155262193694) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 16845471756) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 13153894432) (lf 53332555735073) (lf 53332555735073)) (lf 3211591)) (node (node (lf 127005875364007) (lf 8265006128515753967656) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 16846258284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 8560118002699601379364) (lf 16577798375) (lf 16577798375)) (lf 3359103))) (node (node (node (lf 9597689991) (lf 1008901980485435427) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 9298059828740921819182) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 91268592222216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974951) (lf 8560181070686570725444) (lf 974951) (lf 974951))) (node (node (lf 13959790728) (lf 963880284506996808) (lf 13959790728) (lf 13959790728)) (node (lf 4362543145) (lf 918839882334961728) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061472918) (lf 10066591766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217)) (node (node (lf 12617678988) (lf 8264952079822667284510) (lf 12617678988) (lf 12617678988)) (node (lf 12819226783) (lf 1130504671472320532) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1071957873766367264) (lf 843877) (lf 843877)) (lf 3342675)) (node (node (lf 57728185999369) (lf 9298167911833444024360) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 1130512371275055172) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 135251071254566) (lf 128108608430249) (lf 128108608430249)) (lf 864780749256523806))) (node (node (node (lf 13490004103) (lf 963869282075697204) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 8264961099116549947444) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 8560172030501967134728) (lf 15101206729) (lf 15101206729)) (node (lf 7986913337) (lf 8560262142076933308496) (lf 7986913337) (lf 7986913337))) (node (node (lf 2080563219) (lf 1008918479804039244) (lf 2080563219) (lf 2080563219)) (node (lf 516123) (lf 8265105225299742343240) (lf 516123) (lf 516123)) (node (lf 778333) (lf 118757322850326) (lf 778333) (lf 778333)) (lf 3326247)) (node (node (lf 319523) (lf 900806792127774750) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 1130538756467507222) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 1107994367903711264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 1044936279962452104) (lf 7379517379178834346028) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125705) (lf 1130537660177088582) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484325) (lf 118760409858116) (lf 16980484325) (lf 16980484325)) (lf 1134993975838007326))))) (node (node (node (node (node (lf 90119) (lf 810740302842593320) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 9297978762848117375020) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 1130533262801600592) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590605) (lf 114362497499206) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 1008913530995081268) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761491) (lf 1153030365385375752) (lf 1761491) (lf 1761491)) (node (lf 7852597305) (lf 9076843038133824847960) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447049751) (lf 117660831105102) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 1135019264605536332) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 7969822184643240591382) (lf 680011) (lf 680011)) (lf 3457327)) (node (node (lf 1466531) (lf 7896125284738862252062) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 138001863180320) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1107999865461932064) (lf 7047258149) (lf 7047258149)) (lf 3309923))) (node (node (node (lf 872488965) (lf 1135014319756378152) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 1135001672419491884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921869) (lf 1130537662861443182) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927441) (lf 17181769832) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758734477) (lf 1008913531129298998) (lf 13758734477) (lf 13758734477)) (node (lf 135802505339063) (lf 9298122882434240004148) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154513055892) (lf 118756785979406) (lf 134154513055892) (lf 134154513055892)) (lf 141304224653501)) (node (node (lf 5972877333) (lf 8264898036627138740254) (lf 5972877333) (lf 5972877333)) (node (lf 8389107757) (lf 1130512367248523272) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 891802890870751264) (lf 6510338079) (lf 6510338079)) (lf 3408193)) (node (node (lf 30239724216359) (lf 6715425583125804515368) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 1130533259983028262) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 107763145932836) (lf 7449944167) (lf 7449944167)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 1008913530458210348) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9297978763947629002798) (lf 1466419) (lf 1466419)) (node (lf 1062963875027697860) (lf 9127067656) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7852679221) (lf 7969930289725995352120) (lf 7852679221) (lf 7852679221))) (node (node (lf 96217938911367) (lf 1008911880586788928) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558569) (lf 963870381587415094) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 101165002326036) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 5973155849) (lf 7527055295275178770462) (lf 5973155849) (lf 5973155849)) (node (lf 4228309039) (lf 1130537656284774412) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600452128) (lf 15838576672) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375437)) (node (node (lf 8486322024707295297670) (lf 8265042157312772997160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 2097403) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1153030367264423972) (lf 16040911015) (lf 16040911015)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 963865983540903982) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 8560262135479863541828) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1135017065582231619) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974313) (lf 1008911876090347584) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 1071939182068498454) (lf 5973401673) (lf 5973401673)) (lf 3490073)) (node (node (lf 86441664369572064459407374) (lf 819741998834958366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568160) (lf 1130533258775068692) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 936856480001851424) (lf 1876163) (lf 1876163)) (lf 3539287)) (node (node (lf 101716168335497) (lf 7895990184446622285868) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852041) (lf 1130533261996294212) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 108863999754296) (lf 16040960235) (lf 16040960235)) (lf 918821190502998046)))) (node (node (node (node (lf 1204357) (lf 900812295390167080) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 7896071249239915102252) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 140754334384208) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960495) (lf 130855172161606) (lf 7449960495) (lf 7449960495))) (node (node (lf 909820592747806859) (lf 864791188510081078) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508519) (lf 900818886755680308) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 8560262102494514708488) (lf 14430134419) (lf 14430134419)) (lf 1693418338057388088)) (node (node (lf 100615985488007) (lf 138549404860494) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 1135024762163740750) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 7674737329858134196246) (lf 2056415) (lf 2056415)) (lf 3424565)) (node (node (lf 29140078338053) (lf 1008893184392675358) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 138004682096672) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1071975465952673824) (lf 7852564549) (lf 7852564549)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 878301994438541356) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 7084360467899201519662) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 666607513789169672) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248919761) (lf 135256305746036) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603750411) (lf 900825483422752832) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 864791189248278582) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 7674674275065304383502) (lf 65426915254295) (lf 65426915254295)) (lf 210014640652382)) (node (node (lf 3825393673) (lf 6715389548831227346974) (lf 3825393673) (lf 3825393673)) (node (lf 16980123837) (lf 1130533257969762312) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 1071946878649925664) (lf 6375989279) (lf 6375989279)) (lf 3522881)) (node (node (lf 100617059377319) (lf 9297969753449839362088) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 140754334040102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 127554355527716) (lf 7986864231) (lf 7986864231)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 819750800632234030) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 7896071250339426730030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806791) (lf 972852292208558088) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 8560262128882793775160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026924169) (lf 1135012667535679552) (lf 14026924169) (lf 14026924169)) (node (lf 466999) (lf 9298122883533751631926) (lf 466999) (lf 466999)) (node (lf 135804653068487) (lf 7674674278363839266836) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 10330573028833030733832) (lf 9297942726354516951070) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 516143) (lf 1130512367651176462) (lf 516143) (lf 516143)) (node (lf 141302345490649) (lf 2097184) (lf 141302345490649) (lf 141302345490649)) (lf 3359055)) (node (node (lf 57727112241189) (lf 8265060171711282511912) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 1130522266074546232) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1153055656032239652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 774708756708950046))) (node (node (node (lf 13356032135) (lf 900818892459933748) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 9298122879135705120814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791060552) (lf 7231952413996934955016) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805928259766) (lf 8560226107782356140102) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12147925139) (lf 112155421147203) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897460) (lf 9298167925027583557696) (lf 105565532897460) (lf 105565532897460)) (node (lf 794713) (lf 6789140491931134230550) (lf 794713) (lf 794713)) (lf 3440927)) (node (node (lf 122058542669966) (lf 7379562407478526738462) (lf 122058542669966) (lf 122058542669966)) (node (lf 141300197744825) (lf 1130504671606538262) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 1107993268392067104) (lf 1892547) (lf 1892547)) (lf 3539291)) (node (node (lf 128105521160357) (lf 7379508371979579588652) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527523827993837576) (lf 140750642249755) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 129754720993336) (lf 1941613) (lf 1941613)) (lf 963859941058854942)))) (node (node (node (node (lf 1335431) (lf 92369916117032) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 8265042159511796252716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 1130538760896692312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503516619794991923246) (lf 129756331606096) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11610988683) (lf 918841538581725238) (lf 11610988683) (lf 11610988683)) (node (lf 93694038668630720082395158) (lf 918833285265195060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14161584277) (lf 90169349013516) (lf 14161584277) (lf 14161584277)) (lf 2056427)) (node (node (lf 819742003734659206) (lf 1008923977362178134) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (node (lf 137453853360330) (lf 9076734915458884042774) (lf 137453853360330) (lf 137453853360330)) (lf 3408183)) (node (node (lf 95119098552453) (lf 9298167906335885885470) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 1130504672546062372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1099005860212703264) (lf 15638241445) (lf 15638241445)) (lf 3211631))) (node (node (node (lf 10000343173) (lf 900827139401121836) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 8264952088618760306734) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 7305577260705321746440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753462165712) (lf 8560172056890246201400) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9961593097067773902854) (lf 918841539252813888) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9076626847213796245654) (lf 900819986267308086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 8707754993589701623822) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1720439936224313406)) (node (node (lf 3825475605) (lf 774706002561171486) (lf 3825475605) (lf 3825475605)) (node (lf 1548461) (lf 140754333794312) (lf 1548461) (lf 1548461)) (node (lf 14967038111) (lf 11140382752) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 127005875314855) (lf 7896026211044618059816) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 16846028880) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 135250937036836) (lf 7986798631) (lf 7986798631)) (lf 3473789))) (node (node (node (lf 2617434119) (lf 900815593925050414) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 900815588220796974) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 140746615422984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513980596) (lf 1153056756886061112) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 114358739894408) (lf 109962102161480) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825639465) (lf 7896107289032050409536) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 7674737328758622568468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 1212556) (lf 7527082316872943042590) (lf 1212556) (lf 1212556)) (node (lf 12953575583) (lf 137998641659924) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668568) (lf 972878680487821344) (lf 140752589668568) (lf 140752589668568)) (lf 3244369)) (node (node (lf 31338833158153) (lf 1134999473396236328) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 1130537659237564472) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 118758396592166) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 810737553727979550))) (node (node (node (lf 4899282953) (lf 918841538447507508) (lf 4899282953) (lf 4899282953)) (node (lf 134702591025317) (lf 7527091336166825705524) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 7305793433487435923464) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 8781623065464292442182) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220741) (lf 963882483530252364) (lf 1220741) (lf 1220741)) (node (lf 516157) (lf 963880277192065096) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 91269531746326) (lf 123709622509769) (lf 123709622509769)) (lf 3162407)) (node (node (lf 53330676293663) (lf 8265006123018195828766) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151800) (lf 1130531059885998102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1044943972181000224) (lf 1925283) (lf 1925283)) (lf 3440993)) (node (node (lf 1044936279962468516) (lf 8264952087519248678956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013063) (lf 1130531063107223622) (lf 119311039013063) (lf 119311039013063)) (node (lf 13429788191944845590604) (lf 17181376568) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 1008893184392585246)))) (node (node (node (node (lf 1597579) (lf 1008898686447255592) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 8265060173910305767468) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1130538761970434152) (lf 5302231115) (lf 5302231115)) (node (lf 16040960233) (lf 130856380121176) (lf 16040960233) (lf 16040960233))) (node (node (lf 11610988677) (lf 963877534855512118) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 963869282075787316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443285653) (lf 90169483231246) (lf 16443285653) (lf 16443285653)) (lf 1711436585662906428)) (node (node (lf 963870386419851398) (lf 1135030259721961539) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 9076843001849941131286) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 8264916056523206393896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 1130511269750145062) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 140753461166112) (lf 16443547845) (lf 16443547845)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 963864884029186092) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 7527091332868290822190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 8560181064089500958776) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480967) (lf 107215269249088) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558581) (lf 918834384776822838) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 828743699054985236) (lf 119311441748167) (lf 119311441748167)) (lf 17248821441)) (node (node (lf 5973155861) (lf 6641611579735509680158) (lf 5973155861) (lf 5973155861)) (node (lf 4362592311) (lf 1130504670935449612) (lf 4362592311) (lf 4362592311)) (node (lf 53332287299617) (lf 13288128544) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 6715398561535624495238) (lf 9298023796645367906344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 16846274670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 9076626836764408348708) (lf 15638257863) (lf 15638257863)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 1008901984982138926) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 918829986730311726) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 101164197019656) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 1153030369411907652) (lf 974935) (lf 974935))) (node (node (lf 5570453523) (lf 1008916278633300040) (lf 5570453523) (lf 5570453523)) (node (lf 4362543145) (lf 7896125303430559924288) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 828744798566613014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 1302559) (lf 9297969747952281223198) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1130511268542185492) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 1098979471933243424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 10920940896786378440740) (lf 6715398563727063498796) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57730333745221) (lf 1130517868833275972) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 17181229094) (lf 15638241449) (lf 15638241449)) (lf 864777994370547742))) (node (node (node (lf 11342520453) (lf 963877534721294388) (lf 11342520453) (lf 11342520453)) (node (lf 6936804533563976614036) (lf 9297978767246163886132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1153029265873731592) (lf 15101206729) (lf 15101206729)) (node (lf 7986815065) (lf 9076770976141740277840) (lf 7986815065) (lf 7986815065))) (node (node (lf 2080563207) (lf 1135019267223158860) (lf 2080563207) (lf 2080563207)) (node (lf 417835) (lf 9298122893429356281928) (lf 417835) (lf 417835)) (node (lf 761939) (lf 135249997512726) (lf 761939) (lf 761939)) (lf 3457321)) (node (node (lf 417827) (lf 7896107270340352737310) (lf 417827) (lf 417827)) (node (lf 565315) (lf 137999849668640) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 140750776483872) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 1400875) (lf 7527091331768779194412) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1130538759688732742) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 127556503011396) (lf 15906676909) (lf 15906676909)) (lf 1135014319085289502))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819747502097350696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 7379562415175108132908) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 1130534362313244752) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298226494919463764140) (lf 118760544075846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 1135006073083625524) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990867) (lf 7969930263337716285448) (lf 1990867) (lf 1990867)) (node (lf 7852466233) (lf 1153056760912593012) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615985488019) (lf 123151745400899) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 8265105227498765598796) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 8781478923887937257494) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3277107)) (node (node (lf 1351717) (lf 8265060166213724373022) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 138001997414432) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 140751447654432) (lf 7852630117) (lf 7852630117)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674252) (lf 8265105209906579554348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 1130538762373087342) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936145) (lf 135255768875116) (lf 17248936145) (lf 17248936145))) (node (node (lf 11610988677) (lf 1135007172595253302) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 9298167918430513791028) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 127552879132686) (lf 1761367) (lf 1761367)) (lf 1153060609606975676)) (node (node (lf 2214780937) (lf 9297915704756752678942) (lf 2214780937) (lf 2214780937)) (node (lf 12953559221) (lf 1130517864806744072) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 972867685371379744) (lf 778327) (lf 778327)) (lf 3440961)) (node (node (lf 88859811084653856798556166) (lf 7084360464600666636328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47833655336967) (lf 1130534359494672422) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 108862657576996) (lf 7986815079) (lf 7986815079)) (lf 3539321))) (node (node (node (lf 1105927) (lf 1135001675037114412) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 7379562416274619760686) (lf 3691421747) (lf 3691421747)) (node (lf 936861435992506508) (lf 828737101985218568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389566517) (lf 8781587028970692018232) (lf 8389566517) (lf 8389566517))) (node (node (lf 783713206178758790) (lf 1008911876090257472) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543159) (lf 1008906378532208694) (lf 4362543159) (lf 4362543159)) (node (lf 119311441649815) (lf 114359142055956) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 10330573015638220111880) (lf 783713201815928862) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 4228309023) (lf 1130538755796418572) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738332016672) (lf 15972810784) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391821)) (node (node (lf 1384489) (lf 9298059825442386935848) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1130511270958104632) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 8560262117887677497380) (lf 16577781959) (lf 16577781959)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 864790095440904244) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 1008901980485697582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396644407632502292552) (lf 129751499767816) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 135805995245751) (lf 1153040265016705092) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 945853788350218387) (lf 1135017070347386952) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719529) (lf 1135012667535769664) (lf 106115288719529) (lf 106115288719529)) (node (lf 729175) (lf 1107967979624333334) (lf 729175) (lf 729175)) (lf 3522841)) (node (node (lf 104464276177038) (lf 7896026205547059920926) (lf 104464276177038) (lf 104464276177038)) (node (lf 1441187619047702560) (lf 1130537656821645332) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876131) (lf 972885277557686304) (lf 1876131) (lf 1876131)) (lf 3359067)) (node (node (lf 128105521160359) (lf 8264925065921484406828) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 1130534361507938372) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 114361557975096) (lf 15906726091) (lf 15906726091)) (lf 918841536971112478)))) (node (node (node (node (lf 1335429) (lf 900827139132686376) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1130531064315183192) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927759) (lf 17181491270) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 900819985864613942) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 7896107282434980642868) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 9395503116) (lf 16309182611) (lf 16309182611)) (lf 1693417238545760312)) (node (node (lf 118208171532423) (lf 138546787237955) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 1135030259721961550) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 7969885235038023893014) (lf 1728715) (lf 1728715)) (lf 3473717)) (node (node (lf 55528894341157) (lf 1134993975838097438) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150469) (lf 138005084799008) (lf 55530505150469) (lf 55530505150469)) (node (lf 6778560549) (lf 1098997064119549984) (lf 6778560549) (lf 6778560549)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810447) (lf 7379508373079091216430) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 81372987424776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248886993) (lf 17181868148) (lf 17248886993) (lf 17248886993))) (node (node (lf 43432789794827) (lf 900827140743299136) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010591510958326464662) (lf 7896071254737473241142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 7969822180245194080270) (lf 65426781003847) (lf 65426781003847)) (lf 210014640652350)) (node (node (lf 5972877321) (lf 7084324430306089467934) (lf 5972877321) (lf 5972877321)) (node (lf 12685058221) (lf 1130534357481406472) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 1098968476816801824) (lf 778271) (lf 778271)) (lf 3547567)) (node (node (lf 96218610196615) (lf 7084369471799921393704) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 16845832248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 129753378816036) (lf 7449927751) (lf 7449927751)) (lf 3391869))) (node (node (node (lf 1543626759) (lf 864786790262095907) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 8265006131814288850990) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 1044909887320227848) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549861) (lf 9076770962947600744504) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026907785) (lf 1135014321366990912) (lf 14026907785) (lf 14026907785)) (node (lf 35737953542185) (lf 9298167919530025418806) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 7969822183543728963604) (lf 122609976533143) (lf 122609976533143)) (lf 3482023)) (node (node (lf 253979) (lf 6715425577628246376478) (lf 253979) (lf 253979)) (node (lf 516127) (lf 1130517865209397262) (lf 516127) (lf 516127)) (node (lf 141302345490641) (lf 882806686598234144) (lf 141302345490641) (lf 141302345490641)) (lf 3457359)) (node (node (lf 31338833174537) (lf 9298077839840896450600) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 1130531062167699512) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 101166210285606) (lf 1908841) (lf 1908841)) (lf 774706001822973982))) (node (node (node (lf 7305658333200028598407) (lf 900827139937992756) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 9298167915131978907694) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7305739390291907379208) (lf 123709085556937) (lf 123709085556937)) (node (lf 135805928128694) (lf 9076734941847163109446) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1220755) (lf 112163272900684) (lf 1220755) (lf 1220755)) (node (lf 101717040857256) (lf 918844280381472840) (lf 101717040857256) (lf 101717040857256)) (node (lf 729161) (lf 7305649325995941199894) (lf 729161) (lf 729161)) (lf 3473695)) (node (node (lf 999903581552427150) (lf 7527136360068471586846) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197728441) (lf 1130511268676403222) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 140750642249760) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 128104447385737) (lf 7527082324569524437036) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 140754334285892) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 130854232637496) (lf 68726792478765) (lf 68726792478765)) (lf 963857187447791646)))) (node (node (node (node (lf 1597575) (lf 963862690173468712) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 9298059827641410191404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262138234951729288) (lf 1130533264412213352) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 17181573200) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472331) (lf 100066497511478) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 7896125296833490157620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449541) (lf 9529720846) (lf 16443449541) (lf 16443449541)) (lf 2072701)) (node (node (lf 963857191810515078) (lf 1135024764781297750) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004373065187498) (lf 1130484879457419272) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 1153035863883120662) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 125906229469349) (lf 6420241649148895789096) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 1130537657895387172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 140753058463776) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 94568939372588) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 9297969756748374245422) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 7674512142180183867400) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753327947984) (lf 9076680890955053170744) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9961593105864873598982) (lf 105558351282211) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 8781623034677966864398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050849)) (node (node (lf 5972959253) (lf 7895981169550786134046) (lf 5972959253) (lf 5972959253)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 123160269340830) (lf 140748628738080) (lf 123160269340830) (lf 123160269340830)) (lf 3293509)) (node (node (lf 127004935774343) (lf 8264961092519480180776) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 16846094424) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 17181212708) (lf 6912794663) (lf 6912794663)) (lf 3506557))) (node (node (node (lf 4764917767) (lf 900827139535339566) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 7896107279136445759534) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 90169080578056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 7674737355146901635140) (lf 2023543) (lf 2023543))) (node (node (lf 13959807116) (lf 109964249645128) (lf 13959807116) (lf 13959807116)) (node (lf 3825639465) (lf 8265042170506912530496) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 7969885233938512265236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 1540244) (lf 810734799580200990) (lf 1540244) (lf 1540244)) (node (lf 12819292335) (lf 1130493676355878932) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 1044936275599491104) (lf 140752589668560) (lf 140752589668560)) (lf 3277139)) (node (node (lf 57728185999397) (lf 8265105207707556298792) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 1130538758749208632) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865)) (lf 810734798842003486))) (node (node (node (lf 9740205152082650513412) (lf 98966985883700) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025301) (lf 819754093462863924) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 7674728314962298044424) (lf 15101206733) (lf 15101206733)) (node (lf 7986913385) (lf 1153040265150922822) (lf 7986913385) (lf 7986913385))) (node (node (lf 1482901) (lf 1008918477656555596) (lf 1482901) (lf 1482901)) (node (lf 499739) (lf 1008916274136858696) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 101165136543766) (lf 15101272265) (lf 15101272265)) (lf 3211559)) (node (node (lf 6510092321) (lf 9298023791147809767454) (lf 6510092321) (lf 6510092321)) (node (lf 140750441922748) (lf 1130534358420930582) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1071965570347876384) (lf 1990851) (lf 1990851)) (lf 3473761)) (node (node (lf 1044928033423917192) (lf 9297969755648862617644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 1130533262130511942) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484331) (lf 108864805060676) (lf 16980484331) (lf 16980484331)) (lf 1008913529518686238)))) (node (node (node (node (lf 1335443) (lf 1008898681950724136) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 9298077842039919706156) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 140754334580840) (lf 13758980235) (lf 13758980235)) (node (lf 17248936173) (lf 135254426697816) (lf 17248936173) (lf 17248936173))) (node (node (lf 13758472325) (lf 1008906378532012067) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 1008905279020580916) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154915823812) (lf 8781388847497343172622) (lf 134154915823812) (lf 134154915823812)) (lf 1711436585126035516)) (node (node (lf 2214780949) (lf 1135030264486920288) (lf 2214780949) (lf 2214780949)) (node (lf 8389140541) (lf 16845438984) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1153056754604359702) (lf 6510338135) (lf 6510338135)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 7379481348182792060968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 1130512369261789222) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 1108019656671526944) (lf 16443547813) (lf 16443547813)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 963877534184423468) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 819750794927980590) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 6789077433839769534472) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880275) (lf 8781541992974418231352) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 963875884313002048) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813353) (lf 7896125297933001785398) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 936830091722489876) (lf 119311441748119) (lf 119311441748119)) (lf 141304157438144)) (node (node (lf 3825475593) (lf 6715398556030482104350) (lf 3825475593) (lf 3825475593)) (node (lf 4362592303) (lf 1130531059214909452) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 13959299104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 8486322024707362447522) (lf 7527172394363048755240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 16846323828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 7969885242734605287460) (lf 15638257831) (lf 15638257831)) (lf 3408255))) (node (node (node (lf 11208302727) (lf 1008901980485607470) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 7896125293534955274286) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 107761266884616) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 7969930296323065118788) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 1008916274136809539) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 8265060184905422045248) (lf 532537) (lf 532537)) (node (lf 1777753) (lf 891795194289324054) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 18144022421519) (lf 7084369466302363254814) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581121) (lf 1130512368053829652) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1107986671322202144) (lf 1892581) (lf 1892581)) (lf 3408215)) (node (node (lf 101716168335525) (lf 7084333445201925619756) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 972885277557686299) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638012073) (lf 7969930279830390702118) (lf 15638012073) (lf 15638012073)) (lf 878307491057238046))) (node (node (node (lf 13490004101) (lf 1008905279020367907) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712329) (lf 7674737322161552801800) (lf 1712329) (lf 1712329)) (node (lf 7986815033) (lf 1153040265822011472) (lf 7986815033) (lf 7986815033))) (node (node (lf 3691241495) (lf 1135019264605519939) (lf 3691241495) (lf 3691241495)) (node (lf 417819) (lf 9298167929425630068808) (lf 417819) (lf 417819)) (node (lf 761883) (lf 17181098006) (lf 761883) (lf 761883)) (lf 3391789)) (node (node (lf 1351843) (lf 8265042151815214858270) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 262171) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 972891874627551264) (lf 7315726437) (lf 7315726437)) (lf 3162467)) (node (node (lf 3154485291) (lf 819749695416352812) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013061) (lf 140754334302278) (lf 119311039013061) (lf 119311039013061)) (node (lf 16980484301) (lf 129755526299716) (lf 16980484301) (lf 16980484301)) (lf 774711505823563816))))))
set_option maxRecDepth 524288 in
private def p27023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17240df4fa383023e8a7f5c37f1fd53b960368ee4872f0df41cb41a982f606a27d8c17b0b563ec276ec1811db93fae25583ae9dbb0a9c76e4fe980ce3b9a7f3c02700ed3f9601580769f4717247d14fe38c7a1e462e4866a8db71e3c36cc76f0db201da266c6db0f221752265c4cd09953f8637d855d0e421e1a7c1c06b1f051e5624985148f030e1c03584d10779185630a855d0f2a1eac3c04fdf8b7a0eee1c3806107753f7601a80828e371ef438d83009fb712240734fd986aa059a7ebc63d0cd93f561c385bd07fa0eea7e9c1811db93f4619482209f9f14d47e6c35502d93f2e01a803302a93f26041803502a93f1e7b1811b1f8b0d641524fc38a1e142c2694fc18656054a7dfc31104713ef62bd82070c2e08fa7ddc5e11f73158c3354fb786a20abc18283709f6b16fc0f48f5588123d527d9c2ab02353ec614581a89f530e1401f8fa89f5f09dc1794f838b7a0e1c1fc8f829f5b122428a4fab8ade008a261c4c30e7d3ea622183a08997132c28a4fa7809a3e527d2c7ab0f0215720e1c18103850fc62de83f11eab164c2f045b582f6012c2da8f549f470aa40e14fa186fa00ac1cb4f9f840e0c5a7cec02b09b53e6e0bd85b5052606a27ccc63d0cd53e5e0bd85b703513c3e2df8f0e9f2b0dfc2d984a9075d3e4e253866e9f231ccc39d44c38ede1be225fc4c3097e14527c7cf350f11136e1be858d072d136626c850909b53bbe0368eee9f1b121426b4f7d85263df27c5c5b309620eba7c4c76f0db13e1e02e8082856f171c03083bc856b0ad418582b69f0b16442f04f7d82f63df236fc79b0dbd3e0e26383bc9f03003400481149eff002408b4f7d8b5601540d443b7870e0eda143c06707750a0e143830505053dee29885529dbb01b476e49eb99822a2419289ea99830c7c18d831d13ed32f608e8cbd0276355208ec139028a330208cc11d002604627bcc17f007a06627bbc3410a4a3c6a7bac4f70aa53dce35b85569ee308547b7c7b50e071e643814f6d8b42068224ac4950a293dae31e86549ed318f42ce86549ecf0c0c152c53302d90a8615282a1062d3d961ab82ae9ec7037c08b47918e421e427b0c0f7050119ce34886be8cdf19bc2b586729d533aa428a4f5f81de055a38fc7c706021cbc38f4f5d85321f0438bc7a30e2d123e24780ef09453d6e24e81569eb319b433582ad09a93d5e2998552890f121c32047a9809a1ea27aac28d03513d4e1a983709ea300542bd4f4f8b6e0eb61bf83ac9e9b0dfc02c83ae9e9706042e2857a9e931bd436a4f478106016c06b4f458dea1e227a1cf350ea11ea61bf83ad0e7301dc39c87a90da93d065df8f3f8cee2f0a79ec67718153cee1f383cd1649097e5ea825f16cd18fe2bd86930c7e145279cc2cd05be2aa23d7c33f06c51b2e3d786cb0ee6150a3d0c7b30d161b3636687a09e6f0c7c34d439586fa0e521d4c37f07513cd63d487389e6734846a181cd1a693cc614689b09e5f0c8c34d4f2d86fa160c1ec83949e57194c3534f29883a145c2184f1b9e36150a793c39b088d3c960a7834701fe0582791c14f069602cc0b14f09867e3c22790c64f0c9615ea78fc65d0d593c7619285f30d3d3c6e1b38f198ef21dec39546c5896e1d84376437b82fe00dc2cf827503d6067a1bcc37b06060de2361c0070d8a1b0a78bc5eb08410efe03583be9e2b1514789c6b31e233a443b846e38f461b8a1dfc38709a2171c1df4f0f83020a9c0f381c29df70e1c77d4eff855a3bfa338c5c70c7a0aac3384f0d84ae0c5a785c24f05613c2618f83669e0f006408b4f0581be046a781c20104413c062d0804507411cde3b787369dff18f43384efd8b7a3bda77dc4c707ea0ef2070c0e1062d3be6262867087730e1c1dc4ef7870e0eea77ac5c30b9608ea777c3871de91ba677786e89d43182411f46ef8d9e1bba3a7cea10e9d3bd62e583ba9de717240e141c583020712778c0df022911be23785529ddf1ef43b84eed81ea03bc0114eeb840208fa774c5c71dcf0e1c1df4ee5870e172c1df4ee38302172c0e24ee186560dda76fc46f088d1d3619683768e231ef43a646d18da21c42354c6910d511cce3d587329dbb172c0e1475d8f7a1d72367c6cf0e9d1bfe3d886fe9db73a643b947638ef61d8a3b0c6cd0ec13b6619581589daf1ccc3d5878a9dab0ce40ac4ed386860d345234ed18c8e0c8c34e4ecf85763b3619583709d973a443584ec98e1a1e8c3d94ec7840208ea6cfc6470cbe367a762c0f702ad3b0e76186830d0a3552761cd570d0e36226c7cd5d1b1e1a246ca4ec18312348a3ddc5c10cd91b4e36987bb0d653afe3588ebd9d221eb275dc32906e13ae615c831104853ade0c18185062d3ace75983649d6b08041134eb386d61aca758cea306c93abe75183629d5b0bb469c419383260cbc1104eab863e0c7450b4ea981ca05aa385c7b10e153a9e1c4838b0a293a96169864706c61a6c751ce990e491bd63d486f48eff1f1c1b1872d8da21cb2360c6c10efe1572750c7990f851c16359823384661f0c3cc87049d3f14bc3594e9d81be008a74dc48509453a663d887ae9d2f1c8c74ac7bd0dd13a4e3e286f18ef61bc2748c7bd0f753a3e1b8830505613a361748e8b864e0dc2744c36706d71eec3de872286d302a419a815885eb0dac17a83688a93053c292834102c1151e2a484fb0a8d) (q (ReplayFast.packedGroup 6 0x368a027cdad0f36000402f83bf1b7636a41e08671089e014c2d483ad0e7a1b7c2e482ad038208ac0278cea8ce3368c33f8db4816f3fec0ab4087810e0822027c04f016d02d61aa8376800332746d08da9077e1e6c1e08001081e400c39e8755089e34843388daa80031e6c1e083bf1b52400c39e86df0e761ccc029844f1a4236b46768dab080e36940008ceb00ba1e62000cdab080e36942c183c102be02d400083968f33160c801873d0dbe1cec3998053089e1e6466183971ec600046e14ced9a421e6c1e083bf1b52400c39e8755089e19c629e846a877f1e6c1df83fd1b4d0efe3cd83bf1b560fec6d343bf8f36137c1df8cef082201846d6867d1dd236d21dfc3bf1b4e36b433e86831b6a19c46d943bf9a4a36e41df8cf3025633b2679c689025233ca05bc15f016d36e66dc8dc0a047109c7964dbfa02211a2692cd290d12348a677c4df0f360fcc6928dbf19dd3f1e18381589f6301547d84f2b86a60dd26e2c5c31dcd36ee040879a877f0efc6dd4dc382ba02d23cdc79b193933667a184688f371e6c6e28cd919d6017c3cb8f2b1b4d03c607880e699d300b47e34cd9993a37143cd8da91b86113c66c902519d133666e18da90f36371466c8f2b9b52113c8124cd9a0061cf43aa844f19b2408c27c4dc39b523cac7ac8dc31e563d643cd8dc5204a33ba81bc1291a4140d6813897d01fe2ada813c10302022582812caf50206040455a902512f53cae64e8da90f3637146de8ceb1e56409c6d38f3302be047c0958da1089e013c801873b0e7a1ccc36f80b5000236b46618dab093636cc2c08499072e3692813d035204a40da811c53908d53cae6de8dc50f363caa7fec4690baa108c8134f2b9b52408c6758d2102be369c7fe8167201e0d547954ffd838e25f40818ffd1b4140de4e18101124140d64e18103136140760f48082a00f0c0c15c4dc5a00e371406b8da9078640746d25033807240c62c983a09b8b36f46d34dc39b86188c6e2502f89320552816c50b0aad40ae2dd85e09b7f04ac6df502982ce0d641ad81bc99e30cac0ab44db805e136a66cc44f19b233c4674853d200a400a813c57d074140961ac81669b97372c6925023889e369a7ddc5bb1f7540861818156a03f16ec7cc501d8b2600cc05183a0a00f36f48038da8a03706042e281c30046095407347ab8f56368a80cc02d0b523f1c80bcf91075d405622390138a16154a808c7550e6916761d0859d0945403e29981689b97349c2558cd89b731a246dc4dc388a2113c6e14dbd80c20ee26ddcdcb1b7a19f46dd4f5980c21e1a78bc41f01193ae61ab8eb89daf0c4415c455b872a156c1d6479b9f961e6a761ced720111e6e02e8ec30f36020c0f88da28f370174041805d1b523b0c807879b07723d646d4443b811210ec78b500ba012160c017878b193f1ccc1cb479b80ba1e6c0f28da28f370ee464f8dab0f36402a64fcd210a7a04dc57b8c9f1985403e02e8da90772401a806c5a90759402e6d08da7200a3d3a804c5830ba9401e6d383cd1b5940167a1846a9ffb3d3c7fcc4c31f2d3b0e7618d209f8f10a47964f8b8b320e826e5c6811b953d667ac8da69eef0d4c7664dcb8d12372a794c09300453b0e02e8ec31e513d662278c9c9e572b4c0bb8af69e53050c6d54ec389f2327c7614f1f8d7a0de2761c1351985363e2a68514993f037c7e347bd866205623d8c44f089a327a3d5cdad03a236823d1c5c503811e6e29c84f88f3300bc1cb47978b960ef23c3c5bd07791e162e48f588f0701a47fc477b82ea3dda3bccec31b1d1dbe1c28ffc8edb0dfc7c5411d827e04723b5c6911e551da62938f1e8e5f11847944163829e058a1c8c37d07210e4e1be839287330df41cc4165829e05920b0c14f02c106ae0bd81aa875f0dfc1d741a782f6069a1d5c37f07551bce39786f28dcf1cbc37347578ef61d5a3a5c77b0ef11d0e3bd874a8e431dec3a146e58ef61b92364c7210d911c1e3b78706800f1dbc003473f8ede1cfa3a4c7990e911d063cc87408dfb1e6437e470d8f461c3238ec7b10e390c063d883008e8f1ec43a347598f7a1d62389c7bd0e251b1e3cb86c6849b1e5c12647558f361d5236ec7ab0db915763c3855c8ecf1e142ae475b8f061572283c76d0a0d1d663b385068eaf1dac283471d8ed2141a241c75b09051c1e3ac84828d8f1d5c24143018e3a0c02126c7070499001e36380068d931b2400350038b6e016422783aca003170c1db4fff89e23dea7cbc0591f2d3e9e1e98fa6850f0e1c1434f6d82fe3db2243c693090d3d3e02c8f4e9e2f0e2478b4f238a5a3c8a75dc3531d753bee0358efa8c831a4c3204209830608220e0c181038106fe0c081be88430e24210454982ea15220d0c17f0341067e0bf819e833705fc0cd419d82fe06720dec18103791a9e34886a6877b0e1c1de419982fe0662355c6910d550e861c283a0855b01a415647818b8e1e02787c0691e1d3b8e0368ee29e030e147804ffd88820e827fdc2ef064e0bc27fcc181023203040de4ff78172008a7fac15d016d08a62688670844b089418382289fe701847f8c5c31ded0ade1fd8387098a0ada7d4c5991f513e8e02f81e51f451bee39086fa9f6307447d8429f853e0c5a7f7c5c10cd53d167a285d49e2b00e42038f869de7148c78a42ad83020ab47794f8f9f1e17527f6c1810552) (ReplayFast.packedGroup 6 0x1ac24bdc1050d6a24c67498164842f414436882170656055c49886bb0d4e120484f49318656055c35e848106ee15642ab83510a620464337903501ee126c498865f1a3d24c655d8ab714e619743238e86842f05cc50a832b1b922bc4297893115fe0c942f9851b0d3e1eb43d987b51d221c34381906315720d44745837115220aec1738647042e2712498c32b069e053c35c86a720d20de41bb815714b20aec13b835103fe2a4455c83210cbe03fc1238cee842f0624135826701d20bf40a9808f042d1e9e0558ea08337166c0cd46d18f4e25b436882bb126125861a88ecc92a73b2413346d18f4e25b4368893192623c7c4bf4931a0a224c44bd8981064a1e9c4b685191ca225e419585f306e20d44291869f20d62582368d051126225ec4c083250f4e25b4368896105c60b9c87290ed12a61c3432387b30d3a437c28c897912fe11d476c832b0d7a15647bc815709363732368c7a712da43ac828893112f62604192865f0da2254c19382e920ce1af44bf85191ca2148c8368978a0cf24848348943034a4322368d0670c8e091c36850ed864a0b8c872895320ce191c13550eb89da139c4bf897d0d7a4172874c2fd04cd439e0748152a1cb0b8c17390e512a543360d6823a92f71e9c4b6905112620cb44bd83211d8a254a830c59f0b361aaa728c7a712da37260518ed892f71e9c86687bf1b9225fc4b686bb065a432c4b083490cbe0ddc1a989430d5e184c4bd4dc9a19a1efc3d3896d065a414476a8ec502ae00ec1968dc912861ae48344dc992a60cb4498834d0d721aa435385970936068483084ed05b225847288dc905ce43960c48920a0c3148c83050cd8f4e25b435c90cca1c707fc10a50cd8f4e25b419686a70f4e25b419690cca1c3023c76a50cd8c861c2c3d3896d06f20aec0ab80e904ee254c13482472199437e2f9851b0d41437619c86a8a1b7146c78e50d985f209a286bc41d0865434e18e85f31d491e9e0bb897f0f4e260419c81570d6e434c35350d58a62155a869d05d093625f42738e20a13f126c2ac47a782ee25fc82887a7126141e683c8f1c8f4f12041a1831d0f4e13ec28d89791ffe028c4be81590662254c16883630e463a4484f47a786860c743d3833112a60b441b190750e491e9e1a1831d02b2028c4bc8f1d0f721cb416f83628da309a434586d10f4d17e62fe85f90af54346293909ea19f0d0c35850cd92c2432e1a88376a19338c47f68ddca18f416425b50c585ce0dc2861c77121833a4485fc52320c542f656a85291d2242ee1a7909ea17311dc2a950b7813a025401150b5849e0a023dbc50b08911d5e3ab87b69d5f3abc34e50b38cae03e415a50b18a5e418a857c363215b3a8c34f50ab883a10ba854c247212f0c8c84b50a78396375a852c1b9017e08e2851c0cf044d428635b84810ab1427e32e86b0a13b1eb4768509b8a5a02cc0b250998b36067a84bc2690e1a1ecc34e5095890a1352849c0a11da942460508152a11f197432f8ab6a11b404c224508b8f6e1d2c29f50898cbe41c48315051866a4142843c603210b029411346ef8cbe0a6222cc6ef08b13dbe7b78212a1070cb4834505f86b6417a840c34f0d6241fe7498162a0fb171c1db507b8c261aca83cc65d1d7d41de3df90759d323b423a7c6b30e9e1162839cebd0d3941c6345906f8d9a1f02836cf1d20d73af4831506986a60dda833c0e919e1419633286b0a0c70d24830c65f0d614176298905ca0bf0304152505d89e2155282dc6cd0f6541663b187c4a0af171c1dd47438e861eda82ac3511dc1414e2108514a0a302840ac404380863e2a745c35105c63a2a0ccc0410331413e1a781650d62413607c86570565412e0d68238a09316540cd5047833606642af80090381411603583b8a087165401b819c9eb30ff47ac4e9d80c63a72820c5b7034d1e6e032879a9fe3019c7f8503f8b420ffc3b7473b80ca1cea81ec71b20771c241345025807a06727c8cf911e9d1b6637c83c10db133ce02090248b1f163c67950398a6a05b264fc0410b3e09ec0cf46d780ee327c36b44cd8b520f54014858509990126012804900ed40a60ef8edc899b133403b44c1898212f428a4f8f8b4a11347c744018b2610043b7c03f0edd40960f68595200709cc0cf4ffd8b1e0e527fdc5af004a11343d44ff7849e0aca7fac593080a17827f5c28b13613f8e2e581c09fab017c0414fbd86a23a327c7cf8f07593bfe207803703de3e1a761c55f1ded372e13981529b8714242a94dc18b42067a6ddc5351f1936e61948371061a089a698c5a1033934a601b81989a4b01847ea4d238662055a679c031072d33be1808715053133b630186308f4716a41e683ad0e7a3cd43aa87891ff91e6e11b85c503891e6606f8ff71ec51cee11b87a28dbf3b0c67445e980ae3faa10dc5c91dfd00060008c9c810f086c2f480868ce300b421483be8ab7150c38e8772877f11a43a987510e663cd42ad404f849e09f2000cd210002013c7d181e5077e017c3cd83c11b5236d4029844f0b660eb439e86df0e7640a43388cea8e770a9c0de811904563fd2338c15f0962262a027c3bf1b52113c1d1800100be06043cd804f1a4619c420781e90b7e349c0e081c30d0e1a041ab8d2f1a62164431e82ad1f7a372c48246719a4634a433f86851a623f8c697404f8f36013c2078dab0286))) (q (q (ReplayFast.packedGroup 6 0x416425951d7891a14528eac31d06cd3d863298f60a3a71bb43718148a3a323dc47d8022a39f3af48cd504d8a5e0d3c74a8e912099473632b84dca3970d6415851c981d241b28e3c7c50d6947162ff86aaa3871f143789148a3830d0c1b342fd868a3a4438982fd0e3546fe0ff82109ffb109c7fe51bd8d720dca8ddc1d71bad46e628884a0a36f09dc83646c58a521b128d8d06d04ee1aaa853d1b11b5a429c63251b1a362074c0ec8da08e9f14ac3a7432f865e089413d815aa36b0b7c17089baa36731ac6ee81cb1b6d46c662b81cd18b50dd61aa8374a307195c07c9182a35f1ae430090dca3030d3c29791811ca12b2e32e8acaa35b0f1c63f51ab849e0aba8d4c16b00c605b28d3c7ad1d2241928d2cd35192e08c46a351a3963e2ebc0ed8bb8a34317642bd519f975e2e640e78b1ea33b16ec33641058a520d3c83281052301466e1a690d084df09bc18b519980ba046a8cbc7170535465602f81c2a32703fc14c4ee38a5e3c92215c51b08561a7a0dfc1bf1dc606f403484d8821f043c0b45191863e1a728c7c5030d6146360d28dcf0cbe06fc6f942fd85fa1aba8c5c6570c121ad28c4c603044941ee295907aa30f1afc6a65185a2ca1f1a8c1d15123033a4c0b0504da2a241340b05173830a45ca3d3ce510f4e44b217ec2fd045a0a5a062ce990d3d030e06280c2a2030e6c880517f81da03cc011517d86820b7c8919148a2f70e6c2254f6186623d828bcd10302d519060d282c51b9d030e061802284a7094c320517784fe0a04020819ca2eb2104422857a8dcb1b94395517384a2008a287c39b0a1e127a8b8d133050945be01f841aa2db017c0de516b87361112136c26d062d45a61398224a2cf0b7c6b051658e5a0d928b1c5df0c6145861a08162a10b0cd4842515f85be0d92287c50f088902a6054815aa2bb0804111515b8c2e18642bd4671878619c214ec3c705393d161e68f44a24f16ac89350ed82e643b2758c31f1d611ce61e987389f1f0f347c746df87b21b7a80cc3cd203142f605f90bca1af118486b50818a5e4202266c1d909991c1e1c187068d8f0e0c36344838706120a126c17d049945462979150a0cb0d248324ffd80623ff2820c05920813e761ef8f9c9ec701747b150df864a437a10dc4c904351db602b876ca2b30d541524ea5863e3a9210fc59b043d34c60228d3099df0cb4677504383de410a819c40920651e5e03687969edb01147b65157869e3a54748852f22a2058432b80f909ad43a68748210a2ab055c0ac80851dd9454e07a815aa2a30d3c358514b835a3d92832c52720c941ae29383430cba41ac8a5514f8a46150a0d8c1b10c323b1a8a6c7710a8542461979090a2970b7c17a46c58d8a05828a4c529020205823a6c6b90e99451e29986bd0aad45162a191439e221ac2825c3572095450627e84fb0686197486386b0a02f05b410b44af895e1c7210fc03d043e068214ec5a90056160c2739017072d0a6e14e82f9053544fe02e8f04a27b13bc27684e715f544ee262866e9e8b01647c741a79e8a069a89cc063018d44de0f191329ea3005c7a847a9889a1ea289ac3ef087e3c02899c03d0b36087c0ce5131839601da897c5b107b2073436f512d8a5e058a895c009018d44a68088394a24f15fc0e985d4a24b019406351239d2e0d927f1c06d1fc544863928360a22f1c0c3944ffb8a5e42c47498f248dbb0f3c7fd44038b3200e4201911681231134002c429078600b423486710ea6001436e80908f5316bc3d44739809a1ce47d3511f8ae2181a266c04d0999447602683aea23717947a55119855219b21ffc59907fe445e21f83a0a22b15a430350f18a4a43c2889c4c50565444604085df08293d267a48076a21f0d041b2510d810207da3b5c3330ed53ac628c8eb10d3d442e0c181810471442604580850a2a441e1848158a20b3b5401d906ca20704240878022a203121427984a0a1ff081411f50fd870a0e2422250d78a2e435a328c5fb0bee15ea326c64d0ca215ea87dc523217e3c442a150f986b214d4088816aa1ef106c20985bd1dcd43d61ac810d02cd43ce287850b09ad43c60b190798dd2150a368ce6119120f247364217842e05c436850138896112424c9012926306b411e452d8abe15a43038630842f085c368817321da24c45688477014614b278ec499088d24c649882170da24144503817321da0d3c2978f1d213e2b6428d905d20f22b5278ec6d1042e14bc1a79051140e05cc87684810d6e2b6428d8f1d0f5a3a44358865d1ffe2b52877c1ad05e542f603c80d8a13f0ce4353493192623b161988ec49263085c8288a0714fe0c8432186d102e643b449880a315a243bc84f8ad921be3ffc85e87aca13f43bc10b86d102e643b483686b7213d43be10b86d102e612048764931842e1b440b990ed090214b6569852d01ae3ffc0558ad5020242ec1a78930a1db05c456b42418b3e068211ec241061a08f2845c51721163c72875c5ff088942ee29490baa1cb16540d045078e5a141a864c4810aa541be0518ed4a0db0ce40ab506b86d61ac2833c0a302a940d630481a306a608ea0dfc5c9037d3b2628c8ed09d3f12340734e87865a1aa24bdc52f069e19944bd4e51869e3a7a6e6c32103120b5c1354cef8d761aa238fc65f048e1c7c3584abb835e06e41774ab78c8e425a539c68b20de) (ReplayFast.packedGroup 6 0x2f6a97bcbf1078e2f7297ac50d061e03340b64403878200dc18a8309062616841d084970502068405282270bda100c5d983cd181619fc96752f397660f44969d2d317994bb69768bb325e30f445db52ef8d122fca976cbb307821a4c1e383cd0cd600dc2af84f917622ed423b83a0a5d71dbc11352e183de2ee27d8c1ef17724b840f581e1038e3ec2974d2c916f94b9e5e4805917354b9633f867d17993ec637a8fb117314b8e5d7867f17853ec65d78fb116d619fc5e18689176e0adc2648bb3258219ba970c1eb03de1cc45dc8baf0d0a2efc3448bb7092e2ec42c18397093600bc5ac52df8b862ef296ec55f0cd54b6e34a869302fe0e142d0857aa5b319fc61352d78d1219f45eb52d58cee2f52968d2d125a719fc60a52d1892e19fc61452cf97a2100c5e552cd97ea2f8c1e48b2aa597160c2c08be8a253109c2c4912908d9069e2d581a6a38f14bc1a68f230c261bc48e352b58686146495a52c982d6085a900c2c924014b1e299835502d54b1607f8f250582474a961c02b0b120e5a960c2891f2d4afe7108e0f078a380a95ec0a308951e4e39b8792a57707246ee513185121bd47cb4029805244c27a6c5b71e9930fe638812b187d0b560c482d51b451cde39b8398a287148c8a152b989da151a8bcc35522f14ade07f834704e13a6e2788e9aa433091c7ae42f5a4320bd295ac31f229e45143b9877d1d321cb48c8867b06c94ace3d09190a5630d9478c8546a55f0af41b152ad8b7a0eda955c5471e32485a954c2d324951816302864f0d55482e18d920aa54f147c2708542a54b0d3c0b252a38cba12ea950c34d22894a2694483e107aa37da747c2e71d1d0a76026829ca52305c4948437586560dd283dc34d20f54a7e0148da8a09f14bc82750e9864243a238fc3490e3d0efe1e183be8f33018c3cc527d84e6348a8b9c33122fe45cc142439d873a49f4011529d869228e2789c5231e26150a94dc1730fbd496663c83d91919329665292591ba94a66192869ca52f41944af40c5863e031294ac66b05694a4e63181cb1ba54a461a09148a51f09442f0528d8b9615ea945c03f07410ab615684d2a51337f41e48e08a4e749c463c9273191931966328c5f078e31828a1d1430a894a1e29190cea50b151c941cf1905e949d60bf927484db429c1368bb9163e4a060e98b98a4ff0d0c77949cf8a32145c4e7527d891203c293dcc451a86074c69a527987c2397a93bc60123e149c69388e65079239ca93ac183044549ce1e38c80a4e30f541f08e58a4df166c303526d869e43c22c8c5910b2a09fa935c3330c9a1aaa8a2c5232289447e2b1911ea4cf19cc28a4859a34a34fc42c846510a909460bf9266813f027c01140f184a203c2934c5670aea181a88ac55f2229499e0c081f2a0f339ac73d83d5190d1ba6374816084e3149483c816084db09c413652658b4a17526ebd2651b9e375c0ed8c5aa4cb499463281d118b949960e981cf1bd5498e0e48d20a4c3146428b8988a4bf0c7418f8846a4bb146428b8ae0a4b7018406c52598462387292bc0a302b149562a286e902c5494e1a09251a246058a927c7e70fa2436c3fe524d89da1a32925c3430efe43428f5c17123d512de25b8ed0a133089c0209098a49334c40cd8f790895491e32186a6a48b3af434f5243848e48aa920cf790332054a91fc59f0ca948f62cd81a0857f0afc4db89ab057a26ea91dc2d905be2a1a91cc01f023548de0c2801f002a045c15c52358dfe0842919c1891375486e90d909ca4633a8c3d751798a6a45e2054c3350151454e1798df4814f0cd40539152a3930d5c901518fa39209a217ece91231e0bf2917c31f0d3d486e1918e539d22486c28190628c7b39547298fd70c7a47f231fc5c70c7d48b677186ed0e2e48a2915c1ff06420c02914c65f2325470e28d8ed0a10b180c8425193848e0b048c946a186461a828c1c34f238643428a5c357035a0d3c297914b23060ac2913c69b04bb1bfc180825d042502d619580b4a34317748d0429985820a62912c5cf00e207da911c36b2161483e911920f150d488e16982c3156147ae1a791ea84cf091c1334eb386863aca12cc69304b20c5a3d3ce951d221e9a910c31b242d487e1a890c4a437091c90d521d82fe06040fa4f5d82063d7290dc65f05f948669028722a42f0d0c90552158e463a44868437386a20b9c1b9521389560582322c6450c921572908c5bd0af5483e1648a7aa41b0d543a6520b85a60d92904c2e706f13a3e0d683551d1d3d761a486651eba4192903c255062d481674a912ca4073a54748904d06221e9a8bdc47122f5480619e83648f4f0d3c3d351ff848e1efc3e0870b0e2e1b341348299024a1a2a8fec55f0ca947ee83b90b09b8301146e042c58b22195215fc2bf14f60b3c55842bf857e0b1454351f987160e1424f4acb8cbe2b2a8fbc3530e9947d618e8212a3e714bc1a78160a3e30ccc32986aaa25b0d3c89651ef859a0b7c55851ed9de2055a8f5c3651d2e3b8a25bc4fd096d47a61d884188133081404c8f16841b083434d51e7811e439a141c5950b220a0a8f2c60923c702ac11e51e1873612828efc069047947760c18181047541fe728834f0a5e41fa7cfc6951f3d3d9611a8f64821b043408380228b8b17140e151db8c5219dc6a151b7a36e427a8ecc485094a128c2798fa8a0b3)) (q (ReplayFast.packedGroup 6 0x2d843c5429d8d2a1a4c1c3928c85032f1c5f1868517d109ee14e840316a62c8c140819703c62cac2d481df1642071c34986910d0a2cc491f827b20162c5a5a9c19703c6100c14e8b2b03be2c8496d85c925d90a060cb81e308060a7459583a303be0c2418983c71e760f445918b271652125c24c828126011e16184830f0db715441b88672853b065c0f181df053a2f3c1d186930a1a144436d8c1b0cf630743c887850992467236dc19703c6077c5e786930d2248fc13d813916c50a760cb829d25b6172436d86850d124b4236dc197053a4b6c2e481df25c22f5a14ec3d50b5201340cb81df038e0a745e3900900561b6a14ecba9032e2dc414e8b53182604b45bc867f18522da6264879096a7065c5d5827b16a52d863998fa696a70a7409c812d16c22d4c10d867f16d12eae3498691247d2dc65d48be9028a04e45b88be09753065c0ef8ba90d0a2f1a5d4c1c707aa013401586db17411e463498790974316a48044197832e2e6237cc6f917423f9c5d48f3d0cee2eaa79ec69307dd1be61c386950a2614340bf867d175618fc2cf86f88edf14341c2817f0b421a54289863f17563f9c33b8ba88df31a0c5d445b5843e036a26dc3c709b5065e2018197163d0fbe2e384c50cd5065e88e81970dea1e241f781c70b6a0f547be404980922efa1f7c1970dea1e2437b8733223a16ac2da81c70d261a4437c83ef0ede4bf42d083850d2a144c286817f1e7a16045fd8c130c7e19f461443ef87de1dbe7f392cb0ede2fa43418be09f4f160c3b7c3e11f410fbe349869125fa3e9c3b783ef17653e9e89a8bfb1b971a0c5f9476f8b420c5418485110ede128c1138ff88df3065c37a8789223a16ac2da81c7061205fc7f386f9070a16847d38f3d260240fc6e54fa78b022efa79ecf3d07ce175279ec6950a2614345f88c090c7e3cf237cc1970df23e2488e81c71f4e3f941f383e117b93f965d8804b1fc93e9e2da8fe7032e1be47c4804b223a071c7d3802b07c201da7d3c69117b62fa433b8bef17d6154489d82e70d7d065e88e85b51f4e0f9c1f483e107aa2edc7f39303032e2ec41c2817f26094c1e33b8c26a60b1a54289850d17662efc31f8f3ea6072ec45da93019eda0ffe022831506120ffa7d3c1c70b6a44747d392ff8b562ec47f38bbf0092160c3c587331f413f9e349869125f93e9e88e85b5038e000e0018f7d8b561a4c348804925fa2efa024c5810ba9000e96d85ab009606a414487890f1e3cd47c48003177a170c2e08bb3178640347be8fa716d62edc7f38b4b089e01245da903f16753f9e79a8f4d094e018c7828b8102662d62001cfe700062ed27f3c78f1f12012c03b8025167640fc5db81411701000e3c78f890f1616841c2804b0b5605ec34a85130a1a05fc7f38077000600940138b3b16b2087c5dd857f0bc63e3c7d28bb30c7e12745e18639177d3f9e1398fe716b13e4e36a8f351f263d3297ec275247d44762da81ed17713fe61398f6c96cf1a5418a830f0b863fc411c861a87ff40fc1ff8226913b04fc5c5473f8d2619ac33684a705121cfa2dac5b5080607e22dac5d902fe165490892fd175e227420186950d264b6c2bd8bb30b6a0f245b38bc306260c3c15885df0cbe22425b3c5b50792071c349866b0cda129c26482890e7e05145d0473f9ff23d322dac1c70d262e742db85b517d619ac33684a709920a245b38f97098644722dacb9d0b6e071c2da86f90e7e013432e8bef075e0f3c3178bdca5fb100c58f52fb899219aa908c6950d260e1c90852f98d2a144c2868beb17b60e1c31f52f3804a009c59b52ed8cfe2cca970c67725ca125c5ea52cf885a0e5233ac3870d2a1a4c0bf857b0b3e467497d8675098a1a4c28685110cda135a8cec12d16e9415e1ea83e117b53ec660783d51651227620181f90bb22272615c65d14812dbe5f783c9166922760bf8313061e0abc20181f90b2a2d7c34a869325b615ec0fc850d0a220e1c26e8313061e0abc2ef8b6f185622745998bfd07922faa44ec89d051a0a4c5b64c2b963a2e7c1e48b9c913b197444e4b6f8a1a14441c384dd06260c3c157889111b619945eb8bab05162dea5b3cb6716522fcc1e48be096cf2d9c59183d317b52d9e1e283df16492d7e349919c880707840f58fb107824b842018c2b20ae2d7c189830f055e143428884d50cdd2d7e01b830906260adc5af85a1092e126414081a116ce4be45e44b67856e2d7c24c849707820c5418483cd16ce4b3c5e585ed25d52d9e3428b6702462de25afcb5f078e2dbc5e3868517d2048c5b8c49b16b92d7e5e48b7102462d7c342849b17f530ae9708fb103d630ac97992fd25fe4bb433f8bc8a5db0f1c97652ff97fa0f1c5f552fd892e4b5696a8bd725f71a1461452d58cfe4b5297cc68517f530ae2018fb1078214342888c2b09ae36f2615d2e11f6207ac1848c2b25ea0f64976849902ad4bd660592f18cfe2f2a976cbeb25a719fc5e34c2b83d64b84184830f06e212043398bd90cfe30aa201cfb10782100c96992d7898e4112969c1eb1f620f04201878125c24b4c2018fb1078207ac3c092d725c1100e9708fb103d6078420192ed25e22fcc1f18bf0a5db3ec497092f507821684184876f02b1100e97692f50992126420152f597620f1c5d952ed861e0c4c97682b1227e4bcc08c840325ea4bde97b83cd07b2) (ReplayFast.packedGroup 6 0x1a54349817f01220acc2ca8b3705661654048858902de00bc074821b008e065c30e91b9072e3f9c3988bcb1e6a04e45938037081e3e1c8158b730eda302a30ec0e9101d0ace0b7804705662ee2048c16f0436011c0488c0516320acc601409182de03a48dc816f01d2086c5fa8047032e144425282b3012213cc27889bf138a11844e04091808e065c048861d0cba270c27b89d708c2274230ec65d13950e4e32e89d08123167c0cb86950d220e4c899860704161b5c60e8b470c3a024461346d7a03e2ee21c9cc17203e389a159c5a9201505be10d8bf5008e065c2888b59193e127c591816f005a10a44df8813072613cc39889cb0dea197436b82b30b521b7a36bc6950d2605fc2ca85d6856730743c8866f25822e8a0b7cb23032e2d6464f8511093e086c5fa80470d2605bc15986d70bda109c4df839109e61ccc4e5878b0cba2e8460e8fef0c611b5e0cb86d716a63f9236bc197193e16340b786d722662c5236bcbd10d0a305a2c6c197184644cc5a242b38b06163460d416f832e327c1d18b4102de2c4c36b91330b1a308a0b7ccf30b2a011c0cb850d061e0c4c288840f1dfe3f7481584dd00b60acc4e1816f1362409c3328b7a8daf011c0cb8b1322662cb4026802b0dad2d062ca8047032e1a54349817f166f109c4df88130baf175c2bd4b2384362ed258ec02d259d2c663148c0c962f18a45a44b13808e2c4c5a0802b0c3a1ea45a14b15967a2d143428b3e84e71a0c139421b8436137c77c821b09be144424f489d819e0562139c68917a9086e139821b113a2c543428bcc962b227410d8273162a09cc3c24b158d0a2f6244ecc1f1d8630746078273008e1a4c286830f113a157c33584c916ea2c54595840d16e12c560968bce913b307c7618c1d04e62f3c607821b032e1a543498b15008222742e48b691ea22dd47d8812d165522765e78047032e0c3c1898ba3113a2cac2068ff916ea0abc8118fea962b190c407c5110949086e10d8ec31771086e10d85830afe2f943168bee8437011c0cb850d061e2c543c587890e663f8410d8be91f422cc42068ff925922e3a10dc273183e011c0cb817f0b3e327c10d8b1717d62f1c5ae880f081a04e4591480f9e6a1bd434a8693101e15ec2e485c1173a2f9c7a7861320812c5e0cb8c9f008e0e5c7d3802f005a2c5c0678b36962b3f842d48047177e175410dc197193e16a41398c1f008e2c545eb8bc716b600bc1cb87311e6a2c6410d879116da129c02b83ae963316a41d18047032e0c3c18992e717360ebc0e984a7164219bc7fc82ae962b011c0cb850d061e076c0e88b15163a10347fc92e8962b065c64f8b1516662c5c10d812316312c5602381970a1a0c3c2068ff90e7f4b245c042739fce2efc60f8bc3176e3b0c5dc82731732136e34985c9223109ce7f392cb008e2eb43169009008e065c5d884db16b23f9413981990abe2c5439f8b1ea01316a4286830f0e621ccc79a878b1e9a175425381d30cde2c7c5c082ab081a4b225d6cfe70a2212947618047032e3f9413981990abe166c17782a9162a2ee459a8bad0e7f074c39f4c1f983e3f9c7618bb90cee2efa60fcec3183e4b946074c1fa0123b0c3c28c1ea047011c0cb850d061e468c2068ff916e1402633f8baea0070ac40e78f309ff300dc2068f869fcb01048014fe19df2304a7d8c40d01053cee33c8bbe9d873b0c2058511093e3be60cb8c9f23713b0e1848ec301960562761c50d061e011c5d5d01717012c5618a83092145011e1e08bab162a3be478080471d862f7679d83cf07922f7279dcb2707862c8a023cbab07823be47808047162a2c945ed83db1e762fc277cc197062a0c2477c90871a613df61e78bb49df32c540238bf51df23cee3178bfe9df32eac58a8bf51d8718bc5b74bf5832e144c223913308892fce5fa8b2517e20f945f94bf597ea2c9c1e58b2897eb0f3c1e98c00962b2c545d58047259a2cac5fa83d31f6212645b1cb6302662e2a58ac04717562c5482b8b25078e2c8a5f0cf3b164e0f545f84bab808e2ecc2ae8b1517532ed41e18bb0962b0f0437dc1971a623c0418a8309210d1576067910681cf2fd45f183c31805011e1e0804701ce065c01b806101050fbe1f18bb6808f2de402383e707d2065c1f78d310aba19fc33b92e11fce30241ff8c128abb14341c3817f0d2a144c2d0863f032e34c460a83ff18150fbe3498be1076a0fbc5f543b58cfe19dc5e38fe717d1039e0bf80471646168428683870d2a144c31f8b3307821e5c59583b501ce2c9a1dac3e31652125c121c6771661039e0cb8d310b420c54184913525d5011e1c38695062a144c349850d061e0c4c0bf837d16f2160c1f0855d053a18fc2bd85a30b86039c023806b00ce01841da8b190572090c58a8b1d16662cbc149823102f6290451f81ab0c16198c7f040e796f20f842ae83c107b22c7c0bf8387032e0c5428983130a2200dc0ce8f871fba039c01190b7011a03345da455d96f20f741f083c10b3e166c2af858306fa0a1c761804700d601b40308b19163a2ca45968b31162a16ac5b38b2f0bc608c42ae8f3d166515760bd86390526157437d81aa96f32ee43cbc17f0b2a484213dc6930b8e3be20f1cfd322261e5a0cbc27b176605fc0cb829d0b3e077c0f18bb9175e1a145df4b71a5922e2a5b0c02b20452d4e2cd8bba8807)))) (q (q (ReplayFast.packedGroup 6 0xbe5d98bc309522eda013c003000a009c2048bb8804f1bec002400380060acc0018bb302fe00142d0829d04861dbc00292db032e37040e9817f0b420a742e7802f0a1a0e1434a85130c7e090c13a826d0b46011c025802700ee3e243c780488487000c12182b396f22eca121c003176600142d083850d2a144c286817f0c7e4b8a001c3a308ba001496d85a1070a1a5434980030b7e3d2c1218419032e0014698845d19da3c02121c1d3000a4b6c00185c90d2a0e1434985a11e9616fc15991a306f6090c613867f17a5090e1bd8005092e090a1bdc26d032e305c60c91330dba2cfa159c197000a16847f28dc104ea074c00192db0b9216fc7a08b628487013413686dd1f1e16042c641d388ba09b40cb8b2d2266036a001c26d000a4b6c023819700062c7c5dd8bb9173244cc2dc8b3b177a1b74226919f1e9e33cc39e8b590eaa04ec2348bb708461014780400380062c7c2e783a3000a4b6c2e6826d032e3704023804d005e074c1218077004a2cec8998bba84871b548988f9283a709b40cb8ba5174e44cc36e8b388007090c5cc8197000a37042e7802f009a4b6c2e0826d008e009c5e1867f175e3d2400140278b9e00142d08197004e074c8998e2716ca19fc7f28bd083a700142d08197004a4bcc7f281d28487001496d85c1032e3704599867f164209d4121426d832e001469885ed062a0c241138005032e0284698409186f6024210dc44f089a2d420e9cb3f168e19fc59e40919fca128a017c071062a0c3c13691a2800b1e440e9806d0b961e5c10d8071005e11740028eef1dce106c2638b75024e2e2a002c17f0f22074c14e859f032e3f4c0028797043601c4017845d17ea011c0488427177e0acc8d182a91e7d0ace4df867708363cf45e1428189da05dc95a409182fe1e440e9829d0b3e1e5c140879103a6065c7e982a90121074e5d8802f000a011c10d87910f2e2ee45b087330f162742002cbbb03a600bc0cb91330c3a05fc3c8859b0f2e00141da8be283a72ec43c887971772086c01580710f221e5c017845d07ea106c02385831e5a1cc439986f50f16074c2069265056510360e98791043610345d285ab009606a4144865f04f6389a206c79102fe0a742cf86d687eb00bc22e8bf5008e065c4df81d38f221e5c10d817f17722eec0e9859b053a2e6210dc00504361e5c5d9421b84361e42139c4511699086e1398bb904362c7a159c3870d2a1a4c0bf859b25be15ea10dc2b3070e00bc22e8bf50d2605fc77c83f50d0619f46118c290436171c2fc43f5870e1a54289850d02fe3044609859b0cee18fc60a42b3806e065c1fa4273870e011c34a86930a2205fc13982b3081a30642e1857b0b3e127c286830f07f63fc480b8b8a87eb01841fa440d806e0e1c0cb86950d2605fc5de85c30af6167c0308bbf0d062edc1fac3fb01050ace13983870d2a1a4c0bf8b2b165e170c2bd859f166219dc3418b331e7a2ca2139c02f0c1217b422e8630805f00bc3c841e397920c3c18985bb0b7e2ff48018b9e805f1e5c5dc802f0bae078c5f3862717dd078e2eb802f03c6001415983f5164a2f2413992ee85670acc1fac3f5165e189c59a43f5808e143418783f71fe6033480b8b8c85673f9c0028b2517f6372c139c047032e14341878ff9081a4b245c341e38f22175c01782b30afe011c0cb81e31fce09cc61283f5174e449c3c5873325850fd67e982a9260d09ce34a85c30c3608ac3b69281008e1be402581a683c7175c017827307ea1b7c1fa85cf008e065c187831317a6076c3318efb03c60abc5bb89b1051e19d2331c5c725b109ce1c385d7005e1a54349817f0cc6168c2bd859f04e62f343428fe08cc7173c03891a3056615fc02386630e661e2c2ea4663870e1a54349817f177a2edc2e18f9d0af6167c5df45d7805e0acc2bf85cf008e065c2f185a50bae1e445898bb1163e2ebc8d1837d162a04b45b58663028a2eda331c3f5098e202c3c089c31f4a198c5e14b158b4a15fc023817f0f16175489381db17360a742cf8bd50d063bbc1fa8bcc96271e442eb8047163e1db45cc81d325fd27468938b988f2300145d945d7800a2ecc023850d061e175a3b6c1970a1a14442e58fd300da40a41548ef71dce0fd426b46df9dde2d9a36bcc230cee3cf471345d787ee03345d543b5876a4be2159cbbb0c5a2f12017c00517e21e5c601802f000a2fc43cb8c03070e1a54289850d02fe167c31f8fe725e9086e34a869124dd00be60486770d06302c79e8c00800b2c8c002802f0c462f12017c005176200bc2148197043644cc30f8b4884372ec40178427177500be5dc80050436011c01782b3169500be0cb873b16762e6401781d301922c7a159c44f19b205ba10dc005176200bc159821b008e065c3498bbb17722d2c2c48b1d0e761cc45cc8f3503a607447a68b1f175e129c1bd8fef1e810ace002861f1789086e029844f0ce100165de821b17ea2ec415985d71762065c89980050c3b10a459d4005976211340cb913304362fd434a86910b36181c10580050b06011c36b83950e661872002c005167d1b5e0cb9133005a2cea30ec44d008e1d4c23445d784362fd45d88631056711342ca80470d2a1a4c0bf82b3084e10a45dd819722662c5a159caef11de175a017c02f176105be029844f201902461da8bea805f086c5fa8047032e) (q (ReplayFast.packedGroup 6 0x2324762888506460b64323877f23f2137c195880b0e1a1b34134868f0d16091c32e88a5122a0d4427988e10ba64314410477f8aca15dc76286548edf1dbc19786b911911dbe19788c9065615b401080170aee02d41bb87f706a219b445281150cbe03fc68f46df81423ad2197cb17065e41443b7817105a21fdc1a18b210a3a14d448a8909243222941ac86df02b20c1c3bf907b0d6621840608ea08eff0c6c3bf46df908a247c2b98565070e008400b8011003a023c05191d10c0e146c20e86df21b61eb43da8e910e9241ec359843310c2113422880c119692c862b9856d1d4e0c3c0b689090182218430d8b158c262ef23b7c6f90ede1e5c58a4b198c521aaa58ac8e10b460cbc27c81710a6a1fda3b7c25b0022159484981a1108a0b4c1af88210312096c1798da2865f1dbc8368b15110a2c6446482d10ede0cbc86e8601002215940d08845213e126c2d188e10f2e20841798b1d8312368a58ccb15110a0cbc3b7874d016a0cec1a887f7245a229258ac76f0ed60cbe3b786f90a3a202c1c386b911920b7c1a18b15065e1c8c3938e951d222c6437186b3219e434432b865f122a229429a82e512121fdc410816102c603e4229845109b2137c0a68e0500ea11fc470432f8ede1be458a86b911920d0c16f83390ae615b42b2857706ca0c748ba80a10c020cbc3554b198686147474890cf21a2197c48a88a50a6a093c48487f7209a10fc1ab8860962b1dbc35c88c906861474442831b0eda485c48a89090e4614d421f8e951d221fdc43086b302c2058c07f860901562294498835705e6480a23dc47908f51dbe3b788c9123e202c01080170022007458991d10a362c5458bcec511092c561698647063e3b4484b87b905f24592589c389070a11e4223c0a3088d1dbe2b9856d0aca15dc3b7905122e91dbe3b788211d8a22142b985650042005c008801d041606840c48dc923a2181c36f8d2a8edf3b143b78885123e15b42b2857705ce19b432a8d9f11491dbe762888506560dc41a8876f058622924e8d1691b7126fe05187bc93633a8c88748db85d20de244ec0a302b5202e074838b070a12942b285771d8a202a3b6c3430ed9202e83686548fe30ce40ad47cb98c6317c2138c668f2f11fc20646c58cba1b123c8c3c9189d1dbe12d85650aee247c32a86471ab91db618d9215242d1bee18f8eae8df31a4475346df923e17cc42246dd88c2422a36bc3871afa16741e38d968dab0e1c5ff838517de0c241e18b6f113a303233ac0f90cae136230ecf110a7d173623088bc88f70e241c290ea880b173423d85590c3a1af42ef85cf0aa63d5c29884050fe21f7c3e5834305ba198e32e90d10f821b34273868c880b173423d85591eae154c298840506f61af40108017022e175c32e810109ce346a31fc2dd249517362d185cc83df07bc0cf461d8b4618742e6c37b0902173230ec387070a11ec20845cd9eae085a2e1c3472459168e2d1861d079617342e183851bf1170e2d1861d07a217342e183850c5e37f230ec3850b9a0e1c6fb45cd8b86168c1e283dd07ae0e1c702862f1c11170e1c38385257d168e1c285cd0b46388431785cd070a170a2ebc8c302e21fc22e6c3871c0d170e70c83c71bf5168e70883c31bf5168693883d307d20f7c72d459f878a0f4463d458d87ba320a2a7c35b02d90dee240837b0ab2361c1c38d7d170201141c4838b0a2a14cc27b88d70fc6113c274c44d20fd0dee5c08481008a0e1c1c4838507161af41bd854f0a2a14c446d84050cba35b46c284e91af50dee2408b8106f60ffc1c3838508261044828904286f70ffc35e80450a720e1c1c2837b0a9e104431486231b0635ac6cc8d2d006244a22a7c3ff008a0e1c1c4838b115e3d5c1a185150fc614742988e5111b610143e2865d0de236449098d7a86f70e1c69e8389070a0e2c2a7837b089a14542988405120a19746b6454f808a34fc274c389070a113446b84e90bda109c22288ee89d30e1c1c48385071614542a68531082210144828629076b197471340458b3e01141c38b87078e0f0c2ce8b8a808b0ed42cf8389071613a46c783870b1a167402244e987120e2c2a78514876b167c1c38d7d09d20f141da8d928b3f0dec1c38385170a35bc6b183cb07fe359a2cecd4d0c5e34fa2c6c3d7078635ca2c0c387070a16046b183cd1ad116061e183d91ae913a61c383851ade0f0c6be444187c246b221fce9120f50ed61da8b8907fe361a206c387070a44421bdc40d06f60e142a78b851d4d10361c28d64880b15b42bb866a87ff153475343f586860d921dac5510a962e44753437b870a35ba002c44d00090a8e019916e853f0a8c14f42b380be3f7213ac5850ba909b6195906884874a2463241d7865645520e9c5970d463daa022c0451b1235fc1e68d7283a31674250419789d2422a022c0451b020f446b8404587c60f2c6ba40279c26075c6f3400587863e447fe4003804e000c0228c01000a4b6c0cb8dc103a62f2c13a8c090d0619e40e841d38d021a240e8cc0b0b76300a022c197000a34c4022847f1e01011618a8309088210fc1134027800a000c0cb8d3107fe2ed2001c005032e34c4022845d0006009c2038f010106016c05280d680932fdc2268c20804f01240138091975e1a245db4077973207445d74049800600142d081970a220242023c3f31b79) (ReplayFast.packedGroup 6 0x15cc2b283b4881b206c2f68017088e0cbc010856d0aca18cc35c880b0bc21ff42d184df081a2124291853f0ee21dcc7488e9920c63b444168fbd10551036223832f0bda008431986b9002e1ff42d184df0aca15b42f0880b081a2404291853f0ee21dcc7488e9920c63b4444a8fbd10e910362b280170ada17b401086330bc217cc35c8447065e1ff42d184df1016148c29f87711d2242fc454801d85ce258200bc76f0656103440d877f002e103c8fc4017803a00442b2819d1b52111c19787df0ada0e1c00b83850826036426f86d3252607040e18f53046b08d414f46d38a46200200ec0210ae6159400e8633076b1dbc303401d888e0cbc40d86290d721f9c20780d906be20fc3ef8573003a0cac3bf883306aa0304766820905760c5c12284f3088e0cbc2b68577070a0e2c3358ec5094a03a442b84610da60ed4482485792022adc43a48338156111c197835f107e137c594817324d9206e01085730aca18d431886b90c0d1f9e3b785730aca181c1c38447065e00842768e1b0da638742268e068fbf1f7c3f380cb1db11ff646988350be6239a3f3c6910fce15cc2b286070ffa2eec369881b08a62d2a40dc02117791ff61c38bb28fcf11e43efcb130ae61a442b2860700420e1c5dd86d3176a2ecc2268bbc8ed311845da46d3922223bc2f98838888f1af422345d7879a0f9c63a427380420e1c6b88c9908a235da10dc2730436301c2298b4e84e700841c38bf904e62fc22a5cbdd17e22c941ed8bda888f101401085730aca1dbc40d8ea70a96414422381478c0e18ca022d2931b5100862b9856d028e0cbc01086bd112100863fe85d700423a9c00183150612011430486d30c3e1da411190fd0fbe20cc45a8e510fa33af486d46d38ffa175c0a3832f00423a9c2028387070a2fbc5ff8c0d078613dc45745d78ed2051c19780211d4e011434b86090ae615941a185d702e2120482884470aae1f4430387e7249e188c2f987ad0efe305c6118e910cee1aba2ebc14706f60cba010c147065e10142a685330a62008400b81170bae15b42bb866b10fa0dec28e860910ae1eb41a186d290fb1f7c080865d1a3d215e0a3832f0a6610142a580450d2e05c48288447249d175e0a3832f0a6614c42eb837a8ffb051c240832e808b051c1978405008a1ff427b88e68ffb051c19787fd080901160a3832f080a01143fec3390d6e055c24d86a6808b051c19788cf008a05c43b487fc90370c3c18483768ed3051c19785730ada417c30d46f99d4e0c2418a8003044112be6e781cd1bd5067e06380d8828f051c58986090df2202c0cf8b210ed20d6c25788848ed3229493f8ef3069e1f7a0cfc5730ada186c58986f91016051c29188c30c1215941a9826d0c46187c58b819f01821da20cfc80b070e0e1447d853f164e067a3b4c32b1ea60d4c29185650042005c0b38fcf02360aac2768cf11d163a3c29f8fe50ee236a4748876910351be658986f90ede215c41f84af89da051c2918b130c1214fc3b884af1d2214d4452891490af051c304852306861acc3e2874b02ee4ae241fc80b0ede215a0cfc5450a7e085c26f85a2828f051c58981770b9a15b42b988c31212186c06080d900e2005c010860916260d6c59584ed2072059c08d80f90f2e15940088577070a0e2c8fb8e8b033e195400084a501d2414476682bb10361da43e086e30295206e40d887d031220fa0a3cb1311862424304856d0ae6186c1ad80c109da40e429185650042005c2bb83850716059c06c80f9023601c447a85cd23ee3a2c40586550a861dd437184a501d2051a47ac3431e26145c8a088f492132cb423087eb02e62422596c909162605cc3f3490996262424595cb2b11de119446b4b2b88c2118c46949098a46230c58985390c120e1c1c284ed165239441a787c51e261bc428b890902c623bc29b844f09e610443118e7696531fac23087e6964f137c2084b23893609f2461cec5164512be30487710ee63a4438886b30d5a0bec1a188b5118622f420e84af08a92c8e3048b1308ba2c8c3138b270c422ca4779833b1dc12ca686e880a96472c9c310862708ba2c4c27685470ee63a6459490dd16452ca645a886b0a2e3b4486e88ce964f1884313845d16262c9c86e817709da22d4467852320a2422c4194b278656189c2b9856d20d2186a591c17708ba2c4c304880b24fd2c862b9856d0c352246136861a8a9f03042a74885818205b2412d2451ca1111e1c48385088d204e44285190a7e1dcc74c8891249e422c0ba883290032004409908b10492c5e19a80a102a6036c1128ecd03d63f9248fd09f093641b248acf131ca20d0c3ef49099d4e1a4440548fb8ee21dcc7488e991ca2493a470c003062a0c2411148c9a5223a5c88745818b020e1c1c28d651ae20f1c6c048a582ee4a6a36bc3850dae35ba448c8b502ea1f9a442c7fd02ea233a437c3d518ed21863a487768fef126c6c947e39e320d920cbc7f70fc61f9c3e881970ff9215e28c8517119e11ec45a4845a0ea1dca410c5ff21b9202e28c851712011fde29085250fd517362e688b48edf1ae484f864321ba1804836826d01d21d341bc80b506760d4415d91b70936168c3b7883510ae224443787e3064207fc123814f20791dbe3cb82ee865f0cbc464876f123e3b1444287f70f663b4428d8dc911f51fde3b7891f065e))) (q (q (ReplayFast.packedGroup 6 0x5e45dc8029178a157458f8b81009605045db404b88f6157458f8551099a2ecc5c084f9098e049c5b5402980060a740148585172500a602881d903520a749408b99034e1e3c7c4804b000600a45c941a78b561752028cb1f053a06a40bc81d904ea0e4c0018b9917262ef45a58585039a08c402881a687270c3c286873f000603245cc8bb517262ef459d8585039a44bc7a28bb1176600e41c9821717010e4e008805b017236f477b81091f550a760bc8bb8835305e45dc817903520fbc5da41a9976a06a41ec829c84eb2ee45da827503520f8c1ec8bb7053b2ec479e84971e8109d65dc800317262e640e685ab053a2ecc1c98f970dea1e2413a43938d260a243dd865f17850a76286830f1fe22eaa0ecc17903b214341878bb9176a2e0414e901703520f641f3806d17622c7c01c81e501050a76286830f1fe21e6c0d482a7259107660bc8393000614341878bb9176a2e4c5de829d176611341df89c103b22c7c7d18bc317024b2432f82a715690efe0018b930b0a071c0f28f8f009a2c7a14ecbbd177216941c98181053a0efc0e381e5163e0ffc5d885990c610ffe0018b93080609d21dfc50d061e3b7439f40e7a5ee039a1c9ceef03532ee40bdcbb5079a2eca0bcc011178a1a54349817b030216fc0f384db0af618a47c2857d0b26188c3178003176a2e4c5de8bbb17622efc5e181790062178c213837d0b5a0efa0bdcbc50726188c31785bd0a220ffc0bd83f11f0a127a0bdc3ff0c5207c40e38003176e2e645da8b93177a2c7c5dd85b100960f942f1858b080a1e045e184d50cbe05ec0d4888f0dee19647d244d58d261a4417282c51e7510165db812f16d50ffe7c183ff03e22e045b58127163d0ffe79e85bd07e218a47c285e10afa000c5cc8bb517762e4c5de8bc317622efc0bd85b10bc6109c018837d077f18e439b876687272f141c98bb3077e18bc1ff86230c52101423d84d5000b2e645da8bbb177a00145d844d580060c2418783130932125c78a828505720bba23dc00317251016202800317322e4c0e58b1e880b0c54187823b163e3df44cf8b1513810ffe008862f17661a5418a8693061e07c431185d90bba08ec2bd8b1f1efa235458a8854877f2f141c98bb3005f188c31785110a1a134c5db802f176a2ef41e5844d15e90e4e286851116be0e4c15584d517660e4c5af82ab0b760efc1ff82e709e219ca1ffc62f1fea2ea21dfc50d061e1cfa1c9c6930b7619aa1c5c693061e0c4c15882af0b764bea1c4c0030d260c24348831316460b121c3c9a50592269a1c2c30f0626195c1588f3081c7038c8108ea8813f0b4446440978022025c04f437b8022026c794432f85b20b7c4d342738022166c88d421b801a3dfa0ced07b1d263c8a0a3c31b25550126060835b1dd5009e74a8e910a9219d48674021863a443a00bc5350a9d0046008801700420cbc01388af02ee13b416f92b50686239c23d88d30a2e453c3be872d06ca0c748498834804f008419780110b4613bc27c80270b46005c5899051123e1b547538b2b0a3a14d440986d6804f004401085a309f20cbc00b838907161afc23d8b2b24ce0ce4836853509362294355859d0c5a1602010c011004e1adc202854d004212048288b1307fe0c3c184837b02b201240a380c902da0672024c5730aca181c010838711ae1ff40248c04828f0e1c1c2854a804f008424084050ae615948288b13123e051a008c3bf00221014207847d004218d423e8021080a0ffc187837b004e0a940cec21b0fcd009e35b84050a9a103c23e80210ae615941c48385019218c437c8edf0c0d00461df86710022005c19786bf08f611fc1c38389070a0e2c9338ed5212614740648027082218a469f847f070a09cc27688ef1ace109c6c54027802e137c69f82730b9a23bc41c83430a2e0c7478d40118ce2005c19786bf08f611fc1df8081004215b42b2838700220e242bb838b114a499c76a90930f5214d4064819d09da19ac0008e11081e3b14179880b195a39240138e471c72114c1c94671865e0efc23f867116261ea43cb840f09da39fa3cbc0210c6919c623f8017077e020401083871b3a35f46c3844d117a13b48b392b50fd60bca1dfc79710020cbc1df867108fe2c4c3d48c8b027e392a3d4c01702ee1732338c801002e0e1c1c286bf08fe0ce483684150826126c58c43bf8f2e0e1c1c2881b105635bc6be8c55005601340108d9d07820e1c1c2847f082a361c22687a90ce20efc0e781d51926109c69b8d33226e366a415c7971002206c4058017070e0e1435f847f082a18a48f8481b80420e1c1c28d4f1aa2311c6b08d5b0056013423f84151aa618a42268d59084e0efa405c01705be0b64435480189ee10123f3c0170fce22f23f5d1b712211f9e0b887ea8f2f005c3cb87df9d8a0bca3d5c5330aad1dfe05591a4802f414400b419786a2065a3b7c3531d8d1b4e6548ddb046238aa365c0a10441111e30e90be848713b429f419785c63fda00bc0171db2033c7628dc90aca1dbc223832f10161f7c753851d08ba0e1c2bb838508fe19548fc84df09f214fc29a8773032e3a6436586d30c5e090a369c447065e005c22e81730dad12be3d584af039246ea365c83511a6436c4734273804209cc226844f19351036365869e802f372400b43b589da150a00bc447065e005c595840d1c2a) (ReplayFast.packedGroup 6 0x211c92188a68f03053c39f92430f011e16297847106a20cec3df878510ca197c35a861310ed1e16238835106761e143c48029114d1e2638a92288f0b1c54914873e8f0305cc420473f82e62282288c5110c861ae484f451188e219442888dc924d114461aa835106a6144238fc6470fa914466e485790ade19b428885130be6389c323865f10c9144e32388708a23221c3fc88a710c60c840a7852f03fe1c7a238c5bb0d220c242898ec50e7e1e041b880050f0a1e24288847111fa11fc5da84611219144676285bb0d221e2444385670af219541848377177e00141b882bb0a26144493486290c5a3c9c2218737093e193427982e7122e486445347898b763b142b385790d22195439f830906ee1e045df864706e21e1428c8325000a144c288878f24d218b43c48f268f1f191c0028513177617cc438847188e245aa3c4c181030617b4934861f0d3e110c11d87ad093e212c74884f3233621e23c2c5670af21a4432a856f02fe22040a18b9703122074173866d1142197c61447818b76001428686f88e7f3b142b385790b761a4432a8651177d1cde0c0817f17722e4c0e68b988df311f47ba46f5818208e2374c17f1b6d1b966d18c5d0396373a0a1c8810c8e246a08ec11d026e05040a18c30823b047463881351871047608e8133199d1b6e09f81271a091b5e0c08015003e061408b91cb02350dae83d836b0f5d100e294810108051b5636a86d719aa0f6c66846d787920f3c66946d5986a30cc1e18c368d0b0c04890467585820b1c43345cd8d221732339c56f030215e494a467190da191c47146519052191c4234299853234e2326c8050c8e208a2fcc8f120d622c2107c20f1a41173619c8eb68b770cac75b4299830205fc9318d3484e7091c14c425786ae080411f8335062e095412b81d904e516c60d68f0a8b47167c63a459d847e4774061458ba24605822c2cd5f1aaa19f46ab45818202138c138457d86b603040b3457b8a2e05d41a085778be6136a2b9ce971e4515b618d92a88acb0b7c887455d863a492a2a0c32b02b215040ab454b82da46a4132454989f6058a2a0d2c7077e456226dc31f215a0d9a26ad0e121ad09ce1008272888b0804775827384723ad41398220881b05343728364880b14cc152801102d5100e0b8834123a605821ffce951e450fc61a1914487df191c16992b2851f11f42ac421d854e45b210cc219043a0c5a145c28f0516376a146ccfd051a33d21dfc085007600421cec16d060605621c9c5330672055c0ac9105054a05ac04280108717019c1dc438988963db46d4409f82e2027a1c3c5250dd215021c2c5e706270224210401180223a720ebc01103ad0c3e0089178858b00441ce42af802245ca13dc01124d509d6008917e821b004408640c38022030a132c01122a9098600885f884bf00448ad42518022440a111c0110ca107be008864c83c7004477641d9802242da0d4c0110f3105ee008901a82df00447a5410580223c82073c0110af5008e008802280ef3bdc2b4842080a30f34802816e8097012c65b844f1ce9012e2268451196500be01b81ee80531adc48f90a0800b2f140148005005e0414025878500a24b5c028830f06260abc13d8077092e039c60583d917d5039e07383d925e1039e24b92d280ef01441878313055e09ec96a405180060c4c1848be10b9e039c24b830f03ea0dc478a8673055e4b547ff866e8097041400285cf0052000c0fa817b00a200a4002810500ee1434187831316fa2e0c0b681a912421f141a7852f0de2058407c804a835300a4002810500ee05ec028850d061e2df45c1816d070a4544490417b805200140bd8051005e2c6c5c1868502722e3c24d8b54834f1464291840c82f700a4002810500ee173c00183150d260c24348831300b607d47ee827d135206a432a85970446266406481a680a3041400285cf0052000c0fa8029000a041403b880d0a1a0c3c10b91a925920c240288156820b04140148005005e1434187873f16d24b8a082cbc5005200140178309061e1b6c777817a812310fc3d6402f80520244002cbb900522f1434a86930d22001401782c50c5e07640018baf1726097c58f8bb503aa04120ecc01104a24682082c9a907b60f3c5d883f1176500be00880030d2a1a4c184831304fe16441c48105242215ec2dd862f17e6176401781e3164904162b7928e800b2ee40148bc500060c24187831306e2001413f838903b100160088bc500522ee4132830f06120dc434a85130d261a44002805d04c218bc35f8629020a111413a838b0af617741c3438b861201742ec83879fba055a082c01100ba1a5434985931e2a3ed42ec84f1071648e42bd4005978a00a4187830906e20764008850d061e05ac3488693178a0b14014826506120dc434a86bf000a0e4c2c98fb51d360e2c1c385d90af6219443c87d510ce05c4082438787162ebc170838687272f1400286910d260b14407429d858e47aa002c49902f23f7c31186290c5e001423d427590da21c443b845f17690996349869104b60b1412f426380ba037c7ff811a84c30c3c184837103b1097e0018baf172609845df41d98a1a19cc31785528353000c0d48b95172e098c5ab41a984be09841328b5a834f000c5c98b3b041e2eea002c005176505e602f81e91fb9014606f837b02b1012e1578fea8053)) (q (ReplayFast.packedGroup 6 0x1ffc0ff91d50e461c6c0c08d350ade15e42e68359100e0a443368d4a8af714cc43a4027804e15ec40088088af71f2426d83410c9a06041b387231d2a3a442388803033a205226dc18302fe0c7440687fe804f208c3e48769103a009c26d86cb1011136e326817f06821de43ff84db0af6083c05188108ef3193426d85ed101d1da6326856f0af21da440481850d7a0ca41bb83510f111da63e48823063e0d7c32685670af245f440b8fff20ba3b14278862f0caa0bcc3bc464d8d96202440587690a66193443ac4811ee5193636588090ace15e443a8331100a195432682d305e637c243ac6cb10120564047882320a21ffc18e828d24ae200c40881ff10e91da63b4887d0d971b2c0c24769830605fc44280ab0ed22024146880d10061ffc40a823383fe0cfc1194769910a20741aa85bb1116061405280cb102a1da44084885910a20241aa85bb0a1a05b2445c18302fe3f440c2488582ee2072119d07b0c2608ca420c17710811fce0bb888b0fe520be41788cb0be622c2420c91b110a2102445c17110ed22162f988f6910315cc784487d90121f240ba881c90ef1f6c0b988c490eb17cc7b890da90e30c9486d85f31edd21967488e950a5e21940b047898f12201a436c56f0af2245c335886b8cba352a432d0b322a1135e24284f109ad1b960c0817f0dc90ab67e982ac8bcb18d42f2863683f313d47bd403783f200dc0fa485984aa3a7a42bc4271b7e3ff242ac039080e3f52426c5190c8e1e8476845fd86721aaa08dc00d0012046a12bc0371fa905be1ab910b040208e40dc816f04ad027e04f910e88973704225416f86ae080411c8eeb0d261a5447085fd02dd11161ab8201047206e43488337088a481c0ec4445866e1a441ab82011e1a1112425c5ff109311e495e48478a4e4a8a10cc0030431167e1e9859e88830f642204595858248621c9c5cd072505e6207817885670794159443d8a5e4a921c2c43d070900be2ca802e87ef0fdc7f9483f8302216212ec32104b920e616191fe906f060491b4835868e464a419c463105b13ac2a3482b88c6151a2cec3510e99027e8e48722804f14642ce892709f6273c6e489bd068205d405187bd135a482c3918e9502c602ac18d809f13b21cac3a58e9105a2162c07c92871ca2195c3048027105643cc4ea8f23134611e411e8f271ddd009e28c859d124e273c6e489bd02ea028c3de89ad0682482c3918e911ca213ec74a81630e561d2c18d809f13b2009c415c9d509be11442a3459d8a32273c27d80a31b921ef44de906724ae26b40bb80f501de0c0c18389d50686482c3918e9120f61acc4d186090b3920a610090848fc71f8c2a143ff87fe1dc23f3c3370fcd206e05291888d970ca40c1817f0d95204e27681a6901f0cd493a480d866a1b2a3ccc799221d0bf632f82fc901705c43e446e983021ba46ee81cd1c49200684981848ffb0b2492547eba3620bb23f3c60124e91f6613b82ec8fab188411e46d38cbe1b4a39bd2750c521cda3e9d0c10e45014622780508b630b942d847cd88ee42323ddc53302d51ea60b8917c8f331c8c74a8e9108e11e5e18f82d313623b423c0cedb254d083e1078c8e8e7f0d9439386cd030205fc276840d244a1a3a37ac7db10a2067445c46ef8a4a3c9233ac5192321144627690fa88e344b48f28e5088073a6476442e98a4a13b414cc5190a850a4e2738402851b06040c1835b0de90a2e18d831d105109fe26484f8839719d443282d1111506162bc847106a215bc33681cb0a220d4c1aa8015003e0614174811504fe197c0c08ddb19fa069407f87d284ff1f2413ec65f01fe33f20eac1d504fa0a3467b427d85260a2c6e741d59be60a2c67e418582fe11c41818511030a07520e5c51108e20d44181818502fe072c40382e903ab03dc13e41cf830205fc6db92bb1be9072e1a881c706aa1f64181856f030200542bc818502fe19b40e781cb04fe0a14377836d236638c46a68fdd0cf2197439f8e2109ea22620e7c3510af215bc33681c70ace06040bf8da11b6a36dc1b684af1b4617840e7868118ae103c6d541cb86a215e42b7866d038e0d540c08015003e05fc0ea81cb039a072414c91b31c62389432e8f85022a22641fe840f09b10a660e383510ade159c0c0817f06da12bc62e82990bc218bc20786bd1bce37a429e88a083ab15e41a8856f0cda071c2b3818102fe37746ed836d095e373c2f081d50d02316c2078dd48ddf0c0c0c2817f04fe0db4717451188e20d443c088650dde1a5c28885670af21954717836d05b237c23c0c6ef0d2e144423883510ade159c2bc866d0caa197c71646ef8a2211c41a9835106aa005400f86ef0f9a1f543e981ff064204541aa83510fb20b04123833b0ade15e4336865f1782352c67e871b023e40ea377c51108e20d4c3c0882710c60d441a9884d1096091c19d80ff05821e5c38a86ee8f2f0d441a9884d0582091c190870b231d1e0623883510f021e5c0ce88968f2f007c1a8801506aa04542bc856f0cda197c07f8ce68f1319b43c2c65f1a951e063c2814f08e20d4c1a8835506761e043cb87890af215bc3368575002a006c35d905d0c36031c3cc88971132184c059865d19711e660a78247245620dc3c7883a8f2f221c43286bb20ba21dc43c878f8c2602cc4bd47818f0205cc440478188e20d4419d87808f13) (ReplayFast.packedGroup 6 0x17a61a081710bd117361a0817109ee1bac39281610bce04c4096837d06fe17322bac4f7069e11f4828855303f220c428588c10aea1efc86845759d32436c2ba88b28bd30b7c2c545cd9ae617346b345e7863e443a2e6c3f3189916ee0a78383070214a4273871d0ebe14f22c7c4f7051d15e60a7838307021d6438e87ad0f7e464433c91508aeb028c793456f817602fc0a145418a621be2187c541061d144e38e85128acf19742a084b28a9741bc45945418ec21f0485d453d87060dfc08084b48a271d7c16244af8a6a4252222c6430d1d10162769284877f47c43299170850b093c85a828505ca40921bdc34303fe0c74342432f85c20cba1b6c38107061c72187c4fd09f60b1632e84b2855f0cd436f42a180ce1e1a046c1ef1f8e0232148c533021a05aa146c51920ee42fa145c343063e4ad428c83650d021a1c839928681c7038c28a411b82363e1a13dc4ad0952340213ac0c10479095e6808d09095234120f0c1e104ad09962cb85e7004d003e007844484c3003c1df425f801e1012128c00f0a95088e007854083df003c1bd4097801e025a008c00f0021075e00781d683c7003c18741d9801e0b120e7c00f055d072e007827a8393003c13a410d801e0432061c00f018506a60078264830b003c1304183801e097a0c0c00f04a105fe00782228297003c0f74143801e078a082c00f03b1039e00781a880ab003c0824027801e039a011c00f0045007e0b992b6802b01547cd400f802a003c0e380270fbd005600782e1001e071c372818102fe12bc2b785670bc20ff420483c1002a188c31786291b4637b46f38def1bc6007c2268856804f0054007818506521cdc00a836d0b75007e007818102fe369c6e881c91bc90056007818102fe46cc0e786e91bba36dc0e3856f0ace005400f85e11eaa0f0420783fd1c063884707858f00b216dc3988f350bd20ebc7ca8cff094e3ecc718400f8396003c29c86cb030605fc40685750ace009c0a581430662495c3038e29108220ba0a1c5670af219540a18e2e829714e436586be828705dc28988ca804f14e4365918680370d34382400f8396006c0138143004e006c0e585330d9615d42b785670302003c0c1857902fe203414684811eae155c26f82a106060c641988f6702d6195430d814b03e607dc06d82ed0c52177c7c180a302a243e41d0828b052204cc4368d451a9217e42f986508523159c2bc865519961b54338414b81f20a4403880c902aa03a41318fff0cc20aec0a586e10dc63a44393836310a2466c45f42a1804e006c240817f030205640ab853d06b20a840f9854984c60324807453d830205fc75b82a5000a03242ef81f685431b2c00d835906cd0a2e3e58c6918c2318c22688ea82871b2c0c0817f0286083e2ef910c8287231416f85670af2083c27c8ec521f219540a182ed1be1083e46e84ef0d7e38820e5c01b004e1b2c0c0817f0b9a0ce476a906d06b20d6c10790dd0fd617f435b81f503e6177c311862f093641bc06482a10d9620fc14585490a7a379c76281ca8a930604652420f804e006c2e683590d9615ec107836724390a862b785790cda060442e86d311410a2e0bb8850841f41b436586290c56427c24d87d91a9a37d470b8e210a7a47ba0cfc62b21b9006e00d82a10d96067c24085570a62083c762802905760bb414583030a91083e2b786cb033e12042ab85310af219ac00a8ee7003e045c3268ec5039639546858e43041e12c436b42a18036009c365818102fe0a840fa85cf0c5e067c14886b70cc219cc76281cb0d52198c36bc1710fd91aa62b385790caa232c2898df08ce73ffc0cf46619ffe19362b785790cd61b5c33942a1804e006c365819f09020a84181833105da3ffc2a4c56f0af219ac41b42a18d960a841b3cec505d90a86365819f0d6e0aec172828b833e15d42b390510902495c7ff860705160a84417925f24950a8648b88f10be620ea145c56f0af219ac1488e27041e197448b8ea510f1083e32e88be833f1fcc43b401b804e083c76a801b0192083c3f380271d8a1b2c148801b033e487417685cd06720d5c14586a90d6e1bd483685fd0c8603a42ba856f0c360d9a145c33903061a4476286cb243a0bb41508d4b0b9a0d5c15d801b00e241b407482911daa1f9c06480290dea0a2c6a6861f06ce19e4206419f804e1b2c1488ed503e203240cf86291a99067e01485df1d8a41b407483390fce1b2c0c085fd0d52190c24d8623047a0d9c43388ab118a0b642758de880373b1483680e90d960a4419c85cd0fce060400a817f003607cc0fb82ed06ae067c2fe86a90c861adc31186f5018e0d9a0cfc015003618ac0cf436786ce209c42e831d05be1cfa1b3c1812349083e76286cb0ace15e432a83671a92083c38f851306860c7c744915086cf060446587f9110e0c6c16992210a5e1e643918eb310c63a54304877f2259083e36585670af219546a4871f0a260d0c18f83671a9a152410786508a930cd48ed92748a27191c433420f82fe1c8c3928e951d32436c28980a308f2083c06b922f0156152226dc6611a950a461a1834f069a1f6c1468850804f1b2c40480270c9a060c0bf828d09b6200c19f880d0ffe07fc8ea8b7f0e4a3a64148882321b6204492b80a30662083c9138804852319343658027030605fc4068b7f1012136c1468803067e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b84369849920a235544218f6d05ce349c0c4881e8da703a40a6837d1ace010c1be84f311be01d440f82e71a9d19b602180ef06fa0dfc6e48ed90a1607bc48e869109a2359c6b1849b09820e142fe44d1893212746b985fd07663ea2247c0430a6a1b542478ed506860d7c36980e90a6a010c48e831f06ca1c8c3938e910dc603dc441814901f219b47c6865709a21ac2336c043123a0df424d84990d7e191c73444d18a56241a247c0430da643e4451837d06fe1b5c6b98d67008643e4451803b0a6a197c6a585c7093a13443368169091e0dd236bc49906fa0dfc6b184c50f091b4e29a80430da61b5612888c68da70d7c021906d0d7e0d7c8b390f91a460bb235dc7f123b217f2355c5351f9e0d5476a906d04c205aa303c4850ca603dc2fcc4f3094517a604981808acf148436e455f87060e040a7852502e6156a2a5d23121b514ee29a825081e3123408480f08a17010c28c851b11f10fb63ac874508690e4e3e786070fc90dd605e80b90045023619d835902ce05b4083850b03de0234289433b817a43d217dc3830702150c17d877105ee1d62162c33b02060404162851f07da17e407c87dd111a0d640b38375119a414405e80b90aaa20c40a188b30726422a1bac33920da0dd40d444b58a321e04768443186360b4417dc38307021f8c17d855a87db0cac0ab81010a3e0df41c08dc9096a1f9428b8ed9011e0fb4218853e896b03e425a8fd88863218421844b583ae0dd6033805b06fa0dfc25a812706e912d61be837f18ea126464043759ac612646b9436d893a359a19dc2c50abe0dfc1c1851f096a1d843ba875f1d321d1c1ba81770a760db42a5851706750db66e4837f0706147c25a87610f820db43f28ed520da024c0a180bd21ea159a1b6ced5011e41b419c837f0706147c25a875f0e8e0df41c08517086a17b43558f5b09362f7c1b6453b86fa0e0429d87fb0fba14646e490511db21f943e7808f0be610d229dc51f0a762334762851920a221a429f88310646117486d869f116617b492b80a30aaa0c0c3db816c8a77147c2f4853b0a7d17a628b85190c9914ee29d833a8acf41944494375858a157c1bf83830a3e12d43b087750a86145c28c856706ea23fc6e488cc86eb0dfc1c1851f096a1d843ba85430a2e17a419c851f06fe0e0c25a87610eea150c28b875d0f3a1d94373837511663b1443491c50d53190c338c65d0da90dd683680e902920aec35c83748bd31f946e487dc8acf0b1428f837f070612d43b087752282150a2afc37f0706147c25a87650de605cc8f9451382860552162c0430a4e0e0c1bf8513123a157c3e087610589157e293865d00861ac41a1834d118e47dc42f4555817a157a289c0431d8a220c289879d0cba1b5a289c52707060dfc289425186560d5412845138eba0b121f6c0430fea11843f443939176118483388b2834b069414d433b8a260bec2f4428f8a962332021c53d051e0df402186710676236476284ef10f60b641c989190c8e422444d835107da20641738ecc87db0df41bf80750ba60fb42aa868e87273b6435d8cef123e3ea4733433b80860cec338828f1d8a0e4c2b384e507060dfc32e86a909660d3c3ae87d70f3a1b5a2b3c21723061f821c9ced9051e0df41c986bb19de247c7d48e671ade139410b439391ca1fec1a786a88677088c021c53d00860a3c1c1837f115a230427285270cba12cc3ae879d0ace1f7476288690da60cec1c988cd0daf191c36ac2d90d151b4e021853d11820a3c35488ac8acf14f402188c10a4e0e0c1bf828f115a13942b346cb8f824542338c53d0a4e14bc11187ee8cc711dc7ab451387060dfc1c085270a2519461c183810cc519366e488fe8aaf3944228912c8aab1c843d244758a6243221b6c38306fe0db2021c2df008611d429ec4811ffd11d6326867111e611d4074906688eb19c432688f308ea0d0c29e84ef063e495c05183030aaa10340b886510a660a948d4855e8aab01c406d44d7a0ce028c78e4043808614f423a84d70d6e0d0c36544d788ea14f42ab85311042135c48c40438a7a19c4147837d06fe23fc1a186a90d6e1a4476a906d21ba23cc1c280430a62145472e84bd0aa91a1623b8ffe8abf02e40a190668a7b0a3c33888d10a7a42e426f85f909e2236229ec28f0a6614c43f0853d11b1135e27285f8877314c426b43b7876e0ee42af8009074119c634284810ce23ffc147864d11b21fbc48184ef02e2117c6bf46cb9ffe2464354c4e50bd11a1633886738a6643222aac6b70aa919c627884df0bf20d0c16f8ec5005221ec48c86470a361bea331c52f0eb1136e14484da8cc319bc6a546518bf21fba283c14f07060e0428d85070bcd163e2f686430bf90a3e2e6858f08fa0a3c0fc87ef0c9b139c2fcc3430bd1136e33784da8bd30e0c1bf865d21a2149c82c436d86da1d7c25a458f8bd20a3c2fc82230ff61aec2c745f9851e17a41be83810bf2414476c8dc90f9e023c3f2851b0c0f436c2f987b50e9210d22fcc2230bd30a3c3ee85cd88fa14cc7ba450f8c861a7c2f6850e8b7717b42fe457582be116a237d06f11e50a3e27b828f0d6e163c2378541061e246229ec5292522139c37687610a7911be29786bd08dd0c3e1bf84e7061e16ea237c575063e13dc0a785cd06da146c2f4810108de1504479446f88de0e6c28580a31dbd) (q (ReplayFast.packedGroup 6 0x191632f8c2a8c73197c55f46158d263c322fcc3570f4d010e02186448bdf010c36445e980861d9a2d9c0430eb5163e02186c0800f010c003458780861b0a2bcc65f1589157e4f2907b1441143e198803a8a17183c35685b308a9141e0748dcc89a30b6442644c19d1643ec55f42ff85fe2b32257c50f0d39128602183250ee21dcc7488e991ca2454494c869f0c7216b42c385ef0c29123e276914c88df13b400f445b8cbe259a01dc15902ae00ec148c359052202141524459a0da098476a44358a46118420e8f230166184c22c440585be1012218c6131d6510be1a1831d1d1241ea1c9c4610c2649fa14cc7230ee21eb41b282990d0e19d21c1c24f05ca452a0eec18903ba19dc6e691e721d10dfe0c4837da48234821b9c6bd04d90c3e07791e085ff19bc3c242f7861a4132162c189246a1efa132c37502d9078e055845a822319e434e404385ee010c0f184df06fe0c3c1b987f5058a1a4484f90dd0ed6192c44182d909ce13bc48988df090a14d4355851504ca0ec42578e4302220bb2162c2f70086078c16284e712250b1617b804306e61fd418781e309be14d421a8251118e13bc16f88df0a6a09442428ec5058a43e417f84a105da3da472a4373869e14bc18782f70086078c26f84e709de244c46f8373118e05c416f837d123a427c86e876b0c96220c18d84570b161c8c07c8e9122a2195c26c83b102fd0df617b804306e6231c0b881e309de237c297830f06fa15e4285839b1add0dce02182f706560dcc217891c86e7010c17b832b03c613bc46f84e712260c3c1bf876b11063b547af81ef0cda0ecc03d88a302260e0a187c2f700860c3c1c98912861f010c17b8373061e1fd21c9c04305ee10c448e860711060dcc3fa83930f8e1cb422b86b9118d115e0b8922087270bdc02181e30862247419c837f20da3b541c98f5f06e61fd48a88e510cbe1824451890720f6217c11e81b903dd0dce02182f7086224740f184df09ce13bc489837311bd10d617b804303c6137c32b865f1b760444451443185ee010c0f186970d7e139c48986cb00861a5c35f832b085f010c17b8ec502b2220c051850b213a053c32843ed81d21fc21c9c15104c206a4033805b07070e0c095812f18950e0e66f814118810e060f78ed486e70b1483642f789da078a162c535090a03bc07a828f2212060401183b3095d0a3e29a82f683c70b141b981e3051d0bee29a837505ef05a42f4839c83c70bec0f182f685ff12142fc41e38a32157c28c837d0702372417f8fc1011e028404d81e285ff372428c837d07023b64047803b0142078e04981e307250bde28c855f05f60bdc0bb8ec50fba21a487c828d11190bde28c855f05f6148c1c183810ab60bdc0d392b50fba14d417f88b3014615541ce42ff8be6414441842fb8a460bec17f88f287d721142a142ff886a4144845883c85f714646e4925711820cc40bb843110f50a3e1628373051e24642378523086a41b407480f705fe21ea147c373051e0bec35583eb0d220cac1be837f090a33c476a91051ebe0db404980230bfa134424f8d63070a13021f5c1730a4637243f285170d723b54047906d06fa0e0c1c0909f21ba12742f68bed07d90bee147853b0ff619341b985170abd0a3e1b98523051e23340bb83eb11fe145c17d43eb82ee0d0c29183eb01d203dc07780f511120c6c90582d10e461c9c3958eb31d2a1b8c3a581490a8e03e4217912d08a2243a217c7fb0a6a0dd40b443eb82ee0df41bf83812202239448784630a8e1dc43bb87110e82115c1f580ab00e2028c23c80d4851f0dcc836828f20de0d0c291837d07060e0424785070a2e14fc3b887730eb21d1c21785ed0bfa127424d8bde8a0f05dc2a3877d0c0e1cb49058872891f0d0c0748523091e05dc303887305a20c6c9058eb30e461c9c74a8e910dc64a1c0a4865701f223b42288463225a23443f284f31b75123e28b852302ee0bee16f82fa851f41b407483730a460a3c459848f0c0e21a417fc2d905fd123e23088ba85ff145c1be8383070214fc3b887730eb21c2c3a382f705fe10bc2c78268851f108c147443588c2240a1b9c2c50086244c247804306e6247428388c720a2210c21a86cb8a761fd221ac04306fa0e0c1c0814f0a5e372447c850b0be61d643a284350d77023c76c450780860dcc48e81710a0e1fd429a854f10be0c7c1a1804306c61c8c748907b120d0dce021906d1daa44141b988c702e21fd40498535030205a4077837486e73b5404780430d561fd482888430c0e220c190866d11461aec38686b920da03a419c8043213e0dcc3218dcd103d1aee02187010d723a1c84185ed21c6217a336c65f0ca720d438b86ca8a0f010c1638171114643e43fa448f8086244c2478507059a228c16c8e8b1105141e0218913091e231c1688ec51105123e021848f0fea14bc33688c70ca624742f3831f0a0e1c8c3948eb311f23a543a0912d120e02ac304804306fa0dfc791845110be11e40518099047a0354038805f07d6050c88088de8ca7010c33688c7091e1fd436987270dc61c8c74a912d0156194c1be906d06db126c1b646538d7617f484f80e90c5a053403880d88c0f1214303865323e203dc3de8fa909491b4e021910f24420c744419277108519b66788043091e1fd4297814f07060e0407480f711064b14451866d0eb2) (ReplayFast.packedGroup 6 0x97619b86d68443079442a421d83ca0872101c3570b61053675d820106520882075c34505f9038e1a0858a804b05cc2c04007804a05dc1d880e301d62bbc275802514ba0cfc003845d05be05344c1814f0a4a0e3c5828ffb157a0ce43038a950636482c759858b0e461c9439487270c1203e474a8e910dfe1c2c37e86cd02c64a1c118822f0cae0c043ed8245143207744e481b50b9e1a3c32185bb04b906d631a86310bda1a8c12e84871bb206d40bf40e3804a0ec4075800708c6294c19f8521071e2bcc071819d12f103ae012817701d60ec43738025040629744c18b05067e14941c7c519071d080e07583b10dce00942908203068210fc3b2838f14c510fe1a08f231d2a1c8c90587910aca0c7c54d87cb143d080e4a2926113120cfc1c741918a321012075c3b10dce080c4c18525004a297419f88e90782001c16f8607152a0c6c905858b1d661c8c392846901fa03ec308860d1d2a3a4438587530ea2058c94380ad0cb2161c2c780eb0322192413542038a42001c1d88025087e0d041018607033a278451882df063a1bcc905443f87621b9c0128945085e080c49943b1804a05dc1d84405863e1f8a1d8c3b100490ffe18e829e8763145c27682df2506453a101c3390c02028436a87f1044a089c64f849d040602041d8438f863e0a7e2768f1a829b038c3ac4025800e00940b0814d000e43e414f846115c22aac078828d15010a7e5738aad051a1e1a12cc3250be6204a012c14d000e009412c41538696053c77180ff048e0b0437586ed23020c0438b815284b30964524896f15c22b6c1ff82e884b31184573897105d21dcc74c8ec921b62a0c3e58a0a804b001c0a6925d004a292456d852109da10fa012c4610049053600380e3029a05860b9896f08c225c20a6c0e3029a2b6c4b7819d14910536003846108ca038c291845d12e2292c5698339069e145c12c84ed010e43c41388543228a08c405580f90ee61ddc3ba86ff0e161bf4371909320da3b5450580e90126058454182d903ba05344dc80710ed2050a0b0ced5012641b40e4807b01b1021e2768f12804b43e412c4007800e152c2024007800e152c2918a490a2e15143b98e99004a294432889df14a23b243e58a2c804b001c3c28941069e152c2918a490a2e15143b88e9502c203ec07e87750dc61dcc8a18ef30b5a1cdc42784a709da19643038a2d05b2292c3a3814f0a2e1074057860b0e3a120c36385ef0b6603ac1c7814d004a1cba003c54b080a1e142a580070a2e25bc0ce8ada800f152c0038539230d001e2a587d906961e1429185450ee23a547918f250e6e02ac05891430cae3bcc11886110c1a1824348816101f603e405687750d9a1b8c3bb86fd0ee61c2c37f87c9116e13b432c860715060b6419c87db141607744dc808708fe41b456980e9029a01cc00385ef0bd2010c2e8868e810f374c6f381e503ce0a7c06a80870c611f6e19c86010daa02843f88227044a126c1868c9f0e0a37a23ecc54b0f0a148c2a2877107db3a4483d8970829303e4085814903de0fb23ebc76703dd1f3e55990db13f11f2e05087bc8f93257c7918aac8f4b13b416f92b08f230cfc8ea4789863a47021c9c51707251e1e0788a828f0b038c2a587598a721afc07887588f031c1c2f446e78a6a03cc05e80b90352144c181809b030205aa1b5c31f06d51b2e18e87ae8a9705dc365439d8a6a12140799109017a032c28940e38a721e04071428f863e152a0b4cebf21b503ce29a828f01360e72078c53501e203cc04d809306ea06040b440f38a6a03c4079837507391b2e36590f902e625c44a0896f0a4213b428b822d869a184c30e86b282a708b414a40f3866203cc0a946cb8a7205cc3658aab12de13b43c0844701c64972365c5230a2e1b2c372c5230dca1b9a071c5350d22437476a9105070a038c17d47818d7e0ce48828f5f05f51de64af84d989da111a12cc511155901060e487f0807b0684020803d0fe106c67f18fed054e13620c2c1b10402077c0d78f0322ba041412c8184839b327465381cd1941176e4ab898f051a2592110d27d0441105e1aa90f905de0dc21d8c4f300aa0ec42ed84168ed72534764893c8ed30ecc0d9806e8ecf042c42c461b997a30b4623813d1899179631a85e50c35166e113859b04411d9628c851714c51a864a986a08ebf0fa41ee8c76887f150c21f877080d71214269806b1f191d6e145895c8eb343e417687011ac11d1601c8f8a8e831d043a283c70f211d166ba83e118951d066b18d6907aa312239fcd951a5e35e42668c528e6f149492a45eb8bd6022c210470185be0b34380472192a23b444bb471f8226042c0114705844a089c0ef8ed68e030b6453846f5859a26ba379c7231d66114490246e9849e0ae2137c00304dd1b9e35986df0c2642fc51c46d18da211044378e568dcb0d3494e407780ee1452370c62d0449123600c848d20a51b7e85f8aac8dbb42fc56446d78c023ad236ac6010bf9030e29a835b02da05ac08480c28da703a455b46cb89da1872364c3b30825185686582ee84770a7c30a8183047519860c1823c8c7318e4330467584aa0ae20c6c18d031e19d2187c489061d1b0e1ab90cc8d83197c4da44478a46111a34fd1970f8117e610085f9155d1a1e3d68e9120f62b8a33ac0070bd1194628c85451db6436a326c65f1401))) (q (q (ReplayFast.packedGroup 6 0x1b400f825d02e6149428b8447076a0d040b985250ee21df474a872d1e4a482c3038701004227a2020c69106720d5c1278317040a3e7c0dd81b90396052c02081c90bf60a1200fc007000601b40b985250a2e0ed422385390d7e0d040b985250a2e1dc474a8f25003e13b495a829f063a281200fc17306821df4396920b0ee23a5474884711ca244b43b98e990402028415785ed245e08ec0c984ed05be0bc47e9801f08a6390a223c1730a4a145c0ad848e866f1dc43b983371d2a3a643de8f2501421f3a036c00300d9105e1ab823d21fe06e40a1426fa12209bc406425d814209720adc3571d2a3a443d38471060e08140dc81430fae056a19bc7710ee63a5474c8f2515663b44538406d80da001a04ec1430c9e192c05f81b90cc101b60b98539013a1afc76a809320da149428b86070286123c74a8e91225a39442388abb037201b436f870108a6354204ec1731a9902564bb908b125d003e348835704020cdc12e800f013a025405f802301c21d9a194c2f3065e3582134c20104e1000e003841723ee145c001844723ee000c0c283531dc20cac00e8e8b124e11940dc80bf065208f431181b08007000c24141858402053413883531d9a3b8419582af030a187c3b7400386a63b341958e8b000609a449584ed099b159c4ab426986a63b84134832908cb0cac76c8f5f03dd0ca628b81b9022602fc11c823d0622182431382b901b2195c03d821709da1194194426986a63b3415d851704d233c417c86d2882f001c2418417000d121e1a78268829b02840a6448386a63b34770832b1d8a3b647af82ef03de2aec05f90bd08df189c11e4417869e05cc13440038142000a134c32b0a2e3b647af81ef037202fc11e8609010d08ee2378a7c820b42fc4a740eb8a2e0ed2001c2011e06166c001823a800f0414003841701d605cc29d894481d703ac29d800681d7105c0828173000e120c35c91af20da1d3484f8379126603a41a88643057646dc4b18955048e0c8413480eb0e11120e20b810502e6260c0b9898924c241ec3df8e991da23b144aa4417820a001c20b84831daa023c83680e90d72427c32190dd0bda46bc355817312523b841bc8351057646dc49f893d0642091c134870f0e92435c4a34483800e14ec0828173082e253427690511252159c4a34417800e105c21fc6b906f246dc0db4417800e14ec20b810520a205cc28b843f088f25ac276844708d311844c7443f82e610fa146c92d051a3b14495443f869a148c21f90db0f5a3a4483d86b10cbe259221fc517126a13b44968461088d105e082817320a2001c87c841709da0ccc4c744179d16007487c822709da0cca113c517044e248c4ab81ff031221c21bec07b042d0cce28b8521045b118411643298a46187435642cb80fa07da159c3290c6d09c619580a1101a42647e041a58596069212cc34d248506de86e85fb235e00f484f85f700aa0cac770835106f23b547af82ef03de17640db807903ed06c69208f32832f1dcc74c8ec91d162552082c105000e065c0d88a63241a251435c8ffb20aa28f20d8c197020a001c29d81b10d7213b448f8d9283632c140ce8988832f0414003825914ba148428c869709da150c87d87710ee628f474a8e911d3206c48f991511d9203e432b819714610966082825921f20d3428c82710a222af212cc007020a0d3428c8259130609c6309808684b30d3428c819d09da3fec17492a104e22af43b9865701f23a640cb8ec91529041619982b3020a118421f825914d10cce00382b3020a10fc29d8461066609644c74333841611841998ffb06562b24745801d15420dfc4ea433383fe0c9486d85f30f6a1c0c35d82148567041421f82b3000d0ca688a85e485671184159905114490ace82884610a2e14ec113c93505d213b43b982b31d323a2c113401f803e2b22159c01f13fd06c674c90f91d161daa082c10508fe34fa0cac4eb128504166a684ed0362001c21f82b3020a065428b80f1088e24fa0cac5470ee63a6429d876a820b001c21f81b10566151c3b88e910a2e41ec0828523032a0d5429a8fcf23523a340de8d3f0c5e033493d9063136506562238964820b151c3b88e9120f61b742a387711d2241ec3b98e9906fa0d5429a8fcf235205ac084833306ea0414194841700fa065437080da86fb151c3b88e9120f6176a159c2b30a2e11a42a387731d3241441be4469803e29121bec51721b6007c4ee42b38a2e151c3b88e951e461dcc74c8e910dba007c7688ec514ed06c62768007087e145c0d88e8b0566151c3b98e990ee23a4487c907b12ae3b444c742b386a23b3400e8e8b0a8e1dc41a5873706563a447288d3f0c1218bc828877f1a8633c4777837d056634f42668c448667436c113cec913e106c6003843f1a7e151c3b98e9921f23a2c3b587711d2a47cc07c8e9122a2195c1a88ecd0656007428b84a70c5a18bc1138fe30362414467892410932126c15987410e7e214c52a8a2f083a1924199422785720c4423480a1044d11a69208f331346436c4cb443f800e0efe35c8d4c870f1ae484f87f719e10cce2a387710e223a44291850b029e0d3c7289151070e156c305863b01f61e02129c14b04a509e618e831f143d06fe19983be836306c40df411d823a186a137c27904dd0ec61af832e8603129c26d42e982e60ba217ec1772441) (ReplayFast.packedGroup 6 0x1dc42b38e9120ca2aca075c6df1d7a03aa05ac4e302de0bfc05a416f89c6145c37287c50e9614fc2308aad0b2a3b1454140b5816a292c8e780ea816b02d4528856713bd058632e84d0812b000c0368173010e0444291818502e6138c28b81610ef205bc04e8094830b05cc2718941016a25c2088c9730a2e04440608ae3011a118426c8aae822313b42918a4d15c602d628b822c810f01b40018087020a02d424184e3020a0cac83491f7030a05cc29c8e8b003a4904088895d124e24ec0c4819708d236a20cbc47f0c5e085c27c85d31b8d044674584e30cba061426884cd125504161959069018215f40468cf1227e0a1478240b5a3ee06140b98937132613b42b3898a810f05cc088808705620412004c2ef20a2002405a41059d8a0d547669051016a14e4177800984a211942848009017a01e47ec80d900d211fc31781f709f23db4120849e810f041421f8173010e25ac2ca8ec512b9021e0b980870f7e3a6486d90510519021e8328086820b0d443a6801d1d16138c28f817320a23b640478105127625344ae892703fe466c19082c4820b41447458517032e14fc84587731d3204120cbd051003a3a2c2308227128d04460cb920d20a20ac428b852302221efc3e28e990e96094c230824284a7288486d8b0c822342fc088419789da2524199898a81d72b9c86d8a0a80db145c001819701d6148c27685430ee21dcc7488e9900da03042be905104a6419412e8ed5220a024c086827884bb414404687ce84a7145c5718a0d21f6159c5578aeb0676041c1c0406d8a2e000c0cb80eb0a4613b42a1825300da145c27685430ee63a643b88e9120ca0094497895f21b602744bb406d8ee23a440b7825d00da4a5a129c5170a46150c3b98e990ee23a4474a897304a643ec238820b21b62abc0d68aeb2392010417940eb86a63b8407580c10afa33c476c80df03de0174142c06908de0362075c3531d9a1d340c285170a4603ac27185430ee21dcc3ba8e911d321b3428b9065004a0a144b590db12590a1628b802505760cac745801d020a436c493865d249a352c2e782a9036103ae29180eb0ee63a641a9874d030a0a641a9874d030a3a2c14284871325065e29c8003051613b41578517032e0acc17fced5012641b419d81428567414435f8d9309f211fc76282b30bbe0ca2157c51700060a2c29184ed0a861dc474882af12e6293421a8ae2855f00948cd89408517000c145920d20a20abc271851700060ac40cbc66f032d0ac619d8464855f148c07587710ee63a4474c855f21b629b483d8b0c85170a2c28b852309c6150c3b98e990ee23a44012827906a23a2c3a6919b0ed50a2e291905101d60efc3b98e9905160a6633782ff1a96436c326428b8ee63a641958e8b003a0a145148aa506fe2762142d0db1d9227ca13cc66f10d5094e4b98a0d21f617e2012c34f0049065e29190fb0a861dc4748886b0223290483d8ac4810f466c49f4007863e0d0c29192b505160a643928e911d3204449434003800e005c1298197000e0974001808704f205dc142893312c60c743e99200850b148c001808705be05dc7fd89fd063a3acc1fa87a50e463a5489684511579094e0018087032e094a13cc33d0682258a129c1770a460d0c1c78ac31ff626220cbc007013a021c0bb8003000e05bc13c82df03760fd4930815b0e45021e0438003000e094c0b9819684a7001c00b8087000625bc043800304a63fec5554253800e021c001815b0ee20ba404e8ae0832f005c4b74087800e0d4c04385351f9e46a40eb4087810e001c8fb819708ba000c115818508ca02fc12980d908c60df2043c007002e001c241800706a63b8435c8ecd030a065c001822b1d16094c23180870a320a14579408789da148c043854312aa262414fc4030ee50a1623280bf00f60ecc55d811300dd021e1a784ed010e1144878423b8a22258a0cbc19704da001a0cbc007002e1ae4001828502e649844c4852309da08ec0cb853e850b001c95c84831d16000c35c87710ee63a6414289891d922552142c15b000d094e582898311d2286428c84a105d108ee26c896284330c740dd4003800614d42a780068377148c1a1829e832713644fc417f88fe020406d409d9daa024c8368143013a02fc84f85fd0c3e105a0a4c0f50376105a082c93b1da224aa007c3070f4d000e001800f02ee086200fc31d1255003e001800f003e001c3b88e910efa1cb40bb8343241604140a486070a460d0c0bb851702fd05263be872d02ee0d0c90580a104ba1ef43ad40038006007c00781492186257a007c19302ee003c10cc517039713b48a741c989da4ad20c9c00f0006052628b84ed0a46150c0b0853e801f003c0bb877d0e5a1dd4371801f000e064c3c4909302ee13b40a482fd1255064e0bb851702de148c1a1817f87fe05dc1c7893a82df0d5c19a82010142203475a816f043202ec05f8255014e008a007c0070006007c007897082930ce41ab824f00823e7c0a481cb02fe122c33382528293093c1ab86190cd208f437482b1017e0aec0a4400f8ee63a6428b800f125e436c4bb8747032613520ddc0ef017602fc01141938ee63a6486d89770bda17f4325864f030641b420b80bb0139003e1ab8201055e003c4068219049e1c820a5c4450bf901b60b985250a2e0cda010c1ad1dae412a00fc003000e)) (q (ReplayFast.packedGroup 6 0x29ec4d5918d146901ce88283390642027458e924b1ebe0bec4eb405580e6010c76a809320da427c86e85f700a901ce02180651daa024c882906d06723d7c0a1837500f2036431781fa80cb01cc02182ed23de00f403280b102e2027454340659daa024c836804305da00f40a1807903f607cc03280d90c5e067a02ac0550286176403c81fa813b0b544dd4073808647bc75640438b3a02740398a0f150e010c4dd803d05e60b52039c043236a01cc02182f3236a00f417f80af13ea279c49c831b045902be058831d03c602bc39140b1924a2c744ad40af9d2a44b40578b1d047628d2057c9a10166274a010c34f1d2a3a4489691f3015603e4498918b0041010e04e923b007a0bfc19c92571daa024c836804300e6293c4ba8adf069a2b940598613083a050c0d9807903ee177c876845f0e9d01ce17f8171129624e418e822680870bfc0218a4f12ea067457240438086252c49c842f1319010e1a1803d0a5e02c44f3885b146a0c7491087230e4a3acc0718e951d221c2c07e80fb14ce44b48a8860b08a2183c0578659031a36a423f906d14b203a4277826b081a010c03985ee816300f40ce8a230a5e053c0ff831d01d60dec17a8eb301c61c8c392817d016202b411886110c1a03ec74886ff22a2196411d818d23ea368c6d082110bda079c04785fd1b5a1fc424d867d1b550a1632e8db484f309e409f8129188509e663981271a0d09d641c86b084bb0234176422589ce0892129cdeb2092368a116c22d144509460c48924815f02bc0568a66849f19e46e641dd85a60772122c2df0525090e0ff8791222e47d20fdc2ed007a07ea010c357004109067df82b8807b0ce4830803c8477067454f422d8ae6078a113c7af0e463a4483d898c844b1974838919a8383070415c4219831226da101c31105ed078e8878365067e252a0eec2dd135506fe161921a82c7184c0b141bb869e06de3e890d0836b10ac2128756835f0e943098847096603e428281e3201d024604890da803707fc297801a832f469c86d401b8c2602cc00d4193834608f20c2c0bf217a06bc237416381661d3a076c3311a4603b404a41619ca61c8a0a9c7d12161051e91192208223461486741058a3615da05ace611cf60f7c644406d9dee0a1c92d4009a4e616842d1400785da37d2001c10502220414004920d0082000c003806d09c6051c05a8ec50eda45040818a74816b13f427d80b51555051e046800880db023431c4009820a001c00180410012138c1c3814702a601b48c191410206258a0a9d1830eda25520a3d18312dd00be35c81b680130ce427f84fb130a13b47fd834f157e01b454b800905fa0b4418d81470e461c9439487271d66117474a8e910dfa1b3430481630d6202ac0a98a5f005e173c0a592470d1d054e20b906c805f01b430480ab005e286c32b870b0dfe2a5c1a7833906f607fc118824503ba06d44e5414b8b9e18a40a5402f8c02028431880d5005e0892082c0070a3201040018b09020a05cc7628989153602342ca8ac2816b419408180b4820b001c28c804109fa04144c4800316120c040468ac2820b000c0208b0909c604041a786c4800f001c08281119d8a000c020817702e604440a9920d15020bfc2ca8aaa82a705cc0bb804112de25542ca874d06a2258a088c1851309041600381050326001c08881050082000c0dd831d24ee286a088c1050082000c0c98111152d041619c80410006054c08292a70ee23a448328161241a01b45554161a54e1dc4748802512de08ec35c82e323363cac4a241538082000c0a98185254e1dc4748906502c248345554161808248340b04185a41a2b720a9c3390012138c01292a712de25543ba86b90d9a1aa4353400986722b7454b89850d7246bc8fb83771436297c1a8832102a62afa003c0090082000c0bb8193000e2c22004cec5001105860438196820b2b7427684c0801306140b98041000614e40828161150225541aa8ecd011a00220b0c4e302e601042ca81bf011a058456141cb89c605820dfc4e302c22622082c00315ba2c2454b8985020a3b24580809114bd065e524907b15b506160018041030a4a9c3b88e9120ca00940cb895514ea466c0438a30832f000c0208185254e1dc47489065032e12d456141978082000c0c28025032e4a9c3b88e91096a466c0438a62832f12d44c441858a462c2454b80f789da0faa075c31d067e0d8204ac1ef02b1023619d808d017206a42898143060a026c0f7810d1fb501b612780f70f7a3d8417281be808301b40bb8517032641440368003008205dc28b818502ee145c3c481770c9a13b41f8404181d601b400181770a2e06140cb84ed068605dc28b83f11e26195c3048095039601041ab823d08b21ba20e5c1770432279204ac1770a2e453c3b98e9907e2195c1a18095040647541a1852302ee266c51482db0809025604a89e4832f05dc1c9879114410616395874b039503ae03681770a2e000c0758193030a145c0bb81bb063a424c4f940eb80da05dc28b800301d6064e271865d07e103ae1a1852302ee03ac0c2c1770a2e044618d81ba81d70e3c55240b58cca431a04ad0db14d9021e060808c80db000c036808702e6044404a852320a202d42be80c1011a03ac76a906d01be44fc0f780d902df01a413a87d50c4e4372075c4e30a2e03ac230853f0326) (ReplayFast.packedGroup 6 0x399207dc3e724f103de0018a0f24662a1a04ec0030139034e00181dd150e0b5c4dd40ad8a5610c204cc33d013102a600189b7032e273204cc32306c61bec27f81e280d70b0c7294031800600c2020c003159500c610c8a02801f2b94001c00f02ee00c4001803d814605f40b385128063099c0188073000500c6007820d007a00c40078ec90f5a05cc1f6403d801e05cc4a0403184ce0a04007800301a60dfc0b78aea804b19c43ce879f1d221c2c86c86b0801f13b4001802506f600c40078ec5000600f40e4837c807b099c762800f05020a344f58031053a00f495a8a7c807b00c495a80250006034c140800f1d8a2a9455082b302b62a4c3b8882a8063099c0078ec5000600c4133800f1d8a0a0454485190a46000c05180250a861dc474a8e91051a27ac0d385ed01a611e41bd917b150a1edc4a8848502b600f2018c4e309d62a141598a7e801f000c012837b001e00c418d82d10006028c06984790a460d0c17e8eb30e461c943048e911d32433c32b80410a32064475884df09d617b425784490f6e18c44be8fc300d63bf2020c00300620bf4395874b01a60104007898f13260acc4198980808313b401882fd0e561d2c2a3845d0006148c39386cd05a20c6c75986090bfe20840a58630801f00c418d82d1000600942928341221e05d439180ab0132028c23c80d50f32017c0a1889d0606003a018c267006100f6012833f23e611c48a88aaf01f23bbc8e6403181ee0094001837b006213b400189770652170c5758ab315ce02a4159877110562b62018c025000620a47628041067217fc8e2803d0c0a192c0c184ed20da126c1b68d271b1600c46c640a99d223a540128003105228442918ec5014611e41bd8977225a39440108ae708a226f40e3819a804b000c0398024814f0b6411240a582de094a039c16f08f2094a012c02500e6148c113800304ce25041a182d101a641bc4a4894d056606540c84073804a3b14133807312a20724762802500e60df4001407381ee148c012800300e6099c001906f12ed01ce18d82d11d66184c837898e804b0094039829f044d01ce01282270006034c03982b3014a4884391872b1d2a1d2c8378a6914b60c3c41640a58006099c8378a5080e7000c8378a6c804b3b140398519004a06740018267014a2a7454182b3063e1dec2758a8c814b0a7c039c34b0a4a053c762800304ce028c0ce847901a641bc5738b0d1542242c24282b306364884168829d0e46038c759817515923a4407c80fd01f6184430680ad045e454438d8657049601cc512818d048617b442487b722ae137424c8eef02c22272039ce9122a2195c00180a30c060cd405480a7014a0a2c077870500e50ace0518473056503de28c852301ed0a361b48002806300c414642e98f8a4342159c2b3083e0ba2187c46314b63c8c4c042e9a20213cc1cd830f012e1b240a1429f853e0ba2108c05d022d072e7bc819902a9034e0e580d3041a000c1c08dc91d8a08448c189508703000c0e580d3041a3b148c1837d81460df44ae420d800605cc0bb8dc9137e25420e5c1cb04190dfe0b9817712ed08360018dc906fe096c25380030a72028c14086bf04190ca63b6918312ed0836106817f06510dfe0018dc902ee05cc14089770b2a0234559437d8bfe212c2fe849d0fe1034e001847901a50dee060820282cf028c23c820300b6036a069c00324ae0c1c18190670146129c2aa8f1702ce034c89f803502190b1632382c486c3017406c42fb8cba1b020bac17524a10b8e33282e280ab0b4c02a426986360bea0a3c4df028d06ce05281b2829b0534134433f82e61bba19bc227146901062118040866702ac8274317a23e0bfe2cb865485f70cf495742f78e463a547488556859f0b3c58e419b8312066a17acd151cfa12ac73742e5831246fa171c69f20c90b163d0929884df018c8ef420186ae080413742b388e63c9a004d273001216842cf858c85633bd47f442af8886035a14cc3cf1ce50a4e68984b11cd50a362c485e30f2617d2145c30d0606421a11dcf4701b5089e113800280e70d3c0394227844e08ec6e48a2c850f15ac8fe4281a0de000a133cdc90005094e92b906701460c0c046855501de059c8cc80d284a307d401b923c847726fc001422784763b140bb800320de089a11dcec500060944837836902ee148419f838f047509468378281154108ee550842f13ed08b633786451a95089e0e48a368423138495a420d8a7213b427c8d92814b11e405286030896206a101c4790146035a0fdc6470d161e743cf875d1d3212da0f3c34b2135078e12383210e4a078c385826683c71c8c392871b1d3208320d9c4792491067e1298da30b9e34a48238dd6833736a40cd838882fb02ec04c416f8aaa03ca057c147015d05861829006828f051c3af80b4828f0f5c1f183e518f503ae0318f07227102c6644907907a231fa057d259190d027649c825112b5002e005912a812f01fc03d8022805f424c01740739d2a080c432912d036602ac04b8f17004500be762802e80cb19dc6da404383fe1c6a017c02f0085015619081610d95010e02a89f50086280c12391ef067201948828f5d1ebe0bec5134065940627d4507893902e2051a02ac04320da3b54882809300ca015406180c10afa44fc06c816f02850156021803d00ca0bb48f7805500e6)))) (q (q (q (ReplayFast.packedGroup 6 0x41ec0e441f5832241ec211406b8cbe0d2416182471d221c4c035871b0d5e0a5c21181fd206907ae19691bc83cf07240c681890519075e23c8632837b0c7c1928280806300c41f541a583ca34e2079c00301e60ecc76282d70b2a0dfa087c22b037a1902079c1d7034a060c05e833f076603cc05c8513002e105c07882d70142015415240bd8a6a02f408741d7834a000c0708182834b079c0fa814f00060ecc1a380ff034a0b5c12382c106f209b47708417061a14bc0eb82950e2a1c6412c86f1054a0594050880d04e202ac0f580d083af14bc20b83b301fe0d1c32f82730e321c5c37887c102ca08c435a41a58006236c1128327076603fc83484170cbe069438c86f103ad07d600180fd02e23fec1d941e780061afc35c83b30cbe194c76282d683af079c0f1418b864a062c2f88212839b022c3ca41b186223d920d4c3b50b2a0e02058c0b107ce0a641f48c80834311dc80941038202040c4b2415f8ac64b720a6c2871f31042e1b98037806e06c40af810b0cae3a2c1a98dc91dc23b340a682a901c20cac0d08369013a0a7c1bd81910646191c28d90db0be614ac35087ad05f23b2a0d0c52f069e45443df870b1d3202ec8e182190516191c5398dcd026e06a205dc32921b60c3a01bd20905ce06b40858e8b06a60dc475d8fb7060e412c86680bb0b82188c0fa803703421c7c7dc41b186a63b3a0afce8b0006042c32b8353065603847708ecd003a05340c182a9044a057c0d4c1b12102188c8f1415f8216195c1a9800301c2060c74582d7003a05341959241044a45443e086cd054a062476682ab05520aec0eb85cf19d6057c0e680bf0351075e001868d09de04ac0a08465030201ec61d410b83ae000c085846d05ce089474582d70656053492082a503120a141bf81fb022611920ebc48108ca02fc1b081d682170dcc085421b8436020a085c26d021603e40fd410b88da021c08580ab03f60a9c11e862701b20174232410b88da042c0fdc46503af11b47458abb017e0902085cdc905ce05341b782bb1d1609bc0eb8369053e0dec32381fb21be0e243d9811302161c340f790e71b9909be21e86f10f8a3944304826f08c911b61ab8ecc88d70d5c852424186ae0902214c42919d240441fa44698b7a14b2233cc2f197605046644145828a343c71d812d190105160a28d01025e31ba0a2c131028a3102231c2c705a20faa230c1750c8e060222cc65f07790af619e830f057a0efa225d0d513090fa61f383cd19190f9e058829907c60f2c641429987ce0f9414c40b1816241e41f483d31cd9112616f86f484f709ec7204445895212ac68e4441888a1b4422085d6888f051467144458da211141ed83c31905111663d83cf1cb510fe1ba900e886b25bc5248add15b61e3c555436786ce3952088c34302210d5616c81fa84ab0ca41c98595056508be32e8578807f00fc06d422388ee0292104c003054907ee293865d09ce07ea0ebc0e1045d0706273867082d70cac35c861481c314ec070410d84f2356a070c0e102d604347ec416b821a33c489f816b01b1043605e81d681c30cac0ac833b010e0cac90f8355013607bc0508093021a038412a82090ae215a433581c082d7088c04680410cde088c23f84f9227a387a070c35501c23f340b5801119e103861aa832b0a1a038467840b3831a0da4059833688630b7c16c8ec505d100be2c985990c6d000e001802e80a3000c02842bf80060afa217c003241d10ae001889e884b000c4f344238006252a20bc00314dd101600184668807000c58543ff80062c0a1fac00308d90fc6001846a87db000c52143eb800629ea1dfc00315810ef60018ab8876b000c55843b380062b3a1c9c003144d0e3e0018afa8713000c4c8438780062c1a1c0c00315d10dfe0018b1086fb000c4bf437b8006261a1b6c00312d10da6001895a8697000c4ba433f80062bb219ec00315bd0ce60018ad6866b000c43f4329800627d2187c00315310bf60018aa285d3000c54342d780062a9a159c00314050a960018a2a853f000c49c428d8006288a145c00314390a060018a0e84cf000c4eb4253800626aa125c0031341090e001899c845f000c4924227800626ea112c00313b5086600189cc841b000c4e241e380062c3a0eec003158d072600189d2835f000c53041a7800629aa0cdc00314cd06560018a4e8323000c4c6418d80062a7a0c1c003132906060018afe82fb000c57b417780062bc20bac003152105ce0018a588297000c50a414789ee106207ec00315da052c07e84f115d503f60018aed028e25dc82f8a510296137c07e8ad90a4e19748cd87c10f862b9c3b086cf035d05be3768761108d052e0b7897702962bac0a3cae701fa2b641d2834f09ca051c868416f800619cc576414b800611d457640fd80062bb423e80fd01ea25da07ec0fd0006150457641478f821d84080884681fb2bac1a780fd05d103d60a380f50136055207ac0f5028f000c57681471ffe2baa0a3c003028e2bb47ab8ec509262a240a583590b2a2aca0a5c533054a442412f414780062bb429981551a46055c1488a8906063d9c559816b010a06042ca8aea81fb1d8c3788101087a3b140018a8901562bb423e84f715ce0364273884705b2020422782f31c89009e3498695004d03ee03083bc816b019c6e240af815e051c07d80b507b6) (ReplayFast.packedGroup 6 0x95e12b82671c7612c47274267895609ea126cc471aaa04bc66e40dd81ba0932054c0a904cd0b8e9568d7c85c341ec14642c383de0552160c3c10ba90abe1e08404855b0f041fa42a987820fc2152c3c107210a6e1e0839685330f041ca429787820eba14ac3c107590a161e083a884fb0f041d5402187be008213ac3e1004109ce1ee802084e3117c010426f87b6008212ec3d9004109661f2802084831394010422387aa008210ec3d30041086e1e88020842f0f3c0104213879a0082106c3cb004107ae1e4802083bf0f1c01041d7878a00820eac3c30041073e1d38020838b0f8c01041758ba600820b9c17502e5070e23b9014836b0f6421441a990ea000a0d2d0a10005067e28d81b48327071c0cf41919b7a4ab4057418187ae0082089c113017e06e4120417d83ae0cda060c0c10d7d05de295819080d7197c34b864706461afc014c02909f6140c34e806b0f5905d62228d1909623a120b9cd111ce612b473c416d851219bc070811904f905ae130811c82b701f403c8022822f017410d401380ba46647e28116801b00340098082815f02bc20d802082971224252411b874a0082082c1d7082d03963118dc5010d030634b80f281630b84224407580ea0082043c4190162008200bc0e11d8a021c82f801701ca030482f801720a20954101846301e60c7c1a1835b02da14742be80f9020a0efc2f9851b215d041607a838705fa436c12387ad1d221c4c35982950c12064a07ac595032e0c3a072c1a905d102b620a8441004100260048020813b12ec28084b880d3149c32e84e714e500de745801d00d200dc2114069853e07fc1a8809d00d2060c6e4887106f501a60b581ea809313bc0104029869209d2012c2d909ce19742938024804300a46e48021009225b410b806923062b52034c02100521a1419c4049804200a4111833880530084024821701c200a45688ad320a2417c240857b140e291c04880f4809301240108ad3009201a401080291da641445038a4715a202b456a853110ea024456c40ad804206dc32e8ad9238e15ec4b6406980420124568802920be25b482880e5140d012601484810d7a3b8486a8351023500a60bb905100420ce4070814b06f900860248029004214f40244021820a01a408d80ad0042460c4e140ad820a01240ad831f02ea25f482f82df14ae02b457a415b811a2602010c105023600848c18afc804314bc0248481020a0c7c16f85e71d66044439186090cba3a54010916114ae02ac3bf81a501b1045607882ec820b085c08281148093070c0018181063e0df402487a9071d01260018181063e0df414e8049042e0d0c1af843106ca1c8c0ad8173033a05f20e1c003022a0d7c76282df0425052e072814a82eb0c7c34b834321a21f1c396915f022b085c08a808d009104560ba8115042e417c82881a314b6015450b41a38636197c16483430c8e20e483184fb07de04dc85441758cbe0b24144835f0d7e3b1417684610c79045616482171d8a414482f8a93145e27b4240828f014a2a2a082c57b0005039607281150e4a1efc1a7815d042e000c0c090db21621ecc024870d020a475419c410580063b14678801d02ea11840748dcd0419039608a815d042e1bac8f980f90f7e14bc1a78ec5021204142f981b7064a436c07286b10f6a195c38183b915aa0dcc76c8a57011e438a082c7250dd6057410b8a93244204147918af8822b3a6486d81151d2a1c8c08481810dfe057410b814f1d8a2a4c190922115b204141958ed904b2023c024921f05ca271a08ace9921b6057410b834f021206042408fff22922bf2084c0290005041652d837315b101a616e81c706be0414084806920a23b1454781cb05e63b02084c10515fa0c7c1c7834305ba085c82f8a5706c61c8c748907b15e904168288eab0c7d03961a08104818707546f38de51bc60f0c02440b78a4e197416f811080d341445094049877a12047ff811b077a085c82f8a3b009241ec55a404980d22aa41de821720be28ec3e3872d1e721b2c024406981c2085c1de86bd0902435408d4049a0a227ea00cc0b71e1e006420d810901ca009c1cf8049054e01a40e280c301ca0c24153806923d903960248f0f016e006420c84cf02120a9c03481c50a9e045406d80d90f36475c1c28630803302dc78780191dde02c200cceef054e01a408481c303be01240d1821d1f023bc408a80e5003233c41768fd7039d087615380690212071400b8048821302dc0248f0f054e01a40d191e90b96172405880e5021207bc06d40e581f20aec08a821701ca134c28e853106fa0ef479286ed0e2e116414d40b780920a9c03481e5043a0ab429a8ef1016d087624280499dca012208dc66f211e352a024cf0f0092106412e82a7034603e415d821d02360e3a10ec2a70cde097478780490832423c7ab82171a95046e17183bc80933c3c153806903ca465410e81190b8a046c3c1804920be10440018631055e445212ecf0f054e0f0405881e50235096e20e875721bd07f61a181b683af191c34b825b03fa06540eb82d3011a1afc1f682ed0cbe18f2109c6bf04ba35820fec0e1084605740eb832b0c8e37240d7851b1da247ec3d983ed0e1a487c125905119e2141c21241d7884614bc32383230d2e065435f82d308ae05c439287971d663a6428d86090d3606bc2f681d683f7)) (q (ReplayFast.packedGroup 6 0x3cc07081bd1d8a490417580a9800200c43fe825501520b5417e40f7a0a2038476280f7039600020d0c62508fe388c6ff83f7045104260848df882db082c7314169886237d2010c0211cbe31dc10e8e56804305a401081eb1cd505a663f81d7190d04460938d3e8213318c0f58e0481f3317c10b8df681df099c50440e39c02075470640a59d8a025c82880a501c628345428321021203f4323868720a2283486d869b03422b72071c48119e23c7c35e914706560ddc2ac835102320bbc23284f7093201e413d827903d2345c0938c8a814b025c24080a5149a1af48a3832b06ee25241a8816d1481029604b810920a20dcc00b803d141a2a1407e897315ba076c2f990db0a3620943d691fb0c123a547488aaf02920d5c0ab8305060e1b0c11f82f30665025e13e80a520a21adc7628cc10a5e025c05582df02e2494a04bc48101ae024c06c80710a5e0d0416f8171221e04440718eb30e46195c07c86091d2a44b40b480e901de103404b804882d3055c1828303060e3f6c11f81ef00be1dfc15c822c814b41442408169007a080c05280ab126e2524119898a82d33b1482886b704fe14ac141828502d241ec3df87c71d321cb43658a291436470c4f94169868641441498169002e08b451981a3148105a649b898508b605a2141c6b706863b14828808d126e264c4ac90d3130909fe828829504fe023416f89370506264a13fc66f04fd0a564c5801714c90a4e4c9801714d909fe762827f050b0b241698a7885070a3c4c2427f9d8a0d7c176822f1be509f6084848120a21eac7628559205a13dc26b827d02e209e4090902e84fb264c4c5893712b2191c22585f304e23a0c18b8e8084ef11442268c9883870e6c27b81c2834317b405181a120cd007e2b6801f249509d683e9001208a3ae20f4c1e903aa085c63e41e9990a09bc72e416b96021ff455e404f8506013c2f0830303d23c2a08fc0c902d502663238098804b0d5408f8024846b012434740298cbe191c191802880d70cac1b6906900d608c676283688453077c705420b991607ac7384167a0ce059c0a141db84160c844f541d3889a113c65841899a8212a469e417583120002003c6bf000d049617a8293095a12a46864121805e4a2a082cd4b0b0a1a0433f8d88819b47ec194401581120052032c105066d005621c84208003019462b8001002a36aa032c0011b5605d40668065081236b40008dab0d0612746d94065824236a406680011b56369403283fd1b5a36dc34485830d0619f46d18db31b6a08a47d18ceb1b4216ac0928cc304ee074c6d7842703b6071c160878d04471d5415641db800236ac066806507fa36b43418db30cfa36d43448da3045233ac0928cc300c211947d740659b4e000406681210822088c0328da903b636c422682850e7a1d540908da9055203320edc121000203340ed8410844716bc6d881db8c4636da029c053089e0abc13e4175998604dc690412188fe03360008dab019a369c10d8dad041a0be46d440cd877600046d585bd0b8e36b433e8db480cb00042738daa802b05046904001802a11fc000402b889a0a54186873c8003005427b80651b4a00540008da707f6315c01580cd1b5a160c090878b0e660a6a090c175024200046d380cd1b5a01946d28583002a076c6da84c5016a36c42d282c083b703346d680651b4a160c09080150b4e0b020bac0150002369c1fd80d8824300540008da707f6315c0668dad08f6071c85381db1b4603647e98fe30e7608d431a863106de1a9435f400180ca36946d480cd074602b4090800102ea032464a4175819a06d46d6412180ca03341d180ad002a020403280cd074602b46d28da91b5a04840288c9c8243005425380cd1b5a16a40648c9519d2406439880591e6a3684142873b089a36c2032c015080e315c24c832d198500560668dad002a315c1118da705ca03346d6801518ae09d40904015819a36b41188da3002a3684110827f1b4900560668dad05ce005467584c70992369c6da81df1b4a125c33b8db2802b00546d284990672330a00ac0cd1b5a01940ef8da7056e36d40678c951b6e00b42c18175002a18b437b8daf0e6610b41cc42e780ca0c9c27c4065819a36b46d4825d042636946d38497056e01946d94231819a36b41738da703be369424c823085cf40dc172d2d719d509fe0ef8eef1b4d03361738da705ca315c20780cd1b5207546d284990247419c81940cd864e0b9462b840f05ce369c0918da503aa36a4312862b08f2033c0668db11b5e325464e842d08a60ffa118ccc3026a3482091c2e518ae103c27c8499092e330c6d983491b5208c46d1812319d619ec13f8db484630b9462b8fb51b4200e420782e71b4e07c47fa80830b72016c6d8823d193a1ec4118819a8693126466182e518ae40cc23d8437097e33ac19cc11f1a410cb60998d2085cb0b946d482e71b4e102c0f58da5080240ba193c5511b6d0abe7a182ae861b1d5415442e588ba01c417241218242369424c8cc285f318bc6db42e78b7a3e0c67583f90776315c0938d2085cb348462b80d901b604cc0938cc304c233aa171cfff1afe362413d82131ae509ee6de838b01b109e66c38d6f04ba07541718d9684cf0a2c16f8481068604247628fff143e27bc50d80698c8e01a2086c279021a31440968ce482df1144226816f0879) (ReplayFast.packedGroup 6 0x29635e800281431564001409f8aa6000a04ec5510005025605a80d880eb02940014065807e02b2020c0611b8900de2788002806309340378c3e80533b94056401d89860a5a007c10109ce33ea003c5b503ed000e001800701e601046e4801d0052027c1bd800f0a36436c34c829f0bda02844e88fc08053000c0798007003a00a46e4865f1d8a414432980ba805337248288094803b3b1400180750f661eb4748800701e6003c0a7852f1ca2454485890bb0cb20fac3239051056600746e483bf0a3633c40ee80e904b6425c1248706803b000c07986470646001c21586590cb61c3467881dd01d2182c135818f0bd1003e020836d00520da2001c00f1d16003c6e49051001e00dc018800302160194195801d248202743d687b51d221c0c17085ed0006019419286bb21c500c6195801d248200c201bc0410006003c0858065069a414414480090656372400e9241006e053c018809d0f5a1ed4748870301560cd4194830f04a614bc7289151064a07fc2f985ad0c1a196438d818b042a38542d980dd033d02ae04e87ad1d2207ec0ba82e0813b00c405d91c3051605d410c403180060b5c11281750411003e82880310012000c07e86bf050210c4007879d0f5a436c19e80a3137e0ba43238f2f0bda18dc8bd85cf0469003e00480030d7e00c4020834b1d22394430486330c6a173c2f691510862414414080fd001e027476282e90c8e3cbc3d986cd0e1a1a3c09b824f0092177c113409d9d223a542ab8d8680630d7c004804100060d0c01886bf013a18d431b86090bda10c405980ab0f5a3a4472881770d6502ce18f834306ca3acc39284fb018902ae1af80311e6e05c404fc0410c8e08c204ec09d0bbe0d7c0018ec503b50276004835f00061afc70b8007086237d404c8e0f041a075410b8e211c0631ac0178221007207c4819902b1f0e058492b40998b7a01b2003c007018205a2003c00305763b1400340958566436c1df403181e6000c07e81e3006201040c18171033a105c04a820104121afc18e800901310256020800303060b1c0b882db076606741128383082d00c60018041030603f40b880f30006078c02081830062025204cd10f05ee361a018c00305ae00c4020818301fa0b4404f90ef0f3102560ce841680831b9c04680410cde0384060843106cd024622680e2807f00e401f408f99b6050467d407585b20b341f5406f80de050436d406f80e20934096844680d70d3c29486b50f821f0c3b086cf09660274282857480870964106818118e9006e72682131c7500560f4816c80131204001847908ba002400a81e30806105c079808d01290056004848108f2414400a801b011a3b141ce82548037117403740158902005400484790036003c19e80910329006e004848100363b140be401b802a120400d8431051d006e00d848108f20ffc1bd81711101006e0048015090211e400d808d00860efc762830f057a0262021c08d051e3b14217401b811a0fb4762839d01ea069a004c481002a414400480f3037a005c23c801b00860cf414e83be8087120400480f320a201ac0ee82b30be6436c3a1804280d7120400480f30a36414423c8015002e006c76280cd20a211e42408015002e002407981530035010e240800901e6146c22e841d215610cc1c6808f02aa05642b78303060e034411f86210341006e1b6834b06f60a7c86d8ec50f720da43968268802b120400a828901e6010c00d801700d5006e021801500361204828847f08ba01d4146829f084a10741a2907b0a56184c3e1874f0d9e02ac22a8fcf02360e4a03ac0430902005400d828901e6436c3d68e9101c207d2021c01b0902005414480f30a3611e4828845d02ba053c1a38ed908ca3b14297808f00ea01bc07f83250be6436c3d687b51d2a1d240b2843301661074123804303350056240905108ca3b1403a801501c200dc1b64075801209b47bb818505dd005623c8ed9019e0cac0ab80e11d8a006c240800320a211740378075002a019203ac4810006414423f81dd03c60d4400e85f31dc207240cc81e70c5a01d462c401b890211e4828828b07fe3b14070830f06f6032c1df810b003606ba065c0e10cda0dea04ac015030501be145828d053e109400ac34f01ed002600480cb0ade0552004c00908fe0d5c2358239047e412c30b806f002a1214068809b01261c7c0a1817a80df033c7e44015802e120429b809501a20c2400a8fad03dd002600b847908fe12041838315040a081c2108fc7019e032c04d8157012a05240dc862500de09d429b8795092a0022037c1130e3e132c03740f7883a058a05ec0b508d23fa2054c067015900ee1db8e0680033b14000403186360c8c19f4001800203841798d3901c20cba000c001006200ec0ac81570152033c2a440a981c20004018803b05d6055c0ac80a901b2098405e80d398ba049c67b40bd827e04a461e40a989020002018c00101c20c0c7b387bb011a0bac240803101b60544054813f026a30ba054cc5d02663312018c0c904c60552000d05101c203dc001801703460c64198808d01a601cc00b82bf05d60004018818701e6000c0e580a9059e02f408784248003000c00081930366072a069c33705ae0634069836a83b71afc06991528347414407b81a3012b3d7c04a41cb8432090c112828f0495068e92b833b017a))) (q (q (ReplayFast.packedGroup 6 0xe06e80a30006003a024c07320a2017a000c017016602940048ae705be05c44c780730002414402a809b144a03dc18e924b1bce045403a40178166005c04f809d161a460c024409d802e0c7c05b8106802f02940598ae700123b145418647019a2b8c04e80a7002e292a04ed18312e1026605d8fa8812f3b5407f812d00ea05fc197847f01ae036c03f8097017602640a682871fd2095c0738154813302ec06d810b0a12128c7b18de9025633da04bc17f05e5024e05d80a080fb11446554065889a114c65640619922355c6a981b51a9d0156055845d002e06a416f8001013603dc02f8ac914d2289402a831d1542492c078809680bf005c02f8a3f14ba278c0cb86e7012d017e18f835f00be2af4077816b00aa03c454a405f85be146c14789ff037e3b144f840018002036c06b815502b201f405c8303019d013e05280d08093263c3b683011542053c56440338066328a01fc093021100ce22880e2801b0374006401b801203a400d400d8012005400680a51d8a0122006c0bb0012001402180e1001a124401f83a10ac20c4c28a400d8012005405280e10176002400a8043006e00cc032800d01923e1c041814900be018431181a9047a3eec03a8ec520a20bcc027809d056a09c421a40618106018476282f3065e0302032c0bb001200dc13d8009015a3b1405d82f3065e0262019c0e10176002401b803300ca05dc0494065801202ec01b827b00c9038605d800901b63f2c07040e982ae075412e8e0881c3002411d40438012010a060c0c103aa097471e40dd8012135c20f8166809f00240278499018b00fc8339030809f0ec41af82f3001200dc0bb8fbb009e07546f2404f809e38da04cc009013200dc0bb404f8cae0d7c06287df001205dc1af8de3065e024c02782b51e160d6408b404f82f207842df804e818b0d7c17882fb05ba378a060ce35042638ca04cc09903aa09bc637409998da085c719409381f207541378c608097012c666813f197d012e09981391aa5012600482f3065e379a021c0c1002900ee0048014803700240b48e12801f010c0498039001e0e8404f80750012032c0a181d11ec636f4025801b0076084c0af81248077057c0b9401b8086003c04f80490075003e04f800f048201d2007c0a30126027c6de810f00960024021803902a6035c02d8083001e079400d8135025202640e3906700ea3d8c0e7811b1a261e8c68c409999ae3d8c687400f80120284052800e803f09440b082ec801f027c004809300960284070861f008600e406b805b0106043c676809920ce3b147b18251057601d408d800f003e25c204cc093013e36f4703401b80363912025c04b00120312025c093008600e404c903301ba08f408080fb01d2043c04f8f590012041c120804b194a251c1228a4a820f027c03a40dd80120324050862901b9040600480a5014103ee04981230085031631180a0813f002406640938012036c021803f0126021c05190308133017c80e4043813e00240248043013205b204fc00902ba024e004809f018a09ea021cd250012010a00ac0a101760344035837904f63b142328cf11dc212641a882ef00f20052035c0d1014202ec07d80f500d625cc080897080d7034405080bb01f603d413d80931a9a041c08d806a8127034403a406b80d6024a080c11b01f6028407a827b028e39c413884d712dd01ae05084df020219740b7806a820f041c080897081f7028413d814701f6361c13c8d7d042e084c62a8d9709ae40ca07dc171014203d40a390511d8a247c03a84d700d203ec4c781fd126903ee13d8271012501a616f817106be0d0c07d806912a900be01783a0820f02840a390511d8a247c03a84d7013a05c44c7835512ad02764b88a0b01fa06ec56d40939ce2017608d8074806b058c01b817b016618a40498163018202740ba8ec50069004e0098375042100d6056805d1ec644fc01a810680bb02b402e90510586447c17f814a820f0d64083826482f7024c96b81628127058c01b809282af37e46fe82131bed03ee4c4817101f9024e0ba862902c60274049827b0159024e00281630182027405280b302ea024c064805b018705540e685128127001406b9051223e445433580fb070a14543ca848902f6024c0ab8d2302b6058438082f3018505ee02f81ee82eb058c24c8fa902a905a670281df1bf1058e0b18629016600240ae806d20a244520b1c7450c5a18a40ba808680970904025816282cb031404f41638482046c735415d82d20572021c16502c50086010804302db00840b68c7903aa32020bbcf59054203620bac0cd076e06420b6c021042e09bc72c416982da07140b4416d82da08340c08e5a82db39840eb8e6c82d3057410d82731cad05960b2820d030237da0b2ce0503ae37e20b1ce071c2207546fd415d82ba397c72c82131cc905760ae8e6b03be39ea0aec1d504ba39ca001c1c30005025e04b800282a70b8c00140138026000a0a8c3730005053e2878002829310fc0014147a05a000a0a1cdc3000504b62e680028227051c001410f8cc6000a085c6f9000503fe2a0800281ef0a4400140f58f56000a079c1f900050386846800281bb1f3400140d1a1aa000a067c25f000503367ff800281973d5c00140c58a62000a060c54d000502ee27b8002816b13d400140b38d6e000a055c5330005) (ReplayFast.packedGroup 6 0x340638067003e005400285df0fbe004400480d901b60214009800d000244940f9800b20a23b148724001800202941bc40018022002406c80db010a004c0069139224a043400c830b0606005c2c880c700ce003c002800106ba113415a8145016a407c82891768033004400480d901b60214009800d2272006c8928ecd002e46ac0588018802f0044002832f0176005a00dc5df0009003600280bb0012004406c80bf001a03b400e400d80360034004801101b200840d8401d803600340a880110d860cbc00b401b801a0544004801101b6001400d82f3035a007410f820e803b054400d82f30012458c002401b8012004406c80bf01d900360a880090022036405f801b001a006200dc0ed0e01006600880030026001400b80b50232034a00bc02100610046002807b0076000c0048011002e3b9c05980a520a203b400d8468802f0024002801107f60592008c011000a01ec00180ed000a02040048097065e0bcc06480648023001403d8464800f002402080948007004404f8007000a002469f8c4500f6000c0238ee507fa371469d8d43047a06d40648c8e800700ec00180170c52350a00bc03b0006187c69e85a9002e336c02b80091a7e00140158d46802f001405d8013013e04641448d3d002208ac0028d41002e34e415382ab1a6a009402c85b7003a06aa00bc013013e001c6228f63027a32ea008c003007618a400280110102005c04f80130046101c1f9800f003203ac69c8d410262336a011c0270046003a013c00900220014040801700f600ec04f8013003203240758061004e3b9477482b5014a02c2013c009000a02ec20840198032008c13b8000804700140088081002e01ec04f83fb1dd2041200cc0031a8e187c01d4017802a001417980170021001e00c8006801b03b41764007804e0034004807101b603640428003002600140168087015e0a8c03380cd0046031c0a881d91dd200a4037800705d500b6013800d001201c406d80d9010a000c0098005016a026402d80ad018e3ba4016835705720c44158402d801201c406c80db0006026402d8005016a02b47748d4b004e49ec17d80ed000d00a61ab8674804f002403880db0006001400c8027016a026401440278012021c0668ee48033000c00480050c52024a006c0710006001405d8009000a03cc00481430142036406d8085002644e40318261000a43dc08c844306ae047425180190d4603947638629009d000e004800d000a34fc6a280031a86004420483fd1a76109c2c48027192e0324647802d0532088c39a40279a7a35040048d3f000a139c0294011801a350400480d901b63114024813b04c2119a001c00d1a82001400485cf0006036406d8c45010a0a8c024813b0022119a001cd450afe002469f8005010201ec0018d3d007234ec21380268007002469f800d0026014400084e90005009e15687530e660a92010c00901b2047c06d4013825a0012007c009001e00840958d3e801f003c0048cf8801f00340048e11001e04dc0048d3e801f003c004801301b2036c1308c3680270034004800500fe009c06f81650025009e0048cc6804300240068e108037028c04b401780f603b2007c00d001e002400b8d130282338200bc009003601c40438021005e005c0028009019603cc08c4017801200640388289055600cc00b929f03da009a019c0090032071c0228027a4fa370200bc009002e377c39c8de0802f013400b8004803f0034043401b801e002400f813f0036338200fc009001e340c00dc0710012036406d82610095005e36c8f96801f0024088400d817600160138005001e015400b8043001209ec25e8515001a056c045801a801b0014004801704f6010c0368569091a005c777800f25ae015401380791dfa0adc006800920a203b46e492bd003e495a013c0170086002400280db01b2028c042809b00ce008c24480768037022406b4017801a006c02a8043001e00242ee85d9004e005c06b80db00f2030a00bc0170076188c0068035019200cc0004035801a002401f4017802e00f4017c0091c09005e01b800e801b01ac007806900860024006803b0e8a12443188005002e1452006c06b00d2010c0078009001a00d400280d90c6212442f58514801b01ac780800f00d20024090802f0c6a003406a82cb046e0174005406b801e126483340438086003a034c00f0932002406240158012029400a4065800201a471c80651c8d01a60e9807d1c7d016e02d80a880bb002407a4017802e10ec06b403d80ba000200bc009006a40cc2f58630800706940808009002e01a4080801701fa000c4b7851b007a3b144a8403d8c8e3b4482d81c08007040400b8003069a00f44a040038202005c004800300d305944b940038202005c07e9051125e06dc001896e802f003c004801705be4144079893b0aba264a00bc31f0686003c004905101e601d40018ec5016e005c03481b71255017e6578e4d1c7601447224033812200ca02ac00d001d00e61f980390105013e05e80868043104c0104049811e049c0978d40804b06246a540018002002407a8025009e0cac1bb8351023219bc11780750206347a012c001001201aa00bc64706460092000c0a5002e00040838ec509ce197429390510006012456d8a831416146c16c82c4809305c41a182df14e6191c4ab808d0091)) (q (ReplayFast.packedGroup 1 0x3cc03a8001000e000c01d86230016020403d80ed012e0bcc19780bb0192139c02f400b8002002400280f3000e044a000c0090022036406d80850026) (ReplayFast.packedGroup 0 0xa80050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27023 : (runProg 6 (evenMask 217) (s27023,get4 s27023 0) p27023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27023 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),Z5448,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z6604,Z1856,Z1856⟩,⟨(R u120 Z2775 120),(R (R Z7648 u24 24) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4450,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6849,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u60 Z3062 60),(R Z7811 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4616,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5790 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2302 45),Z7344,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3530⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5275,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7462 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),(R Z5482 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1920 u103 103),Z6676,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2869 120),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4494,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1390,(R Z5630 u103 103),Z1390,Z1390⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z7095 u24 24) u88 88),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u12 Z567 12),Z5198,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5988,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3613⟩,⟨⟨Z934,Z5335,Z934,Z934⟩,⟨Z1761,Z6424,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),Z5526,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z6770,Z1963,Z1963⟩,⟨Z2942,Z7703,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z334 72),Z4531,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u12 Z1416 12),Z5675,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2220,(R Z7195 u80 80),Z2220,Z2220⟩,Z3318⟩,⟨⟨(R u12 Z583 12),Z5224,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u29 Z1556 29),Z6084,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2457,(R (R (R Z7427 u24 24) u80 80) u88 88),Z2457,Z2457⟩,Z3656⟩,⟨⟨Z985,(R Z5374 u103 103),Z985,Z985⟩,⟨Z1818,(R (R Z6485 u24 24) u88 88),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z7533,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4404,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,Z5554,Z1322,Z1322⟩,⟨Z2032,(R (R Z6820 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u60 Z3009 60),Z7742,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5723,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u60 Z2248 60),(R Z7299 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3432⟩,⟨⟨Z747,Z5248,Z747,Z747⟩,⟨(R Z1627 u24 24),Z6208,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2507 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩,⟨⟨Z1018,Z5422,Z1018,Z1018⟩,⟨Z1834,Z6544,Z1834,Z1834⟩,⟨(R Z2678 u124 124),Z7610,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,Z5455,Z1091,Z1091⟩,⟨Z1860,Z6620,Z1860,Z1860⟩,⟨Z2787,(R (R Z7654 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4463,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5606,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6857,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z551,(R Z4632 u103 103),Z551,Z551⟩,⟨(R u93 Z1488 93),Z5805,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z7351,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3563⟩,⟨⟨Z894,Z5283,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6320 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7468 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z5497,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z6704,Z1937,Z1937⟩,⟨(R u120 Z2877 120),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u78 Z293 78),Z4508,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1395,Z5653,Z1395,Z1395⟩,⟨Z2197,(R (R Z7116 u24 24) u88 88),Z2197,Z2197⟩,(R Z3208 u110 110)⟩,⟨⟨(R u12 Z571 12),Z5208,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u93 Z1528 93),Z6004,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z7405 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3617⟩,⟨⟨Z960,Z5342,Z960,Z960⟩,⟨Z1786,Z6440,Z1786,Z1786⟩,⟨(R u49 Z2578 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4364,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1260 29),Z5533,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1974 u110 110),(R Z6783 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u60 Z2961 60),Z7710,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4536,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u60 Z1420 60),(R Z5685 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,(R (R Z7231 u24 24) u88 88),Z2225,Z2225⟩,Z3327⟩,⟨⟨(R u12 Z588 12),Z5229,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6100 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2461 u64 64),(R (R (R Z7431 u24 24) u80 80) u88 88),(R Z2461 u64 64),(R Z2461 u64 64)⟩,Z3675⟩,⟨⟨Z991,(R Z5382 u103 103),Z991,Z991⟩,⟨Z1822,Z6500,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z7551 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4427,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,(R Z5564 u103 103),Z1330,Z1330⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z6825 u24 24) u88 88),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3045,(R Z7767 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z459,(R Z4589 u103 103),Z459,Z459⟩,⟨Z1450,Z5738,Z1450,Z1450⟩,⟨(R u60 Z2259 60),Z7307,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3460⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5253,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6228,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7447 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨Z1025,Z5431,Z1025,Z1025⟩,⟨Z1838,Z6560,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4278,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),Z5462,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1865,Z6636,Z1865,Z1865⟩,⟨(R u63 Z2805 63),(R (R Z7660 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z270 u8 8),Z4476,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1375,Z5612,Z1375,Z1375⟩,⟨(R u106 Z2164 106),(R Z6935 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z557,(R Z4644 u103 103),Z557,Z557⟩,⟨(R u93 Z1493 93),Z5855,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z7364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3570⟩,⟨⟨Z903,Z5298,Z903,Z903⟩,⟨(R Z1733 u42 42),(R (R Z6348 u64 64) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2550 113),(R Z7472 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,Z5512,Z1167,Z1167⟩,⟨Z1946,Z6753,Z1946,Z1946⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z317,Z4518,Z317,Z317⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨Z2209,Z7124,Z2209,Z2209⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z575 12),Z5212,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6020,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2409 109),(R Z7409 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨Z969,Z5353,Z969,Z969⟩,⟨Z1799,(R (R Z6456 u24 24) u88 88),Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z5540,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,(R Z6789 u80 80),Z1987,Z1987⟩,⟨Z2990,(R Z7717 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4555,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u12 Z1425 12),Z5708,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,Z7248,Z2235,Z2235⟩,Z3339⟩,⟨⟨(R u78 Z714 78),Z5236,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1580 93),Z6156,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2478,(R Z7435 u80 80),Z2478,Z2478⟩,Z3689⟩,⟨⟨Z998,(R Z5391 u103 103),Z998,Z998⟩,⟨Z1826,Z6516,Z1826,Z1826⟩,⟨(R u60 Z2642 60),(R (R Z7569 u24 24) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z4196⟩⟩,⟨⟨⟨Z141,Z4434,Z141,Z141⟩,⟨Z1344,Z5587,Z1344,Z1344⟩,⟨(R u120 Z2068 120),Z6832,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3049 u124 124),(R Z7775 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4598,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5756,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u106 Z2269 106),Z7313,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3465⟩,⟨⟨(R u12 Z783 12),(R Z5260 u103 103),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6260,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z7453 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨Z1035,(R Z5435 u103 103),Z1035,Z1035⟩,⟨Z1847,Z6572,Z1847,Z1847⟩,⟨Z2752,(R (R Z7640 u24 24) u88 88),Z2752,Z2752⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4291,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z5473 u103 103),Z1128,Z1128⟩,⟨Z1869,Z6660,Z1869,Z1869⟩,⟨(R u120 Z2820 120),(R (R Z7667 u24 24) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u78 Z282 78),Z4490,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1383,Z5620,Z1383,Z1383⟩,⟨(R u106 Z2177 106),(R Z7073 u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z561 u76 76),Z4687,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z7377,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3578⟩,⟨⟨Z930,Z5317,Z930,Z930⟩,⟨(R Z1737 u42 42),(R (R Z6404 u24 24) u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2554 113),(R Z7479 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4340 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z5521,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z6757,Z1954,Z1954⟩,⟨(R u49 Z2895 49),Z7697,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4522 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1412,Z5667,Z1412,Z1412⟩,⟨Z2213,Z7168,Z2213,Z2213⟩,(R u120 Z3305 120)⟩,⟨⟨(R u12 Z579 12),Z5217,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6052,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2435,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3642⟩,⟨⟨Z979,(R Z5365 u103 103),Z979,Z979⟩,⟨(R Z1813 u103 103),(R (R Z6472 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z7513,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4386,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z5546,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2001,Z6801,Z2001,Z2001⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7734,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4567,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5715,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2239,(R Z7293 u80 80),Z2239,Z2239⟩,Z3357⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z5241,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1591 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z7439 u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3704⟩,⟨⟨Z1005,Z5406,Z1005,Z1005⟩,⟨Z1830,(R Z6532 u64 64),Z1830,Z1830⟩,⟨(R u120 Z2661 120),(R (R Z7575 u24 24) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4206⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4446,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1350,Z5592,Z1350,Z1350⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6841,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u60 Z3055 60),Z7785,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,Z4603,Z512,Z512⟩,⟨(R u29 Z1473 29),(R Z5766 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7335 u24 24) u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5268,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6284,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z7458 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩,⟨⟨(R Z1040 u88 88),Z5443,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1852,Z6588,Z1852,Z1852⟩,⟨(R u120 Z2764 120),(R (R Z7644 u24 24) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4258,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),Z5449,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z6608,Z1857,Z1857⟩,⟨(R u120 Z2776 120),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z191 u76 76),Z4451,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1357,(R Z5600 u103 103),Z1357,Z1357⟩,⟨(R Z2107 u42 42),Z6850,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3066 60),(R Z7816 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4627 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),(R Z5791 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z7345,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6308 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7464 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),(R Z5483 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,Z6680,Z1924,Z1924⟩,⟨(R u120 Z2871 120),(R (R Z7673 u24 24) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4495,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1391,Z5638,Z1391,Z1391⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7109 u24 24) u88 88),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3195⟩,⟨⟨(R u12 Z568 12),(R Z5200 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1507 29),Z5992,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7400 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3614⟩,⟨⟨Z936,Z5338,Z936,Z936⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,⟨Z2575,(R (R Z7501 u24 24) u88 88),Z2575,Z2575⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z5527,Z1200,Z1200⟩,⟨Z1969,Z6775,Z1969,Z1969⟩,⟨Z2946,(R Z7704 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z340,Z4532,Z340,Z340⟩,⟨(R u60 Z1417 60),Z5678,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2222,(R (R Z7203 u24 24) u88 88),Z2222,Z2222⟩,Z3319⟩,⟨⟨(R u12 Z584 12),Z5225,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6088,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2458 u64 64),(R (R (R Z7428 u24 24) u80 80) u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3658⟩,⟨⟨Z986,Z5376,Z986,Z986⟩,⟨Z1819,(R (R Z6488 u24 24) u88 88),Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z7535,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4414,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,Z5557,Z1323,Z1323⟩,⟨Z2035,(R (R Z6821 u24 24) u88 88),Z2035,Z2035⟩,⟨(R u63 Z3011 63),(R Z7747 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4582,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R Z5726 u103 103),Z1440,Z1440⟩,⟨(R u12 Z2249 12),(R Z7300 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3434⟩,⟨⟨Z748,Z5249,Z748,Z748⟩,⟨(R (R Z1628 u24 24) u64 64),Z6212,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7444 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩,⟨⟨Z1019,(R Z5423 u103 103),Z1019,Z1019⟩,⟨Z1835,Z6548,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4273,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5456 u103 103),Z1095,Z1095⟩,⟨Z1861,Z6624,Z1861,Z1861⟩,⟨(R u63 Z2801 63),(R (R Z7655 u24 24) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1368,Z5608,Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R Z6862 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z554,(R Z4641 u103 103),Z554,Z554⟩,⟨(R u93 Z1489 93),Z5809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z7352 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3564⟩,⟨⟨Z896,(R Z5286 u103 103),Z896,Z896⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6328 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7469 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5501,Z1148,Z1148⟩,⟨Z1940,(R Z6712 u64 64),Z1940,Z1940⟩,⟨(R u120 Z2878 120),(R (R Z7683 u24 24) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z300,Z4514,Z300,Z300⟩,⟨Z1396,Z5654,Z1396,Z1396⟩,⟨Z2198,Z7119,Z2198,Z2198⟩,(R Z3209 u110 110)⟩,⟨⟨(R u12 Z572 12),Z5209,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6008,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7406 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3618⟩,⟨⟨Z962,Z5347,Z962,Z962⟩,⟨Z1787,Z6444,Z1787,Z1787⟩,⟨(R u49 Z2579 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4370,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1261 29),(R Z5534 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1976 u110 110),(R Z6784 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u106 Z2978 106),(R Z7711 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z383 72),Z4546,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u12 Z1421 12),Z5693,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2229,(R (R Z7235 u24 24) u88 88),Z2229,Z2229⟩,Z3331⟩,⟨⟨(R u12 Z589 12),Z5230,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1567 29),(R (R Z6124 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2466,(R (R (R Z7432 u24 24) u80 80) u88 88),Z2466,Z2466⟩,Z3677⟩,⟨⟨Z992,Z5384,Z992,Z992⟩,⟨Z1823,Z6504,Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z7555,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4428,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1333,Z5572,Z1333,Z1333⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z6828 u24 24) u64 64) u88 88),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7769,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4590 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R Z1460 u76 76),Z5741,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u12 Z2260 12),(R (R Z7308 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3462⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5256,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z6248 u24 24) u88 88),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7449 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3739⟩,⟨⟨Z1029,Z5432,Z1029,Z1029⟩,⟨Z1840,Z6564,Z1840,Z1840⟩,⟨(R u113 Z2719 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4280,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),Z5467,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1866,Z6644,Z1866,Z1866⟩,⟨(R u63 Z2807 63),(R (R Z7661 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4479,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1380,Z5615,Z1380,Z1380⟩,⟨(R u106 Z2166 106),(R (R Z6945 u64 64) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z558,Z4675,Z558,Z558⟩,⟨(R u93 Z1495 93),Z5956,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z7370,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩,⟨⟨Z920,Z5301,Z920,Z920⟩,⟨(R Z1734 u42 42),(R (R Z6356 u24 24) u88 88),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2551 113),(R (R Z7473 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4328,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),Z5515,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z6754,Z1948,Z1948⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7688,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z320,Z4519,Z320,Z320⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨Z2210,Z7138,Z2210,Z2210⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z576 12),Z5213,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u93 Z1533 93),Z6024,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R (R Z7410 u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨Z970,(R Z5355 u103 103),Z970,Z970⟩,⟨Z1800,(R (R Z6460 u24 24) u88 88),Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4381,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z5542,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,(R Z6790 u80 80),Z1996,Z1996⟩,⟨(R u106 Z2991 106),(R Z7731 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4556,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u60 Z1426 60),(R Z5709 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2236,Z7249,Z2236,Z2236⟩,Z3341⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5237,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1581 93),Z6172,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7436 u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3690⟩,⟨⟨Z999,(R Z5392 u103 103),Z999,Z999⟩,⟨Z1827,Z6520,Z1827,Z1827⟩,⟨(R u60 Z2648 60),(R (R Z7570 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4198⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4435,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1347,Z5588,Z1347,Z1347⟩,⟨(R u72 Z2069 72),Z6835,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7776,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4599,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5759,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u106 Z2270 106),Z7314,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3467⟩,⟨⟨(R u12 Z784 12),Z5262,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R Z1654 u88 88),Z6264,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R Z7454 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R Z1036 u88 88),Z5437,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z6576,Z1848,Z1848⟩,⟨Z2754,(R (R Z7641 u24 24) u88 88),Z2754,Z2754⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4292,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,Z5475,Z1131,Z1131⟩,⟨Z1870,Z6664,Z1870,Z1870⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7668 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4491,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1384,Z5623,Z1384,Z1384⟩,⟨(R u106 Z2178 106),(R Z7078 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z562 u76 76),Z4702,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5972 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z7381,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3589⟩,⟨⟨Z931,Z5321,Z931,Z931⟩,⟨(R u106 Z1749 106),Z6408,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2555 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z5522,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z6765,Z1957,Z1957⟩,⟨(R u49 Z2907 49),Z7698,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4523 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1413,Z5670,Z1413,Z1413⟩,⟨Z2214,(R (R (R Z7190 u24 24) u80 80) u88 88),Z2214,Z2214⟩,Z3306⟩,⟨⟨(R u12 Z580 12),Z5220,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1553,(R (R Z6056 u24 24) u88 88),Z1553,Z1553⟩,⟨Z2450,(R (R (R Z7424 u24 24) u80 80) u88 88),Z2450,Z2450⟩,Z3644⟩,⟨⟨Z980,Z5368,Z980,Z980⟩,⟨(R Z1814 u103 103),(R (R Z6476 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z7516,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4401,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z5549,Z1307,Z1307⟩,⟨Z2003,(R (R Z6806 u24 24) u88 88),Z2003,Z2003⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7735,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4568,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u12 Z1430 12),(R Z5717 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2240,(R (R (R Z7295 u24 24) u80 80) u88 88),Z2240,Z2240⟩,Z3359⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z5242,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1593 93),Z6192,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z7440 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3706⟩,⟨⟨Z1009,Z5410,Z1009,Z1009⟩,⟨Z1831,Z6536,Z1831,Z1831⟩,⟨Z2664,(R (R Z7576 u24 24) u88 88),Z2664,Z2664⟩,Z4210⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4447,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1353,Z5593,Z1353,Z1353⟩,⟨(R u120 Z2073 120),Z6842,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3056 60),Z7797,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4604,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),Z5774,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5269 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6288,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z7459 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨(R Z1041 u88 88),Z5444,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1853,Z6592,Z1853,Z1853⟩,⟨(R u120 Z2771 120),(R (R Z7645 u24 24) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4262,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z5452,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z6612,Z1858,Z1858⟩,⟨Z2777,(R (R Z7652 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z4452,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6855 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3067 60),Z7821,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z531,(R Z4628 u103 103),Z531,Z531⟩,⟨(R u93 Z1485 93),(R Z5794 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z7346,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5279,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6312 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7466 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4308,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),(R Z5486 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1928,Z6692,Z1928,Z1928⟩,⟨(R u120 Z2872 120),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4496,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1393,Z5641,Z1393,Z1393⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z7111 u24 24) u88 88),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3199⟩,⟨⟨(R u12 Z569 12),Z5203,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1509 29),Z5996,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R Z7402 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3615⟩,⟨⟨Z941,Z5340,Z941,Z941⟩,⟨Z1770,Z6432,Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5530,Z1254,Z1254⟩,⟨(R Z1971 u110 110),(R (R (R Z6781 u24 24) u80 80) u88 88),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u60 Z2950 60),Z7705,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z343,Z4534,Z343,Z343⟩,⟨Z1418,(R Z5681 u103 103),Z1418,Z1418⟩,⟨Z2223,(R (R Z7227 u24 24) u88 88),Z2223,Z2223⟩,Z3320⟩,⟨⟨(R u12 Z585 12),Z5226,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1564 29),Z6092,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2459 u64 64),(R (R (R Z7429 u24 24) u80 80) u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3671⟩,⟨⟨Z988,Z5377,Z988,Z988⟩,⟨Z1820,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1820,Z1820⟩,⟨(R u113 Z2614 113),(R Z7538 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z5560 u103 103),Z1327,Z1327⟩,⟨Z2041,(R (R Z6823 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u63 Z3018 63),Z7748,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4583,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1441,(R Z5727 u103 103),Z1441,Z1441⟩,⟨(R u60 Z2250 60),(R Z7303 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3437⟩,⟨⟨Z750,(R Z5250 u103 103),Z750,Z750⟩,⟨(R Z1629 u64 64),Z6216,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2509 113),(R Z7445 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩,⟨⟨Z1023,Z5425,Z1023,Z1023⟩,⟨Z1836,Z6552,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,Z5458,Z1102,Z1102⟩,⟨Z1862,(R Z6628 u64 64),Z1862,Z1862⟩,⟨(R u63 Z2802 63),(R (R Z7656 u24 24) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z244 u77 77),Z4471,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1369,(R Z5609 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6863,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z555,(R Z4642 u103 103),Z555,Z555⟩,⟨(R u93 Z1490 93),(R Z5826 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z7362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3566⟩,⟨⟨Z900,(R Z5287 u103 103),Z900,Z900⟩,⟨Z1712,(R Z6336 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z7470 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4324,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,Z5510,Z1161,Z1161⟩,⟨Z1943,(R Z6749 u80 80),Z1943,Z1943⟩,⟨(R u120 Z2880 120),(R (R Z7685 u24 24) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z314,Z4515,Z314,Z314⟩,⟨Z1406,(R Z5655 u103 103),Z1406,Z1406⟩,⟨Z2199,Z7120,Z2199,Z2199⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z573 12),Z5210,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1530 93),Z6012,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),(R Z7407 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3619⟩,⟨⟨Z967,Z5350,Z967,Z967⟩,⟨Z1788,(R Z6448 u64 64),Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1278,Z5536,Z1278,Z1278⟩,⟨Z1983,(R Z6786 u80 80),Z1983,Z1983⟩,⟨Z2979,Z7712,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z386 72),Z4547,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5696,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2232,Z7240,Z2232,Z2232⟩,Z3333⟩,⟨⟨(R u12 Z591 12),Z5233,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6136,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2467,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z2467,Z2467⟩,Z3680⟩,⟨⟨Z993,Z5385,Z993,Z993⟩,⟨Z1824,Z6508,Z1824,Z1824⟩,⟨Z2626,(R Z7565 u64 64),Z2626,Z2626⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4430,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,Z5575,Z1335,Z1335⟩,⟨(R (R Z2056 u8 8) u56 56),Z6829,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7770,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4591 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5745,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7309,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3463⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5258,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1639,Z6252,Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R Z7451 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3741⟩,⟨⟨Z1030,Z5433,Z1030,Z1030⟩,⟨Z1842,(R Z6565 u64 64),Z1842,Z1842⟩,⟨Z2734,(R (R Z7638 u24 24) u88 88),Z2734,Z2734⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4282 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),Z5468,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,Z6648,Z1867,Z1867⟩,⟨(R Z2810 u56 56),(R (R Z7662 u24 24) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4480,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1381,(R Z5617 u103 103),Z1381,Z1381⟩,⟨(R u106 Z2171 106),(R (R Z6947 u24 24) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z559 u76 76),Z4676,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7375,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3574⟩,⟨⟨Z921,Z5305,Z921,Z921⟩,⟨Z1735,Z6360,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z7476 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z5516,Z1186,Z1186⟩,⟨Z1949,Z6755,Z1949,Z1949⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7691,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4520,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1410,(R Z5664 u103 103),Z1410,Z1410⟩,⟨Z2211,Z7140,Z2211,Z2211⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u12 Z577 12),(R Z5214 u103 103),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6028 u64 64),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩,⟨⟨Z971,Z5357,Z971,Z971⟩,⟨Z1811,(R (R Z6464 u24 24) u88 88),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4382,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z5543 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,(R (R Z6792 u64 64) u80 80),Z1998,Z1998⟩,⟨(R Z2994 u124 124),(R Z7732 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4558 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u12 Z1427 12),Z5711,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2237,Z7257,Z2237,Z2237⟩,Z3351⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z5238,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1582 93),(R Z6176 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7437 u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3691⟩,⟨⟨Z1003,(R Z5395 u103 103),Z1003,Z1003⟩,⟨Z1828,Z6524,Z1828,Z1828⟩,⟨(R Z2651 u56 56),(R (R Z7571 u24 24) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4202⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4436,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1348,Z5589,Z1348,Z1348⟩,⟨(R u120 Z2070 120),Z6839,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3051 u127 127),Z7778,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4600,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u29 Z1468 29),(R Z5762 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R (R Z7320 u24 24) u88 88),Z2273,Z2273⟩,Z3498⟩,⟨⟨Z787,Z5263,Z787,Z787⟩,⟨(R Z1655 u80 80),Z6272,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R Z7455 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩,⟨⟨(R Z1037 u88 88),Z5438,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1849,Z6580,Z1849,Z1849⟩,⟨(R Z2755 u56 56),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4294,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5476,Z1139,Z1139⟩,⟨(R u45 Z1873 45),Z6668,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2867 120),(R (R Z7669 u24 24) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4492,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1385,(R Z5626 u103 103),Z1385,Z1385⟩,⟨(R u106 Z2182 106),(R (R Z7083 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z563 u76 76),Z4703,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z7386,Z2382,Z2382⟩,Z3591⟩,⟨⟨Z932,Z5322,Z932,Z932⟩,⟨(R u106 Z1753 106),Z6412,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2556 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z5523,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,(R (R Z6767 u24 24) u88 88),Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z7699,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4524 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1414,(R Z5672 u103 103),Z1414,Z1414⟩,⟨Z2217,(R Z7191 u80 80),Z2217,Z2217⟩,(R u120 Z3310 120)⟩,⟨⟨(R u12 Z581 12),Z5222,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1554 29),Z6060,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2453,(R (R (R Z7425 u24 24) u80 80) u88 88),Z2453,Z2453⟩,Z3645⟩,⟨⟨Z983,Z5371,Z983,Z983⟩,⟨Z1815,(R (R Z6480 u24 24) u88 88),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z7520,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4402,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,(R Z5551 u103 103),Z1316,Z1316⟩,⟨Z2030,(R (R Z6818 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7740 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4570,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u60 Z1431 60),Z5719,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2241,(R Z7296 u80 80),Z2241,Z2241⟩,Z3373⟩,⟨⟨Z724,Z5245,Z724,Z724⟩,⟨(R Z1604 u127 127),Z6196,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2505 49),(R Z7441 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨(R Z1011 u24 24),Z5419,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1832,Z6540,Z1832,Z1832⟩,⟨(R u120 Z2667 120),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4211⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4448,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1354,Z5596,Z1354,Z1354⟩,⟨(R u72 Z2074 72),(R Z6847 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3060 60),Z7801,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z517 12),Z4614,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1477 29),Z5777,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5271,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6300 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z7460 u64 64) u80 80),Z2522,Z2522⟩,Z3764⟩,⟨⟨Z1042,Z5445,Z1042,Z1042⟩,⟨Z1854,Z6596,Z1854,Z1854⟩,⟨(R u120 Z2773 120),(R (R Z7646 u24 24) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4266,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z5454,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z6616,Z1859,Z1859⟩,⟨Z2785,(R (R Z7653 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),Z4462,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6856,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3068 60),(R Z7852 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z550,(R Z4631 u103 103),Z550,Z550⟩,⟨(R u93 Z1486 93),Z5802,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7349,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3559⟩,⟨⟨Z883,Z5280,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6316 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),Z5494,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z6696,Z1936,Z1936⟩,⟨(R u120 Z2874 120),(R (R Z7680 u24 24) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u78 Z290 78),Z4506,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1394,Z5645,Z1394,Z1394⟩,⟨Z2189,(R (R Z7112 u24 24) u88 88),Z2189,Z2189⟩,(R Z3207 u110 110)⟩,⟨⟨(R u12 Z570 12),Z5206,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u93 Z1527 93),Z6000,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7404 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3616⟩,⟨⟨Z959,Z5341,Z959,Z959⟩,⟨Z1774,Z6436,Z1774,Z1774⟩,⟨(R u49 Z2577 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3864⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨(R u29 Z1255 29),Z5532,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1972 u110 110),(R Z6782 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u60 Z2959 60),Z7708,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4535,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u12 Z1419 12),(R Z5682 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2224,(R (R Z7230 u24 24) u88 88),Z2224,Z2224⟩,Z3325⟩,⟨⟨(R u12 Z587 12),(R Z5227 u103 103),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u29 Z1565 29),Z6096,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2460 u64 64),(R (R (R Z7430 u24 24) u80 80) u88 88),(R Z2460 u64 64),(R Z2460 u64 64)⟩,Z3672⟩,⟨⟨Z989,Z5380,Z989,Z989⟩,⟨Z1821,Z6496,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z7546,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4426,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,(R Z5561 u103 103),Z1329,Z1329⟩,⟨(R Z2052 u8 8),(R (R Z6824 u24 24) u88 88),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3041,(R Z7753 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z455 u77 77),Z4584,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1444,(R Z5730 u103 103),Z1444,Z1444⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7305 u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3439⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5252,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6224,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7446 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩,⟨⟨Z1024,Z5426,Z1024,Z1024⟩,⟨Z1837,Z6556,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4276,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z1864,Z6632,Z1864,Z1864⟩,⟨(R u63 Z2804 63),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z247,Z4475,Z247,Z247⟩,⟨Z1370,Z5611,Z1370,Z1370⟩,⟨(R u109 Z2128 109),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z556,(R Z4643 u103 103),Z556,Z556⟩,⟨(R u93 Z1492 93),(R Z5830 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z7363,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3568⟩,⟨⟨Z901,(R Z5290 u103 103),Z901,Z901⟩,⟨Z1731,(R Z6340 u80 80),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7471 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1164,Z5511,Z1164,Z1164⟩,⟨Z1945,(R (R Z6752 u24 24) u88 88),Z1945,Z1945⟩,⟨(R u120 Z2883 120),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z315,Z4516,Z315,Z315⟩,⟨Z1407,Z5657,Z1407,Z1407⟩,⟨Z2203,Z7121,Z2203,Z2203⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z574 12),Z5211,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),Z6016,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7408 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3620⟩,⟨⟨Z968,Z5352,Z968,Z968⟩,⟨Z1789,(R (R Z6452 u24 24) u88 88),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4377,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z5537,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,(R Z6787 u80 80),Z1984,Z1984⟩,⟨(R u106 Z2989 106),Z7716,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z392 72),Z4548,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1424,Z5700,Z1424,Z1424⟩,⟨Z2233,Z7241,Z2233,Z2233⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5235,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6140,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2469,(R Z7434 u80 80),Z2469,Z2469⟩,Z3684⟩,⟨⟨Z997,Z5388,Z997,Z997⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,⟨Z2628,(R (R Z7567 u24 24) u88 88),Z2628,Z2628⟩,Z4195⟩⟩,⟨⟨⟨Z139,Z4432,Z139,Z139⟩,⟨Z1341,Z5579,Z1341,Z1341⟩,⟨Z2067,Z6830,Z2067,Z2067⟩,⟨(R (R Z3048 u124 124) u127 127),Z7774,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4592 u103 103),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5753 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z7311,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3464⟩,⟨⟨(R Z776 u77 77),Z5259,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1645,Z6256,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨Z1031,Z5434,Z1031,Z1031⟩,⟨Z1845,(R Z6568 u64 64),Z1845,Z1845⟩,⟨Z2743,(R (R Z7639 u24 24) u88 88),Z2743,Z2743⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4290,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1120,Z5471,Z1120,Z1120⟩,⟨Z1868,Z6656,Z1868,Z1868⟩,⟨(R u120 Z2817 120),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4482 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1382,Z5619,Z1382,Z1382⟩,⟨(R u106 Z2176 106),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3158⟩,⟨⟨(R Z560 u76 76),Z4686,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5964,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2331 45),(R Z7376 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩,⟨⟨Z924,Z5313,Z924,Z924⟩,⟨(R Z1736 u42 42),Z6392,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4338 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5519,Z1193,Z1193⟩,⟨Z1951,Z6756,Z1951,Z1951⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7695,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4521 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,⟨Z2212,Z7154,Z2212,Z2212⟩,(R u120 Z3304 120)⟩,⟨⟨(R u12 Z578 12),Z5216,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7422 u64 64) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3639⟩,⟨⟨Z972,Z5358,Z972,Z972⟩,⟨(R Z1812 u103 103),(R (R Z6468 u24 24) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4384,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z5545,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,(R (R Z6794 u24 24) u88 88),Z1999,Z1999⟩,⟨Z2999,Z7733,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4560 u103 103),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u60 Z1428 60),Z5712,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2238,Z7258,Z2238,Z2238⟩,Z3352⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z5239 u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1590 93),Z6180,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7438 u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3703⟩,⟨⟨Z1004,Z5403,Z1004,Z1004⟩,⟨Z1829,Z6528,Z1829,Z1829⟩,⟨(R u120 Z2660 120),(R (R Z7572 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4203⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4438 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1349,(R Z5590 u103 103),Z1349,Z1349⟩,⟨(R u72 Z2071 72),Z6840,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z3054 60),(R Z7781 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4602,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u29 Z1471 29),(R Z5763 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2279 106),(R (R Z7332 u24 24) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3500⟩,⟨⟨(R u12 Z796 12),Z5266,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6280,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z7457 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3761⟩,⟨⟨(R Z1038 u88 88),Z5441,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z6584,Z1851,Z1851⟩,⟨(R u120 Z2762 120),(R (R Z7643 u24 24) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4295,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5479,Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z6672 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2868 120),(R (R Z7671 u24 24) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4493,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1388,(R Z5627 u103 103),Z1388,Z1388⟩,⟨(R (R u106 Z2183 106) u110 110),Z7091,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u12 Z566 12),Z4704,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u29 Z1504 29),(R (R Z5984 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z7397 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3596⟩,⟨⟨Z933,Z5330,Z933,Z933⟩,⟨Z1754,Z6416,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7486 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R Z5524 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,Z6768,Z1962,Z1962⟩,⟨(R u113 Z2933 113),Z7701,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4530,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1415,Z5674,Z1415,Z1415⟩,⟨Z2219,(R Z7194 u80 80),Z2219,Z2219⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u12 Z582 12),Z5223,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u29 Z1555 29),Z6080,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z7426 u24 24) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3649⟩,⟨⟨Z984,Z5373,Z984,Z984⟩,⟨(R Z1817 u103 103),(R (R Z6484 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z7532,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4403,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,Z5553,Z1321,Z1321⟩,⟨Z2031,(R (R Z6819 u24 24) u88 88),Z2031,Z2031⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7741,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4571,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5720,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2242,(R Z7298 u80 80),Z2242,Z2242⟩,Z3385⟩,⟨⟨Z729,Z5247,Z729,Z729⟩,⟨Z1606,Z6200,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z7442 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩,⟨⟨Z1017,Z5420,Z1017,Z1017⟩,⟨Z1833,Z6541,Z1833,Z1833⟩,⟨(R u120 Z2673 120),Z7605,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4212⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4449,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1355,Z5598,Z1355,Z1355⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6848,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u60 Z3061 60),(R Z7802 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4615,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1478 29),Z5781,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5272,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6301 u24 24) u80 80) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7461 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩,⟨⟨(R u29 Z1044 29),(R Z5446 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1855,(R Z6600 u64 64),Z1855,Z1855⟩,⟨(R u120 Z2774 120),(R (R Z7647 u24 24) u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27023 ok27023)
