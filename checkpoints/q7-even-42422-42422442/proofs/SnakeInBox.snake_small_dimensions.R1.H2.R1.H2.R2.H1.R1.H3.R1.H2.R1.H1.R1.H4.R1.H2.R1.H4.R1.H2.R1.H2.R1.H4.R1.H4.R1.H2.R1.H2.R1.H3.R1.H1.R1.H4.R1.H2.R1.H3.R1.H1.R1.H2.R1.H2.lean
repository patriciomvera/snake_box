import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s29966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144001175226966046) (lf 130856380121168) (lf 57349)) (node (lf 15772016811) (lf 7896026204447548293148) (lf 15772016811) (lf 15772016811)) (node (lf 7718232147) (lf 7896071250339426730030) (lf 7718232147) (lf 7718232147)) (node (lf 17249050849) (lf 1071947981182058534) (lf 17249050849) (lf 17249050849))) (node (node (lf 9740205152082650513412) (lf 1008901984982138926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 7895990176750040891422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 864791189248278582) (lf 1810587) (lf 1810587)) (node (lf 3506479) (lf 140753327317100) (lf 3506479) (lf 3506479))) (node (node (lf 29139004465171) (lf 954870336271843392) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 1144008871808172072) (lf 4094009373) (lf 4094009373)) (node (lf 109412288176133265261412394) (lf 1008918473160114252) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 675618012652552206) (lf 3490145) (lf 3490145))) (node (node (lf 1288063580369010702) (lf 1144052854756982908) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 56630687948871) (lf 6715425585324827770924) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826975162423) (lf 85221681004558) (lf 69826975162423) (lf 69826975162423)) (node (lf 864780749122306076) (lf 140751985098774) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 1204363) (lf 117660831105064) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 1144000075715379228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 9371900848231422787630) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3482023) (lf 17181925424) (lf 3482023) (lf 3482023))) (node (node (lf 13758472331) (lf 918833285130903604) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 7527091324072197799966) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 954863182198456374) (lf 16980353237) (lf 16980353237)) (node (lf 3522881) (lf 738665108900970504) (lf 3522881) (lf 3522881))) (node (node (lf 954848892909928580) (lf 112163272884296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592303) (lf 1008905279020367912) (lf 4362592303) (lf 4362592303)) (node (lf 139104127639757) (lf 9298167936022699835476) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309935) (lf 118756785913870) (lf 3309935) (lf 3309935))) (node (node (lf 123158188507292) (lf 774704900767809564) (lf 123158188507292) (lf 123158188507292)) (node (lf 12101424440460528091144) (lf 9371765739143089799212) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2105591) (lf 747682760227078164) (lf 2105591) (lf 2105591)) (node (lf 963856087936163868) (lf 972886382169604132) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 10000343173) (lf 107213927022636) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 9371954881531346681884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 864790089736650804) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 140750642700356) (lf 3244303) (lf 3244303))) (node (node (lf 43432789794827) (lf 1144021519816441908) (lf 43432789794827) (lf 43432789794827)) (node (lf 532521) (lf 1008893184392626206) (lf 532521) (lf 532521)) (node (lf 23623114832) (lf 954868679756546112) (lf 23623114832) (lf 23623114832)) (node (lf 3457357) (lf 118756383260680) (lf 3457357) (lf 3457357))) (node (node (lf 118209782145171) (lf 1135019267223158860) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 1135012667535654952) (lf 12819226783) (lf 12819226783)) (node (lf 139654017663150) (lf 882790748243132424) (lf 139654017663150) (lf 139654017663150)) (node (lf 3391869) (lf 118757188304916) (lf 3391869) (lf 3391869))) (node (node (lf 99517413499013) (lf 7084324429206577840156) (lf 99517413499013) (lf 99517413499013)) (node (lf 12248998395249496195084) (lf 963864884029276204) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1711436586065756268) (lf 882790749182656534) (lf 1711436586065756268) (lf 1711436586065756268)) (node (lf 878296495940796446) (lf 972886382303821862) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 4764852231) (lf 810743601377476654) (lf 4764852231) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 6715389548831227346974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 954862082686828596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178789) (lf 14496784464) (lf 3178789) (lf 3178789))) (node (node (lf 783713206178758790) (lf 1135007172595253302) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 8265105202209998159902) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 7896161332227578953792) (lf 1990819) (lf 1990819)) (node (lf 3359063) (lf 76971183046668) (lf 3359063) (lf 3359063))) (node (node (lf 237595) (lf 1008922871206674499) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 1008922871206674472) (lf 1728707) (lf 1728707)) (node (lf 68727329415221) (lf 666609718919331852) (lf 68727329415221) (lf 68727329415221)) (node (lf 878288799225069596) (lf 972867689532129302) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 26940786663461) (lf 7895990175650529263644) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556239) (lf 8264952088618760306734) (lf 61028197556239) (lf 61028197556239)) (node (lf 9445881521099734106302) (lf 1130512369127571492) (lf 9445881521099734106302) (lf 9445881521099734106302)) (node (lf 918821190502998046) (lf 140753461166128) (lf 918821190502998046) (lf 918821190502998046))))) (node (node (node (node (lf 548871) (lf 98966985670696) (lf 140753327816812) (lf 548871)) (node (lf 59926403964941) (lf 864776895194464284) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309199059) (lf 918829986596061230) (lf 16309199059) (lf 16309199059)) (node (lf 2105537) (lf 140754334040102) (lf 2105537) (lf 2105537))) (node (node (lf 9597722763) (lf 1135014320159031342) (lf 9597722763) (lf 9597722763)) (node (lf 1098977826827436180) (lf 6715425577628246376478) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826971) (lf 9298023804341949300790) (lf 1826971) (lf 1826971)) (node (lf 3309873) (lf 140754334679156) (lf 3309873) (lf 3309873))) (node (node (lf 5704491029) (lf 963877535526600768) (lf 5704491029) (lf 5704491029)) (node (lf 12953559213) (lf 95662343831592) (lf 12953559213) (lf 12953559213)) (node (lf 68726792478797) (lf 8265096220299510841420) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195235) (lf 6125057700878335901710) (lf 3195235) (lf 3195235))) (node (node (lf 14966579343) (lf 6346391615862070296604) (lf 14966579343) (lf 14966579343)) (node (lf 98531217821735768159698950) (lf 7822230229749414133804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880279) (lf 1130512367651176462) (lf 16577880279) (lf 16577880279)) (node (lf 85766739353628) (lf 972868789983297572) (lf 85766739353628) (lf 85766739353628)))) (node (node (node (lf 1597587) (lf 138549404860456) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 9371954891426951331886) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 107762542051396) (lf 3178761) (lf 3178761))) (node (node (lf 11610988677) (lf 954862082686738484) (lf 11610988677) (lf 11610988677)) (node (lf 1107986125593821334) (lf 9297978755151535980574) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353181) (lf 1144014369366589494) (lf 16980353181) (lf 16980353181)) (node (lf 3227973) (lf 747672310303211528) (lf 3227973) (lf 3227973))) (node (node (lf 954862087519248516) (lf 117660831105096) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228309023) (lf 100060390408232) (lf 4228309023) (lf 4228309023)) (node (lf 139104127393965) (lf 9371954913417183887446) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195253) (lf 1153052356020912142) (lf 3195253) (lf 3195253))) (node (node (lf 352291) (lf 864776894657396764) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 7822284272944942678060) (lf 5302214667) (lf 5302214667)) (node (lf 2007257) (lf 891797948303196180) (lf 2007257) (lf 2007257)) (node (lf 1008913529384468508) (lf 118758262308900) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 11074117765) (lf 94563234840611) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 810734797835272222) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375389) (lf 118760543928347) (lf 3375389) (lf 3375389))) (node (node (lf 43433863667727) (lf 878307492667850806) (lf 43433863667727) (lf 43433863667727)) (node (lf 1007677) (lf 7822338308443889827870) (lf 1007677) (lf 1007677)) (node (lf 15101305049) (lf 1144019866924679232) (lf 15101305049) (lf 15101305049)) (node (lf 3178833) (lf 140751984984072) (lf 3178833) (lf 3178833))) (node (node (lf 118209782145159) (lf 1144026463994478659) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702576) (lf 117653516124200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2105581) (lf 137997836746760) (lf 2105581) (lf 2105581)) (node (lf 3539325) (lf 1153029266679037972) (lf 3539325) (lf 3539325))) (node (node (lf 810742502000967812) (lf 7822194192156302082076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713566560397) (lf 9371900847131911159852) (lf 112713566560397) (lf 112713566560397)) (node (lf 141304224719069) (lf 138003206029334) (lf 141304224719069) (lf 141304224719069)) (node (lf 810737553727979550) (lf 1108004266729979942) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 11208302727) (lf 864786790463569966) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 7822194193255813709854) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1144013269854961716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 130852286480464) (lf 3309861) (lf 3309861))) (node (node (lf 1155209) (lf 1144014369366499382) (lf 1155209) (lf 1155209)) (node (lf 1400987) (lf 9371954882630858309662) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 8265105220901695832128) (lf 7315693605) (lf 7315693605)) (node (lf 3539287) (lf 972886380558991372) (lf 3539287) (lf 3539287))) (node (node (lf 1269907) (lf 1144030862041055299) (lf 1269907) (lf 1269907)) (node (lf 46734412128261) (lf 1135030259721961512) (lf 46734412128261) (lf 46734412128261)) (node (lf 13724904574675183108148) (lf 882790748511567884) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 774708756574732316) (lf 8781397859094644441110) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 26940786663433) (lf 6715425576528734748700) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322920481182758551566) (lf 819750794525327406) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17249067261) (lf 140748494503963) (lf 17249067261) (lf 17249067261)) (node (lf 107212987547678) (lf 1153030369411907652) (lf 107212987547678) (lf 107212987547678))))) (node (node (node (node (lf 1138821) (lf 105564055535656) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 7896071240443822080028) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 7822338317239982850094) (lf 16309182611) (lf 16309182611)) (node (lf 3219847) (lf 10402529328) (lf 3219847) (lf 3219847))) (node (node (lf 42333143932939) (lf 878301994975412276) (lf 42333143932939) (lf 42333143932939)) (node (lf 7986405427) (lf 810734799580200990) (lf 7986405427) (lf 7986405427)) (node (lf 2056395) (lf 1008906378532159542) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 7231790284410349322248) (lf 3359035) (lf 3359035))) (node (node (lf 99516339626131) (lf 1008913531800387648) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058205) (lf 1008901980485435432) (lf 12685058205) (lf 12685058205)) (node (lf 59930162339885) (lf 9371909871923351961676) (lf 59930162339885) (lf 59930162339885)) (node (lf 3195245) (lf 8781388847497343172622) (lf 3195245) (lf 3195245))) (node (node (lf 15100797085) (lf 7084261378811794538524) (lf 15100797085) (lf 15100797085)) (node (lf 117661100425350) (lf 9371756731943835041836) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577650871) (lf 1062934733740933134) (lf 16577650871) (lf 16577650871)) (node (lf 918841536836894748) (lf 891802890870849572) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 1409359877) (lf 783720896249823267) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 1008892084881047580) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 7527091336166825705524) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 118760410144836) (lf 3326217) (lf 3326217))) (node (node (lf 13758734477) (lf 1008905283517022260) (lf 13758734477) (lf 13758734477)) (node (lf 3691421737) (lf 864777995108745246) (lf 3691421737) (lf 3691421737)) (node (lf 17114587351) (lf 8265105215404137693238) (lf 17114587351) (lf 17114587351)) (node (lf 3227975) (lf 74772159791112) (lf 3227975) (lf 3227975))) (node (node (lf 2080563207) (lf 139651063988296) (lf 2080563207) (lf 2080563207)) (node (lf 8523341855) (lf 1008906378532012072) (lf 8523341855) (lf 8523341855)) (node (lf 69826438324271) (lf 698134917183275016) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211639) (lf 675621313334919188) (lf 3211639) (lf 3211639))) (node (node (lf 1400995) (lf 954848888546983964) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 9371810775139363586092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1024123) (lf 1071941933398343700) (lf 1024123) (lf 1024123)) (node (lf 1144003926019784732) (lf 1108004266595762212) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 13221798021) (lf 1008900885470511148) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 918821190502776862) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540295949585793046) (lf 1008905279020531764) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3490077) (lf 1130533262130511942) (lf 3490077) (lf 3490077))) (node (node (lf 9961593105864873598986) (lf 107214598160438) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 8265060184905422045248) (lf 843877) (lf 843877)) (node (lf 3162451) (lf 666609713886167052) (lf 3162451) (lf 3162451))) (node (node (lf 963870385950048390) (lf 123151745400899) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 112155421147176) (lf 1597507) (lf 1597507)) (node (lf 7852679251) (lf 1062934733338279944) (lf 7852679251) (lf 7852679251)) (node (lf 3473791) (lf 1071938082557263892) (lf 3473791) (lf 3473791))) (node (node (lf 88859811084653856798556166) (lf 9371720694350722990108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 9298167914032467279916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445872513899808129212) (lf 1130538756467507222) (lf 9445872513899808129212) (lf 9445872513899808129212)) (node (lf 819741998096760862) (lf 118760543928368) (lf 819741998096760862) (lf 819741998096760862)))) (node (node (node (lf 13355835527) (lf 918829986595848227) (lf 13355835527) (lf 13355835527)) (node (lf 3557187605) (lf 9371720695450234617886) (lf 3557187605) (lf 3557187605)) (node (lf 15101272277) (lf 8265105214304626065460) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 17181925456) (lf 3227943) (lf 3227943))) (node (node (lf 5570207763) (lf 918839882200645667) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 864785690750451752) (lf 1548349) (lf 1548349)) (node (lf 7986864231) (lf 9371954901322555981888) (lf 7986864231) (lf 7986864231)) (node (lf 3473755) (lf 140746884251660) (lf 3473755) (lf 3473755))) (node (node (lf 1279038238836817932) (lf 1135024766928781398) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943859833552900) (lf 6715398563727063498796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104664576181) (lf 118757658820620) (lf 139104664576181) (lf 139104664576181)) (node (lf 878297595318222876) (lf 140747555078166) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 2751766537) (lf 810733700068573212) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412361) (lf 7896026214343152943150) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105599) (lf 137999849750566) (lf 2105599) (lf 2105599)) (node (lf 963857187447791646) (lf 140751985475652) (lf 963857187447791646) (lf 963857187447791646))))) (node (node (node (node (lf 1138823) (lf 112163272884264) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 85767142047772) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 9371864819434403758126) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 130852286480432) (lf 3326211) (lf 3326211))) (node (node (lf 9887797121270128132100) (lf 98966985834548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7986405399) (lf 9297969747952281223198) (lf 7986405399) (lf 7986405399)) (node (lf 15101305037) (lf 7896125297933001785398) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1153002877594271752) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 1135014321366990912) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091037) (lf 864790088797028392) (lf 16980091037) (lf 16980091037)) (node (lf 13429720636300764741676) (lf 1144031961552699470) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162479) (lf 118756785651726) (lf 3162479) (lf 3162479))) (node (node (lf 1581213) (lf 7895918118056491204636) (lf 1581213) (lf 1581213)) (node (lf 44535120453641) (lf 7822239236948668891180) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144050111280234678) (lf 698140415546802196) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 954852741669879836) (lf 7305793448880598712356) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 2483134469) (lf 864785690750451747) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 8265096193911231774748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834406036) (lf 9297978767246163886132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 1071964473856475204) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 1135006070465912884) (lf 112711552966797) (lf 112711552966797)) (node (lf 450601) (lf 9298023791147809767454) (lf 450601) (lf 450601)) (node (lf 1843297) (lf 9371954895824997842998) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 1153029265873731592) (lf 3408201) (lf 3408201))) (node (node (lf 47832447049751) (lf 954875284275494988) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 918839882200645672) (lf 17114341567) (lf 17114341567)) (node (lf 13503516619794991923246) (lf 1130493675550572552) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251))) (node (node (lf 88253503491431971867082756) (lf 1144000075715117084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089211) (lf 747682760361295894) (lf 2089211) (lf 2089211)) (node (lf 89620801191966) (lf 118758396264486) (lf 89620801191966) (lf 89620801191966)))) (node (node (node (lf 2617319431) (lf 1144008874291871788) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430828) (lf 1134993975837786142) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804250415303) (lf 7896125296833490157620) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440927) (lf 1107994370387132486) (lf 3440927) (lf 3440927))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 2056381) (lf 7896161313535881281566) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 963875879145553984) (lf 843843) (lf 843843)) (node (lf 3342675) (lf 738667307924226060) (lf 3342675) (lf 3342675))) (node (node (lf 188425) (lf 139646433083459) (lf 188425) (lf 188425)) (node (lf 680003) (lf 117653516173352) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 140747891343368) (lf 16577896691) (lf 16577896691)) (node (lf 107215269134371) (lf 6125057705276382412822) (lf 107215269134371) (lf 107215269134371))) (node (node (lf 100067236438178) (lf 783712101901647900) (lf 100067236438178) (lf 100067236438178)) (node (lf 1062970472097415308) (lf 810743595270570030) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1720444884832141374) (lf 747687708499165220) (lf 1720444884832141374) (lf 1720444884832141374)) (node (lf 878307491057238046) (lf 17180524592) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 1122313) (lf 107214061289518) (lf 1122313) (lf 1122313)) (node (lf 7852171285) (lf 783713201413275678) (lf 7852171285) (lf 7852171285)) (node (lf 1827037) (lf 9371954894725486215220) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 17181925592) (lf 3391789) (lf 3391789))) (node (node (lf 12013723795) (lf 105558351306816) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 954857684640038952) (lf 8389140541) (lf 8389140541)) (node (lf 7986798631) (lf 138546787237960) (lf 7986798631) (lf 7986798631)) (node (lf 3375457) (lf 6051198666989325418510) (lf 3375457) (lf 3375457))) (node (node (lf 8117414155484147122316) (lf 1135030259721961539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 116561454579844) (lf 7822203208151649861676) (lf 116561454579844) (lf 116561454579844)) (node (lf 139104664330421) (lf 140747891376140) (lf 139104664330421) (lf 139104664330421)) (node (lf 878300893853155356) (lf 972886381230080022) (lf 878300893853155356) (lf 878300893853155356))) (node (node (lf 11745468587) (lf 9371756723147742019612) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 864786790799114286) (lf 1728595) (lf 1728595)) (node (lf 17249067201) (lf 91269867634726) (lf 17249067201) (lf 17249067201)) (node (lf 1134996726899245086) (lf 1071975471858434118) (lf 1134996726899245086) (lf 1134996726899245086)))))) (node (node (node (node (node (lf 90117) (lf 94568939094056) (lf 17181638736) (lf 90117)) (node (lf 1417261) (lf 8264961085922410414108) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 8265006131814288850990) (lf 5839151123) (lf 5839151123)) (node (lf 17249050817) (lf 1098969578946330662) (lf 17249050817) (lf 17249050817))) (node (node (lf 9195012228) (lf 1008901980485607470) (lf 9195012228) (lf 9195012228)) (node (lf 846776247694688404) (lf 8264925058224903012382) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827027) (lf 7822284278442500816950) (lf 1827027) (lf 1827027)) (node (lf 3178801) (lf 140754334613612) (lf 3178801) (lf 3178801))) (node (node (lf 46731190509587) (lf 963875879145439267) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389107757) (lf 810743593928343592) (lf 8389107757) (lf 8389107757)) (node (lf 16040960235) (lf 1135019264605536332) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 7305586271203111387150) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850382935736334) (lf 1144052852273938499) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 47834057990151) (lf 7084360466799689891884) (lf 47834057990151) (lf 47834057990151)) (node (lf 69826975031351) (lf 882790748645785614) (lf 69826975031351) (lf 69826975031351)) (node (lf 864776894858919964) (lf 747687701318516772) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 1335435) (lf 123156241842216) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 918820091125661724) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1531287650685304852) (lf 8265105211006091182126) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3514795) (lf 891820483057057819) (lf 3514795) (lf 3514795))) (node (node (lf 95118293049483) (lf 918841538447507508) (lf 95118293049483) (lf 95118293049483)) (node (lf 855784546461073558) (lf 819741998834958366) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 963870381587415094) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 972867688592605192) (lf 3547567) (lf 3547567))) (node (node (lf 954862087519248530) (lf 13086867528) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592287) (lf 1135006070465789992) (lf 4362592287) (lf 4362592287)) (node (lf 16980484301) (lf 9371954912317672259668) (lf 16980484301) (lf 16980484301)) (node (lf 3342703) (lf 140747018469390) (lf 3342703) (lf 3342703))) (node (node (lf 1335331) (lf 783712100156768284) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 864785691287486508) (lf 1663051) (lf 1663051)) (node (lf 2023641) (lf 1130494775867523092) (lf 2023641) (lf 2023641)) (node (lf 963877533110681628) (lf 8707755005684329529380) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 11074084997) (lf 918828887084204067) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 9372080982320913285148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 7822284277342989189172) (lf 65426781003847) (lf 65426781003847)) (node (lf 3326223) (lf 140754334285892) (lf 3326223) (lf 3326223))) (node (node (lf 25840603750407) (lf 864791188308672547) (lf 25840603750407) (lf 25840603750407)) (node (lf 516157) (lf 1134993975838048286) (lf 516157) (lf 516157)) (node (lf 23623114832) (lf 963875879145504832) (lf 23623114832) (lf 23623114832)) (node (lf 3359055) (lf 140746615816200) (lf 3359055) (lf 3359055))) (node (node (lf 100615985488007) (lf 1135019264605519939) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325167) (lf 1144019866924613672) (lf 17114325167) (lf 17114325167)) (node (lf 1958125) (lf 1130511267736879112) (lf 1958125) (lf 1958125)) (node (lf 3416479) (lf 7305793440084505690132) (lf 3416479) (lf 3416479))) (node (node (lf 98967590576290) (lf 774704902646890524) (lf 98967590576290) (lf 98967590576290)) (node (lf 12249124497688531386380) (lf 1008900880974069804) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 14020088513050675347516) (lf 891797948437413910) (lf 14020088513050675347516) (lf 14020088513050675347516)) (node (lf 783715955963707422) (lf 118758396526630) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 4765048839) (lf 819750800632234030) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 963869282075787316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 16846094416) (lf 3195173) (lf 3195173))) (node (node (lf 9597722761) (lf 1135007169977540662) (lf 9597722761) (lf 9597722761)) (node (lf 1466539) (lf 9298122870339612098590) (lf 1466539) (lf 1466539)) (node (lf 133056612024482) (lf 8265096213702441074752) (lf 133056612024482) (lf 133056612024482)) (node (lf 3408215) (lf 118756651433996) (lf 3408215) (lf 3408215))) (node (node (lf 253979) (lf 1135023662652096579) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 1008923970718318632) (lf 1613893) (lf 1613893)) (node (lf 68727329300565) (lf 738675560435449868) (lf 68727329300565) (lf 68727329300565)) (node (lf 85764591607836) (lf 1153011674626949142) (lf 85764591607836) (lf 85764591607836))) (node (node (lf 2751782949) (lf 8264925057125391384604) (lf 2751782949) (lf 2751782949)) (node (lf 61028197523471) (lf 9297969756748374245422) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445881521099733975230) (lf 118758262923300) (lf 9445881521099733975230) (lf 9445881521099733975230)) (node (lf 918841536971112478) (lf 140753998102576) (lf 918841536971112478) (lf 918841536971112478))))) (node (node (node (node (lf 548883) (lf 107214463729704) (lf 140753462034542) (lf 548883)) (node (lf 26941055082509) (lf 7527136358968959959068) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 95662746697774) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 107762541953072) (lf 3162371) (lf 3162371))) (node (node (lf 7453250302387237781643) (lf 1144009973803499566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 7084360459103108497438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 9371810780636921724982) (lf 1728715) (lf 1728715)) (node (lf 3326257) (lf 140754334695542) (lf 3326257) (lf 3326257))) (node (node (lf 5704687637) (lf 1008911876090232867) (lf 5704687637) (lf 5704687637)) (node (lf 12953559197) (lf 918829986595848232) (lf 12953559197) (lf 12953559197)) (node (lf 68726792478765) (lf 9298113888429124780108) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260771) (lf 7231862345302922264590) (lf 3260771) (lf 3260771))) (node (node (lf 8191210140077751713934) (lf 6420178592157042720796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14362927298) (lf 7896017206044386557996) (lf 14362927298) (lf 14362927298)) (node (lf 16577880247) (lf 85221681266702) (lf 16577880247) (lf 16577880247)) (node (lf 107212853280796) (lf 8781397866791225835556) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 7158066364012550996100) (lf 138551552344104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 9371864809538799108124) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510599237781) (lf 9372080992216517935150) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 138001863278660) (lf 3211529) (lf 3211529))) (node (node (lf 13758472325) (lf 963869282075574307) (lf 13758472325) (lf 13758472325)) (node (lf 1107989974220062870) (lf 9371765731446508404766) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321431) (lf 7896161326730020814902) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 972868788104249352) (lf 3293509) (lf 3293509))) (node (node (lf 1237015) (lf 123158389325896) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 918834384642424872) (lf 8523341879) (lf 8523341879)) (node (lf 1135037413930401964) (lf 9372081014206750490710) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3228021) (lf 6124994653782087483412) (lf 3228021) (lf 3228021))) (node (node (lf 417827) (lf 85766739132444) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 7896071249239915102252) (lf 15772262603) (lf 15772262603)) (node (lf 2105561) (lf 85222083919892) (lf 2105561) (lf 2105561)) (node (lf 1134996726765027356) (lf 140748494864420) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 13221601413) (lf 954857689941966892) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 819741997224230942) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1540295949585891398) (lf 9371810779537410097204) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3391773) (lf 118760544624710) (lf 3391773) (lf 3391773))) (node (node (lf 9961448981879698046982) (lf 107214598111286) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516123) (lf 7896125284738862252062) (lf 516123) (lf 516123)) (node (lf 17248821469) (lf 918839882334961728) (lf 17248821469) (lf 17248821469)) (node (lf 3211601) (lf 1153051256106614792) (lf 3211601) (lf 3211601))) (node (node (lf 819742003734659206) (lf 1144026468625399884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559295) (lf 123151745351720) (lf 17248559295) (lf 17248559295)) (node (lf 17181819116) (lf 118756382826504) (lf 17181819116) (lf 17181819116)) (node (lf 3359103) (lf 891794095449096212) (lf 3359103) (lf 3359103))) (node (node (lf 30239724216359) (lf 7895981168451274506268) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 8265105209906579554348) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445872513900345131228) (lf 1062934734277804054) (lf 9445872513900345131228) (lf 9445872513900345131228)) (node (lf 810734798842003486) (lf 140751985229862) (lf 810734798842003486) (lf 810734798842003486)))) (node (node (node (lf 13355786375) (lf 878307492130979886) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 7895981169550786134046) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509781) (lf 7896161325630509187124) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326245) (lf 138004682096720) (lf 3326245) (lf 3326245))) (node (node (lf 9530605704) (lf 105564055601216) (lf 9530605704) (lf 9530605704)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 9298122889031309770816) (lf 7852564549) (lf 7852564549)) (node (lf 3359067) (lf 1153030365653811212) (lf 3359067) (lf 3359067))) (node (node (lf 1269899) (lf 1144030866671910996) (lf 1269899) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 1144037459110920232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980549875) (lf 1130511268005314572) (lf 16980549875) (lf 16980549875)) (node (lf 878296495806578716) (lf 1153012774138593302) (lf 878296495806578716) (lf 878296495806578716))) (node (node (lf 2751782921) (lf 7084360458003596869660) (lf 2751782921) (lf 2751782921)) (node (lf 12322920480632667160590) (lf 7527091332868290822190) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17249067261) (lf 140748495478820) (lf 17249067261) (lf 17249067261)) (node (lf 954852741804097566) (lf 118760409792580) (lf 954852741804097566) (lf 954852741804097566))))) (node (node (node (node (lf 1204357) (lf 105557613084712) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 8265006121918684200988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8929188018558074372242) (lf 7896125293534955274286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3227907) (lf 16844980272) (lf 3227907) (lf 3227907))) (node (node (lf 42333143932933) (lf 864790088797028387) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228309031) (lf 7822230222052832739358) (lf 4228309031) (lf 4228309031)) (node (lf 1663131) (lf 1144014369366540342) (lf 1663131) (lf 1663131)) (node (lf 3391803) (lf 7305577260705321746440) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670547) (lf 1135012667535654947) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091061) (lf 1135002771930857512) (lf 16980091061) (lf 16980091061)) (node (lf 68726792233005) (lf 9371954907919625748556) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244397) (lf 1153011674090078222) (lf 3244397) (lf 3244397))) (node (node (lf 1581215) (lf 7526983236581629083676) (lf 1581215) (lf 1581215)) (node (lf 117661100425350) (lf 7084369473998944649260) (lf 117661100425350) (lf 117661100425350)) (node (lf 140204310421719) (lf 1071941932995690510) (lf 140204310421719) (lf 140204310421719)) (node (lf 89620667285532) (lf 118758262046756) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 1134992876326469660) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 819754093462863924) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178765) (lf 138003206406212) (lf 3178765) (lf 3178765))) (node (node (lf 95118293049477) (lf 1008905279020490804) (lf 95118293049477) (lf 95118293049477)) (node (lf 450613) (lf 7822284265248361283614) (lf 450613) (lf 450613)) (node (lf 14967038111) (lf 9298122883533751631926) (lf 14967038111) (lf 14967038111)) (node (lf 3293511) (lf 118756382998536) (lf 3293511) (lf 3293511))) (node (node (lf 3691241495) (lf 112163272900684) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 1135007169977434152) (lf 12953575607) (lf 12953575607)) (node (lf 69826438291535) (lf 698136016694919176) (lf 69826438291535) (lf 69826438291535)) (node (lf 3252619) (lf 972859992816402452) (lf 3252619) (lf 3252619))) (node (node (lf 1466531) (lf 963856087935942684) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 918828887084433452) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040507) (lf 1098963531162615828) (lf 1040507) (lf 1040507)) (node (lf 1144000075715338268) (lf 140751985213476) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 1105927) (lf 1008900880973979692) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 954849988058611742) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419007622332438) (lf 1135006070465953844) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522845) (lf 1071965573368102982) (lf 3522845) (lf 3522845))) (node (node (lf 9961593105864873598982) (lf 954863187500105782) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1548467) (lf 963857187447881758) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 9298077853035035983936) (lf 827459) (lf 827459)) (node (lf 3195219) (lf 972858892767887372) (lf 3195219) (lf 3195219))) (node (node (lf 963870386419851398) (lf 138549404860494) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 565315) (lf 1008918473160097832) (lf 565315) (lf 565315)) (node (lf 7852679219) (lf 1071941932593037320) (lf 7852679219) (lf 7852679219)) (node (lf 3506559) (lf 1098959680724140052) (lf 3506559) (lf 3506559))) (node (node (lf 88859811120682653817520134) (lf 6641611578635998052380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062962225558880396) (lf 9371954890327439704108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9335178535360133824700) (lf 140747554906134) (lf 9335178535360133824700) (lf 9335178535360133824700)) (node (lf 878301993499017246) (lf 140750776483888) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 11208417415) (lf 918829992434565166) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 6641611579735509680158) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866687700) (lf 9298122882434240004148) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309863) (lf 129756868862060) (lf 3309863) (lf 3309863))) (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 94562832187432) (lf 4362575925) (lf 4362575925)) (node (lf 7449927751) (lf 9372081002112122585152) (lf 7449927751) (lf 7449927751)) (node (lf 3490139) (lf 1062968268711362572) (lf 3490139) (lf 3490139))) (node (node (lf 1279055281468424212) (lf 1144031961552699459) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747289221) (lf 7084333445201925619756) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980549845) (lf 1062934733606715404) (lf 16980549845) (lf 16980549845)) (node (lf 810733698323603484) (lf 972885281718435862) (lf 810733698323603484) (lf 810733698323603484))) (node (node (lf 3288670217) (lf 7896017197248293535772) (lf 3288670217) (lf 3288670217)) (node (lf 53331750395977) (lf 8264961095818015064110) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249067233) (lf 882796796832153638) (lf 17249067233) (lf 17249067233)) (node (lf 963877533244899358) (lf 118760544010310) (lf 963877533244899358) (lf 963877533244899358))))) (node (node (node (node (lf 1204359) (lf 10939383848) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 954848888547246108) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158293) (lf 954858784151945262) (lf 64327135158293) (lf 64327135158293)) (node (lf 3350935) (lf 138004682096688) (lf 3350935) (lf 3350935))) (node (node (lf 9887797121271134789636) (lf 107214463893556) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65424633258023) (lf 9371756724247253647390) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386013) (lf 8265060179407863906358) (lf 16980386013) (lf 16980386013)) (node (lf 3375425) (lf 6124994647185017716744) (lf 3375425) (lf 3375425))) (node (node (lf 117110136348821) (lf 1144019869408149568) (lf 117110136348821) (lf 117110136348821)) (node (lf 9298023808193998979228) (lf 918833285130780712) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980484331) (lf 1135030259721961550) (lf 16980484331) (lf 16980484331)) (node (lf 3244399) (lf 140747018207246) (lf 3244399) (lf 3244399))) (node (node (lf 1843357) (lf 8264852999531353325596) (lf 1843357) (lf 1843357)) (node (lf 44535120437257) (lf 7896026213243641315372) (lf 44535120437257) (lf 44535120437257)) (node (lf 17249001717) (lf 675621316220600340) (lf 17249001717) (lf 17249001717)) (node (lf 954848888547205148) (lf 972885282657959972) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 4630618117) (lf 864785697394393132) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 9298122869240100470812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9002984002601856041108) (lf 9371765743541136310324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 1130534361507938372) (lf 3326221) (lf 3326221))) (node (node (lf 7527046286980775231620) (lf 1135014320561684532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362510377) (lf 9371810767442782191646) (lf 4362510377) (lf 4362510377)) (node (lf 23623114832) (lf 9372080996614564446262) (lf 23623114832) (lf 23623114832)) (node (lf 3457353) (lf 891787498379329544) (lf 3457353) (lf 3457353))) (node (node (lf 84023517546408279781031942) (lf 963882476215304259) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 105558351282216) (lf 12819292335) (lf 12819292335)) (node (lf 17114718443) (lf 747682759421771784) (lf 17114718443) (lf 17114718443)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 6420241642551826022428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 9298077842039919706156) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056435) (lf 1130494776001740822) (lf 2056435) (lf 2056435)) (node (lf 107212987236382) (lf 1098969576328527910) (lf 107212987236382) (lf 107212987236382)))) (node (node (node (lf 4764803079) (lf 1144008871808360492) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381414440) (lf 1144001175226744862) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 119311441649815) (lf 8265060178308352278580) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473695) (lf 140750777180230) (lf 3473695) (lf 3473695))) (node (node (lf 11745353871) (lf 1008906378532118582) (lf 11745353871) (lf 11745353871)) (node (lf 1564851) (lf 8265096195010743402526) (lf 1564851) (lf 1564851)) (node (lf 942147) (lf 1008911876090347584) (lf 942147) (lf 942147)) (node (lf 3375445) (lf 7305649320498383061004) (lf 3375445) (lf 3375445))) (node (node (lf 172041) (lf 139651063988302) (lf 172041) (lf 172041)) (node (lf 1614019) (lf 123151745400872) (lf 1614019) (lf 1614019)) (node (lf 9224480056519836713138) (lf 140754333794312) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13086818339) (lf 738672805482364950) (lf 13086818339) (lf 13086818339))) (node (node (lf 95668720124038) (lf 7527055294175667142684) (lf 95668720124038) (lf 95668720124038)) (node (lf 61028331806791) (lf 7527082325669036064814) (lf 61028331806791) (lf 61028331806791)) (node (lf 1720444884832075838) (lf 90170355744804) (lf 1720444884832075838) (lf 1720444884832075838)) (node (lf 86866250981406) (lf 129756868476976) (lf 86866250981406) (lf 86866250981406)))) (node (node (node (lf 2751537159) (lf 954858789453594670) (lf 2751537159) (lf 2751537159)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 9372080995515052818484) (lf 1810643) (lf 1810643)) (node (lf 3457325) (lf 1130534364192292972) (lf 3457325) (lf 3457325))) (node (node (lf 7748434236364146507923) (lf 107215269249088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 963864884028997672) (lf 4094074925) (lf 4094074925)) (node (lf 6912794663) (lf 1144031961552699464) (lf 6912794663) (lf 6912794663)) (node (lf 3408225) (lf 666610815545278478) (lf 3408225) (lf 3408225))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 8264925065921484406828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023543) (lf 698139315632504846) (lf 2023543) (lf 2023543)) (node (lf 819744752848519196) (lf 1153030366324899862) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 11611234443) (lf 7084369465202851627036) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 7527136368864564609070) (lf 5839167571) (lf 5839167571)) (node (lf 2105597) (lf 137999850012710) (lf 2105597) (lf 2105597)) (node (lf 1134993975838007326) (lf 140751985492038) (lf 1134993975838007326) (lf 1134993975838007326)))))) (node (node (node (node (node (lf 548869) (lf 107213926793256) (lf 140753326932048) (lf 548869)) (node (lf 26941055131685) (lf 9297978754052024352796) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438002440724053245970) (lf 9298023799943902789678) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141304224555201) (lf 140748628738075) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1006739467) (lf 1135002774548742190) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574692) (lf 9297942726354516951070) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827019) (lf 7896071254737473241142) (lf 1827019) (lf 1827019)) (node (lf 3211569) (lf 1099009161364930670) (lf 3211569) (lf 3211569))) (node (node (lf 1946329093) (lf 963875884313002048) (lf 1946329093) (lf 1946329093)) (node (lf 8389107741) (lf 819750793317302312) (lf 8389107741) (lf 8389107741)) (node (lf 9224444023324234301610) (lf 1144026463994495052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539297) (lf 675618014800035854) (lf 3539297) (lf 3539297))) (node (node (lf 10671546511) (lf 1144052856904466556) (lf 10671546511) (lf 10671546511)) (node (lf 98531217785703672605851654) (lf 7527082324569524437036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13798700558169410289718) (lf 1130511268139532302) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 878307490923020316) (lf 7231871364596804927524) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 1597579) (lf 123151745310760) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 7896125283639350624284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531287650685190164) (lf 9298122879135705120814) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3547567) (lf 891820488761327684) (lf 3547567) (lf 3547567))) (node (node (lf 112710479093899) (lf 107214463942708) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974220161190) (lf 7896026205547059920926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353229) (lf 1008906378532208694) (lf 16980353229) (lf 16980353229)) (node (lf 3178821) (lf 9002749773083725561864) (lf 3178821) (lf 3178821))) (node (node (lf 954862087049461892) (lf 116553870278723) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 1144013269854748712) (lf 8523358271) (lf 8523358271)) (node (lf 16980484269) (lf 9372081013107238862932) (lf 16980484269) (lf 16980484269)) (node (lf 3482023) (lf 1071975468100337678) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 810733698323644444) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 7527136367765052981292) (lf 5302231115) (lf 5302231115)) (node (lf 2105589) (lf 882786895388696596) (lf 2105589) (lf 2105589)) (node (lf 1008895937198424092) (lf 8781541981979301953572) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 13221568645) (lf 918828892922937388) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 774706000279437342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 7896071253637961613364) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 108862053679174) (lf 3326231) (lf 3326231))) (node (node (lf 43432789794823) (lf 864791194952532022) (lf 43432789794823) (lf 43432789794823)) (node (lf 499755) (lf 1144001175227007006) (lf 499755) (lf 499755)) (node (lf 15101321433) (lf 1008911876090298432) (lf 15101321433) (lf 15101321433)) (node (lf 3408207) (lf 1062968268442927112) (lf 3408207) (lf 3408207))) (node (node (lf 118208171532423) (lf 1135019269370642508) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325151) (lf 5235081256) (lf 17114325151) (lf 17114325151)) (node (lf 17248936173) (lf 891797947497889800) (lf 17248936173) (lf 17248936173)) (node (lf 3441021) (lf 882786896194338836) (lf 3441021) (lf 3441021))) (node (node (lf 94569074278532) (lf 7527046286976412385308) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124496039062568972) (lf 1135001672419491884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1711436586065756220) (lf 85222218137622) (lf 1711436586065756220) (lf 1711436586065756220)) (node (lf 783713201077731358) (lf 140748629082150) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 9597689991) (lf 864786790262095907) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1008905279020580916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227941) (lf 129752774836304) (lf 3227941) (lf 3227941))) (node (node (lf 1171597) (lf 1135014320695902262) (lf 1171597) (lf 1171597)) (node (lf 1466523) (lf 9371909846634584522782) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 9298113881832055013440) (lf 7852630117) (lf 7852630117)) (node (lf 3424599) (lf 972885281047347212) (lf 3424599) (lf 3424599))) (node (node (lf 1286299) (lf 1135023667417153620) (lf 1286299) (lf 1286299)) (node (lf 46734412161093) (lf 1135024762163740712) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727329300533) (lf 747682759690207244) (lf 68727329300533) (lf 68727329300533)) (node (lf 89620666974236) (lf 747680004737122326) (lf 89620666974236) (lf 89620666974236))) (node (node (lf 22542605918217) (lf 9297942725255005323292) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920481182758551622) (lf 9371756733043346669614) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9445881521099197104318) (lf 1062939682415673380) (lf 9445881521099197104318) (lf 9445881521099197104318)) (node (lf 89620801503262) (lf 891820483728162884) (lf 89620801503262) (lf 89620801503262))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 864776895597117468) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 1135002771931070510) (lf 16309215443) (lf 16309215443)) (node (lf 3187075) (lf 138001863180336) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 1144009971319988270) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 810734799177547806) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 100060793208886) (lf 2056403) (lf 2056403)) (node (lf 3195187) (lf 639585919246123016) (lf 3195187) (lf 3195187))) (node (node (lf 29139004465157) (lf 1008911880586788928) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980123837) (lf 95662746484776) (lf 16980123837) (lf 16980123837)) (node (lf 68726792429645) (lf 9371900864724097204300) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309923) (lf 7305649321597894688782) (lf 3309923) (lf 3309923))) (node (node (lf 1302685) (lf 6641539521041959993372) (lf 1302685) (lf 1302685)) (node (lf 117661100425350) (lf 8264952087519248678956) (lf 117661100425350) (lf 117661100425350)) (node (lf 17114783959) (lf 137998239399950) (lf 17114783959) (lf 17114783959)) (node (lf 918823944650850332) (lf 9002758795676143108132) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 1089541) (lf 139648916504616) (lf 1089541) (lf 1089541)) (node (lf 61026184060971) (lf 954848888547295260) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704738771141) (lf 7084369478396991160372) (lf 134704738771141) (lf 134704738771141)) (node (lf 3227913) (lf 118760409694235) (lf 3227913) (lf 3227913))) (node (node (lf 11611119757) (lf 963869287243235380) (lf 11611119757) (lf 11611119757)) (node (lf 9076653868811560468630) (lf 864777994706092062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603743) (lf 8265096208204882935862) (lf 17114603743) (lf 17114603743)) (node (lf 3342661) (lf 9002758780282980319240) (lf 3342661) (lf 3342661))) (node (node (lf 2080563219) (lf 138551552344136) (lf 2080563219) (lf 2080563219)) (node (lf 4228243487) (lf 100060793061416) (lf 4228243487) (lf 4228243487)) (node (lf 1957999) (lf 9372081019704308629600) (lf 1957999) (lf 1957999)) (node (lf 3277173) (lf 675621311187435540) (lf 3277173) (lf 3277173))) (node (node (lf 1351843) (lf 918820090991149084) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 8265006130714777223212) (lf 13758980235) (lf 13758980235)) (node (lf 140753999134936) (lf 118757658886164) (lf 140753999134936) (lf 140753999134936)) (node (lf 1134992876326379548) (lf 1062968270321975332) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 11074183301) (lf 954857684640227372) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365801) (lf 864777994169024542) (lf 26941189365801) (lf 26941189365801)) (node (lf 1540278906820018198) (lf 98961281581108) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3440925) (lf 138003206422598) (lf 3440925) (lf 3440925))) (node (node (lf 9961593097067773902854) (lf 918834384642424867) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1007679) (lf 8265060166213724373022) (lf 1007679) (lf 1007679)) (node (lf 17248821465) (lf 7822338327135587500096) (lf 17248821465) (lf 17248821465)) (node (lf 3244369) (lf 5534689831825006821388) (lf 3244369) (lf 3244369))) (node (node (lf 963857191810515078) (lf 116561319460942) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17248559293) (lf 138546787188776) (lf 17248559293) (lf 17248559293)) (node (lf 1990771) (lf 118757658787848) (lf 1990771) (lf 1990771)) (node (lf 3383707) (lf 972886381095862292) (lf 3383707) (lf 3383707))) (node (node (lf 56627600613383) (lf 8264916049926136627228) (lf 56627600613383) (lf 56627600613383)) (node (lf 130305886822541) (lf 9298122878036193493036) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445872513900345131196) (lf 1071941933532561430) (lf 9445872513900345131196) (lf 9445872513900345131196)) (node (lf 878300893987373086) (lf 1153052357631524902) (lf 878300893987373086) (lf 878300893987373086)))) (node (node (node (lf 10134610055) (lf 95668450951214) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 14564384981) (lf 8265096207105371308084) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 134150821412944) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 105557948653632) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 783720896249823272) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 9371909865326282195008) (lf 7852564517) (lf 7852564517)) (node (lf 3391835) (lf 118756651696140) (lf 3391835) (lf 3391835))) (node (node (lf 1286173) (lf 1008923970718318659) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1144052852273938472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443662549) (lf 891797947766325260) (lf 16443662549) (lf 16443662549)) (node (lf 783715955829489692) (lf 118757322522646) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 3288670245) (lf 810733699665920028) (lf 3288670245) (lf 3288670245)) (node (lf 44535523156041) (lf 819750794927980590) (lf 44535523156041) (lf 44535523156041)) (node (lf 141304359002337) (lf 140754334023716) (lf 141304359002337) (lf 141304359002337)) (node (lf 954849988058832926) (lf 140750642348100) (lf 954849988058832926) (lf 954849988058832926))))) (node (node (node (node (lf 1335429) (lf 13086818344) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 9298023790048298139676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 8265060175009817395246) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 14496784432) (lf 3260675) (lf 3260675))) (node (node (lf 42334217805837) (lf 864790095440904244) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691307031) (lf 7896017198347805163550) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956932425629850) (lf 918834384776822838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506491) (lf 666607517010395144) (lf 3506491) (lf 3506491))) (node (node (lf 117110136283283) (lf 1135012670153392192) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992669) (lf 1144009971319816232) (lf 12684992669) (lf 12684992669)) (node (lf 13429788191944845590604) (lf 1135023662652096590) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309933) (lf 972868788506902542) (lf 3309933) (lf 3309933))) (node (node (lf 1843359) (lf 711654508266242076) (lf 1843359) (lf 1843359)) (node (lf 44535120453701) (lf 7527091331768779194412) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204310421687) (lf 1130534357884059662) (lf 140204310421687) (lf 140204310421687)) (node (lf 85767142006812) (lf 1098968476816900132) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810447) (lf 1144000075715428380) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 7896026217641687826484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 1062957274601717828) (lf 3195149) (lf 3195149))) (node (node (lf 112710479093893) (lf 1008913530995081268) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362526761) (lf 7896071241543333707806) (lf 4362526761) (lf 4362526761)) (node (lf 17114587295) (lf 9371909859828724056118) (lf 17114587295) (lf 17114587295)) (node (lf 3342663) (lf 1098953083654111240) (lf 3342663) (lf 3342663))) (node (node (lf 5838725143) (lf 954875282128011340) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 1144014369366392872) (lf 12953575599) (lf 12953575599)) (node (lf 69826438291503) (lf 698140414741495816) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277175) (lf 8707538824106122330132) (lf 3277175) (lf 3277175))) (node (node (lf 1351717) (lf 1008892084880736284) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 94563235069996) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007723) (lf 140754333892628) (lf 1007723) (lf 1007723)) (node (lf 1144021518205829148) (lf 882796790993518630) (lf 1144021518205829148) (lf 1144021518205829148)))) (node (node (node (lf 1006706695) (lf 1135001675037114412) (lf 1006706695) (lf 1006706695)) (node (lf 11215908654132681343016) (lf 963857187447570462) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441748119) (lf 1144013269854912564) (lf 119311441748119) (lf 119311441748119)) (node (lf 3359007) (lf 1130534361642156102) (lf 3359007) (lf 3359007))) (node (node (lf 11745222795) (lf 954863182198366262) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 1134993975838097438) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 9371864829330008408128) (lf 827427) (lf 827427)) (node (lf 3277139) (lf 6051207673089068548108) (lf 3277139) (lf 3277139))) (node (node (lf 1543675913) (lf 138546787237955) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 1135019264605519912) (lf 581699) (lf 581699)) (node (lf 7986896979) (lf 1130534357481406472) (lf 7986896979) (lf 7986896979)) (node (lf 3539327) (lf 140747421122580) (lf 3539327) (lf 3539327))) (node (node (lf 88859811120685952352403462) (lf 6715398554930970476572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 6715425586424339398702) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2089087) (lf 140747555692566) (lf 2089087) (lf 2089087)) (node (lf 864780749256523806) (lf 14496170032) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 13355901063) (lf 918841538044854318) (lf 13355901063) (lf 13355901063)) (node (lf 3557072917) (lf 6715398556030482104350) (lf 3557072917) (lf 3557072917)) (node (lf 680011) (lf 9371909858729212428340) (lf 680011) (lf 680011)) (node (lf 3326247) (lf 17181638811) (lf 3326247) (lf 3326247))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 918828887084204072) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 112155421147208) (lf 7449927719) (lf 7449927719)) (node (lf 3539291) (lf 140751985016844) (lf 3539291) (lf 3539291))) (node (node (lf 1279055281468424204) (lf 1144031966183538774) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 116561924366530) (lf 7527055302971760164908) (lf 116561924366530) (lf 116561924366530)) (node (lf 16980549813) (lf 1071941932861472780) (lf 16980549813) (lf 16980549813)) (node (lf 810737553593761820) (lf 1153029266813255702) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 3154485291) (lf 8264952078723155656732) (lf 3154485291) (lf 3154485291)) (node (lf 1513254010252525640) (lf 9297978763947629002798) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17249067201) (lf 1130511269750145062) (lf 17249067201) (lf 17249067201)) (node (lf 1008895937332641822) (lf 140750776565830) (lf 1008895937332641822) (lf 1008895937332641822))))) (node (node (node (node (lf 1335431) (lf 13086867496) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 1008892084880998428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 1135002771931119662) (lf 64327135043605) (lf 64327135043605)) (node (lf 3416479) (lf 17180262427) (lf 3416479) (lf 3416479))) (node (node (lf 10537246859) (lf 918833285130780707) (lf 10537246859) (lf 10537246859)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 9298077847537477845046) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 972859992011096072) (lf 3408193) (lf 3408193))) (node (node (lf 117110136283269) (lf 1144019866924638272) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 954862082686615592) (lf 1564735) (lf 1564735)) (node (lf 15906726093) (lf 1144052852273938510) (lf 15906726093) (lf 15906726093)) (node (lf 3260783) (lf 972885281181564942) (lf 3260783) (lf 3260783))) (node (node (lf 15101075613) (lf 9297870667660967264284) (lf 15101075613) (lf 15101075613)) (node (lf 1477224663142154308) (lf 8264961094718503436332) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023669) (lf 1130485979774369812) (lf 2023669) (lf 2023669)) (node (lf 954870333855924252) (lf 9076680879959936892964) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 4630814725) (lf 864785690951942188) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 9371909845535072895004) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9003002017000365523092) (lf 864790089333997620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 1107993270875504708) (lf 3162383) (lf 3162383))) (node (node (lf 1171471) (lf 1144013272338382900) (lf 1171471) (lf 1171471)) (node (lf 532533) (lf 918821190503039006) (lf 532533) (lf 532533)) (node (lf 23623114832) (lf 918839882200711232) (lf 23623114832) (lf 23623114832)) (node (lf 3375437) (lf 972886380290555912) (lf 3375437) (lf 3375437))) (node (node (lf 100615985488019) (lf 963882483530252364) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 963875879145439272) (lf 12819292319) (lf 12819292319)) (node (lf 16040943791) (lf 85221278351368) (lf 16040943791) (lf 16040943791)) (node (lf 3219847) (lf 972867689397911572) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 6641602571436743295004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 9371864818334892130348) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056427) (lf 85222217875478) (lf 2056427) (lf 2056427)) (node (lf 774708756708950046) (lf 140748628820006) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 1543626759) (lf 1144021519279570988) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 9298077846437966217268) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490079) (lf 140750776918086) (lf 3490079) (lf 3490079))) (node (node (lf 96217938911371) (lf 1008913531129298998) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564843) (lf 9298113863140357341214) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1135012667535769664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391829) (lf 972867688861040652) (lf 3391829) (lf 3391829))) (node (node (lf 153933104447496) (lf 963886874261880899) (lf 153933104447496) (lf 153933104447496)) (node (lf 1630403) (lf 138546787237928) (lf 1630403) (lf 1630403)) (node (lf 2007157) (lf 698136016963354636) (lf 2007157) (lf 2007157)) (node (lf 734173611149213724) (lf 7231862349700968775702) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 100066766635142) (lf 783712102304301084) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535523106831) (lf 7822230230848925761582) (lf 44535523106831) (lf 44535523106831)) (node (lf 14093884496544902529086) (lf 882795697320525860) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 107212987498526) (lf 130856380121136) (lf 107212987498526) (lf 107212987498526)))) (node (node (node (lf 4899020805) (lf 954870335063883822) (lf 4899020805) (lf 4899020805)) (node (lf 99517816152213) (lf 783713201815928862) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 864791188845625398) (lf 1810635) (lf 1810635)) (node (lf 3359023) (lf 1099008061853302892) (lf 3359023) (lf 3359023))) (node (node (lf 1220629) (lf 954868685058244672) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1008900880973791272) (lf 4094074909) (lf 4094074909)) (node (lf 1925227) (lf 1144037459110920264) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 6051207674188580175886) (lf 3440993) (lf 3440993))) (node (node (lf 1288046537603203086) (lf 1144037461594194016) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1630279) (lf 9297942734051098345516) (lf 1630279) (lf 1630279)) (node (lf 69826975260759) (lf 738675560569667598) (lf 69826975260759) (lf 69826975260759)) (node (lf 819740898585133084) (lf 118757322784790) (lf 819740898585133084) (lf 819740898585133084))) (node (node (lf 15772000427) (lf 7527091322972686172188) (lf 15772000427) (lf 15772000427)) (node (lf 7718215763) (lf 864786791201767470) (lf 7718215763) (lf 7718215763)) (node (lf 17249050849) (lf 118758397141030) (lf 17249050849) (lf 17249050849)) (node (lf 1135014319085289502) (lf 1153055658313941062) (lf 1135014319085289502) (lf 1135014319085289502)))))) (node (node (node (node (node (lf 90119) (lf 95668450738216) (lf 140753461166160) (lf 90119)) (node (lf 59926672416811) (lf 9371765730346996776988) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430150867) (lf 9371810776238875213870) (lf 14430150867) (lf 14430150867)) (node (lf 2105569) (lf 140748629696550) (lf 2105569) (lf 2105569))) (node (node (lf 5033271307) (lf 1135002771931029550) (lf 5033271307) (lf 5033271307)) (node (lf 1098981675319574676) (lf 9371729702649489375262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056415) (lf 8265006136212335362102) (lf 2056415) (lf 2056415)) (node (lf 3244337) (lf 140754334629998) (lf 3244337) (lf 3244337))) (node (node (lf 3557007381) (lf 963875879145463872) (lf 3557007381) (lf 3557007381)) (node (lf 12953559221) (lf 864786790262095912) (lf 12953559221) (lf 12953559221)) (node (lf 1941613) (lf 7896161338824648720460) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 8781325797102559870990) (lf 3162467) (lf 3162467))) (node (node (lf 14966579351) (lf 711654505716105244) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 810742496161595436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114783987) (lf 891797947900542990) (lf 17114783987) (lf 17114783987)) (node (lf 89620667236380) (lf 7305658340891777351716) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 1335443) (lf 123158389325864) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 8265060165114212745244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 9298167915131978907694) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 1130512371275055172) (lf 3383707) (lf 3383707))) (node (node (lf 10537246853) (lf 954862087988478004) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220161174) (lf 8264961087021922041886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832738461) (lf 1135007169977630774) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 7231871349203642138632) (lf 3195205) (lf 3195205))) (node (node (lf 7822230220957683957892) (lf 116561319460936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309039) (lf 864791188308672552) (lf 4228309039) (lf 4228309039)) (node (lf 15906480301) (lf 9298167937122211463254) (lf 15906480301) (lf 15906480301)) (node (lf 3178869) (lf 140751985033230) (lf 3178869) (lf 3178869))) (node (node (lf 319523) (lf 819740897712603164) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 864785691690139692) (lf 7181295691) (lf 7181295691)) (node (lf 17248985305) (lf 882790749048438804) (lf 17248985305) (lf 17248985305)) (node (lf 1008892084880957468) (lf 1153030367264423972) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 10000375941) (lf 918841537910636588) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 783713199668396062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003799) (lf 8265006135112823734324) (lf 65426781003799) (lf 65426781003799)) (node (lf 3424537) (lf 138001997496390) (lf 3424537) (lf 3424537))) (node (node (lf 43433863536647) (lf 864791188510081078) (lf 43433863536647) (lf 43433863536647)) (node (lf 499739) (lf 918821190637289502) (lf 499739) (lf 499739)) (node (lf 17248821471) (lf 1135012667535720512) (lf 17248821471) (lf 17248821471)) (node (lf 3457359) (lf 1071975467697684488) (lf 3457359) (lf 3457359))) (node (node (lf 118209782210711) (lf 1144026466477916236) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 116553870278696) (lf 1581121) (lf 1581121)) (node (lf 2105583) (lf 85221278613512) (lf 2105583) (lf 2105583)) (node (lf 3506557) (lf 972885281584218132) (lf 3506557) (lf 3506557))) (node (node (lf 98967120789636) (lf 774704903049543708) (lf 98967120789636) (lf 98967120789636)) (node (lf 130305886871749) (lf 1144008871808450604) (lf 130305886871749) (lf 130305886871749)) (node (lf 1711436586065690684) (lf 118757658902550) (lf 1711436586065690684) (lf 1711436586065690684)) (node (lf 810734797835231262) (lf 1071975469710950438) (lf 810734797835231262) (lf 810734797835231262)))) (node (node (node (lf 10134560903) (lf 864786796906020910) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 1135006070466002996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260709) (lf 138004547862608) (lf 3260709) (lf 3260709))) (node (node (lf 1171593) (lf 1144014371850010678) (lf 1171593) (lf 1171593)) (node (lf 2056371) (lf 9298167906335885885470) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 9371900858127027437632) (lf 7315693637) (lf 7315693637)) (node (lf 3490135) (lf 1153029266142167052) (lf 3490135) (lf 3490135))) (node (node (lf 1302683) (lf 1144030864524427348) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 1144031961552699432) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727329169461) (lf 85221546786828) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212853018652) (lf 972868789043773462) (lf 107212853018652) (lf 107212853018652))) (node (node (lf 3288670247) (lf 9371729701549977747484) (lf 3288670247) (lf 3288670247)) (node (lf 12322785372643846045710) (lf 7084369475098456277038) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9408965512754617893054) (lf 1071946881670430756) (lf 9408965512754617893054) (lf 9408965512754617893054)) (node (lf 86866653634590) (lf 972886384317087812) (lf 86866653634590) (lf 86866653634590))))) (node (node (node (node (lf 1106053) (lf 107214597963816) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 7822284264148849655836) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 918829986730311726) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 108862053597232) (lf 3195139) (lf 3195139))) (node (node (lf 24740957888523) (lf 819754099167117364) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 7527082316872943042590) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 963870381587365942) (lf 1728667) (lf 1728667)) (node (lf 3277107) (lf 6051198663690790535176) (lf 3277107) (lf 3277107))) (node (node (lf 46732801187861) (lf 1008911876090257472) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 963865983540641832) (lf 12685058221) (lf 12685058221)) (node (lf 68726792429613) (lf 9298122895628379537484) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506539) (lf 972867688995258382) (lf 3506539) (lf 3506539))) (node (node (lf 12953313437) (lf 6715326497336932417564) (lf 12953313437) (lf 12953313437)) (node (lf 13356253318) (lf 9297969755648862617644) (lf 13356253318) (lf 13356253318)) (node (lf 17114783927) (lf 118757658837006) (lf 17114783927) (lf 17114783927)) (node (lf 918820090991370268) (lf 1153012775078117412) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 872488965) (lf 139651063988264) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 963856087936253980) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307415701) (lf 819754093060210740) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 118760410406980) (lf 3293449) (lf 3293449))) (node (node (lf 13758603405) (lf 963869282075697204) (lf 13758603405) (lf 13758603405)) (node (lf 4362526773) (lf 7527136360068471586846) (lf 4362526773) (lf 4362526773)) (node (lf 15101321375) (lf 9298113876334496874550) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 882780298319101960) (lf 3162439) (lf 3162439))) (node (node (lf 3691175955) (lf 139646433034307) (lf 3691175955) (lf 3691175955)) (node (lf 8523341871) (lf 963870381587218472) (lf 8523341871) (lf 8523341871)) (node (lf 69826438324303) (lf 85221278965768) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162487) (lf 7231799298206673846292) (lf 3162487) (lf 3162487))) (node (node (lf 1368227) (lf 85767141785628) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 9298023798844391161900) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 1062934734143586324) (lf 2056315) (lf 2056315)) (node (lf 1135014318951071772) (lf 1071975469576732708) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 13221666949) (lf 954870334929666092) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 86866250760222) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540295949585891350) (lf 954862082686779444) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3473693) (lf 1062958374113345606) (lf 3473693) (lf 3473693))) (node (node (lf 9961593105863866925062) (lf 918834390481076278) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 94905178124558540946620442) (lf 9298077834343338311710) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1153045214564942040) (lf 7896125303430559924288) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342673) (lf 6051198665889813790732) (lf 3342673) (lf 3342673))) (node (node (lf 963870386419851410) (lf 117660831105102) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 140750441922748) (lf 139646433034280) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986913395) (lf 138003205914632) (lf 7986913395) (lf 7986913395)) (node (lf 3408255) (lf 118757188567060) (lf 3408255) (lf 3408255))) (node (node (lf 88858040197222780681601030) (lf 9297933718055750565916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464516) (lf 9371909854331165917228) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9445872513900345000124) (lf 1107970730551590934) (lf 9445872513900345000124) (lf 9445872513900345000124)) (node (lf 819744752982736926) (lf 118760409694256) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 11208351879) (lf 107214061240366) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 9371900851529957670964) (lf 15101272279) (lf 15101272279)) (node (lf 3211559) (lf 17181139024) (lf 3211559) (lf 3211559))) (node (node (lf 3422724115) (lf 107215269199936) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150015983770) (lf 810742494416699432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 9298167925027583557696) (lf 6778560549) (lf 6778560549)) (node (lf 3440987) (lf 1062926485121794060) (lf 3440987) (lf 3440987))) (node (node (lf 10478020865789331144716) (lf 1135024762163740739) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 6641611587432091074604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443662517) (lf 85221547048972) (lf 16443662517) (lf 16443662517)) (node (lf 783712101566103580) (lf 1071939182068629526) (lf 783712101566103580) (lf 783712101566103580))) (node (node (lf 26940786647049) (lf 7527082315773431414812) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 7822239238048180518958) (lf 53331750412365) (lf 53331750412365)) (node (lf 141304359002305) (lf 91269867372582) (lf 141304359002305) (lf 141304359002305)) (node (lf 954870333990141982) (lf 1062968272469459012) (lf 954870333990141982) (lf 954870333990141982))))) (node (node (node (node (lf 1597573) (lf 112161125400616) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 9371810766343270563868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327135158341) (lf 9298077843139431333934) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293443) (lf 129752774836272) (lf 3293443) (lf 3293443))) (node (node (lf 9887652997285959254020) (lf 878307492533633076) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7986405415) (lf 8264952079822667284510) (lf 7986405415) (lf 7986405415)) (node (lf 15101305045) (lf 7822338321638029361206) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 972858892499451912) (lf 3522875) (lf 3522875))) (node (node (lf 99516339626117) (lf 1135012667535679552) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091053) (lf 819754091852234792) (lf 16980091053) (lf 16980091053)) (node (lf 13429788191944845590572) (lf 1135024762163740750) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342701) (lf 1153012773601722382) (lf 3342701) (lf 3342701))) (node (node (lf 15101075615) (lf 7822131141761518780444) (lf 15101075615) (lf 15101075615)) (node (lf 40136939708425) (lf 819749695416352812) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204310192311) (lf 140754333843470) (lf 140204310192311) (lf 140204310192311)) (node (lf 107212853329948) (lf 140748494602276) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 7896161312436369653788) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117540287063797563540) (lf 8264961099116549947444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3244301) (lf 1130533261996294212) (lf 3244301) (lf 3244301))) (node (node (lf 112711552835717) (lf 1135006073083625524) (lf 112711552835717) (lf 112711552835717)) (node (lf 532535) (lf 8265006123018195828766) (lf 532535) (lf 532535)) (node (lf 1144037465621446814) (lf 9298167919530025418806) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3375433) (lf 972885280778911752) (lf 3375433) (lf 3375433))) (node (node (lf 5838921751) (lf 954875276826345539) (lf 5838921751) (lf 5838921751)) (node (lf 12953575583) (lf 105557948629032) (lf 12953575583) (lf 12953575583)) (node (lf 69826438094895) (lf 738675560167014408) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342711) (lf 1153003977911222292) (lf 3342711) (lf 3342711))) (node (node (lf 29140078370853) (lf 1134992876326158364) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162629) (lf 918828887218683948) (lf 59928820162629) (lf 59928820162629)) (node (lf 2072827) (lf 738675561106538518) (lf 2072827) (lf 2072827)) (node (lf 86864103235614) (lf 91264834207782) (lf 86864103235614) (lf 86864103235614)))) (node (node (node (lf 1543577607) (lf 1135014320024813612) (lf 1543577607) (lf 1543577607)) (node (lf 1369121227842879528) (lf 1008893184392364062) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122610110881943) (lf 918833285265195060) (lf 122610110881943) (lf 122610110881943)) (node (lf 3408159) (lf 1098987171132375110) (lf 3408159) (lf 3408159))) (node (node (lf 10671480967) (lf 963870381587324982) (lf 10671480967) (lf 10671480967)) (node (lf 1548443) (lf 1144001175227056158) (lf 1548443) (lf 1548443)) (node (lf 876647) (lf 954868679756595264) (lf 876647) (lf 876647)) (node (lf 3293523) (lf 6125057699778824273932) (lf 3293523) (lf 3293523))) (node (node (lf 188437) (lf 138551552344142) (lf 188437) (lf 188437)) (node (lf 614467) (lf 1144026463994478632) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 1107970729612066824) (lf 7718199347) (lf 7718199347)) (node (lf 100066497421366) (lf 140751985082388) (lf 100066497421366) (lf 100066497421366))) (node (node (lf 100617059360903) (lf 7084333436405832597532) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854107422429315212) (lf 7084360467899201519662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1720444884832141422) (lf 140754333909014) (lf 1720444884832141422) (lf 1720444884832141422)) (node (lf 864777994370547742) (lf 129749620490288) (lf 864777994370547742) (lf 864777994370547742)))) (node (node (node (lf 13356032135) (lf 95668451000366) (lf 13356032135) (lf 13356032135)) (node (lf 7852171301) (lf 7084333437505344225310) (lf 7852171301) (lf 7852171301)) (node (lf 1558312546783019034) (lf 9298167918430513791028) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3326251) (lf 17181638779) (lf 3326251) (lf 3326251))) (node (node (lf 14161191059) (lf 105558351282211) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 94563234840616) (lf 4362575901) (lf 4362575901)) (node (lf 7986798663) (lf 1144026463994478664) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 1153051256375050252) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 1135030262339436640) (lf 10537312397) (lf 10537312397)) (node (lf 112163408068740) (lf 783720898397323308) (lf 112163408068740) (lf 112163408068740)) (node (lf 16443416757) (lf 1098963530625744908) (lf 16443416757) (lf 16443416757)) (node (lf 810733699330375708) (lf 891795194960723990) (lf 810733699330375708) (lf 810733699330375708))) (node (node (lf 90068884478223274941366282) (lf 9297969746852769595420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513262256791076940) (lf 9371765740242601426990) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 17249067233) (lf 891803996086911014) (lf 17249067233) (lf 17249067233)) (node (lf 1008893184392585246) (lf 1062968272603676742) (lf 1008893184392585246) (lf 1008893184392585246))))) (node (node (node (node (lf 1597575) (lf 117658683621416) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 1134992876326420508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531287650685304900) (lf 9298113871936450363438) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3449251) (lf 17181138992) (lf 3449251) (lf 3449251))) (node (node (lf 11610988683) (lf 918833290969448500) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 819741998432305182) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 9371864823832450269238) (lf 14832804045) (lf 14832804045)) (node (lf 3506497) (lf 1153003977105915912) (lf 3506497) (lf 3506497))) (node (node (lf 810733704834072708) (lf 1144021520621748288) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592311) (lf 963869282075574312) (lf 4362592311) (lf 4362592311)) (node (lf 15906726061) (lf 9298122900026426048596) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 972886380693209102) (lf 3285391) (lf 3285391))) (node (node (lf 1843393) (lf 9371657643955939688476) (lf 1843393) (lf 1843393)) (node (lf 12101424440460528091144) (lf 9297978762848117375020) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577896665) (lf 738675560972320788) (lf 16577896665) (lf 16577896665)) (node (lf 963859940924637212) (lf 1153029267752779812) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 9463472261) (lf 878307491996762156) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 9298167905236374257692) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834291348) (lf 7527136372163099492404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 140750642962500) (lf 3211535) (lf 3211535))) (node (node (lf 25840603750411) (lf 1144013269854871604) (lf 25840603750411) (lf 25840603750411)) (node (lf 434217) (lf 963857187447832606) (lf 434217) (lf 434217)) (node (lf 2883681) (lf 105558351347776) (lf 2883681) (lf 2883681)) (node (lf 3391821) (lf 1153030365385375752) (lf 3391821) (lf 3391821))) (node (node (lf 118208171532435) (lf 1008918473160097859) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325175) (lf 1008911876090232872) (lf 17114325175) (lf 17114325175)) (node (lf 17114718383) (lf 137997836484616) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 1153011674492731412) (lf 3375485) (lf 3375485))) (node (node (lf 88255274414894044026257412) (lf 6715389547731715719196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12249124497688531386436) (lf 954857684640317484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2072701) (lf 882787994900324374) (lf 2072701) (lf 2072701)) (node (lf 774706001822973982) (lf 972885282792177702) (lf 774706001822973982) (lf 774706001822973982)))) (node (node (node (lf 2617368583) (lf 810743593928343587) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 9371864822732938641460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522847) (lf 140754334302278) (lf 3522847) (lf 3522847))) (node (node (lf 96217938911367) (lf 1135007169977434147) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564827) (lf 9371900839435329765406) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 1144019866924728384) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 9076536751577721241612) (lf 3424597) (lf 3424597))) (node (node (lf 1269787) (lf 1008922875703066708) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 139646433083432) (lf 1663171) (lf 1663171)) (node (lf 68727329415253) (lf 698139315498287116) (lf 68727329415253) (lf 68727329415253)) (node (lf 711654507528044572) (lf 7305649325995941199894) (lf 711654507528044572) (lf 711654507528044572))) (node (node (lf 819750800901554310) (lf 7822203199355556839452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028331806735) (lf 7896017207143898185774) (lf 61028331806735) (lf 61028331806735)) (node (lf 9445881521099734106334) (lf 891802896575283236) (lf 9445881521099734106334) (lf 9445881521099734106334)) (node (lf 918823944785068062) (lf 17181638704) (lf 918823944785068062) (lf 918823944785068062)))) (node (node (node (lf 4899282953) (lf 963877534318641198) (lf 4899282953) (lf 4899282953)) (node (lf 103915996881045) (lf 7822203200455068467230) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 7527136373262611120182) (lf 2056413) (lf 2056413)) (node (lf 3457327) (lf 1108015261108060268) (lf 3457327) (lf 3457327))) (node (node (lf 1946329107) (lf 954868679756505152) (lf 1946329107) (lf 1946329107)) (node (lf 8389107765) (lf 1135001672419213352) (lf 8389107765) (lf 8389107765)) (node (lf 7449976939) (lf 954875276826361932) (lf 7449976939) (lf 7449976939)) (node (lf 3473761) (lf 6124994650483552600078) (lf 3473761) (lf 3473761))) (node (node (lf 1288063580369010710) (lf 1144037459110920259) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 47834058006599) (lf 9371729710346070769708) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826975162455) (lf 747682759824424974) (lf 69826975162455) (lf 69826975162455)) (node (lf 878301993364799516) (lf 140747555340310) (lf 878301993364799516) (lf 878301993364799516))) (node (node (lf 11745452171) (lf 819740899323330588) (lf 11745452171) (lf 11745452171)) (node (lf 5704933395) (lf 7822284274044454305838) (lf 5704933395) (lf 5704933395)) (node (lf 17249050817) (lf 1062940781927301158) (lf 17249050817) (lf 17249050817)) (node (lf 1144003926154002462) (lf 129756868477008) (lf 1144003926154002462) (lf 1144003926154002462)))))))
set_option maxRecDepth 524288 in
private def p29966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b463768476880b1b6420246958da61012349c6d108091a3e36b84048d1b1b5420242cf8d2a0b3a33bc693059d098634682608c2b1a3c13041f78cee07da006c6150019184e309800c8c17182c00646178c2e003230cc6190019442e27d806307ba0e1287ac06121e9436e03190da851b0d7414650a78b76429a0ddc4e90375427e031909ea16312b485845598b6e156207dc16901f5156e2dd855a8bbf16e42ef45e38b72178a2f2c5b90bc9076e0d781da83b306bc0ec417982ca05e20e4c1ad0391071e0d681c6838706b40e141c5835a07121bdc35b06f514162de85048b9f16dc2e745cd8b6e17322e5c5b70b95104e1b084128317059c0c545d38b6e174a884c3050b890dde1ad837686eb0d6c1ba41dd80e6077283fc33f20fd42062dc9080a08b0d6c8225035894a40d2784c06100c63c22883c2e305ba0a92113c40708bd088611082d5044d44160359060a0530cec81446518ca20b3c38186948ceb1a6433a5103875a0f52838c4b120e107760d782a103b91b7637d84318e861b72214c4310851434e0d3823703a10dbe1a9836e83a7069c0e94741834e43d411b90d28e73069c3a046e588ee1b9439c86eea1b3436436e462f8dee18bc04051018c5e095c37b8688872301d41c84427884e125287fc49f08711c7639a871f0e391c4639e8710a1fb0114041463d8e7618f238dc7330e3543ee10784e7077a439a87cc66d04ad43de02080828e4714e433a86990e450de621783788d231d3434882ce8c8b1a6432250f589e60f8c1c250f3883a2c72878c29521b542e60d790b8a1df42f4067443f8b220aa221dc43b08f610fa876c309043943ae1c29097819e1904358466da12e19b2874c2990b090f2e1ad83ca89f3069c27c50e789fe14621c8c35d0721433686686b2a1cb0d741e5c04b079a0dda1e4c3cb07921252871c58709c51c2639e870909b943860d781dca1bf1614397c7270e761cba851c1a700b213e627c90a286f30d6c1bc50dd8c96195a7d5c20105dd3ea67d58fa886f3013c1bc50db834e13ec0e94fab8b563eaa86cc74321af1bec25e50d584520382869c6b3219a0742868c177008e4212867c42f0241433637b8672a19712141e7474184620742233c35d0e811196232848308cd432603b9060a18f101c23150c5885a4242861c35b06f1430637b862e8557019c04142a985520b6c15550bf819642f633886418e6619021c8c45b07210e3e007814c87170d741c5428d80e20e3a144c28d05a60a2285dc1630b660cc42ec901b02fd42e603b81dca16f11641c550b5a16a31241818b82a16b0be417982f5171d054e23f8479067e178a0a7c1530036053a837c58f20dd42ce191861081e703cc08f50b185b20b442f685e48cf71c9433d442988521252857c33b054542b6079814c8ea308ec2d987508377069401c8211037542ae08d8286a1530cd482a4697859e1a8c34b50a78812156a394c73d0e5142960d881fb00551abe02d86aea1470a5c0e950a1803a138a84fc4fb070b0d541c2472d8e3e1cb284ec26305dd426e0d784e2a1331a8431446638102198c39e862a8d0f1ccc34350978e761a0a357c355070a0204357873b0c5142560fc8242a127107c3a286df8e721b7a848c35b0e8301141bc461d8e821874847c6fb097d0db61a9836ca11b1cec357508b834a06ea2e1c5b10b85422631b8664a10f15e42e7508581e60482841c3a50781420625a83450bc9184630884bea0ff16e425885970bc541f60b18329026605fa83dc163065a03240c050678642419a83cc3030a26171a83bc4c10c230d2438087030d3d113e22785d18c3e19622acc4a50ba104a62db85cf0ab2138a091c123002604a2307c00d0c22183a1c9c075072541d62dc85870bc6120c2ad50738982176c323c74b0df1117639c864687270d7422e8392a0e30d0c2f3506f867e1782836c26b05dd41ae24f83d4a0d3098c152506785f20d222f3c5b90bcd41961ad81ad00a200aa831c40709291c6639d87189b2736546c98494a08b01441bb46ab8dee1aaa335c73d0cc503d607a82ee8c37186c335408b82d6022a32ad0450ca90e361ae838ca0c30d741c75059a0b2195282fc52d049141761f3905b8c42196a2e0c5b10b81077e0d781dea0b31d3437c50578232044c015505583f20922361c49f086d189e1f386270d85414e0fc852504454146203843c8c6f1ccc31b504f8e9a1b0a389c7330e25413624c83d0a09716dc2e846a78e7a1a9a824c6f90dc31d3437046c78c961bea310c6210d8d19e63a186788c4f189c37c84c0a08f408437d50458e9a1cfa373c7030dcd187e30f86e4a0870c2481b45e18b721782820c1f9048940fe3118746a07b02342839036a0771d2c39f5039836206cc177503783f2088a81ac5b7062e14a42e945c58b621712819c69d0c971d0c325503186be0d8424a502f87f6113a816c0fd0aba10e2815c35d00ea0e3a814c263204d287e17c82f7143d409e0fc830f05dd05ce0b08172a04b408434e47078cc21a8639d866c8c4b1894350460d8c1a1c1c26e47518bb61d4433fc7250cfd19f63a6867ca047101c21c50218e861d0280fc69b203b1d3432a501b8ea61976381865c8e971d343a55019811a088a80bc30f043d40561a490138e961d3434d46238c461942808c16105ee05ca807c163064605fa806c3ab079d) (q (ReplayFast.packedGroup 6 0x41ba1e1c3a50785457e2fe915d8aea173a8adc52d0bb5456636f8422a2af15ec15450af83ae42ba8aac36906ce454e30b84dc8a3f147c2715151864a17628a7c2ff0ace1712897c317225d02a61be845e813f02a404f514d83f20d0c124409f813e00aa8a5c263050d452624283d4a28f40942e3514589160f528a1c49b0b9d45061d283bea25f126c897513f8a7e0d0c122806f049144f63a585daa277075c06c8242a25f180489751398192060a89bc3050a0e171a89ac55d050d44ce1d283e8a26301bc015512f8a4a412a896c74722571a6425d51298a4e02c41115127a0b60fa2892c32f066229e2891d01b0301448629b85daa23f041c0b9511d85ba087a88dc5830bb109ce1398690a2330bec04a810f02dd445e06d82488dcf1b9c3a95115809e0dda889c12b0af60a9a888c0750719443e2778f84a21b010c0e2510b8cc63e121b7c41d06dd18be3178672a1e3188436b4f0d80de3c32877c275037142f602480eaa133076c81490e0a12f013414081c6a10f012c1bd508380a20dea83cc68704ad3ec602890c29e2301447884de1809e378239cc4f50e7106f613b81bc9f4b0ebc7d1c4ef06d906f627681bc9f0f13cc0178f869f3f0eac2824f9d84c60a9a356c6ad0c6202027ccc081213207427c8c4f31f0f0f6c3574f858072082c8454f618dbe1b627afc26306760a9a7aec47908c53d6e02180829e770c3c81b4f3981620f4a789c04300d23c4687081db038e40a40e243d985ba088a1e9c3d308fa0f62385c4fb00c608c41ed870a9e1b09040ed4edb9db63d82215c33d054d109e21584269e1705ec0d04efd86660d3a76fc03b0772073a76cc4bf0da21bea0e7c3f50d961b24353908d039d3b5603090f50466425a626c26305051d0e13590a68e770804271473588660dea1d8c3b10da91c8e2bb84348e3f05ec379c4b903411a9624d85ca8ceb192c80840d38daa1922066c0cd01a601a433a8efd010601043a1467581a601a41c68fa90cea0f7476c46759f52033438f80d300d20e34041802d008a00fc0ed82290cea01045a2873b0b520a2415f8c4c8ceb3d7c7ae8ed507ba018404283b90d4a033a08ac11501f5034e33a80d28d6b0d3c16982a28ceb19d43918f888ceb3ea4066871f1dbe0f743a68f0b01d21cd488586b50cea13ec030813303aa08bc3798f9286df13ac1b74f0ba2161ac4320806107ba3d6c11780cf010a03a476a4ef9825a032a76fc74d1db33e9c2d58fa0953f2a7c55f8133191d2a7e09b8135153d3b5e09b83868e8308bc0e8473b82ae3cf238fc0cd0e3e3bf47d487410e9a1cec1bc874382ae3be238fc741019a3ea438f8069071a020c87b80451db216ac3a181571e751c0627d822f0e011c7e7d487410e9a03342d58f630e3e0e5476b8f8506f2055c79c4ed78e821d3438f86f39f520f742d586f31f2d184e30980ce8de7079c37946438c86033a392c04506ed1bce2d580cd1ec601747d384fb0de619cc35983891f2e04d4392470d845e1c323a0cfa91dae1d047874ed79dae0114367c0690105190e1fb86430d9d1d067d480cd0e9a3e4c3a08f6100ba3e841ee8f8909f61bcc39286730d6604d41c44edb88923ec276ccf5f072a3d72309c6410c253b5e3a687029bc310cc861474d80d60e323a0cf9303ce3e22399c4b503151aa61d6808a81a3377c6f08494819b3ea403382ab002600b4022803f0e9a05340bd80d1019a034e78785ab1e2503361ee80610e6a03340ee81db0452034c31f86410d4e1ac41c284d109ee3e7476f83b906d9033603083dd1dae3e143998085019a1a9631f86410d4e1ac40e7c36d09a20e12068c2ab0026019c0a6817b02a21d341c6803f008a00b47d48f0d1db63e6404283b91f2206540e781db04521d041b586a50d5218f431b80d101320f7c1078fa50a863e8a3a0c41508e63e820e7c28f0e823c3476d8f91039e3e1a3a6c067071a0aac0228fa90e0616ac7d48fa70e870e547cf47419f0e079c7c8473d8b5210f20e7c08500be08bc0e7473b9e1a0e54785473580c2442c3588641019a034c042822f1db11cce76b83b91f091c9602f822f03a242f406947238b563e3a38fc5ab1f4d073e06590bd039d1c2e385909e813b0274015470f87ba0f6c788470d819e42f40e8470b8d6a19d40e847039f420e547cd4701a1de075237bc4ff0e451bd627987408de7018c87846f18b6241e2377c5b7210d1a8e1f790828303058c0c041bf834a06fa0dcc1a5037106f60d281bc82eb05840ba416f82c205ba0b8c16102e10dae1a9836a86e30d4c1b8418382c6060a0bfc16302fd05f60b1817c83ab069c0ea41cf834e073a1c3c355070d07460d381d08bbb16cc2ee45d98b6617622ebc5b30bad0e261aa83888b8f16c42e345db8b66176a32fc6a30cbd194e35186528da71c0c36946998e061c020fbc69903ed186634c86188d171a6434546438d32190a31dc6990c7518c634c86308d1f1bdc34746178dee185a359c6f70d6518e637b86388d831c9436046bb8e4a1aea368c7430da119de3a186768d7f1d0c35f46d58e9a1b52346c71f0d19185638f86148ddb1c7c39a46cd8e661b3234ac73d0d29098639e82608c6b1cf431a46938e761a4a305c73b0c151406387850089bb1c3426e46eb8e16137223bc6f508ed1b6637784768daf1bc423b46d58dd611da369c6f308ed) (ReplayFast.packedGroup 6 0x10410783bd051636ac5d9839520c236a2145c165138a010402182d705ca0a0c8db427b9a6201140218041234a09ec2d28d7884f7357c6b18d6905ae1204172848f1aee0a2c21e836e82bf057c6b885ab1af1096602d816b02ce03841208d6503d213ec7cc41bf84ae08a442380ea82bf083c422802d05ae0ba4111849302ca1204172815f036a069427481ef1f0a19840df83d504b20d5402d910b072e0e647148e6d009e0a2c6d5827b137a2e1404880ff0c15096603c80eb051a392c2d58e5a837f16942d48e748377392c1cc8e6082bf015c0af85471bd5057e42282d705d2088c2498169090205ac832804d03860f5c10782d705ca07cc1438af50b4a0ef471f408780f203aa02bc1bb03e606ec422805706c607b430d4057971234c41078d2f05ae0ba4111884505be015c12481bf005a124c0af81650902059c1eb8d4109ce43ec1de87150e2e271453286390d561a2c1b880bd0452026412c808706460bdc0c086570c961b4420c817297130ba416f8057083b039c124436f883a09ec5c441bf81ce354a0ddc2e900ae08a442282d7044606fc016836f037634c402280431ad246946b184e71bc506ee10782570d0a1c4433590fb0376186e30d8051008a34da30dcd41008637721b7c493090235d46a9820f008a0f5c30d8e38837f015c1148845005a0dbc8d281bf09d2378e8458b75a0f219921b7c2e905be015c124884505ae088c2498169090205ac83283d7009a05ac0b49065045200b45ba91a906de378c10782570d0a1c4487d91aa9bc735a41cb8de286df05ac0b49065010218ac31686a70d0e095c1078d691abe0dbc6b885a91aed46a66ba8e39041e186a5bac16b02d241945ba51a382b636a25bac05b1bc62dd41468e529bc70a346b64b75841e095c342871121f60a3471241bfa34a358c6f382570d0a1c4487d8ddd009e056c6cf4057a34606fc5ba91a91a6e0b5c1748223108a46c48d2816b02ce015c3168687236646d202bc02d09261224240848f2372020402d805701a236dc1c88de2a373056c0ac8d9f1bc636dc02783911bba0e5c6ef51b581c235f25bac1bf23462dd48d4c1db23592dd65ba82d705d2088c42291a3236213fc8d284e903761994389851907761a1c8d9816b02ce03846c54b75837e0b5c1748223108a468c8d891a51ac634c40f782d705d2088c0b5816723522bb20dfc2d705d2088c42291a3236246940df8d6316ea07840ed8d6496eb13a402284ff005a46d484541bf8902124c422804507ae0b5c1748223234646c427f91a5037e2dd427481bb236b199438991af0a3146ce119825696eb01146ee861b877a2bd20dfc045037e37741de8b750462076c6ec41bf808a07840df83bd236506fe0f084e9008213fc0168165138a146438b861b03b606fc0838da0a363469424984811aea379c8da8d53008a0f5c71c83bd15ea07848d851b59aea00b40f781bb0cca18dc6ba849309020f5473483bb09261224240848f02d6059c5ba8a65013202fc0708d92a347211416b82e90446124c0b4848102d6419402183d7234638e46ba8d53077a083c8da51b7820e2e128dacaf503d246c60ed8e00a3471204249816b02d241941eb884500860b5c1748223234605ac0b3820f23620ef45ba81db01c2469a8d8c20f1a8246c48d9c1db1be546c611881e915d946ae0ad8da6a35308cc0708d5ca34b46a48d28d72a353082c1078de4a34f469c119822f1c01469e24984890902123c6bf82311b25211e0b5816701c1211616b82e90446124c24088471c2e359c8d383d51bb6084442283bb1c21469e16b82e904460712423d1a905ae0ba41118847041a083c8d34f9982d6059c07082291f31211e16b82e9044646a48d5848109260f5c8d7884582d205ac4228847005546be8d783bb076e35a28d7cd6f077a38a28d6d1ad03c207bc69d51ad9bb207a469b51ab892612048d651a985ae0ba411191a902d205ac6b98dff235600ac0d68de50416078440151ad87aa0dda8d5c2d705d2088c8d48dff1ae605ac0b3835b06ba38d4727803b09f6018c0e28de5041613bc0f0908b0cc21a843a081d121aa36428d4c49302d212040b581af00560d6c1eb91a91ae646ac0e28de4a3570d6c71a820b108e0ee473251a98902124c1ad83d723561204249835b07ae083442391a91ad20edc6b751a986b646a28d5c35b234e083c42391a9877a0eec71451a7838a358a8d2c20d1ac5468e021804d1a62056c6af51a1826a05f2377c4a106261bba8cfc09502e9467628e84e2a2cb17ec8b2519b896616440a38462a33317ec18c84a922f2412c2b5918ca32f06c40d78242a32b04fc0a2802aa32716cc0b086d0a3230a040e4518f86b60d7c1e7518d8a36138a8c5c57109c5462632384bea30f1b1c2605185a0b2130a8c1cde1218602d605a8178a303122c2428462a2ff06048bed059097d45ee25185fd0ae645e618c85cea2ef0fec2115175895245928b9c2f5049e45ca125c58d0962178a123c24b05ba091a896d12d0de145ce0fa8216a2e3148c1e7516f8bee404e29f9012a2db441c12250138686179211dc0c90a6e08ea302d0130bb1103e24d860481f7103c07d515988f6118a3a2d1590e8945ae19885daa26b03f489a46058c0a412a82fc0bd20bd45a6340823aa2cf163c2f146818cba1a028b2c3192095458e2f891618a7e))) (q (q (ReplayFast.packedGroup 6 0x433a1b5c1591b950a2e003800f1a7a0dac699806f05ae0ba41c382231aa234c4107828b1a7634f417482df1aa609141188370870f001c1b58d3300e201bc69d806d1a7a0ba416f85431aa609141188715070d107611890f90e710e1e69a8d3b1a8a122416f82e5091e355c156846908920a745f84371838a46b4576436b817a03aa04dc3b30da9023e2fa85e2800f023c003809b037f0ba416f841d03b5040e2c882a6813706fc1b78057070e0dbc38782df05d2090c1b582d706e2087404d8833041641846ef409b81360dbc16f82e904860dac1b88007092605a4240816b10da0f44081802b09261224240848f0d564184423486d82d205ac1ad80450055211e6fb81e101a11c3e1b590611ad91c362f485ce8d57124c240804507a22c3458483ed16150dae1b8809b06de0ba416f81bf04860dac6b28d5d1ac607841ee822f16190dae16f82e9037e090c249836b05ae0dc410e809b000e0dbc02b84810e1a1c3c1e886ab07722ecc6ec8f091afa13ec1ee8085045e43aa387c2df05d2090c386816902d60114015838710d91c360b4816b072a1aac022802b0a86469c419887704161c3a355cddd1b0637cc10583dd045e2dda344c2e905be211a1b5c1bf05d2015c249848106b60f4404d836f05be0daa1b8c09b000e0dbc02b849305d205a416f848102d606b4832804307a200ac08181bf06d7090c1b58371070f150c8d3437190ea21e41dc83dd1b050dae6b28d5d04b30f741178878837f039c003410386ba001c1b78d6d1c4a0ee4073835d1bee0ba416f82431b0e08bc43a409b800e05a40b5809b1c8a0d7408181ad008600aa081cdf91ade001c1b782e905ae0b7c10e8fa90416078407382431b1608bc576409b9bf2001c1b7809b03ce35bc1b7805709f6018c0b5816701c2362c042870d07c639a42a28e6e81370ba416f80e70485001e17482df02d6059c047809b000e351c8308e4500b62e141b78d6f02d205ac0d781f302063ea472c81bf00560d6c71483971a5d06fe02d81bf009e0e5c71441bf84160204885862b09de19ac71490ef1cd9040e1b79061000e351c7228b8503e6023c73484f300b605a40b590651c5243841cb80810c5242341c384410206168c730410382d20b7c17281670d55025e6d581551b89023e2a18056800f0dc45c2808f06de418402b825907da001c04b83b91ada0dac0df40979c4a0f6c2a18e38800f023c1b88b8504b20fb41b7906100ae124c174816909120b7c240848f02d6059c1ad90650a8606fc5da80d11ca607bc105810307be1a143448d870c6a19ac86080e1037202041228007035e025c0158107009e36a25dac49309121204247816b02ce016c1ed83dd1bce364c0f7820b01c202041149100837f06fc6b64b8582d205ac5c290651aed09661b89061176a35b41cc836f1ad213cc6ba825901d535a60f986ae976b0dbc830808f07722ed41b88e250732015c2a18e3903e63e1a5dac37106de418402b82e902d20b5c0b59065043a05ac0b4906509261224240848f176a03440f7820b15ed2ed62a4816b02d241941cc8bb5041637aa047c08f06e33e1402b409b86e203aa047c05706de4184249816909121204247816b011e0e641cd81bb1ada38941bc90651b5203440f7820b0136040c422c5431ca5040e0b581672366095c86a8d86813700bc34286350cd6026c08381b8811f0dbc830808f1ada07cc08141bf87b635d2081c05b06de05a40b581bf1ac641946bb8d69010218ac31686a70d9a0db408184d11aea1abc1b5c3dd04b235720dfc05b00ae00cc040862d0d9a040c2a18d74811f023c1b781bf03de0b5c17481b5043a2bca0dfc36f20c2015c24984890902123c0df80d103e63e1c26a41bf811e0dbc830849302d212040b5906507a206fc0b58169035a05940f98af5135a2064015804d038236a40838b1a837f016c047802f06de07cc0df808082070f6c1fa408f86d618ac1b7820b040600bc02b906103e646440818f87011e13562a18de6811f3e1c1aa86a7040600bc249816902ca12040b5906507a2150c71c836d09aa13ac7428845011e36c2081c6a70416080c249816902ca12040b58ddf20ca0f44712835306da13542758e57108a36a4047c9ad011e040a8c8d06123210dae1b7820b040641841b5919180b6377c0e2804d23450dae1b7802f06d5370e6e181551b510dae0f9808082071a9c307810306d5443e2b5855aa1f738bc1cd8e60a11305940b381a09f0b15246ac4e6d809e36aa72cc15b1b55378e6fc839b1be535e6734839b1c712ece1058bb28d1735947008df70d1635fa423c245108d35de01780351ad134be277910a9713422404c4b85806600bc6b14845809a464238ac5a11ab11aae0a682a6837f18b434381bf06dd1a2e04283e31da919a602780f2870f016c1c346398a06426a30dce591cb6166c72b4419838208721b8c24501c1015e02b836f9c2a16ac70f4057908a0b5c17482230926120402b8d7306de0f5c71a83711aa2010c8d290611c9e39941dc839517650dc602b884506de38d40168d7306e23794026827a86e307bc887866921824184727805b072e02021b7c045009e354413dc15b1b5d057e042809880af0b5c1748223108a015c0af827b0517151c6ac427b84f6124c240804507ae0dbc02280411b4e083c8d7828a86df1204249804507ae) (ReplayFast.packedGroup 6 0x1dc034806f1a7a35146a38d531a8234cc124870f072a08cc605407780ea03a469e407581d235146a38d531a8234ec1ca870a806b015c2a182df091215242f2803107220a2c0328069006a09648d382df00d20ba4032824300ce2c542d1816705be0ba41218a4705ae0b94151834f21122c142378715161d00d600e800f003e0b9424790c506ee46742d1855a806300c401a81bb00ae00c401a80791a6a0f2c1bc800701d601b404b83991b8501561f18e44806b01e401a8aed000d014e0ac8dc6806b039402b854320560d74585807706de469c16f82e9048600c402b83cb05ca378c87d8d79216e0ab41be839b1b06370471e83df053a2fb2018c03106de2c2c1c880570d5e015401a868b1bbe00cc6ab8e5300a601d47124053835e0e4402b816902ca05ac1ad83cd005602ec029806f040602046c3862d046641e203acbb300e900d601880550d5e2c2c02b839102ca05ac6fb805903a206d410d80d1017600d41d780810c5618a435386a106da13e4275861a83a301540188df700b20dbc02b83911bbe00cc04086290d42135203ac033010218ac353816502d60dac2498fa280ab1abc072835d161601dc03a805900aa35fa03ac35d161601dc1b7816b02d201d401581ad0d5e015c87283910a8618ba03ac6af00ae43941ae8b0b00ee0dbc1c8816502d6014c03a80710a86469c317821b01760ebc3668035010218ac31486a70d420db435684d10b4a074470346cd82b23702356c03506da134427581d11c0518be36686ad1c5221b401a862e8d9b05940b58de71c7200cc1b58081040618ac05d86a71f491ab60b2816b108a080c05d83af0d5a1ce433886730d9a43041fa808107be00d46c146ad9bb237cc01986ad1f45211620e8dd906d637ca357c079000e2bb41c8836f0062001c029805700f235b401780810c521a84075806f1bee135639c884486fb05646e2403186fa00bc01884d51aee357c1bc8d7089ab015c585837d006600d4001836f0d5e3ea40728bb507ba3b5426a46af8d16015a1becd57170a016c1be8b0b0722015c34580e5010218a48468b0d0d5e1aac38790f51cd11abe02d8391010218ac353805702ca05ac3578d6509e6080c05d83af079a3e8c71c4d31803e42825c2c05b0722020431486a1000e01e402b854301d601bc036886d1f224234350805b1c02373427d8b8489270ebc2494b0b801e001c02383911a62355c69b8d632346056c0078007008e00b46d88d7b09e62c2a6b2c62b0c5219ac846838509a213cc8458de69ac7003c6aec0e5000d355e2a180569aa3122416f85ed0bc934de0078007009634d669a83970736391269ace25073238a2698c00f20c134be0d6804900552ece02a80e51b0d124e10180ba81a3124c0b284890902123c0b580d1176638925dac16502d6360c6be8bb3879a086c05d4b859dae436a586cd7d21ea379a585c3e30d5d2bb603880ea8723015c576868b07220a2c58581f302b236f2585c39115da1a2c145800700e607ac0f98dee8d1701243454aed87222bb469e81ed1a6d2bb60f881f31bb520768d68def1bb6079469e4371809e0dc2383c59705591a2e10d81c487230e44383804115da0dc487b806500d6150c074868a87230b5c172839115da020c032806900d6150c074868b218a424414381c708da16ac06681ed1c3d1a2e12c881d03ce37e46f983950d152bb6074800700d238540f38dfc903b37dc0f38e0e8e0f01a413d466381c6001a1c8c00f007e001a13dc0e9000d0966249848107a2001c032806b1c2236046b38e0b1c1e0f74586405780ae3992043c7072115015e043805701d235ca043c0871b22354402a82591bca00cc70b81ef07220204315866b037a39f413d8e4f07ba1abc27b8e7f0b363a0213dc2591bca354470b81ef010e36441c880571ae60ba413d804b06b60b7c03b8dff048608bc584407782d205ac0d78077005509ee12c8de51c6a120424983cf010e364402b8d7302ca05ac40e8d5107360154331836b040602ec023827a903b0ba416b816502d600fc10f80ba8cc709640f88de486d713bc01e86632115096602b8d7302d205ac0d6804906d637fc40e8aed20ca00ac71a835d1c9e018c27d8e1704b2038c6a8803503d23e6212cc0571ae605ac024816915da385c0d6802b06ba393c1b58dff05d20b7c6c8824304b12bb65768e4f103a0dac6ff80871b22385c17482df017a0f74117824318152bb603a806b15d920765858d5107230e6c1c88e351ce6372c1bc881c96172c2c02b8d73009201ac72783951c6a071405887249617015c6b98049035a05a40b5906500560d7471a83951c9d0dae1b5806900e62bb66e581591aa120760aa8dae86d7021c0b58169035a015c6b9804900560d747278d9107ba385c40e80e903e63542043c05701ca35ca02bcaed1aa2021c6c8808d00ae01b41b54aed810e36440468aec810f02340438d5116160f74727806b00ad2c2e5858dff017a124c240808d07aa0ba416b816505be088c70b8243045e2774607809516ed2c361dc839519e92c2e0438d51011a01a402b4087817a023404343918732393c1c88e7295db019402b4877809a071243ac06f01c121b67088e690e7237e2423c3050b8d1c5609c85831b9d1c3e35583df07ba394a355c493091212042478d8b1b260f6c6c3438787ba2c321b8c16902ca)) (q (ReplayFast.packedGroup 6 0x128401a51b38bfe0d3a8d8c609069d46be23690c6a35b148c2e54597867e165a8d5c2d3054d46a62b985caa33f17a47054e6d867a39b2328c25f0ca2467a8d3c55d1da946962f88e0aa2470c148914205840a1a428d1c1d704850a7e14f8242a32309a4177518384d645e62b690a6a2e740743a58dc505c636f28b4c50707a5459e2ae85aca2cb0bf40878172a2930c143259021229136f61988dbc976b0ca45da51498e6a40f42e351358c9605ca898c051038d448e325902102e609e4884511f866a0d3a88ec7470c461d0288dc223043e01240e351138092011c141510ba1ba2112880c00f024143ee143804d050943e680d907ca1eb0cc40bf50ef862615e425085d2a1d70cc40c046c386e6047436143d7893e0f5c245843ca1cb01141e950d5a112010c14141038256040a6fccdf9190e0ae459f40a583fe029435450cf87ba3f4a570c13702662b82862c52d017a091a860c143215d42de0d881af048942ae0eb90af00da091a850d16b0662448a844c1c5050541e62c185dca0e715bc2714fab8b7a3eaa838c143027a00aa832d02300e6090a831c49f1da9417e89e86489a8316ec6a05025808e01241445023a1c2090a386c3130aea1c327d2c49f20c5377e254816522ea377c28190809f4715d42f486f4816b129c18880b485330a640ae4f9985ea0d226ffc33d1bfd35ce2bb8d729f0b15dc2518f849b8b0cc480e874b1b893e4619f91669f0f15ec2344bed84c62fb27c2c11b1da93c263a985dc9dbf0d9420f8475077d19ee25285230ba5085e33d82169daf051c7144213864a0d220dac1b504253b562369022836b03f40da4e858966062a740c58f054d39fe81283489cfb127c1e74e738c9a11740ae4e6d8966051c0c54e658c461d4a72cc3390bf20d3a72bc32d065e2ba2729c1610ca1147629d851c879b0fec1e64e4f85ee392e08481729c8b019403482429bbf16dc1b784b51bbd38f688e834e9c7304248bb4dcd8662098c1528e290af604ac6e64e3583ce3a9a717c40d0b1215bc6b44dcb8662372c8b54daf860a36ba714c2630545389680e907c9b630c146d84d3f9be207ac69f4bb389462eca70fc65d0ea6198a70cc27d05dd385e2ec86470e9d3856131858f054938461218e0f80d24382705c58f06dd381e1b184209c070d048134e018582209a6ffc591028e0a9a697c4a31a5d37f61dd85c69bcf40a42dd8de69bf30b0415b8b309bef0be42e245978b2e179a6f9c5751bdf17ec37a4deb8a4a17ec1454de7a05216f4271451d8a3a3e7a6f2c70b0511054e2f4858f02a6173a6f1c527044106ee840853b0375377e81881288ab3148c2ac4ddd8a5a15ec6994ddb82560a8a6e6c6631b97406c0bf4dc58cc6444c0bf41b5836a0a226e1c1b31ab137060fc83430a7e35126ded16b20be06026d8c5c7207e1cd26d7d0210c961cd42e3808d1b27141c79d4d9188f245226c7c5bd03fa0bba6c5c55d0511354e05c8d529b0f1a741a44d838be241ba32ac6550b85360612e8690822f05a4132902681bf0c146c0817281bb037c06e40b5822e02d26c0d03f221135fe8b9867b8cf6193a6bec0bd01a135e632386569aef01cc0ed4d758222045c0154d73862242aa6b8c30f05c609f410e473b85c60b54174873a9adf0b8c16a828481bb03740154d6d996204d45534d6984ce156a6b3c28510ee0a1a6b2c2670ade41d26b1c58d20e13566132802a9aaf41ec19691689aa7129c0bc4d45848a3514124473ba0721cec1774d47809207126a2c06f21c1350613382ee9a7b1c4c3324d3b85de40e40fe84e29a6f00840a84d358e4e15a2699c4b5068a179a697c11b02f116562ca84e298170c5405c822297db0cf41774bb5827205fa5d9c30f023602e40bc422584fa08925c2c55f0e112c362c584e28857098c2154b0b8a7a138a576c3951dbd1c06031870090db16cc83946ad8aee1ab21e1c3ef07851d0617e911e8d2b017c3a0468f86b21a3a349c3590d251a361ac868c8b6b0d6434a440586b21012280c5b50a0118560d5861484c306ac13041f7835207da422c301233d1d26195911a85170c4c1454735860a05d2399c4a922c91c561f184f3046613fc29c470b80a20712207c30d081d1bd625491788d9b01440e446af866240743a5866302fe15ec09584628d5b098c85546898e7e1d2480e874b0c4a06048b5823320cd198e19885d88c8f0c14325902102e644d4884462f821218b618281728c570f3c1e9848b011a10f407e816e8c53162c8ce461b895a0cfc2f144f98932133a275c375094e460a26ac5770871124e099900e889f14fc214c5f121010f36227817e872304d40bf4387897e0df632385d886df12d41a285e286d70e9423b428b8aea1732044c24504920224898427b85ba0b44293822284b3013c21490c2843714a42ac41d1868614fc2f041bf88861b420ddc345096a438c2f140d1868a1cca04bc04f0e6901d60b4816b1a5d00d62b985ce806300c401a8d4d00ea0194331407585be0ba401a827b00d2090c03583911c9638546c78dfd045e0e1c73040579c9638bc1ca8e60806b015c01a806b04f5015e0188f8500ad00d602b85430a9200c41c88035000e0f2c04b868900ea383c7088e191bde382c6c08063072a1bd203ac075000d025e0df8d5880ef038c12481da806b015c2a1803107220ba416f80350796) (ReplayFast.packedGroup 6 0x76c6fa47159c561cf46c283dd0e361ac438a8e0c8e3716f42dd909f1bea248c84d47158e361c5471d85471c853fc62a48e709fa71cf42de85bb035a20542714fa787f63d848bb4f5b83d6428a789ce0903d2388239ecf5b170a1cf47d88d4e9cc7124423f83d10d160f3a39ecf5b170a1cf46a7cf130b563e9a39ec73d1eb62e141bc8e4d1a9e0e64731473d9eb62e1423f848d1fa644c439e8f129fa70b641738577050d3d6e7ad801f0b7a16ec0d684e29c6738cc72683951cc52e160d68fb28a2b1c445c285149f6716f42dd835d09c53e9e72f8e43072e356a789cd4f1c9a0e5c7194f098b7a16ec0d6835b09c53bae106908a9dbb083476e436d8c12447a000c395076e139c1c2800106d91ce6197907b0a6e1974784429f85c60a7a372c5270a951a56189849b22bd19c634c84be8cdb042431686678d8e12fa047c339011d18de03390f682bf1a540af86370ce113b62d085a309da199c02780451d92056c7ab466789da003c2d185a120c215363338ffa89db16842d184ed0a9a4944764454d9d920e6480144ed8b46168427686670a99095603182310e7219b412a46679fe20e548014629815e0f4a2a6c5a30b4244147fd44ed86b6430c1bb862901d2153493284ec8a9b127c2d0852707aa152c11083ab035a499a276c5a10b3a3ff41bb90c306b644343728fd304ee13b47758039093e10540de86670e5a15a42a68083003a34c48ce83ab07a93bd64068811055e202273ac1e31f791b968828fa68c5303a42d085a306ee3bd41ad8fdf1cea18a47e580630dca150c293900b221a10741058fb28dcb16842d18fdf20063bd41bb90c3093e0d6c1ea90090a9612141d5820f09f21b92314c1af00d2383c0ed858b0c522c2c2a54e759cea39e40f381ed1f963c4c7d946e58dca2bdc40d822124cf438c0e38f3b0a811b961f8837f16c6208c2c484e288a71b942294cfb86fe3372647cc8f0b22163c67d4c8f991e16346494605864a18141094fd383da3f4a932c06b0105498e325862ca44f489c8a85261892e10d292fcfa903e23b0292ec48b08fa10d292dc497086a496624184cea4af127c21a525580d2076a929cfb303e23b22880c01b220138f61848e3ca4a305647fd83931f01493e35786f8a49b461c0b8524b860e488c1a75249861a173286cd0d922ed491e09983291c51491624e8178a08f12ec8239108a2d31bec32590210e6a211c0469168a48718b486e817ea4831d0486e83908ba715d42e952098a463e7a8e6c30d0c0615628d4c5ff239944f61a185e0a24306dc7d44f9f8bf646a2290c5211f3d3f7606491268e8b453c2b3874483070cc40c14fc7865e0e1a697c7310b091ab617b8d2e88230cbc89042e986221ab2136c26d08210b5e17480310a0e0b5c1114089a16e02220e7c395039d3a8e75192088d130c843444fb9a27a12fa78cc32506420c7c5fb4de1850a37841414f159f723c5479282311e313ee67e38fdd1f7148fe18185c4a47b0c040ba523b85a20a9a91cc6f1138134be1808d2ea46f2a743a48aba8033006400780ba9f6b21145c94e3583e638d2757ceaf03d63ed2217c42f1cf948d681f86f0a4670c8c1c852318c961cd4046830f04460b8c32350198c8e1cd41719018a0b34164260522f9b8a1cfa916c33110d948ae0ee845ea4530c040b945d38626174a913d12b0ea50df61be84c0a44b12fc192913da27a1be2911c2db05a20a12910c32520ed487e2bb843c81ef03dc0905215835a485290ec4a90ba5486e192886ca43301bc0ed4d2f860a2eba205c3111a5d0456205811497db059c5f64d3d8a4a43ba28bcd3d0a2d485e17b8174a42b06c410f52138de22a12109c2f9042548467d883d2a41f1bb42c2520d825611927dbc33122fd3bbe106820b1ddd3ac675881eb1f6d482e1928e7ea4133e4c7dc81e51d65481e1888dc3050e0a140d68d749d47481c75581e11d45481e0f781e91f11481625383cea4072ed4482520194c621144c84265815600aa08ac26502292c1e1968b06a3ff45f40be51fd85c60b5486a51fb8e1610dc1408434a3f30c3c1434d3b861e34ea8fbc807049e200a8f9c64b108947ae8f591f2a3eb0bdc17a82f9139d416682c817e9c5345f40bf406d80da01bc7144d59a07235641774fc7846608bc7e34fdd846e3f7273fc2f91cfe37da8f9ca4d14ee09345314ee39dc608447c951f1864647be2609059030147b619090671f3229ba8f5d1eb148e093c52251eb84a2094c52e51e9864645fa8f3ceb302b63d028f2cb730606301269bc0191a6d36f63a5901d03f20cec6de51e38ada138a8f0c845206740cc7cc51a9894246a28efc32d072108e612681f5047146e6182864b20421cd42e3808d237140ee81d85c6a3bb097c8df4d6d95c235b28edc4a3086d377e1a281650b720c6481c8ddea3b3055c7aa51d78366009c00e814d055947560b081631335354e18a8d52a0f30cac83c4a39820e28e28e9c4b3218d45ce19d9172a3a316440a651cf861a0ccc8d951cd861a00d28e5c2371f794726026821ca38f0be42e351c58b12147a8e1c10b22ed470632b91bf83ea0bec33b4c0b8a4e302a8dec2ff0b8546ee2c8846d0b59086e18b821aa247448c32b51af8b1a46ba8dcc50704411046208855aa36f40743a58dbca34f05cc88480fd234d28e60858a38a36b459481f914e806b)))) (q (q (q (ReplayFast.packedGroup 6 0xa400b81211fe237d47c690a385b60d3a84fc4c7235225ea84ac36f034142361ad83610946487a82cc4a7015e05e2805c35b06c2476a804c31902f13ff60e282888f5306643d44f8d8aea0c4c1434e8184c60cfc7404ea59f2a3e340f48ea49fe317fc6fa4fd38b6e059425490309dcf3fb41de8ef0884f125c250849f08fe12041af8427098e25144bd8ee71fa6130c37c86fb203a1d2c325874111763fc4444901320522614472874908da25c27f8c30f098e3fc448c81930ffa41ec4ab4ff1898e0adc143826311c93f4e4bd83ef12ad3bde19982a29dcf131c4a284df002e0d6c01280bb0a56215c04a88451dce3bdc32583b721ad3c4e1f7912c9e1b1e2c490809510813c2608489389dd7131c08489649d5f0cbc7dc4ea780ae3832743c965098e1e72741c325070d39ee095857b08c905f680e817c9ce30c2c18387789c2b0cfc70a4e6f8256403a731c1092499396e26387849ca30fbc47d4e3b9ad623ba71bc35f06b645c271ac411111138ae3e682bd0fb1389e19892408bdb126c25685ed099d386e0b2849d0d19384e4a586f110b915366b5835d0052007c70d8e1303361e2c03d892d0c02133c25584af12521f740a681351ef615347bf4e1b9ad617dc25684cf1c27126c24e8e0d925a131c3c54dfb866a42526fac4c712f536562748eea9ad735ac00f801701051b761058ef28d4f1b742104517826604dc3f944e789ce00f410685170d4d362e1838e589b1325941b289449b0b43341c44d6b86ba0d6c6b58eb71d7a0e547604d6b86ba0d6c6b5839907363f9a6b5c35d06b63fac1cb8ff29aab0ccc1a791cf060e1ebc8a787789a930ca482c4d438efe0ae43b34d35882a13243d48017210a120423f84bf0df21bec3a59021229e1de43cb8d350f6a10443b890290ed607146c5923e9a6b11e4465c5f11f211536257893112461f741ee83db2141132e24c918e898f01ec4138057898e0d741af836100ae2cac26684c509920e5472d8e5f0929015e1ae835b0a9a015c265454d86ba0d6c71944cb86ba0d6c465854c898f0d741af835b06c226c42a684cb098e38cc02b849493630d6c26684c50992390c71f9030904f007c00b808300f6209c4d88ec10b563b0a4d8c35d13620e5475e85ab1d7d26c61ad8eb90b563ada413c07b06ba0d6c41389b10df6130c1cd83991fd216ac7f349b180f60d6c325902113621cd4423808d0a0e0f4c03f8818904f01ec03f882693630d6c40a89b11fda16ac7f5473d8e7a18b267ad2351089323e81088470a0e48c25c2c5510d271a4c69a4b39835206ac33b436d860e0db2595c4cd098a13247378e7120612c76131864695db157406f49b18c96408439a83bd108d24ae32686df0841232e26384cb20612056182864b20420ec66fe873480f70ec44958815098201ec182835b0df6192c810862d221203f42ae843b119520561d8892b211e0c141ad864b20421cd4423808d1bfa141c1e989208eb70ee41db8db08e7b40fc42343b180f60ec4493835d06c2067c0ca88ef0fba18bc324901d246624a415b84ab0d5e323c22f43b186b60d8424b83b1086e100e2ae80fd01bd0ec61ad836124c10736264868c80f7073439e892102da05842d88029002e0d6c03d8403124e0fec090862f0212181c3248f4907623d52201c07b039a125c2018657033e065447792330fb91a362dc84ad2061100e1ad83610c964084316910901fa157421e407b839a1cf449081610b6224ac25f86fb0c9640843168735108a44244238037011a0ed404888410a0e0ef428685090da20fec20184010eb60d4400f801706b61d0444d85691e761c9c40a81db0106183403d860a839b1cf4490875b02c216c41a8801f002e0d6c494846f125612fc37d864b204218b439a88452212211c01b808d076a02444208507077a143428486d108361544078868d0dd600343a0889b1e7620540ed808300f701ec0e68ea68e7b0d6c39e8499125645a425f48cb9c96249a39ec35f06b6463c1e88507011a36c2390c7dd20fa232a38dce351d5d1c460748eed1f52082c7ea46cb8216041c4d846b3963a04244d2441d841e1072353c20d03da422a1facb39070b0adc59541cf9ca20f6c73d400380061c2a071c3dd07b63652001c0b1208900067848b850002389c0018e630e7a16f42dd81ad01c639441db892109c5038e0008b850a92397a03bc3df1b11000e0008b851c8d00060008ff10b7a16ec0d684e3002e071400080031fa60bac16c82231c26007c17582e103e6079c6a480771bf5000e00085471ce100061c28fd30e7a16f42dd81ad0d66138c00b81c50a860bac16c85470446000c1db8e210002365c7868f1301c6356a001c5471d050006273806107ba0fd40e786cb0d92000c38886a7211a18f400080cf09ae093428c471580c20f7457646b38d661c5473d85491d0d1c563598fd30e2a35540f98e1a8e2b0e141db85070d66398c39e82eb05b2443467a83dd1b2a038c11146b387b61cf42de85bb035a248c2714385870a38dc2a48e42870b38ac6c28e3b07b6361471d84f30e2a38ac731873d19ea1c6c1dd87211ad61acc1c2805b1a85361638a85070b7a0bac2dd82d9035a138c00b81c504463c346fa8fd31c1a07a46a1c0e31a851c6e731873d035a33d470685bd0b7616dc2718d3112ae142472185471c7613cc29c82290462) (ReplayFast.packedGroup 6 0x1304198832f1dd606fc3ec886b200b036c7364ee7a43648b43ec49858f3a261442e852d032648947284ecd87de49824c2c85d0f3a14b48ed87e38fd20fbc3f149279d9a0ee4797485d924e01ec42e8ee7123d249e03d879d1296261403d879d12960d6c493807b10ba247c3ce84df002e00940cc80bb243e1502773c603033238da493c543124d384e7f68ff5072e3b0a42ec54710b920be160882e90bb01ec3ce894b10ba26161f7895a90bb01ec3ce894b09821bec810864b06b63fb42a1900510ba3b9c1de80ad242e1ed242ec94b1c2621744c2884522ea1ed2775c325065623220dfc5b30a5a1be437d874b209e176c2eb82cb064a23d448488fb074a06fc1f24e7d860e3bf2460c2bd11813556195886c8eff0acc3bf479d916a2444902807b0a5a0d7c1ad8e370f3a21b426082c30df6192c0ba8173011a0f4424f8eea8f3b01ec71b92050a5a0d7c1ad87af10da1304161832506561bec3c2877f2042171c2838e7d0f3a18246aa520586be0d6c4889275240a0f4c79c927924cd428605e90a0a4f3023403d84b90a5a38dc413927924e549d693a85270a0e244445a87af0ed60c0c93dc61d0b8d49d648884b924ea209c03d852d130a49e67dc83250326246293bc3f1087549d6488807b0a5a49d44c291db0ff949d625c8826a4e705b491a8e3722d6131c3a788570c9648f241fc785107e211447a482b833e1ea2402c805103244b44154e1b9c3624f2938c0ad02f149be24d868ca4bf12b42dc801f000e497a932c001043d497e2649030a43f0cd490f51db86623ee28c2cfb922d646128aec31322b9461619287d8a2d3461c422515f8602083c0ba514d8bde0c3493250d9882e1b4284ac1091ead38de4c284c70f6924f603d87a8924f3b9c80248a382b63cca44dceeb2021225e17c861091130ce492847ef8bea3bf23e9c31523b51e8e8a788968a2f1dc42638888884f24a486c87dc80f701ec28b84270f4635ac3b089110f160bdc3f747a3884e1f4c25c8472884f01ec28b85f1068e12e43f98761084e167c84a47619ad63832213c07b0a2e17c43f9843b0fa6383421383f10f46226c86c8e0b0ec1109e2f8851700f60d6c1b083f1097a1bec325901101fa10f423c84269137007c014815106ba1e5c3c587a30efe0dfc09b8f7a8fe700a400b835b06c212842b98e368fdf248c493892107de12f437d864b02ea45947868deb11351f06490892912460e942228ed88a2f22d43e98517062a0c6449e818d0fc61fa43fe8f130f811f4e2f891688a2f22d40b285f10b7200a400f88a31f2240c47e98151094624f40c687e30fe61fa43fe87d30fde0e942d883fb0a2e374c76c493d80f60c8c49e915f1c51228e03d84b511461fa48af83231c51228e25a88b50be201ec1ad88a30aba1bd449e87e30ffa0fbc17c84bd225a1bec3e09021015a3b9c2e3497186fe0f9249ec07b127a0fbc03d85f121b225c48f884c1017a032437c86fb10fe4074810853f229a124c378906f173543668c29232927b0c8c49e8939826a38a2451c8b521b2497c49e92330cae10c4810926f1be600d445191c3127149be6fb8944a4bf11e41f784c10052005c37c86fb203a1afc8108df724be37cc01a9175024a141c0bc808d0785497e9198970a1b31f8c3f983ef097a1bec81090d91bee1ff286ccdf3006a1f3486c87eea2bf04d44a7510d882e1b52846c343221939c61298f9891770fbc260482185ee12f4407c6c71c95202e3258e4a88771e5c2638956886f131c80881071175072608d908c811f0d14125407ba2be17e419c824b011e066403d84b90052007c00b8e5906120c1c0c981c9029a39c440584730106497a047d15f1b16457c2fc80290672066400b835b06c2047c21b85a90b4610f423c808e886f0d6c21b843a90171eec3b3880f10420ca4920880a886f0d6c1b0843708f216742f15235a46a1d828afd15f0fb238ec2f885a306dd457e937891922be23ec03d85b91cb712ec37c901d1cb6059445a88f5225a20fc923907b119240a4435526fa2be17ac93784790e19457e03d915ea4df23ec03d901310d649b68c2907aa2bf05ec47d8e3b24da457c4848901112e05ec014801f002e0534092810b026a3cc286cc10b21b149b60bd835d0052007c23688ef029a24241bf81351eed49ae19c910d05aa3962934c52322e91c8625e86c70e8101ee014801f00f61c842fc907f03260534738c33f0b1e46ac77e47219266244445a8e7080f724cc48888b500f639c445a872124cf1e5c1f8878a8e431c8415988d08e430fc43a08649203a064c3904e718f0a23ec933891880f701ec49988b50f0a0ce42fc8e71069d01ee499926911f60fc4488807b123149a68e68d8b114a22ec933c3f100f5499619c834ea46b131c3fe4933a46a24cc930c3f112414946183834ea49b0ce42fc921ea46b0fcc1f78922a43f0c241a74e519ca223d28edc0ad206d463e2928732a2e3148c3994e378dde047c21e4e01862e14942e64911894a38da3d4c7a91c0224428b4c24b068a457e1ae8029003e0d842f8907f096216340a58468a13f093c7f8c1f51aaf03246ab48b586be0d6c25380af07a11ea645a87a89beb15ec7ce497b815e102a46ec2631f1922d66fa897b061a427c45a8ff1069e0ccc15988dc9beb16fc6fa510d8a7e0922866c30d069d427e84f830702da)) (q (ReplayFast.packedGroup 6 0x10ec0c681c5097e1c1431286fb20421be43a588fb12b61fa44a68957064a084c8c2915123d2491c714914f046615ec468812b114a3d7c43c4055831201546b585fb0b521bd20c4c0250f52005c0e288fb129a384c3cb40559246005e01287a906be0d6c02a8479090e005c25f86fb0c9640841a8889b031222d41e883cf0f5e02c4283882a831300943d4801700f612fc37d864b00aa121c1a8889b20421be43a58489037e007c0e7818d03123a1c4d887910f5e453c1f7912d0ef2091c84c876a839f009402a84870f52005c1a8807b038a12fc37d90210df21d2c1ae835b09be073c773841122a215ec20b87fd1a9e47a492383e311ca3f946de8d890efd105e01287a900f606fc17c85c70a0e152c2d58d6b08ca145c2658dbd10dd0d463d481c5097e1bec8108919104e1e140c688b50a55005e01287a900f607141ae835106b6244400b87591202247c47a8e510b660e9426186f90df640743a5864b082221ac464883f031a3b9c3ec852f0a66058c19890eb1c5204c409680c10daa0f8c2e440179222015401287a9038a005c20b81a10312115c1f7892088af115c2fd81bf06ba3fd41f1900688af17ec7914417802e03f401287a900aa11e4488807b038a063418c84b709be073c773817901ca03a420b8f211d1a115c0aa8f04882f0d741f18ff31d76115c0aa8f76802f244400b82c11031005e01287a900aa07140df835d0052005c1f78417024206847a88f4b03121c561f18efa882f00943d483ef039e105c90d45c987fa45547f24417831a0fbc1ae82bd082e47a41f185fb1fe9105e6f987cc839f00943d4807b105d015620b8055039e1c544888025038a06843d4807b037e1d8437c86fb0e96192c3a290110b923c2443e88450682036c12481f9109d1d160e787610e0a189437c874b082e00940e281a10f5201ec0df87b50e8a0c941a080db049207e43b587679f32094c3b34761804a12fc3d445c985ee203a20bc055039e1c544888029002e048401287a900f607141ad8901123e1e1447a8e510b66058408483a51eaa3d1476c85c9082e3d4a38ac025038a06843d4807b097e1be43a589b10682036c0c587150f0a209c48c4715804a1ea474384bf0df6192c44d87af0ec234d46a141cf80aa11fc01287a906ba0d840c68fd3116a073c25f86f90df64074810852b08e6168c234812b201e145a295c1c512021f6448c8e511cb61e8a28bc2c10f75137e3f183ef064647a44a5842787be3ee20e7c7a900f6071471d8d6b06c224c476684270982493c3ee405589be05947e988b52062015407380e5128a2cac0e744df804a1ea403d81c50342059c81885b700aa036c28b8e3709930cbc03bc5371f7100960df84df06be0d6c2a6819b099a13242628025206216dc21d805501ca152c4c283d10a5501560df8076804b00a400b819b02420d7400f835b004a357402a8797087625340848911225e35ec6d48da71b5602ec38a8d5e9aa306fc6a8926e919307140df81f911921f6471ac341222d232625f86f9038a491c6de88c89c270bdc4b54e0d85f242ca6c6d1e9216608cc7dc4d4f9c6a255a263c4c7038a17ec48c496b901e12fa43ec96b082221f24d8c43b136238da0e7c4df0a5606fc1ae89230996073c7334b2b86ba0d6c6a749b18822145a4bac3331f3924b678d91cb1fc1095619a904083bf02b410e41c5838a18240cf87a9037e007c00b86e5010624cc00f81c50612182477e892d03be080c1a381bf06ba3b0c7fa8fd9200e3f140f4825492cb04cc6a4492da43e0712490cf090f212246198839088cb0d74014801f0296119425b4857861a46ca420c3390bc11dfe42089210de224b23b8c7970e8b1ed420887708e1f3edc4ba41c5837e1aac3bf870f033e1ea40e291cd24ee141c387874501d21dfc0cf87a9038a47341af835b07a2127c25d86fb0c96408441588570f5e259442ec3011c9520ae2e3884706061daa3bfc8b503891d161ae835b0a92384a387c1c5239a066470641c5833e1ea449981bf0d56067c3d484df0a9214ac0cc870f1ad6005c18681c50b52473c925834f066e1dfa387c017004a02ec7868ef08d5718242a5468d8422082c7eb44cb92422104289892c81c70bac932407780ee038c73583e31b1901de0df835d1caa01dc7234055837e0d7438786ab00aa39a20e6c3fb02161d120dfc1bf0f52066c0e681bf0f52132c293891110560d6c1af849907a2141c018868d112202342969272905720ac0e681bf0f52132c29384990a0e00c434689110a5a1e143d787b523ea0c9481d85da839b0734415c1bf105507360e688f510ba23ec1f688ee839b06fc3d4854d039a2caa4c2c54d099203944a24891837e06543d441cd839a22424a2c01f000e40c416c82eb00020872448c1bf0f5206542a6852d00ae26c449889210f161f741dc82f722d639940ba41cd912206fc3d4912f10ba17dc4a289850a9a0edc01881cc928b1e442638944930b15341ad8e3f039922460df87a9002e009405d925f0a9921760df87a9165615323cec161059d1dfe25e86f90df64074325877f0f9a41f4448477f8e821dfa0dfc98510ba14b40df879d031a3b9a3cec199037f14b442e89850f3a486c0df886d0662064c91a479d930a2174296879d243606fa3cec603061a261442e852d10da0c741a741bf8f3a261442e852d10da) (ReplayFast.packedGroup 6 0x9f408f82df035a1dec44781071b3e0af413b88c51b6636b42d3834e83830b7c0b381af003a009c0d981c084fb005401381b3035a0a141418577024109560b285b7063240e20f1c4ad2025070615180b3a3a20a92051c8b7057a2452044c51b0112179423c848520960b54282408985a20b74825847d0a09014e19d81f90492059418a82ef04d209ac38780a3016600aa024c53f0bcd011e19a8307069e011c02482e50b4a0a1a024c1e3066a0c1c81c81f90382405c6a08053022e012424380888383014c19a81f9060e3504072807584920d6c121405383c640a419a902703f20c1c10e81c100a6153406a902280a70c1c0fc83351a82014c06c870e80a742a40378254808f07e40f18307066a011c6b882d705dd011e19a81f90a06405c18381e304fa0bbc03a8e45050212042478047022e05dc0728243024201cc0298435066a0c1c2d5834e80a70dc40298d4c8a070cd40f18507006207e41838d41008e045c0448503071e03946fd40dd849242dc06e41e3866a0c1c1a782e70002078a3bfc06d0b760d6c071477984c642ba3b8c5b10da11dae190824f23c1148610085208ecf407c83d40218042006c00b45938b260d823b0c3f10eb30dfc1cf474585f2451c1a4470f83f21c3a39dc1f920aa1c3e121835b206d1b2e3259021234d1ace07e92628cd310e433484348d431b4432b83908ceb12ac267466b8aee16b21e6c64b204218b481685c483a73f7483d4087826a0f3202cc6df0cb100ce01981e500b2021c0e946618b9e11e424085e32072123204cc20f013118e618985751acd186e144870b07ad177e2c7861a80e301c41c645c987a61b347d445af806a3e7c16982d120ea115a113c4ab044d005e00b92068b2b005c69d454d802e370a295c0171ab1147e00b8d748a2f005c8f144e3802e41c226fc0172389132e00b907281bb005c06e44c7802e1cea0ddc017037512de00b8de68923005c2ca4089802e0222246c01721c501d600b80748913005c28f4487802e2c2a23fc017161911a600b919488cb005c8cc4457802e463221dc017233910de00b918a882f005c82b409f802e027a1ddc01721490e3e00b909a8253005c0944361802e138a015c01700550d7e258858d0bbd07c60f88f2507ba3fe20f8c3db07be3c7a035cb6f170e032452f406580d607c403242e180020eea0f8c5a103e2000417582d905c20b9c2a3835f035e42dc15285490c12087c1b0838f077707b40f98d38871f47dc4084361835e34fc77a435f802e0d820f8c00105b20b9c0f1c5a5050901ae03282eb05c201ac0f18d7701ce151c12441e380ca01ac2d582e105ce078c2d082a483c716840338487091a0aac009801502a23ecc22f406b80ca16ac03541bd80d243da035c0650b420b8417382a71c1e039c246848708c6000403580cd03da078c6f8406b85c2121c0c5848d08c60bac170824301d21d34032849108fe16e40358e330e4a15241ea406b949e2d3c58481c51689019673c80650b463a2a032c35f00d600046f680651ab607c401985a91d1206f433086a11eb64384704435f802e0d7c0d783618b7a16ec271435f851e00046f680651ab607c401982e105ce382415282a30726397c86d866f0cd606f42ce8e8880d716f42dd8d3080cb0bac24382e105ce1234710836100ca01a403580671b2e090c7048e5f1bae0a8c117829506be3a2c234844917e10d8673c8361000237b413b85a91d110d8673c80011bda38840f682d908fe0b9c24685a91d120a1487b90fd1b6a390c21e90f286bf13b45f44171880e11ac21a416b821205c2036c017067607e41319029022e05ac16b9113005601b48d1426585c60b54141405180a21c2c79d81c6814f005c0508264813b005c053809c86bb1b2c359435b802e18e21a8c01700ea001a0e7c013071d07260e481cf1dda0edc77241cf87760ef47f541c99ffe3bcc1dc8fee838b104480d907a837f0694277803d22a506261318dc480f715ec8174025864a225a00fc6750df5005e0e281bf002e007c0ca818d0f5224f403d80db068241540c48827004a246426387f2804b007c0ca87a9031a005c49e807b01b606fc1a09055031212fc37d864b004a0d6c1b0901101fa10f42bb8573086d06260e287970f0a1ed43c5876b064a0fc426187050c4a1d9a03dc01f032a1ea40c6893d00f61e5c3b8878b0ea60fc4895407b803e06543d49189003e06543d4818d002e009449e835b06c226c43f98573087a12fc07e86fb0c964044263405781b60d0482a4025803e06540e28017094224f40c687a9093e06fc25f89330df21bec3a5864b1362036c1a0824903f22014160883e803f007c70d801f038a06846a88ea6803f007c00b846d002e07142a681a12016046c01288c1123d009601281c51ad6007c477854d0f520d7401480558df212fa014d01d0e96403c73d9150804b07142a681a1002e402c08d8e2a803f007c01287a900ae1f72012c017038a007c3ec84b90342072415e87cc803f005c0e281bf003e253c01287a9034212dc0b284a320621c3c17082eb017a0324124887e804b015c494401f82c6007c00b802508e21ea2012c4bf0df240749198024803f00a400f814d002e07142a681a1096e05942519031116a16bc2a687a91ad60d7472687c11b9100960e2891f0fb222444844017804a1ea403d8055002e))) (q (q (ReplayFast.packedGroup 6 0xb94059833504aa2184158880684ab0b9412a81cb049a0d3609381af1f7a16947dd425585ca02cc19b87b904aa2022172c12701660cd419981ad106e223c431880d049a06dc7cb85a51f290956059831d092908160598337040a1f2419b833305661f3a102c20504a909ce0d781ad049a072c0db8f8284ab02cc19c88bd06660acc47342058166095419a820484ab095432585b302c602cc199831d04e60b9442a91dd116d0b968d481990c9616cc0b180b3063a0b941a691dd114d0d3624a885d0ee909ce470888f2352234c8b281990ef509560d780b30e9e0c7432b8181017a0c742ed834b0a09068e0db824d1f2d049e059833506660ce419b831d024e068c42a8981116e1fe447084951109068e059833506660ce418e85b1098a058c0d188bd10b2239c44582ff03ea097c33b834c834702cc19a81a3040b218419983350566218a0d1c205098a09cc0598333066e0c740d1801d004e09542ec916b0a9e13c429884e10aca052c2a687570dd624e4907454d835e15347de829d1ee115360d7823102663daa282c52d125a08cc1188f1689c3131410280b30666491c4474255898a02cc19987530cba09543a7864b01660ccc87c81990e821dea262c2730b6202cc19a833306720cdc18e81af035a1ef43e487ff0f9e1f0c181825f03ea131439f85c709c2176c3a791bf1bd2083470e44e18a6e1f92262c74b0d22176c70e82311c0909ce1a580b2840b001c059833506660ce419b831d10a225f43fa88d91102125445841278aba17fc37a8015004602cc16885cf094a02ec01391a9024e0cd41998339066e0c741728205117a239c3ff888b128e1ec44b382fb04be058c0fa9119012a043c3248d610d2108160138015024e08143e4888f113e1dd404a81c1247908162d982fb040a1f7c3f587cf0f861d7488c825f03ea394a102c2fb0b66058c102879910f6234c49a81f50ca108160b182fb0b6606b41028863119e1dec0fa9119012a043c32482731d9d08160b182fb0b6606b412f84950eda21cc8b2810f012a192476782051da1125612f81630b6646fc1a6c65720f90b960598333066e20d43de883710961da48b281c19c4a1922059c0b305b246c2059c0b3069e06c40d9834d03820bba0f2cea505ca3eec0f28eb48903036c12140b3860e120415f80b283d73a840f58f828167064c05982b9111d123e88e884689030c2c3b283071012064c3dc87410c92407483e80b3101910fe19b830d20710b960f781e11d590b7e0838798816706bc00e802703660ccc05981af03663bda051c1af03660cf40a385910559001e0cd80070a06001c0cd8195033e181c013801d0902041c45387c908e210fc0a688ad026a3e02003c19b033e12040cd819f032a028c0138015023e001c16f82bd122a23f43ea862d092e192480e82e50be6037c48d855d06623b54920890485cb11c421f82e5120a177c1c88331123510fe24b86748827125c23884ce85bf001c45388950f9222dc24b862d0c92407491988ad15da3b52051c007035e120405188950f9222dc1919243052a04ac09a888f087e22b2051d1b50145095683e888e800f0954238846f05be123c00e838d002a430c27080270826049424d85b7035a066c262819f032a0534281847d01d2039c0668007092a0e8c24081610a0a22b444a87c907f6393c09a86491b361b52282d1650c9a0af413b86df22ee2412240c4810ee9140e084810b0ee9123e44c819f057a23aa23ec47d091e3d2c1cd8f42891f0e5c1cc8f4488fb3a4c74883951d290b7e12a84710a0a229a12ac19b04aa0054013811f08fa0b7c24785030a0b067c15e88fc8a0717f424d819f0cea043c0bd801d004e05347998135057a2412247c48f04a90b7e2fe849b05bd123e0cf8481857a1e0223ec47d04a90b7e2b982de88fb065415e819f0fa910d676d8fa086e30ac415d88c485cb480c462425584aa066c0d781b306e216441528dff05ca1f221b8c88f05260c3414a42e584aa066c168831d08fa192480e8435035e10fc095817e84ab0b9445381af003a009c45681950f920dc412a819d063a053414a808722ae223a1b8c77505ca229c2fe87c906e211f4324901d176a223c2ef8891117911f63ba82e5114e16dc0d881b303820bbc7278895066610d6149888e86e30b44178830d112a0c8c1b8880b0cad0dc60d781b3176a05fc6ed888e85cb0054013917b023e0b921adc5731da90b962fe849b0ae611c416fd25908710a5e25891ae8527009c13e801d0526052c0c9829585660adc44a4293804e005413e811f038206bc0d881b305260a54177831d05660adc44a8335066e0ce443087c9117a04cc83e8f2b0cba0a5c3a98f2d0462177214acda3052a3672149c2b3038209f414982df052e0a542708775056e042444a88a7066e0b9481c846d0b7216646e842df835e06c40d982b3056e055c44a8dbb066e0bba149c15704fa07040d781b1036606b41498dbb1eb20bbc13a831d0f921dd40848f6705be229a149c2b3052609f40e087c90eea0adc0848895114e0b7c172c1b103663724177834b1f010b7e2368471115a24e445841c1835e005400e802702ce059413e811f0382052c16f82e50f9204cc6dc82971b9e168c6e342e5804e00740b381c1029606bc0d682e504ea36dc14a8dd885cb368414a8d9885bf009c0e0801502ca) (ReplayFast.packedGroup 6 0xbbc184805320aa16bc2ef827d149a2c644d4908d16822d0c19881072482490c0818b3c84fb0cec8cb81f9048641542d785df0d6609f40fc908d0676465c0fc824303ae0e3c02990550b5e16f419d919703f2090c82a81d70bce14b43448dcb1b8a19240ab862c8d130cec8cb81f9048641542d786888d670cec8cb81f9048641542d782bd149119460ab81728c5744c41e94219867641540fc91970486075c2f3838f013e05a4177830900a616bc10c85bd135108660fc833b232e177c82a852d0486075c1c78053011a179c04f816905de0bc4184908d0c5608642d78735237219243a786510d1b2d0c344c2bd1649194619d91730bae176c2bd8325054e04f4526462b968226dc5b68175064a417a2dec2bd13490e3e19d85bb0b7a07e41c782428bcf0cec169826904d6027c39d45df867607e412181d70b6e0c5c2ef809f02d246422efc3170b6e0cec0fc82d720da1cea2d7c30f0efd167e2f485730b5d166615e8b1a8a531a3477040b98172354c2949035212e08822b2c5230c5115660b38e02853f0b6c14f42e185c234fa2a2c0011e210b9624b82e4811317ac044435b89420d6a113c46b044d01261a180488043004c0104505866641a20b8c49702e110fe16e843e898f17cc2ef40e385b2038a247c49f0c5510fe17584c6837717c40dd440387e2130a1e1c26b0ab50d362f48034863f17ac2ac42b1867217d4125427d857a2c8a13ac1f9181509ce1918b0684e306bc8eb422b862e0d32011c0b11bc5001e21f800706124854292802281471414794822f1f99008e18481b1035a08740568023061209f2011c0230f5622dc17e81b1035a0c2410e808d02ea193c36081b1035a0c2410e80b11282023490a85070146067c4bb40a38786254a011c1b1035a0c2410e808d242a141c6d8877505fe171c39f901d0612182477e81930ef641f43ae4007887e06c40d68023242a405c18b831504e606b490a83150f020c5c48a81b1202e46e437d8007097e2432011c31f087e123c28381b1035a14940ef8023045622146d88847011a1d1c10e8623061e0ac4051422b8a4a06b40d881df04a220a4190852500460bdc0b08507035e06b42d888470e7e1d1c31184030c5a028c13882750d2208ac1168f8f0a8a3e2a247c507087e123c0468525122a36c40568780891f141c21f81b1035a087418b8315061e24543c0848f11290c7e2cc843f035e06c40d6831f061215946fd431f835a06c40ef82df0f021f5418f859f12290c7e18f81a08b3f06bc0d691b90e9e195c26282931235166621f81ad0362077c16082bd0b3220222b2c0e50439077e18a81de887f10fc4014245835e06c4122443f81660b0441d4245848a090c29690a086e343ac119916a807300e45c4908a869b149490a4293835e06c414942b586e2225415a888e863f1a54003431b82ce16dc21f40a381462252149c343069909ce15e80a384e6009c0118347035a22c445b831f097e1be437d901d0e96192c81090111bee03f42ae80a3115a48cc3e4833d0aca22f414991b9063515960d781b322a215ec15240a38146101c2368ed50b221f2423c8e6f08c50c7e1a3812684e7008c18f82730cce404218fc027004625dc45891b512bd009e013846f063d125619e8ed6863f009c011800704fa0c3c24a8855063e12ac2b291e10a9a25022b2c85504a620a224ac023000e09bc24a82c10ac912560118027000e09f4168830f0c0e33d400384ab035a092c24a85e704a613e440b449589f2167a18fc323064a0c7c3fc8981092a23822f2d159099d167e4a38cf510b11596404880308070c3c2014121892e133a013c5650be612b40038015004e06b42f282d10bc6194423881210b3d19462f984ad002a009c0d684cf092e04842ce82888bcb09f4003459f8b3e0a222b2c565058220a22b2c565000e008c1608195056e1ee42f2880c8bcf482c109855d0d3a1acc1444565800e09f416881af003a009c0d982b70aca239a201c1b3035a0a1420182828bcb0c9417b81af036637342f282d10af6385a2f2c1af036606b415482a502560b440bf82830cae03f489a4565854606540a64503a24605fa270c4ad0a05078e256916e80471eac01187a503c61ec417c81b1035a009493d84e10a0e405c2b241e38be2078c3ae8e0b0bc9078e1a38f0a804706bc00e80270046001c30385e7093206543ae86510f62385425681e30ef6052c267876d026611bc3cf8787071a1e4c07080c906fe3c0a328c1950eba001c328876d038a1e4a2f3c007036206b43c681950eba179c3d886510eda1a2437891c70ed2141c80b4651835e0adc3bd833b1b99179e0d78e150bcb0adc3bd4599861e09f22b2c2bd0ee9153630384f889c313843b445038bee13e2270c2530ec90a4e0b38292898b43ac862916a892b0cf40d781b3028e1c1a1a6c53f04890b96255846b099d0b7e0d781b106821202158c7410ed90a561889244852716e41a2903884e7140c16f88a684ab12a48044127852a223c15e88c4816702cc19982d1024e066414941278166049c1998837101a0ccc19a886305a206cc0d6824d050a1694102c1af035a39d47cb4127840a16c409380b3066a0ce419b831d05ca095442c88350f7a20cc40182ff04be058c0e585c5069a1cfc3a58691045a176a12ac2e501660cd419c8255117a222c139882c84ab)) (q (ReplayFast.packedGroup 6 0xa5425685f70eea048214ac775075e0a541b58439892e180426784830ae6496c88a843887430be41ab83590b66058c36987470b8a0c94368865709b6134c1c882bd0b5e1cbc2b4436b832a0d4c1ac8357074224bc400898312b2058c191819b0b620fb43a8836b0dae1ecc44686530d8221143a08735077e1db442d43a18b660c9433a864907421f6c371819b0f121ade0ab9010874319d439f864907420fb44aa819b05f237f439a8794874319d435e86b70c920d4c1ab83bf0782141c046819b074205840b1875e874316cc1ac83570da61b443a9865707421d7c3f38845057a10443df87cb1e761f121d0d0eb017a0d4c1aa80eb00f20e8233ac5b306b20d5c3c285b306b20d5c0cd86d502c21d7a275c35306b2453c2b39092852b065414a84eb0fda19d40b189250b660d4c1ac835506ae0bdc36a86d10c921adc39f8657242e2114875808d109a02f4897896301d601e46fe839e89d70a540cd835906a616cc1ab878b02c61b5436d841f0aba1b4432b86490c0e0c943ba86e3068e1d9409987170efa16442d6429592d2200414a87650f650a560b18969125e1dd41a9835906ae13ac4c185b112b20fb436a86bd0db60f0420f8421011a159c07e8295117d13ae0b1835306b20d5c30083190dea1574275841f1c623d823bac46f0eea1e344b9877f032a20023c9c77f0f411e4619083230f891e3623884cd095a3e440cd877b0eca0adc46a478b8ece1d7a3c3c96f0efe1fea3c2c1630da91dd62388785032a1fb43b287748f0b11c4237877f02c60c942d9835306b20d5c4ae87650daa1b8c3d086db02660af420f842111ae22bc2ae80fd0f030c448a5477f8a2e1744919477b856e1df23bac19b0ebd1d4606487508edb02346c988be8ed30adc3e847678fda1d961a98359021224ac727475d84c637fa1e2c6c1078906760ca87d6832f065c0ce875e8ea30d541ab905d03011cae2fe84ce8e2f0e444838e4f0f411c4e15e87768c7316c40b1835906ae1c4c31c895d0f42034c317463982c60d641ab87710c711c4e2d8849d033a133c2568973123a04d419186e382c60d641ab84770cbe05fa33ac19b0f3518e637185168b5f0c8c26d84d90e9e195c33190e902fd167e25685f3099d164e1ac835502721134374865f176914a6374865f1121147e0ce87a08a2f0d641aa81350899054e189857502a505de0bb91c90249138e6918d2d148246d463c44df88de19d21b8d01d0e960dc2265c1f9223512de29285eb22e912460f58222891b0c248d8448986ae0d6436844878c3a453a23fceef0a5111a68c3862e88cb149c821445784c647e221dc0db048d10de2fa8840882f105c083810b1435105e4f68109189d0d862ad90a708f6122c1ea9082800f001c2d7434b800e167a081c00702050c6e003859280db001c036409d800e0272053c007014d0b86003851e85bf001c28b42b5800e138a14ec00709bd0a4e00384ca8377001c0dd4271800e12da122c00709210816003848c83d7001c24441e5800e121a0d9c00708fd06c60038468835f001c23241ad800e115a094c0070875049e0038436813f001c20b402b800e027a013c007025100760038360802b00ac003c1e5024e06bc0d98007054a18240d84007804e06b409385a5002a0074168922303d6020c00382c1112907ae1a5812683cb16840934007804e06bc0d6881d05c2079481c82b504ee0cec0f58007040908ae6f981a0843f12948d64127804e06bc0d6812703ce07b47c74007804e094c0034205804e219c12680068363009c16082b91189049e102802681670cbc3a8402781662044013812710521c4c41181b1105a0a4c16f88070642225a0d8c127004e02cc4088713104620a419287670eba225a093c0b31022009c0d885b7057a20241898bed056e2032059c1ad01660c240d8821f0a0e009c18d88290e2e02346d8818f0ec9009e0138127102208ac0594127804e1ee40d9834704e220b414e8007049e080c4038245067618e4093429d8f7209c4416872b064606bc1a4869b203a1d2c2628807038a206a138c0270e561ee419181af05260d2434d901d0bd209c47de880d201e0a745da8fe30b1a207a149c007049e0a4c403472b836206b417a82f71006077c3b24271867e09c2013c027033620a43dc876910220c8c3b388030eda093c4038293105a091415b872a8edb1ee441487691022383441140278ed2204401381a08ed320a40d881ad01661c5c184808d043e141c0cc8db10ec91d9e17c81ad0406001c3a283490a0e1a7490a91b9062a1d923aec8031022093c16f88068e2f06c40d690ed016518ee31d87168eaf1d9c8334271a0fe163c70582708e7702546bf88448073021401c472b86762032389c191004d1c3e1088fa88e0f42e491546758c0e19d2352c5fd0d49184e0d6802b03fe076a134c05d010a184a07dc26901f51ace6ca820d16e91a26389872a8bcf162c13582a68b5f12842b985fb1f3e146c2e782d3214e0d821c7c40723350bbe18c921c85af004c00781508433010c367410382d2027c16b40538676465c0fc824303ae0e3c02990550b5e179c296821905ae0bbc1848103032a09f42ef8689135248944da46898d122c649128b208d130af43a08667167d177e59289b916d616f6333874084fb07e484641038676465c0fc824303ae179c1c7821905ae) (ReplayFast.packedGroup 6 0x142d8816106b20d541ab86d7027618840958d7d07d504ee00285b102c20d641aa835708a5046e0c987f6812f058c0c84081862a49c2027c4b30362062a005c5f106bd00160aa819d0762065c0028199001616cc17485d506b20d4c25f86fb0862107c2ae85b303c603f427582e9056e06343e587810fa1002e2d982e90baa0d641ab85b31db20b1c25f86fb20421714165838709b6136426982bd056e437c2b440058762065c2d98155000a116417487f0800b06740cc83b1032e16cc002891705d20af43fd88b9056e1d7447140058762065c0ce8155009e0f2c8b8800480130d4c1ac8420800b03f42d9835306b20d5c002800909761be437d86d50d7e0efc283917505de025c2d38e2c800b03f4002800983c624dc08d82bd114100161f985b305d2136c0058009000a136425f8e830dfa0adc160845d0b0a1cdc3188645010204ec0ae43cb8762065c2d983cb0339013e0ce831920b20ec40cb819d0b660d4c1ac835506ae0d6c0278ed91c5a388c6d2845b02ae36fa1e5c2e90ba9078e1a983590d4e12fa0cbc3b1033a078c0908df311660af40cb41e3824225e40cc8121121e078c09083cb0d361cfc23389508a3f1c742c2446785f20c941a48121038a220c233893f0de2171c42984898a0e1f4a233c12104ea214c12988248797048480e8e2511b6254483d91731105046e20384a30af243bc08d840b079610f222cc18d03390ec60ce8155024206bc22c846709120ec44b682b1121d0ec62d8851f120e0ba41d8451f8b620d641aa83570962163415885f120260d7c1b788f910d214b43eb80c902c643c41f5448992de0ac448b446788ce25bc2c684b106aa0d5c2f8901306be0dbc4aa88870f2214b43fd80c907d6416c0c04467824216c4233896d031a1fdc0b184b102420d541ab85f120260d7c4a888830a5a032424486c507d5145e15e88b288cf119c28b818d0a3e0cfc3b4451f8be2092a28bc18d0fe111660ce81af130604844bf84670a2d067609087a708b216cc1ac83570a3e06740c987828a3f04843d384590a3e1d7c0aa87a1057a0adc3bb875d0ef906760ce875e88b305543d081210f4e0d641aa83570f6612c42a6875f02c6165c3c183390b5e1eb42f785e31db2397422c8e768b5f1ecc09087a70a9a119c3af459782421e9c3d9854d0ebe05543d084b108ce1eb42f590130ede1e5409087a7019247a22a6c79502421e9c25f81550f42064c3c1835506ae1be482785970a5a15341f545978962165c3bd454d817a39b43bd451f8b660ba2233c16306ae0d641cfc5b11db10ba61ac8357033b058c76c4155873e04d40aa85af073e04d40aa875f026e1df4095819d067a0ba43d98e810e250ba615e8e831bea1dda0aac18d02aa0e7c0cc8137026a1fb43eb87d1057a0ba43e5439f833a0d541ac851f08990dee18c834c809f421c12a804f06f505560aa819d824206743fb818d0f4d05561cf8415088204841a9854d02aa11cc7164155873e153420a844102420d542398e4908ce352c25f835306b20d5437c86fb0dc210c42268155084117560c687d68a9b16cc256c35906ae3b621cfc19d02420d641aa8357073e1e9c3d9875f0a9a12fc2bd86f91a66413c370852d089a04ac06880bd07d61e521cfc39f095a1754400812112fe0d641aa84eb0a9a12fc45f857b0df21b84226812b026e10ac47445d582420d641aa818d0fee13ac25f87cb0df21b84226812b026e3a043e8454d86b20d54225851fa09212fa256c12106b20d541ab897913061fec25f86f9209e1b84226844b025615ec0688d33017a14b41f58954873f0e7c2568517831a2002256c35306b217a437a8ddf0aba107c21886fb097a1f9c1f792690fc10e7e09081e3831a1fda0cec35906ae058c09a85170dd2187c32f817f059a1b620cbc199121d06461ac83570b661b52090c121033e06740f18121033e241c0c8891d0a2e1ba432f907d098e231a0c8c39f03c604841ac8355032e241c3c181910fae0cc409a84ad0721065e1cf81970662147c09a817f0cb2187c28b451f873e078c28f43b1831e1fc21cfc19f024206543eb833103c6048448381610b660d641ab86a083c711bc090819f073e24741d881950fae23e42a681e310d1153619687508763067c090839f123a0ec427088f28763067c09088ed07da23e21cfc121033e0d641ab85b30a9a23cc1cf819b0f06175436a86490e7e211441e912f122e0c141d8439f833e04842d988ed06a60d641aa835703361e0c0b086d10d72204c03f839e8a9b12ac2a645fda2d60f7c87545f787560072069c0d30c5917560b081630b5f1e0c0c9875e874337741f241218242066c1d081950baa17dc2cf85af129117de0908497093224dc3b2878e8bab11bc23885f70f1516be24c83a1032a20043bf84df12e50e860cd8121032a16bc3f0878f0efe1d941d0893b126e250c2fe82e48b5f066c24c85af0baa137c2fbc77f12ba1d943c945d58b5e12640cd84df0efe1e4c1d0920912dd16be0ca819b06aa1e2c23885af0c0e0e2c7fd45af8932137a1d0c1630b660d641ab86d50742192472744ad8ba2113224ec54b08c715ac0f242958096430a090c295095a17dc090877508bf133c23d858d08c60dae815845e82430a542fb8121032a0dac3ba82950bda17543c586390f0d0dae14a8775095a17dc24e84ce8243))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c2ea8deb1c021574162872118810b1625e8721058a1be46258e6d209e14dc35342c5874a12f439086f90df61a646218c4b112630b43a5904f0c9610c4084816b1c960cbc29b91930bba44cc212809301220b141fe83ff0b02031c1de83670a0213aa003c0071f3d1b16286848c8d7b0a2c35cce2f03591a9e05e91328d432dcc8968bfa8d1338bc00e4651a3ea194485a44dda042137224ac495243239b226ed13709b9028e051892c8ceb0b741a7438989f60e2232fc479219505065b68647137103ee0a080fa82d33ac40f9865e81eb05a407a465389861be480e865320fa2f545f7848717e9194e3298a7e8cc33d040ab8f6c8cbf079c7544653950a121c539465185fe0bf450a4645874a1a8c81e83be8c73339c50b862f19e518c66418c7f06ca31f2310c5751f1a43ec842451d83fa147230cc1091a190f9e1d283ef07cd185e25885e91f21183e7258c6e8c1b101c305c46d23351636236840709620a5e2c6836b052d04ee236813b23a5086e2fd821a8c0314dc50645e38bd2023a2eac5251f3d16ee5458ab3090e2ae21ddc223044201341dd45af88f63d72112c2e304490ab613182ac84b309641e8459b8b360a1a2d3c0011c31156e15b82bd18751036206855a8a2b13c48e38df7056e14242af85148b2f0be491045938a7e358a122c24503a1049600d800f024916262968ff089970c5c01a40f981f2090a102c3170a4a132a044c53f0112081489e4579826632622a6c2fd02e90f061b283c08a3f407428bd07b19b1145628f8538873f0e7c5e044f78bf2404a275c45909191376325901889b7139426cc5690e5a119a269c5bb20d912ee2a782698b0a1bb42334005800a09a20dfc005037d12d60028514801b001400644ad800a1862250c0050c15123600284dc88ef00143844467800a1baa22dc0050c191166002861688a7001430741fb83f60ad2225c309012d10b683e8ca28853041c0848c6a81c7159c8de40dd866a123205bc34102ce149c18781f91e76350407180b703ca045c06e441f865204cc1f5c10924850f2e29985d709ee0f921cfcb59036e318a1acc60924a10d5e29f8d8319450d5687386890ad10d2e8b986f8868b15746fb415187de0e9483d80c90a6e449a07cc0f902a10ba619282f50822093c80a415180e605420c4c3ef02a714dc90d41218c921cfc8af8846823715ec4ba40d385ba371204bc6091df900261998188800b0fac002809702c20d641ab800901a60e7c4c140d381a600241f592091f3e054c4a440d380120fac090891d023625a2004c0d3001206762f8808e80130ba40698345024200141ac8355033a1be437d86e10c9610c43a08009115223fc4ae82b708962354226857b02563e72174c34b05d216c4002809702c212b2174c0d30242245c15b91a511c50b3632486f90e7e1cd46fe84c0833b12fc04b40d3800a0b3404b816106b20d5c0ce87f101a60e7c3fd419d800a0b3409087d7012e0d641aa84bf0df21bec370864b0d6e1132069c097033a12fc00282cd02421f5c37d864b01a640420cec2cd02421f5c3b380048243025c002835906ae048417485b107950486002809702c20d641ab841f0242067476c4121883e17bc002809702c204841ac83571db239dc158847280130024002441f859a0fac0c9880085d30b340c987fa859b025c00282e9097e0b3416486fb1c52192c328435384360dd20cec4a106a617bc0ce8e41085a39da1f5c097000a0d641ab85b30797058476c43c58bf616b42a5856b0359054e002835306ae141c29281528013042400443b187860072157d183003909e62c78f91090606c483781e38a7600720d8c26b221d065e2db870d05160c4c2ba847b0a36198410282db0ab606b20c8c2050bc5054e42d8095108a0f143274007800e146c09dc5890039046e3b2800481a703f41ad40978242025c48782c11049025e090813b12fe16cc002816106b20d5c4a880d3127e025c23b86490cbe064c3fb907b0e82211444188b3008e214a069c121027625fc4a885b3000a05841ac835701a603f408388b3060e47344bc809708ee064c324865f0fee1cd4875907b20fa023405e888311b6119413190d501d5034e090813b12fe16cc06991cd12f1034e002816106b20d5c0694097824204ec4bf8097023504ee090813b12f2054c8a6890e82a704840f187f7064606c44b0813b12f200142f4819711b6054c459895122ca192480e817f20f6064444141978242065c4b681e30b261fda0f1c121027625e42f4919f06de236c2c381ad05160abc45941b1824204ec1a58978833b0c342f785ce832f048409d89790bd2163425881210bc60b4419c8343121e220c0cb8121027625e42e784a5127e17340028121027625e4283873b1c02214a0cbc1210b1a12c42f18339121e41fc46d813b12f20abc2ba88b282ab14ec044413b824225440aa8345096a065c29685f10bc6092c2bd813a832f10a40aa413b827625b20aac1210fee25440908155121e0c8c00283050b6205841ac83570daa1b44324869b0e7e195c90b862d20f602344418df70b8e0d2413c850722be22cc79d885283230d0c0958121049625b409c88db1d02145a0aac0050b620584090835906ae0ac42fa896d02aa1fdc368865712a22ed483d88db22c2220a0aac121056225b42fa908106de14b42bd89510277) (ReplayFast.packedGroup 6 0x2fe060852f06ce45043518507011a0bbc12a855d01fa1092035c0bf015201ac10a921b098214dc29885350df21c14312829705820bec1b88597243614dc5ae42fb857a2a4426086fb2042489c22082fb1f0a294452c8a530f6e471c6fb82b70abe143413442fb89821bec533899504570c3c3258e4f20220adc07e84dd1552452c2bb8adc842b02fc00580a9018647c406482c116bd030e1608a5a80d702fc05484b9018647c426087050c4a0a5c15e822b0342463c03540c389821bec382864b0c4a0a5c15e800701862a4c52f8e4f231e2632061cdeb1be629a47278988817f110426086f90df640743a5902106d20cbc436837d082214c429a849320fa02fc06188f71996310466e82ff0b8e17140dfc50d0ac209a2061ce2f017e0da405484c10df2407424990f5025641f4197837d0af61d2c20886fb0c1e332c66e8263225a3e745d382d105ba191c50680ad092102fe24983690152130437c901d21ea04b4197886d23de08d405f80c306e2058c29a85310e9610442d986fb0972001c11584310cf2192c66b8c4102161d04506918f0e6637bc5d385070aba0bec8df8425084608542ab81be81f71be43a580fa86d3002c24984c10df2407483d8cde86cf0da41b384ea892702a400584c10df21d2c55d80fb88222ac204ec0fb0139002e00586d30db6130437c901d09260b042548b048dc741fc64a46db80161b4c8f884c101921be480e8493058217c483f8b2c8db30adc64a46d7856e2a82369c00b015217c483f86c585821af615b8a4a8d270adc554468f856e2a8a005c0a9001629dc26086f9203a41f42548be68b1b130437c901d0b1a1bec810907d0c2f32243788b928b1b41f463f400b801612a62f8907e801712a405484c10df24074307907d001614ec2c686890b7512a605484a914ee130437c901d20fa185c5f344a98c2e12a231cc9910e822a2a254c0a909821be480e860f20fa1bcc254870d0c330acc545460f953a41ec64045e39762285c67a8cd48b03334c50a9169175d11a62f184c10df6192c23489c1225a282a234c4690b0233322f1ccd3142a33941ff8bae82a721143a08b82828f3ed44fd40a982a602a40a3819d0bc60af415b8bdb0eba2faa2f1c5e31a0a340c2cb860d84a22d422f1c4c10df21d2c208835b85822d5a0a3c0a902a60634220819d028e0d6c2f188bb0df6408430689e50de226ea306c8bb0df6408432586f9209e1d2c1d288452022393c5bf8b7d106203fc90d922723260f2c8e3852f0aaa154634786c486b70d6c2a88a33146a271c12785968aa31dac5e38bc50b2e0e3e1288af686b70c848fa818920ee093c4e882b706b611b41c78ba0828f06743078147183a18344ee41478c32279c2a89227057a0cf40a3857b1f3a274a30cc8bb0df6408432586f9074a11040b090111c9e1d0407f861917c60adc3ae8bf48c1f183c31c8a33146a165c12889ae8c730af431c860d88d2130415e86fb2042471c15b8507246231843068c328c73319c3ae82b7194d183e1d2818911761be437d82c113720af4810864b088205848088e4f01fe0adc30786198b62471c6fb86d50a1a2e12307cc7b0eba32ea2f1cb77183a33d44ee4551856e27521adc82117910b163a0860e82a706340a9429786421a4a0a9c5e301520a5c0a989db09821bec3258e4f000e30420a9c153058a271451182e914550b161628d050da62eda162c2f70642130483b86f9049e1d2c2088bbc82a70b14511815314550b1615e855109821be437d874b0c9610448088c5f1a7a186214bc5e301520a5c31c82c511761bec325835b057a274c15b875d13a90d6e42290111c9e03f41ad8b788c7318e435e89c7146a1b4e17a824f24411af63b584c10df6192c8088e4f01fa0d6c5df46398642062445d86fb0e0a192c312863913a21a4e1278f988c731dac8088e4f01fa0d6c5e4429781520a5c2a882bd1bd627c22a8c2bd000e37ac280ce1318c10b164ee84c10df6192c8088e4f01fa0d6c60d42978bc602a445d86fb0c960b140038deb052e1236727874117b90b1645d86fb0c96062415e80071bd627e47278c6e852f0af44e940a9831a0b140548bfd11ee283466e819d19be0cbc436837d098211a429885350df6192c81087412212211c272854f09b102a616280a908822fec4328c0513ae0e942d88161033a301c45d84690df21bec3a5904f0daa192c81083cb0c5a442442380ff0aa21394284868f091902a616280a91416334c25e86f90df61d2c325862f199a1404236840709660a5a2eec5b1074a22ec37c86fb0e96192c8108411142e058442391090c5a1d0436a850d0aa203fc34940a9874a12cc22084bd0df21d2c827819d0c72101c23680a9142e10541d286bc81530cbc29b85dd07ca15ec05446bd8e42058425e86fb2042192c37c874b082233cc2d8862d208e211c76c80ff0aa213943494639833a12f437d864b0df21d2c20886388d4f48e450a45818d5a21147258ba8858b06341628a0b000e333425e87210df630fc3258deb10ba2e92280c41119a90b1616289d7000e2ffc7318721012a0ef65eb8deb16e50b162f185fb058a283450b8537097a1be48279133017a39b44fd86bd056627aa162c007058a0ef45d38cd707ff025473143bd8bf612f439086fb0c961afc4228b8305161bbc2838ba922820d945d142c58bf6)) (q (ReplayFast.packedGroup 6 0x1dde30487130df222ec5194775866a215c1b683350eea0b548d847698df647cc3b44775866a46dc32486f90e8222ec633476f8e82211452f42cd860a0b323b6c1330652140a3b5c00b0ed603743b68989225a0fbc4ca476d8c120ac425f86f90df64074810907d0de226fc38989d08ed70db467a872d0ed6297c3a0864b0df622ec533476b99ea18241b682b1097e1da637c86fb203a192c83e874117221c4c5c0472d8612452484744f7896213da11cc327039608e2371ca43146a3c4c4e84217908a025410b46c78666164436343ffa3520ffc0918f568a4b0c342928deb219a0b7488d46c7a356025a0bdc4bf0d8e2172005c17b00161b8c3968769032629ea3b4c769248e2faa3b4c6090e2639f40cc86490ecb2f6c3a089da8dc7002c0bd876505621b8c0c98ad08dc70ac468286e307e233da3b2c00b02f6064c1978077077f2b1c1df86090e2639f40cc864918ae1d045114751877e2b1a396c2b118311b8e19691ef0982032437c8d05203a17e483e86e2877f491c64a417b877e05ec1f983ef19f2002c0cc817b07de0fcc25f86fb102a286238ecaeb0de229c2261c71d0de2130a38ed247194d130e9238b9682f7002c1df84c321ae05ec0cc81930c96262c54288450e3a2974329c30709b905ee15884c10df21bec80e902102f630ac378907d16fe112c5fb417b8c12130437c8713203a1bec0bd8765200611b4329830724a20b6c323819920fa2752389c3331dfa0b4c6e2460d95221d044ca44c389861bec00582b1077e18243068713060e49440c982db03321cb45758647133d1cb626186f90e961cb437d471383320ac43a881930e251836005819909861be480e907b02f6002c30482b10c1a130c37c83711fb11d9e864920c8ecb491c5fa475fa48e281a396c4110c961cb23a8c19309861be43a584110ea11cce18287328ea32a4439089948e5b1cb456a84dd13291cee57786f116451cce17f898c8e5f2a64390899c8e2f484c52e470993aa21145b846f58c060c342ba8deb0d974944249c2db1acd0ffe2ba85ac877f002c24983bf07e6180c18681931dfa0ffc562924719250ffe0c98603061a44941c38fb90af614b42a581ad0ad6428c20643bf8016124c26186fb0c961be480e8603032606641df83ff0e121c84306907b0b4f1bd46f58a9a87ff066418686031dfa064c26186fb0c961be43a5901d23520cbc2088fb907fe38042d486d887ff1cb483e8ca113fe0ffc5cb43bf89860efc29286f9203a1cba1dfc30d0c063bf40c984c30df61afc32586f9203a46a42d386cb074a1cbc28383bf0e2e0d9483e8be88e5f0c343018efd032646a4145924902461cbc2d48f568e5f1b2c084810b13a51cb6533884513291c764c5872114e51c5e53c836514fd1c4e4cf872115351c36503884517411c2651a907b133d1bd65388845133d1b667ef823304623c9c90c8fca8d9729fc83e8bee8c1b2b5c51a92470e4232a473e8c688b4f27744228b76896b2fdc9238a8689270ac4005436985ea0be45dd401f82ae007a13fc27f0b4d08961878224862f0c5c82942059bd60812044c5e90111065e2f481968363162c0d842798bd609e2179c3050d95067627284b480db0c3c036400b8dea0da40058c0f0642067456382f31a060be49238e291b1a325409582bd1a0a3a0462b42f3958e0c842498d051b1a0bd41798bb71bd6315a0cec6f500160da4607819d1a0a1b64681860d00491b6600586f506d2001c0c68cff1c26288a249c5eb20fe1b62005c6f500160fc4604870909262af2384cc09033a132467b46f586d2002c1f983ef05822d12375c0c922fd1ba615e8c668db70adc61846d3856e325a2cbc2b71939158617c82f71451155e1928076877b0bec1de4511957213ae9238c88892745f483d436986d2002c1decccb07e232f21b4c00b05f70fcc1f78cbe817f0acc64040a9941a001c66b83ff0e422e9c6f58c4080d721145d8400b81521104005806b017e0bec1b481bf09821be437d901d204241f415e83bd2436489c278849317c6217c5ed91c71bee12ee284850d0975124e913921b09e2130437c901d20fa1bec81084411f0a124c60b88711822471c6fb84ff0ac6153c25a8d2e8927489c90d84f10b660c8c26086f9203a05fc09682bd20fa1bec81081630882108c17c91c71bee1424286854f0b0a1cc4130847703521a42248c4f10b661afc0b183a5018214bc36885550b0a0d9c39891410a2211da211c2c116250ef61608b1486d30da419184c10df21bec80e864b02fe1adc1bec2c113450da653d8a85131644b415e84c114ba29cc11586fa85f702fc03582fb09821bec35f8431057a37cc5ed80071bde1ccc5ee855d0a0e3b7c5ec42fb81521bca0dfc2c1148d02fe035800b015211046038bfb10ca29dc198886d06fa130427886f90df64074325902120fa05fc5f38131025a02fc602821513ae0bec5eb82ff0b8e171428481be85f72fec8968b73062a02b419884c10df240740bf812b0df6408435f837d0af6058c2d98f8517fe3e7416e822317fa141c1d2914121b2170210ad1090a9e024639a884701260244284850d09d502fe03580a914ee002c603833117f6130437c901d02fe04b409886fb08621afc325837d10da13c48f78865000e2ffc10a89d71be637bc5eb855d17fa042c21183fd017d085642291650779) (ReplayFast.packedGroup 6 0x9c64f3899f02430cb449c406d8d3604847cc402984e20bb4036400b8016164c0144385857a2a3a1b4c2c10b3100a601483bd09ee0efc1b48df30d450da61df8029077a13dc0c6868f0b2e17340148385077a0da427b818d08821a8c7c287510da612fc7dc838724f61bec15b852f0a6640844668b95247e1ade2a7819d833a34ba351c2bd0db50efe00584f70b820efa347c32506462b422e0c33b02ca0c441318e2f1f5600721dfc029077a002c27b83bf057a317a1dfc2bd031a2a3c1a5c34b097d0e1600584f7077a00a408c82c107090ef627b83bf00521a3c0058029077e13dc30c85910b2606bc66a8cd3066217041de8ccc8b83121c71485c1187d0ef604e86f907791a3e0c68aae8c33491c63f401f864612fc00f8e288b6b1d0461f44f7801600a41df85b5040a001c27b80db1cda05ec30c8007097e191637d864b1c9e1b4a0bdca0b174a05ec66645b58016164c01483bf09ee036c73685b519aa173615b8c9e8b6b036c73685cd0ac216d430cc2b713f916d61a080db1d0a051473685b5097e176619286fb0e0a192c3128349056e32745ca915f24f517366698a0b0cda33342e683bd877a13022e6c46d080e036c7368c7f06560d0474284b30df21d2c2ed852d0e0e10ea2e0c12b1ebd160635b878689ef0efc37944698bfe45721f9c85d15910efe00584f700520efc1f98cf707e234121dfc19307e600a41df83f1157a109e198842722fd0fce0cc800b005218241b684f703260fcc515872118bd0fce26086f90df6407432580a90e2641f4148cc310e8227f2054c9930e822a3a024c2910ced00a60548029001612cc024853f01b6091c0ee80d085f70fe436a40f18cce2112054c0a901e20fcc1f782b70052002c06d8e6d191903c6054800b0052036c736818d06823a140a285c101e2001c17d82b7230e1c3217dd21b098214b437d8e350c960b8c16a82bd056e07dc422862113d107de5cc8e4f137d03c6054800b0052036c736818d06823a140a285c101e20adc0fb40f1a436130429686fb1c6a192c17182d5057a0adc078912d108a2812078c9bf173e191c5c040a98052064c17d800b0052036c7368193031a0d0474281450b8203c4054918700d502a6003818d03260d0406d8e851cda130437d864b0d7e051c6aa852d1c6a0b8c16a8469138228245078365015215462fd91410d46141c10785cd0b523f7a234c62102a503c622084690b0210542f1878b074a22ec89686f90df620e45c989c10e96413c32590212326355419586ad0bb20f2c31685c70aaa14bc07885508b83036c1a085b583f2408a2c2c78519be145637d88ba89130adc4df42c7867642720fbccbb225a2e82014c02903ee0b1c24485150981077e0fc81de89130b1c0fb80290f1a002c244851587de1a3a244c2bd091212446f984d3856e2a22248c2b714c244b455444898df6408435f8315231e02b481b8507238e2a6456a8f850c8a2b741b28ac2862f29845548f1315450b1e163876b00521e22163c1f70ed600a43c6800b153a0b1c55c8df30c310b1e2c98abb0b661bec81086f114c60c5405690370a0e171c2e082c705fe2a2c7c28ab315620fbc37d86bf0df20e94886864483ef12fc0fb86fb204200a43c6800b035e0c5c37883678582296218bc11904c30b0452241198676059408c41f780521e343b5800b0df64084098c1af0676059455c86f114c6046618a81f90fa6134c0f541138232044c06a80d9002900a63c6876b00160c5c0d786ed097e164c37c86fb203a408483e802919761bc48e38489174100a637c901d201e04b40988323057a060483e86fb20421afc3a58163045211042d9916b098a198c27880290a2a0e941f780c10a5e1b542aa85850e621cdc2da826103ee237c61c849106ce0c443228b9e83ef408417c86f103ee19da28acca10a2a329a014c46d219200a2376c591097e0c8c37c86fb203a40848078181057a04ac05e8f5f02f2128e160873a862f06bc25f859308821be437d901d0e96408483e83171916185c4618c8922d6198c3e984f10a0e171c2e082ff0a9e30b42c28f850dda320c2b18c810a5e119a18bc6fb20421be42c98165062e09c48b98cf30de22ec218bc6fb2042164c18b8cf318961bc417f8bb10912171a18bc6f9088202746de8317188231247898b82862f1be43a5916b0cc613c480e90f5025a04c487585b320fa1bec0b18317074a0fbc36a85550b0a1cc42da8487175e244c248431799ba121c66b41798676059418a81f90fa6134c03a409f815a0c5a04ec33b094640743a591b7098a0b540ff81d7013e02740bc478d8ed61bca3c5ccd7174e28340038cf519b91e1e10286fb0d8a1e1a3c4c8bb15611e1e3258ab9132236bc31c46b78df21bec80e864b20fa1e1c80786b70582269a3c3c1f9191632244fd91b705a245223c2c64b142e33cc3a09149061e312a3c1c99515aa33d45334781957244b4531406b80d6285a3b5c1990ed51dfe37c86fb203a192c83e8741108a2e023bbc6f90df64074325907d0e8230e23bac64b0edd1dae3b5800b0eea1ddc3bec33510ae26723bdc10b036e3cfa3bbc36d0eee0814333876e8eef2a643a0864b0df622ec56a477585621dac00587750eee290c8e7875e8eef18241b682b10eee08143b484be8eef0ac42de8c7a8eeb002c3b583350eea215c3bb92471409))) (q (q (ReplayFast.packedGroup 6 0xbe42e385072462269a010c271097e1bec8108e830afe15f42bd83bf040602b408c802104260634542421383120b045ae4021861e0be46fb85c70aba141c8a5802104460eec16e910700e63e72101c4bf0e0a189437d83251f7214b416182c10406296402b8b1284074084187820305f2084c2e384dd04ae142428686850ec611da161c18905822d7425f86fb20420be42e38507246226ba138c27105820adc597427185860b041658271211d0b2e08c8b0e85870b0425f86fb04e20c945b282f9031a363452a4271861e2d9426e89b2840b01ac0058271057a12fc37d864b064a3ee425c8205035e12fc37d864b05822bbc42289a4840b17ec10285d5231e11cc36c848d13a509c603584bf057a1bec81084a300d6002c13882bd1d0615fc2be83bf05860b2c0c68a98859702b425f86fb20420c947dc852d05f249ec2e285070a12143411082cb082a420c2a585ab03910b2e2b4872708b606343e342c3857a0b0c164c2c116450b0e10184bf057a1bec81083250d323a0c2bf857d0b660be4012927b0b8a142428682c10586116c341872704ae15a40c4866d13e10b0e0d481ab0f3a1dca138c27107de0af46314271a44e130490d84f10df6408415e88ab18e60be415b85c70976171204dc4210592026a0a3c4310c960fec084816b23260ecc2104131956a259464240dd97e241f4540406b801601ac06e8147097e1be437d874b204206340cc827102622ec437881af19e504c60cc83bf0e9204c454e42718332046410287d30a22141c2e382c3127248da0a3c199028e08560c68ab4828f06640a38bab033206bc675815181f644b20a3c119190a04cc6a480fb87de336206ec06b001606640c680dc81e333743788ba681bb13dc06e83bf097e03ec53b40dd956a30040a88cd880d7002c138806b01ba285c508842d097e1be437d86bf2042051c4e086f1142a28340a389c1209e1d2c2d983a507de085429680f0842b0fbc2fd8e3505aa282401a855106ca283a0a3d04f0e96036c1a085b320aa283429683a507de03c62ed85d707ca0b2c22186d481bb002c0c980dd01e212fc37c86fb0e9640840a385bf239e1df422b875e828f0ffc37140f181ba0cd442b83bc80d714cc2c0821501e212fc37c86fb0e96192c0a9806b0e92051c13182cd079717ec8ae828b08f606c60d881ac859b16cc3258845209e1d2c0b086ad175e05d493d88150c8e0ed416a86d51c6a14b45d385d708860f9210ac58101b60d040b381f9040a41542c2852d059a12fc37c86fb1f721d2c827864b0586175c3a081730afe03fc26c90210c96224c6248c41042a20541d2838307c90b364818ceb19b20b341d283ef11761d2c82783cb07ca0fa437d85d700c2192c810821501fe18b22c0c58101e212fc37c86fb203a192c900889100d503c60788baa8b03081425f86f90df616043768dbd0f0914ce0c9860906da14cc25f86fb0ed2165c325868e8b2f1bec3bf87748a670db422582050e5a12fc37d87770e5e192c1f7860c89b30c3c176cd4103c909c600582ed04e2064c50b89d709970cbc3008fb8896b281489689be877b28ec5178f13139509c621683bd04e2473c25f86f90e96166422bc3bf0e92263a216ca1714220efc4c84271877a12fc37c86fb0e96408413883ff8e920efc4ce898f0de2112c4c443bf866224e21dec999147a27840a88a2e85db002c25c83ff05da064c1de84bf0df6192c3a083bf00d50ef61ff81930bf612e41de84bf0df21bec3a5864b0e921d0442283bf17262dcc0a98fc706261bbc131857b0c4210aa1dfc5fb1bd6132c621812308e642521dec3ff03260ef41df84be877b17ec25c8deb099631140918473020e3d5a176c00b07fe0bb425f86fb0c961d040c98cf3077a01aa176c00b07fe0bb421684bf0df21d2c3a4819317ce1044640442d801610b41ff43bf8df6192c42283be85db064c1768cf3097e0c142f186fb0c9640843a0862d0b8a312c07e855d08ad0bb60c9842d097e1be437d874b0c9640843a0884505da2ebc356883916e619b493d85c51f8e1424286857d0afe1362176c19305da064c2088c41061e137466e442d832633ac600866d0bba33621ffc42d07fe13dc8e78597097e1bec25a864b02421d042d344f79576301c0908cec87ff13dc1ff84bf0df21bec80e874b0c9622443a48741108a2a246f58a6087ff13dc25c81a10bf612e48d4853315022b641978109070e15ec23983fe8a6712fc37c86fb203a192c83e8741108a30d46f58b9a89ef12e48e781a0885b10b427b8533097e1bec25a864b204204843a08aeb0e3a2aec3298a9a8a6732d4695853315c913de27b84bf0df6192c37687411272048418e8c0706b22f9227bcced089613da216c42d097e1be437d901d0e96192c44887490e8221143768aa9151229843298a9c8ddb192c422868f1572298c64786388d1f18242258e7d0edd10b6347842d156a33ac2998c84885b12fc37d864b0e82211421686ed14d510b625f86f9203a41f42168bf08ddb0c2457184dd152910b625f86f90e96104480e842c8d1f1a3c25f46db854e1b4e6bb82a48d1f1be437d864b0e8221143478ceb1756323c622468f8c12112c3898a6a8b9b301c0908aba8b331d7c4cf4597996a491c5724533a0fa407416644f79a5633d45e743bf83262eaa1decc8f18950bb66028c8f17ad) (ReplayFast.packedGroup 6 0x2a7204fc263067e163c04f409b826e160c8174089862615d41318d6680570c3c0b3833d04c6452c87d82851b1e09fc0d981fa8043002c010802b0136030c0c68223011212fc37c86fb203a408491980f102622b5408b83ef0a7e360c24841319f4609e415e84d2822f29bc14b871681e317c42df82b71bee0c5c2ae858f1b063e4429d8483076102260788117011214fc6c182b71965045e15e81031f462e2c14b8bde82072f3414b8c2481e30adc07883570a7e0fbc6c1912d1735030e04d818d013600ac010800b012217c408180c3097e1be480e904f246629f41d283ef056e29d4837852d12e229e2061c2b701860b0416541038582040c09086bd097e1bec81085f1096e163c7c8906f090614ec52c8df70aba0ec2081c2c1012212dc5b280f181e20adc06140f18be2163c7c8906f090614ec1d8855d0c3a37da068c2b71871026e01081bb00560d1c37940918a7e360c6e0402b805600840058103022e04c40a8818d097e1bec32586f90dc20244189809b108a467c4fd81370bd200d41b7807b141d026e0488313097e1bec218864b0df2270404d834d1751024625f86fb2042192c04888450de22852048c4bf0df6408432586f90dc2413c41c89c1175e05842d888470c5a1cd440a83b501fe3b64078840101a202441d0845081230e0c1c0809081a304ac22280d1017a0f9a0a8cbab031a28440fb88448263008409881031f46045c3794131822e040c015802100161bcc18884bf0df6408409882631d0238540e78073215a422208bc1031b160082081c103031a045a098c5110c2e1bc49238a62822f045c0818199004204c425f86f9203a09e404483b30566084a098c1170056040c0cc84bf0df6408401080f107de1e042c681211b0614fc3508214822f00ac08181990042002c5d5815119d617ac0aa8cd9156a0fbc45d81310df2091480e907b1801040e01580210206064c08b84bf0df6192c0a989eb233e0acc4fd41038972040c0d04117897e1bec325902102a61a9a081c02b02060082085c42913e6042c51b4103a29a12fc37d902101f6165c08183ef096a491c4c486f11339040e261878281f717e4056c3390fde163c169809f83a21b6a015c189013e08b4081818d001600840a780ad081612dc07d802b042a0ef412b84bf026e491c1fd86fb0be2374c13841038312027c1168021097e1bec081811705722d0464789a8822f27ec6478c88820717ac7008155024d00ae2dc8343022e07e4187908d227e0354081802b083214aa116c02106720c3c1a785f50041030e5f88ca3154a0fbc936409f83120084005827d018608b40c683bb062a02b481b850703f212fc37d90210df2407404f908d0a2202f42e391a105fe2a2a1decbe702422a721ddc213097e1be480e82b30767183c5f3422d8186063407dc0fb0261030e06184bf0df6192c1d992470c7214fc02b40c3818612fc37d864b07661be4370822d026e17c41b7857b08a20acc620837f18790ece616874113f509f69268020831300842dc84b90312098c13e8047205215640b281a084fb062401082739d0235dc70a42718ee20e945584257956604845ff4215980a048455c4189831204640c480210016085406184bf0df6192c37c901d04fa02f406d91a10c71030e06181f78c96145466c41898042002c0c48199031a07dc10982bf096e163c6c1853b055e16ec139893883ef06640fb41898042062410a91a5045b12fc37d864b0c72084c090874113ad08560a0802083130084005818884272a2c0908bd683ef300410a81f70a3e1be2102c0c919b1026e0b083fb1c9605ac084809a831306240fbc8bb028233620c4c6fb0c96030c0a0c3090fdd030e5088741188901ae15b8aaa80430504010806b0016030a0a3ca71052e2a1a061c189097e1be480e9233031a030a0a0c06b0042050416089b882830084035814100d612fc37d864b004221141608b008283050416082b7166905060a38263058205044dc84bf0df6192c1094141858212fc37d830f028106261608b66828f12e416085de80430814005806b004209c40a384bf0e0a189437d9021077e0c940c48f990de2094c6f9818d14b10626102800b00d600841388147077e0b040c68a44828f12fc38286250df6192c7418583077e0c940a381891f32211412989a6831312fc37d864b064a3ee429681f7137e29842bb901101fa06243848e3505c60b54143418983122e5a0a3c4bf0e0a189437d90210c960c94741857b0972051c7cc88450de2094c1d989b6828f3a0c2bd84b9045a0ecc13184bf0e0a18941928fb90a5a1bec1df826f23ea0d2416082570d0a1ca40a38a4513422bfc71a82d50c8d051e8fa84bf0df64084741857d16fa26ec6fb85c7028e14342b4422d9d0615ec25c822d076715d42fd86ef059b11cc2d6422d864a3ee429884bf0e0a18940c486fb2042192c37c8e830b0615fc2be826f0b6647d41a4822d23ea2f144e388490b8e0584808850d0d2203fc161c61508cd09c6010820500d6002c11182c31be612fc37d9021064a09c47cc86f104a62d92161c223064a12fc37d864b0586272c73889b285872114138c2c115f5088e338869e8427404407e88dc804300846f5820483f707ec2154021840a01ac005827100423a0c2c183bf04260b040c68a4a84270b0425f86fb1d06160c5998203a042)) (q (ReplayFast.packedGroup 6 0x15041aa4189861e44a417181fd06aa14b40c485da86ab02c429383d300461b942d085a506c2007203bc18d064247d41aa83bb13a201dc4e3438f849e18421aad1f502f60eec19083550c2209445804355875e0c847dc8537178a19b45df849f071e2efc1a483550d3a0bcc5e043bb849e0c8430843b5861e137484743b38b16460a1aac2f9069239fc3a2869b0e96139430285db0afa0d521b7c3a307a90d5e2bb90628447088c14b43538162149c3158022862f36046e2430b865a44e2165c1c31f510a8e2fb906a84ff364446540e194da0c2c54b40118022038201ac035043609fa05cc0b903410a4604d86e720f10a2e0ed82a284ff00d46f5803504fe17fc292411f801e047a13fc0350bf617548c7812306a609fc6238cd119c6331451c83651e9109fe01a85fb1c0215748c785d5057a27d462d8c6d18a2393c084836504fe193201ac317006a065e25285230ba502268e681a0806b0c5c37a8035062e2eb40448290806b0c5c37a8317011200d41658cd0806b065c2fd8317062600d41ab836f05160adc671428b812a0c041ab810902de1924370809b0bf60c5c14586b9056e33a21b7c357062e37cc15b8a1286af17ec18b8313006a37cc0448c87195a280c72780950c9e1b04652827d1921065e2fd8317062600d40cb8df30112344c6918cb914820254180810902de192480e835703260adc6784357832e022465c907d15d10d361b78cf082ab12942fd85230b9615ac0aa801c862f0ecc1a6831717190d361a691cd03260eec8d483b5077a27d454b81c106ad0f0686e90f4877b0acc1ddc34d239a0ecc64d8193154e0c3430183b514062114324911f203a2fcc83d8ca4876b06641a643b3a39e0d321d0ca2714620fb450e43838bf61294291849d0b950d361c1834d188d0e16129824f16210e0e16082bd16410e0605382fa86df071466d423b865e08ea1b4c57308da101c334435b866a215a1abc85d108a34221a6c2bf167d0c5e1598b9c861706dc52b42fb87a60f541b983ad00290b2e15b8c9a85230adc5ce427f8dbe10920d5c2e304ce01d2069c2e301a506a60d481ab0d21003630a800c84fb0e941f683c084f3058c2d982fb0d5d09c618283cc83f70c94324864b06e2361a0c4c4dd0e9d038600780e082f707ec0fb817b004212fc37c901d031206ec0a941898312091480786d683f707dc0bd8021001607ea0fbc0a91b16054a054c0a9031a02a40bd8021097e1bec325819303ee0adc14840a9815205ec01081990d460622122c137026a2a820c4c619155d02a60bd8021097e1bec32580a9248e0a420bdc17b031a09120bdc17b013e054a0bdc1530042002c1388189097e1be480e858f0be2074413c817a831306246674271833209160a98245233e091425c82710342054c2f78e7c84e309140a9802104e227bc15e8a0b061a17bc77e42718042002c13e827f097e1be437d901d0c961d04138427f999e007c565427da39e09160a991a5048a1bca04fc5f1013d09e6919812117f509c661f9233015109160c9800b0042054c122827104c60c1c25f86fb04f2191c4c985f9223e04844ed4279959e17e488f8121182d09c6005802102a6091425f86fb0c961be480e80a9024246843b28257817a49aa122cd0f144a16f462c830704c608ae323908e84070cac2c1838683f707ec667417b870a2aba0a9c153035e0084005817b0406344425f86f9203a48cc568818d02a5080e0bd8153031a00840058203077e084e1608a5084070c946878acb05f20adc64c84bf1b1a1be40c7d1731825062615e8c5882f700840bd8cd502a6063c30481530616002c0108d1115a2048488f8c1882f7054c010800b02f60efc0c68199155d05ee0cc8cce82a7054c010800b02f606245128a2b1d06160c4fe82bd079627ba0c4c00b0042054c0bd84bf0df6192c80880fd06d20c4c2fd88dd006a19120bdc17b058226b20bdc56103120d6c2b084bf056e1bec32587411c9e40841928e831f720b042be857f042608ac0bd8c9d040617620bdd021064a3ee4109824516aa0c947dc927b02f6171427f884309b50916015830f0aee2c74685422b803e2b3c115817b14c9084e44e8c5d24f6171427f84da83133444687818903f70adc64c4189857a31643368d070aee007c565802b177205ee1928611097e49ec37d864b22bd05460a8864882a7054c01084bf0df6192c0c485fb03f637ac377819302f506260c484bf0df6408432586f90e961c140a98021042609bc0c988f119aa282c669874902c20c143168735108e442463f80fd01fe0234272855d067a2c74015828905aa2e94104850b042e2fec06d8243045b086407542178b660cbc7e386970afa15fc1614213897e1bec3258153004207ee0c981f78b6a282a0c4c1530042002c0c98cce82a7054c01082130bf612fc0c486f90df64074325874103ee37ac37781fb07e62992109c4bf03121be437d901d0e96192c3a081f703f62abc5688acf060e2c743a48aa083f712fc37c901d1122048466a836d183107de054889118bd062651583bf1325054e00580211a222894667800b00422b2c0a98d0f239e491c64c41538c12054c62c8e7d060e494464c82db1af241f20a9c3310e82041c32492430e2615e20a8c6e1205d04c62898303042d045e182851303ea085a078cc8106fe31f2061c137026a) (ReplayFast.packedGroup 6 0x40c0c8800b0332362c004849f080e18242bb846d0e4607f4385924a8013002c8e6832d22fe032425f86fb0df2491c1ab8009053632821abc4bf0df6192c37c924700120a6c31789fe8013329c0048d1c85f712fc37d864b248e32bc5cf885d14090a6e183833304c637143238a3483ef09347f84191820602a403b8609001608b41588307033239f492882db050207dc0c842058252152a0fbc1f7097e3abc37d85370c8e26520fbca6f15522b0c56a853707e212f437c867d047229620c8c00b15d6267c56281910c961bec2018ad6832318bc3168adf01fa0d5a081c17b015207dc17d820502060be4196917f1c523634064812b1a323a049238ca28207065c68b8197038a41ec695901d0be21a6c081852701620a0428e8d9103210816196820522fd08f614d823c86c31a0411c42fb85f60eec1b0819703ee02a41628370873b0e7468a43bb9f0a035a1cec1c51a490dc68f484bf01921be43828625052e2f1c5e2837100490d8605481f706c2065c1ce840708da127c196917f097e032437d8a0d04e233721cec32d097e45fc37d80c90c960e74506436181520d847c2831f032e035c196816322fe12fc71480c90df21bec47b8cdf174e33743a590210b66176c923812d03ea0c0c91f85350a621a442b1855f05850d8619684a922fe03241dd431f99ae0714673428185ba0b4489441f7815201dc0fb8ab5032e2b8c140832105f22b4c83b83f1157d07de03b84b903ee3e140d0431ba3d647b20fbc07703ee02a217dc0770de507de06b81f7058a12fc37c87050e9618940a3c297028e104453342c59c5e17c40f1835e83ef2acc0cb8ab9156207dc336899083ef12fc37c874b0cfa104455d85f109520d7c0fb8a9d0a5a298c11c8a4c8503094452a422586260c7a0fbc5b90622416405781650a3a149c89480231e72089418d82dd05020d842ca41bf957606261978fb90a6e2ac20bac97b034103764f291a913bd034e8e6817a81530374069807714e618240548bdf077e491c5f280ad17a902a606980dd015247345f1819913a619b417d8bdc81bb034c5eb817501a701dc06982c501ba07dc0cb81990312182418384bf248e1bec0df89d506fb191c16d9250831330ac0c48054858b362c06940dd83ee065c1838a851b162a1c0cc898b0cda29fc24f80dd097d06fe37d86f9060e0ccc1318b1d1b8a279a0c4d01d20fa00245fa40dd8cda29fc37c86fb203a2c7417980dd040629d2069c07701a606fc0c4801f06f906260bd8197180a275c162866d013e2ffc603849f077e062460040d382f625ec06b81bf02f6065c4bd84bf0df6408418883e501a602d41f391c70a0e430c31443e78e0a18941918b7d1f32094c589419d8a161ada069c19702c60ebc4328c05180e0b145ff85b106620efc14784bf070e3ee48bf86f90df613c4069902117fa0f8429791291db22dcc8f283fd247e067493d43e5837e027c16283230be224e49238bf106be14ec34442c5a48e2f9a0dfc1bf14ed08b6252846880ef06ec0c9822d00ee2f5c0a983e51802301c1018be7058a065c60242c5831a275c25f86fb204219b48848bff0aba00ac16243e5832e30140c689d70cda2ffc24f8bfd17f20fc426082f30df508b60dd8193045a01dc62584c918810f361088b8082b7056c0ac8f368797168c8bc8472877b3a7c0ab8e98845b06ec11643bb99020ae459d439d99ba18bc66b438193f60ae44d4415182a2392a1b4ca0d07e22822116c077045a064c0c684cb142d0cde1fd8e06845b0d54116807702f6064c2648cf30cda339c2bb849f060a12fc37d86ff0c96408417986bb0e6a18b42e38ced011a03f42838cc907ae0fc41bf836307390b16810864b060a1cd431685c7011a03f4283861a845b0d540a98077045a064c16281930aee337417d8cd9040604ec640802b174d0bee24f8188858b33743368cd6845b064c66f42238aee00aa10bc33706b104ee19785b303ea0c040b084bf1f723f1c93d86f90df61c1429885830a1e1a443258b39042e03bc0b94077827601dc0bac2c1160504ee0dd813b00ee05d40c689f882eb13240c689f082db0adc4f4413b82a60bdc03b813b02da4824162416d85f60bdc0b6855718f631d425f86fb0dfe192c81086bb02ea40446fb91c7011a03f40ad855d0a0e0f5c62a83630ec105b61118353170d04ee17b816d00ee08b409d82c58a02155c33382c4827712cc2db81671f4a0eac2528369027508b603b822d05f70bec2ab8c7b0cda31ba17dcc670cda3182116c407045a155c30582b7187508b624f8c6703130bcc84740d78162149c908802280ef05ec03b80d7031a0df206bc077077606ec0cb83bd01ae12fc37d864b2022042417b8c21183e0c94012927b0312457c5bc40d785ee15dc25f86fb0c9640840ba9011011a03f4144811501ae045424f833d045a471c2838d910702050c0c5422d98563a0c2bd822d20d1035e17b84bf0df6192c0ba808d2042127c05e80d707960bec28391c6879712fc37d864b20221be43708c1d181a30941bf83f102ae113423a8626877b3c640cb82f7097e423c382864b0c4a05d41a482b717ea49ec1da820f16e10eee3ae8077097e1bec325901101fa0d5c15b810917dd07f618786e5225207f42a04077837601da08ac13d022901de03b8355832e05ea03bc17b00ee0c3c89482e303fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1d629f85f10a9501ae33190f5098a15ec3b3401582f60054187826f009207e4894401582f609bc024806b02c6005400f832300ea16c417c84bf248e47a449c8e290df60b0405e812b20422ce48e38df700f201ec0c880a505c21de459a853f1ac62cba03dc07b22c626e203dca070b26280203cc4e51d063ee4278854f09fe09a203ac06b002a007c137804900ea01e40c8801f00f20c8c92391e9127238a405e812b014a0b840cb87791976164c6594079856e065c5029163148501d6137804900d6005403a81910646491c25f8e8323d238a4382857b017a04ac31280a505c201ec0cb813b1f32094c59940758646007c9238e831c5215ec0958f5f140a48240cb82fa802b01ac0d5807504de012400a9247097e1be437d86e100f202844bd8191016a458c29f897b20422e4c64183031ac6171c6428507020502d618881651916339c2e08355067602dc67681ff026a0b8481781d70af641a203cc06b002a12fc37d90210df24074923816303560ebc137804906620efc7dc838721ea43ac2bd84f1025604b405e807912f6064405282e100f62e4c4618c83060648fc0ce927a80f315ec1378f5f00f1005603581ab002a02d4112809f09d502d60cb8cf2802b01ac923801480f340843258b9313f6099439a8209108d005603581ab0142064408880b5066209bc0248e2922fe0e1c09580bd0af6029400a807900f70cec0eb82ac80f3049c644406b835601d4137804900f20984035809f0d8901ae137804900ea06ac03c826101420644088897b016a06fc56f84bf00ea29c4188816504de012437c86fb0dc2408491f806b0aba0cec13185c1016e2b940ff807b002909861618aba80f306fc0d58075014201e41308a6280f301d40c88111016a0c440b284bf0df640841378049247e157403c8325004a3a0c15b8fb904a615ec2968a4b0676098c05b9069050a42ac309407980ea06444bd831102ca12fc37c86e104de01245598079153a0cec13185c1016e2ad40ff82e100f7075c8579069025601ea03cc19101fa12fc37e845d04de01241958387053201e404580af058e03aa050c1ab014106fe0d58075037e0b3c6f98ab915d6027c34942cf80ea06ac0df8df3157229bc19282f50c22094c52c42c781b20b82161c3430a7e17c46b28204837f06ac03a81bf24122ae403a8366837f12fc37d864b032e06fa132c4f1204244242a790210b620c14423910916721a4427284ff058506ae137836d0091028603a86f2811707fc06a83ad0142022a0baca3b176a281209dd247173d02de13182c700020a1203ac17b04de012405b807502f5045624f925724ba0bb41e7407584de0124132849f089e15dc1a080db027601d408a81750316120c0d591fb1ade092470881e504ce45e42a384ed24a60b3a0d5c26f009212e413280db068215dc0ba818b02760c4c09481ab07950c4e242865f085e37920bac26f009209941a0857701b601d408a817485db102409442cf866e2d220bac31b20c904763338172822b036c1318115218205d400a4075893e0dcc08e8313059e10f42048074827711b409d804e859f0dcc08e902507ad005e87d801684cb05ec0c6826f0092036c05b8341059e0994041910123fa3912132c0ab00860104872828904ca15bc03a42cf84de012406d80eb0156063405b834106ae0c6c71a854321860bb4167435784de01241aac56f03ca169410243379652080c5a7414588f6451209fcfab0525013e06d83411d0a051409f804f02eb029c0ba4243887e090a0adc15b07790c6e17182d51acd0c4e17182d521f50bb68428ffc859f197c0c540578682059c0fc830f05da015a166cfd9219e3c6a14dc043217909768ec8f7e845b0e2c7f940f985c603e2093c3130cf615c40f28521024d08ae85f81d482eb07fc354413b880e1b0a08dc8a31d39012600480a9024205d402486091cf901260bd817500ee02a4004822d060e11040a78d8b0456182408d8049053609744c78a6102762aaa12ec4bf0d321bec2d88327040604dc538899f1ba607d4181864704ba0b3a14dc609060e428c6b94049897e1bec8108441029e12e40248a61155648fc7e3855d0af60b32024c4bf0df21b8437d85b1064e080c09b8adf14e240bc6e981f506060122115caa904062baa0dfc99d15ba21745374175801202a403b817483230c4482c417582420d540ba817b037e25ec25f87050c4a0b040c88a59076a261a0dfc35502ea05ec25f86fb0e0a192c2188625058206440df822b15ba0ed44cb422b9c9e261a0dfc5271aa6294c07e83371e7106461aa831b02eb04840bd8ab9097e1bec37f864b0862408435d81750a4e06445598bb31322442439a862d0aba023407e8ab107ae2ab4526836307e201fc3ac41918a4e19b41fd89911aa603f47038f3882eb05ec25c8a6302ea12fc37d90210606171c283817b156619b44c881bf0207129c1fd8441013e17c40a780c31ba61dc4057836e8013040c004817b02370a041ac4009815201dc081800903220a6c19680d3060e362c1ab860924a20b6c1158e29025634ac9238387023632ca1abc0a90206002403b80d303220a6c6c5832d02c60c1c4e58a3b147a07d42d88303012e280483e81330cae012485d429b9332034c57183070cda2b6430481fd8aee1b2a0c8c199020500861d78020801707647de40098152) (ReplayFast.packedGroup 6 0x1da005c00b033a05ea056d2471859002e167817b001202a40058321015a2a6417c8353071e297a056c00b059e02e40bd800906a602b415b80f509522e0409c8c3281eb2e2c09c8c62815b31cc15b84a91871002e004800b15160cb4004800b22fe03246204009837602b415e8008816b0c5404081f901ea05da010c33f0bcd00260c6800902f609bc005859302aa17c4254835f04960d4c296831d00410026089837b02f6002c05a819d0011044e00580c5097e1bec8108113229e02e46704113817233aa062d17102f502fe040811302f102b6379800b8332034c0c982b1002a17e40bd80b9015a06741a9818b0386161c0ec84370a5a02fc054800b1716318c0fb8b1e817f02fc4f089cb034626ca05fc0c5017e0ae45f8400b8bf205ec0d5800a828f192c2a6410380ce0532066c0e7019902fe06280bf179a2e6c3b68a6a818b2d9452a876d165d02fe0fa81b7049a3e0c0e58aa51aae328a010c02102c602fc06281030b62051c83d8ff10cae09348df825f164d040e1598c88818b0acc5c9402185662a72004c021001233ac66783531756031450887410c92407408181bb156903162d88c01031a02bc55a8163065a040c32b9021237e097c64288cb018a3644670850701c5037637d81750c96037462041d185a648ea0d5c309016209ec1a7418b8252078c2a541758df21bec80e864b20f606ac4eb414785662f9a090c2bd00ed02e60bd80b50316005405c81750332051c5458121033a02a20a3c17b02ea02bc05a818b028e12fc37d90210df2407405c8015056e48cc0e88a8882eb02d40c580b9002a05ec0ba85f1033a0d4c05481211516002e52f80ad001505d605a818b028e12fc37d864b0df2407405c801502f60adc919898d151219b439a8a93011a03120a3c0b9059e02d40c5801502f62a640a389f703323124919901d0d3606741a980a9052e2e3a0a3c135002a007c09091ff1892095c05440b9816a062c00a84bf0df2407405c8199028e2a2c4488c4a817302d40c580b9097e1bec810864b0df2407400a817b0882051c10189f9153619b418287352212211c8d0835318de02342ae8507017a2e4424780eb042205d2101c0b5031612fc37d90210c9600540bd8203077e2a2c4c687331512182433687352212211c2258a930aba141c52f848f22be08443668f96828f12fc37c901d002a48cc1608a48817302e405a818b002a05ec8b88146837f02bc54c8a930323148c2b282ef0866095205cc0b50316005405c80d3028f2a641df8c7a817302d40c5801501722a2c1df8c4a817302d40c5801502f612e40c884bf003e1be43828a990e96189405c8383028e06fa0c8c98d077e27e20c5c0b502f601dc0ce817b016a01dc1638015031a064c1c18651032212fc37d864b2042171c283818b13d631045c18735042202342e483f11879062e0bd80b500ee0e0c1638015031a064c3288191097e1bec81085c70a0e192c06d83410116110415b82150e6a023407583d31b2200fc366818b019a0ad41e64215816a05ec03b818d058e00540c98383032227e44de802504a626920c8c2c9189105d636680cc816b05ec220826f02ea0bfc05a8191015e06640c684bf0df640842e385c50a0e18a46c885f106a6232c366814f057a030c13b8f62832302d40ba82ff04de05ec2de84bf0df21bec80e90210b8e141c10a821b0bf2152c29f80ad06a60ab40c8907d044a262210dc6f3042b06ec05ac17505fe09bc0bd84bf0df640842e38507016a02bc0cc818d042a086c13a82bd176204ec0e6421b857a173210ac175097e02d40c682ff0df640842e3850702f60664057826f077e0af4558835314c62ab41f881cd88fe172205ac17505fe12fc37d90210b8a15742e385070b7a073413784b9016a0854304854b04360afc2ef421b8a5a12fc37c874b04060efc2eb8eaf131e265c2bd898b0e86079210ac5bd05c216f41df82bd132102d60c984bf0df21d2c2de817b042a0b1c2de826f057a0da405a421585c20af44eb8411141906464ea89bf0346269a0bac17b04360b3c0ba8199031a067415e821482eb110410d82cf04de05ec17685bd133a058c09a82bd142a17e40ce80ad06a627940a78a0502ea273c1968dd503210bb60c9821b0b7a0b3c15e8a14859f05540bd421b82f6086c0cc9171059e05ec10d818d22e2066415e83bf1571086e2de817b057a086c0698a4303260efc4ce421b84de285410d92090bf627040918a0f055a1dec4d442e1857a285a167c2bd19e50b2e15e89fa818b360c465858f0a76364416f87430251030600283e1018a030436a84ad088e155420242c78a4e008c15680b11e750b0e19d916c84d34824134403f807e4392156c35303850a660548be0809309bc024400984de002213fc3211b1905de0bb812284d311c421c426188fe3ea2005ca49151202a40e5824d001508964c6898b0346261a087c2fd021e0472104c2091dc6083c76e42099f5a1b747ed41ff8de245cc39f41d1a38e141c13f41bf81520aec52341ab815245945ff419d8be214fc0e885870409065e324864b02ca435a0c8c25f2381059680e874b0bf904ee66483f119bd04e61278756824f279c51a8a2102230cb406483f123dd040e28b8c0081bb459466b40b7836e0b2a05ac9c1038644844d440a581ba275a050c04b1b2101ee67581391911)) (q (ReplayFast.packedGroup 6 0x3122044c0b902f60e0c639400b800e007c00580b913e602244c68193200a05b44f540898016007c00489f9000e12fc92386f922e627a203cc0b108c900962ae8e38803f16f400f8079004a002c0528089013a0cac0c9899d05fe49ec7dc85070a5a1aaa04ec00b013902260128088814b034c044409d8326263a044c2b300160b2a03cc025003e022404e80790662002c7dc92470a5a281417f927b0a0e1aaa03cc00b00f212fa04ec163000e08a417e810f023a12fc08681010df21bec02481468113001c1ad808880f31be480e907d059500962de802480931d2c80e85b3066243ac87a916b0cc606a4060402580f2009402481930016267424382ff097e265c37d90210b8a157405c860923762662024c049003d0226005871e80f3473c012c0b9000e01dc802802480ef002c379402580160af4508401f8b7a002c00482bf1371002e0c6807700f2002c20a8089003e00540048153013a297c0df802504a6292204ec00902a602bc0cc8015003e031403b90b500f2022415b80a5013a30cc61c802524f6109c283820d0b91027605281630332005400f80c500ee42d40448079064a16cc003833b013a009493d84bf040e0c5c37c409d800e002c05c8079018a007c00a8c7318ce027462986f90805029600a801f00ee01e404482b70172001c0058b8b170212fc04e86f880ef0314005800902a602bc00384a7031a02fc054807680f3031403c818d015901e6005800902a6129c00380bf0149002e044800902a602bc0cc801f094e0054062800b216a02e40c680ad064a12fc7dc86f90df614b415b9021016a49ec6fb850700f20f546c8854b0f8e22ac1d185ab04f102d60448015003e0314005818d015a0adc54c8049187102b600a801f011200245c88c7b153638341298b2480170054062800902a602bc2538007031a002c03b833b0153141c044801f002a12fc37d9021238e2a649238c38814b022400a80090ab502260448199003e00540628c490012312c0a980af000e12fc37c901d0e96029485a927b0a0e02e40c68c451b222a2c203809d015102960cc800902a6129c0c680bf015a2a2a044c199003e00540628c490012312c0a980af000e02245c190b524f6141c0c68a8b1882109c0e64089833200240a984a7031a002c545833b015901261a58006803f0af40cc80070012054c13a804905fe007c00a84bf24f61be437d8507203a1d2c81085c50aba022405780b9031a18a48358d910d9a122c1d580a501522ad4531846d041102a6003907d21ea13143318c85025643247c340a583661d0c00e408980920bfc00f927b0a0e12fc37c80070012054c13a8487002a2ea4057818d0c522acc3668cd702ca098203bc315206d012606284bf0df21d2c80e80070012054c13a8baf003e00540c68ab921d645ac66e83df016e2d0200fc199002a001c004815304ea2ec409d80b71685002e0ef80010169001e024800700ee0af400f800b000e01dc2de89d68017001c0c9800b000e01dc00f84bf0df21bec3a5864b08221d0415e8a0c8093064c003400b800e064c0038077003e16f4004800b000d007e0c680068017048450b4007800e002c054801f0b7a262a00fc007001602a40cc82bd14ed002e0038049001602242de800b003e001c2648994803f002c0038049003e02262648a90803f06640058007057a0622005c0070092002454d84bf0df6192c3a082bd133e066455d4007800e02a400582ff0226001c00f800b014a0cc449c80a90112278406e82bd13ad037623689dd0c1227641f89002811305ec003801f001602940578089080e02a417f846d24f612fc28381750df102260cc8007003e0cc449c8088814b02a42438c1b032e1d0406e89de8017001c05485bd01ea001c005841501520af405240f5800e002c05482bd02f606640aa8c0481bb066415e8bfe801702a400589e5057a034c4eb400b833202a40bd82bd22e2002a044c0a9057a300200fc0070152002400f8c2b05fe022408989e6803f001c004808913ce007c0698c068113001c00480a903320af4603400782c60cb4003808901ba0c1407a811d1f7212fc9238fc722fe03fc37c86fb046a099207ac0dd0222001a06ec089038a001c02480dd01ea27c417f812704fe2832093c3bf038a28bc236832d0c123ee48bf82331fbd03d60248007011207140cc80f502f602bc02480070112037417f8139024d05d66c886ae82730cb42368fc71c5249ec2bd812b0a0e4604835412783320efc0e2827f19b103760e280dd13e2121c51640dd838a066406e80f581ea310206ec009090e0af418f4089800e012400480dd01120446182811281bb002409c8126811331a40888c54800f01240bd8089000e071406e92090b7a319a06ec1750112001c0e2804900120374069839d021e319a06ec01f01ba12fa089c1070239001e04480490012044c0038c7b0e82192480e907b1a39001e05c8049000e0642089c00902ee05ec8e6801f022506460048c75057a46a4676417798f6043c692408982ea05dc0e28a3302f612e4044417782ea01240bd8009148627e48e682e082eb04e40e2804902f605d48b886e882eb07140bd819922e233720aac0af032104e60cc832d0092002408982bd22fe03246344113865a00243758cde81eb0be413f400b815230142438bfe80130054004800b089e) (ReplayFast.packedGroup 6 0x11e02383071cfa04fc2d2826310ee0a1209fc3071cfa098c2cd830704c60a1c626833b0a0a075c1a8813e86a71044069434d89ea434a1a5c18904930acc1244321864202bc19780a486430c94190807a86870acc12c433f8212065a19bc5b30b62024a191c1890222086c8da81b8863f0af415b825686370af412b4317858203c218ac2bf03110c4e15e817a80d712ac237806a861f330c50481352485099e18782670ade0a12180cfc11f9211247b342ff839e0aaa17ec24502662b2a17ac3f505820ae463f42e7892e167a141c2c1017d044e01a816e810f013c4c481950225013e04382831382044c23784711396270c4e489c7026a013c91940878506270408980871392125c30384df1396167c4e892330cba1d4c15e8663137a15ec3354087810e0a0c4e081130c0e137c23d849b139e0b9c4e884a909110b9e08984ab0d5e0adc39f89bf1bee16448b34087850627041918113139648cc04386570af6408430382e70d2a0af44de42e7939e47d48b385c4809f17440274283833e044a000c2e700020a0a0bec19f0326396418382d505ea05f405e908d05f60acc0ef80c905310bee0f180c904b505f60cf819303320bec159825903c60ac43a082c702fa192217dce59060e067c12b82b902a50bd606282b301590bce0da816519ea0442177c135027102c6058852707a50bb607e8fa685c704d41f54007800e28e2170c00707410b3e0038384806b001c01a42cb800e138a164c00715c10b1e0038d6c852f001c8ea4295800e37e213fc0071cad09f6003864284f7001c6584279800e2dea13bc007150509d60038c2684cb001c51f4261800e340212dc00717e509660038a0284af001c61b4255800e326a125c007192109260038c86846b001c65b422d800e2b6a112c0071959086e0038ce2842b001c6904211800e2f2a106c00719d108260038d26840f001c6944203800e2b02100c007133507960038acc83c7001c55341df800e2a5a0e6c007156d06fe003890a8373001c67741b5800e33420d4c0071989068e0038b8c833b001c62d4197800e31b20c8c00718e106260038c4682f7001c63b4177800e31e20bac007173905be0038bd082db001c536416b800e2f0a0b2c007175905560038b6282a7001c5904147800e2c4209dc00715f904e60038a56824f001c5984121800e2cfa08ec00716d1044e00389cc8223001c509410f800e2902086c007143904160038a268203001c4fa40ff800e2daa07ac00716c103c600389b481c3001c5a940dd800e2d2a06bc00707ed034e0038d1a81a3001c51840c5800e3292060c00719b502fe0038b5a8173001c60a40b7800e278a05ac007184502be0038c02815b001c63240a9800e2b9a052c00719e102560038ae88127001c696407b800e30a203cc00717a501b60038cfc809b001c6284031800e33bc018804d08de33aa026c00719de01b403c8c890652110403d8031198e0e4432c861f19f6013203cccc719f6001c6778031098e33cc09a8529009901de0da816e809b001c677844d07f611c46724031800e01e455c8cef009a334c2708cf3066200c46758cdd198e0dfc0cd8a15072204d432c861f009e1144672857b2482181c3358c48809b00c46758cc719ba0dfc1f6822c8063001c67784ab198e066c50a8031014a339408480a900ee334c1b28ee51e8e025404981232202013484280f720c21182026c26f198e339466983650082013475b8f9b00fe06e4332868704b63f3a03bc00719de00c424c80a907a2122c0cd8a15014a33940ca8ab900ee217406b8bae80ef01dc32440a9800e33bc0cd8a15014a33940848cc7032a2ae404680e902d6192432686df01521264055807707f203dc2108f4f07363a5a03bc00719de12ac03b40a999ca2854046816b0c9e1b04669827d19b90296003809d19dd00c60038cef0062339404ec49709bd01de357809c8063001c67784ab0336105450a8109052a01dc0328fb1014a141c1ba83c7006209647698f3d1e82082c0118bae814b08241108bae813b167c679408983ca10fc1244079800e06546774077800e33bc24c849706e901b60ca8ab880d7126c395405585a20f62027c3fb06fe1132024c5230cbe0a546c8403f800e038200fc543223500560038c03069a2ada005c63101e23f9a004c58b0785001e00a803f0326001c0bd803f00f2002c00f804f060a01240048a9114be2a341f884bf24f6411c37d85070aba192c24780550e690026005806d02f6013c024849f000e002423682f30e9e195c0354049800e002c004804f0cda0c140b0801f04522a4c0248c6080db002c004804f0cda0c1400380b902c2007c1148a9518c601260cb817300921cd2004c00b009e0c14003817b007e01e405c801f001231d45c8866d18d231bc24f8c5507e212fc08e90470df603f42ae864b2042414439a884700ab1b34387404f800e05ec01f8079239a002c0b0801f0452002454c8c7b171e0c04633896b032e05cc91e8049820a03fc0248054807f05ec003800b00ee036c044830500da013c05580eb007e141c93d406d80160274044866d000e05ec03b82c70172007c6228b8b18d60c94912806d0a5a1d2c71a915105c608042bd91790039027600380770172007c0048c75189640142ad4089800e05ec03b80db003e02240279005015603ac01f852301a2))) (q (q (ReplayFast.packedGroup 6 0x1960328594821b018c6c281d481f30b0415e82b7162d006e00d811e81e7073c07940bb817611bc2f984b108bd037e23d836b0b5d03760bd8035057a06e206dc2bd03bd02ee16284b1056202ec0c488cb049102ee16280bb051e0c7a05dc2c509520c6a053d07b017e08e40b540a1859e09e4128813a813b431c203836a8107096415981008027004c00d80828113046c0ab81591d2d013e044804e81170dfc0134089865a140a03fc70b1bc1015e06d819500ae39b40c9829480ef01fc0134073811215bc6b3405780ae064c0ca829480af0d0406d80570bce022202bc05700e6036c013834100ee1204276910680ef0a7c1509179011101ce03b807321c101de16b834101b603e469b8057030e06340b3843b090214f417581f905be0aac07580bb048610248bc83c90b46045202bc08b027a050c0ca9111004e06340c9803501b6027407590d1014e015c8438076813b06540c980350c6e015c085408b85ae0aac16b818d210a06548888027032600d402b90c300ef001c23e406d863e0d2a02bc34101b601dc02b806d05aa0c4471a90650a7a0a4c144829b056a022c122808f858208fa03bc26301f101b61a081671f560a54149914a80d70d94013404d8cf2192c03b402780d6013403681a9013a33240138cc308d60b9a036c06b009a06a404e8cc9004e330c2f9808f155a131c161806d1981009e035804d013a33240d484c70586013403580a1155a002c6638329004d0276026806b01422ab404e8cc301ba0b0c195800b004e331a04ec06b009a06a404e819515590276035804d03520274026806b19820374161806d80da0434005841f198d0376026806b01ba002c66340dd809a01ac0508aad066206a4036810d0c0e009c661859108de0064172812b07d63302013c44100da0434035804d0352181c187924105c603f461e802719810286035804d032a06a2026c19f0c12028432b804d1cfa064c161907d0405013602682bf01b90286036810d0c9602843a0804c81431824036810d060e39f41be81d680db066c0358199035101ae050806b00d9028617980a080d7002c0a680a10336287c03582c1169901ae08680a1064a0b0415b82c301be05cc39e86490a0e1d2c03540df821a0b0406f8109168d037e0508607064a125c2098471090609c43a786570cc605fc2bd85ad0aba055c06f414d814206541608a4e81430b0406e406d80da02840cf8cc8819b04247398e4a804f125c238802709a902861608b4e80d7131c303854b22b62d3a024c3752186028427c402788f6496200cc4ab0bc9002e0a685bf03ae1a542fd8019033e066c24d806b032a053c89780490a960f14291851b04d20e2c1ba802702460b4416a86611a8a47ac17a80cd05820ae40058c84819b06b40d780e9023500662df814d03ae126c2fd80190b52173a00cc5bf029a075c34a84710632048c186806b032a053c89785fb0b52087c1ba80cd00320bd40d881af86ba06bc0d68a4b026e29520d6c13502662cba066c5bf029a075c2d4804908e217ec10f83750d2a44bc0e190b1061a0c640358195071a0bd409181ad019a0d740d8c2c1027f0afc15c8c2c819b053c23e80cd01d2039c0d7813f07da3d2c38a8f50835f249c79841ad821a105c1258a9f05760ae4148414d8bf606bc28d81b3006a126c0f381b10b5206b42e7826b05a20a94153807302990a4634690f50cae192c914901115e106c60d78035093617ec26784830361079e0ca8034835f01242fd854a8093012401a410b82160b0418a410b82420af40a94007800e0cfc08040498a861a9423183510bf6126c82582d105a6167436d81d90ad6007427e8269099e01241ba840f035e01ac1c58695225e070c25785ed0a5a16fc091814f0cc2079c148835d021610d40f08300852347ac23e80cd052204d4099813f190a2e6c84f8bf085233cd42738f2e83cf1a54091912f082e0bf414881e71e550d462a185a90d490aee5278a8d05762ab217ec195153d0a465a48b09168e2d3c5798291049e0b0c8e78b36821b043417e819f14110bf616089aa85e70adc26382c385e60b0c63e424b84960bcc63e8695057a30ba179c19f0495074e1d281d285870b0459442afa0f60312142c44b03ad038e8b2903f01c509b605f80ad036e05aa122c2f3037108d617c830302c907ce20880c0831735940c541d7806a08d415c811c827f0e7c09a8137154502ae17e82451931011e0cf8047032604fc055857b0b1e16440eb819102ee387c44841d783320afc07880ff1c4e055209fc1df057e04e2055c609033e00d40c980ab0586075c19d8199008e487c2f0834f05a60bc4153812b0a96141c0f98205029a157409f817b03be05dc32a90f4827f00d409f4241857e03c20f9c26d033a04fe15f811d01e204e40f980fe81570cec0cc80470a8e487c1a78193033e0b4c18682a5054e0904095813f015614fc13682bf033b077c080819d02ee0f04422426d82de021c0b681a300f207ce1988502827f04ac078815302721d04324901d21ea49ac07f40ab8a7a0abc2a3819f06760d3c16982a7054a011c09f8285048214f4156826d0332048c83085a90a8602ac1e980e923ce07b40f98fa91d1e1c0c20b40aba122430c05580ea84db16b41d8845508e50536206826d02990a1619d913a847f047409d80f119ea038209fc23f220d) (ReplayFast.packedGroup 6 0x7ac094816503fe06d2053c315024102862ae85770209027e000825720fa077a043c083006a00c410d80e3031102060508087000207d404f8081108a04c4324824d0cfa029c09c40a1857204ea043c087221602e204fc6570cb6192c33f884504720382049c00103c605d412d80c503ee049a048c001030e078a043c00120fa09da040c00103ca0984099830a80e700d40bd811d02fe044a036c2c101fd015e02b800100cb0b0405f405780ae0a540bc833b02160c44131807280b300d401880350582047202bc1a10003064c0008294809b48cc44880a4806f037c0c0402b849a054a012c24d022d008e0c9816c801f0664041400d857e0a62003c2b304b500068d2819300ae0034000818d000e0284026810a801b001c000841502ca0634007818900ae02bc090824d0019003e05280830e8219243a5805703e602ba003c0010446042a000c1930002063401285bf0646001c02b8321031a000401280830b7e16c415e82cb032e0a6401182828003015c19e80010286076c83485a102ce0cf413180250326015c24a818d010600040a1818503b641a42c58065072615ec0958305001e0a0c05082cc801f086c0a8820c8003015c131818d067a059c7ce828b0bce003c88080010b2a16747fe402583ce064c0dc8215006e06340418e4f0c9a1b7c02c875d00560094104405983ce064c06e40378226064c0c6808303ce085402b8275000e024c19781b9049e40cc727402388221d3c8108df7238e13943aa86250c960bdc0b082e90c5a1cd41a4803708361b441d383a9074a008628c863b0131001e003809f000e17c44448294800f00840548007033202ec0dd802322c6360c296805901b60af40d180ad053204fc7f84059839a086c1068189018202bc09a8567238601641854023800e066403640078376068407d80bb0bf2048c00381bb058e053c79b402180420a540be8021804202a42d880bb0376024446582730282008c0608479010e073410d820d031206d41d2808102c6159c1764021868e021c08c8273119611e40408125037602ec8568d830a76008400e40a98152034c0eb8347010e046401a8273062502a605480d3806a075c07d81b8815300d40dd80a90226075c0d891631b06034c2c482748363094c08e413f8532093c0d140f981f204fa0d7caf500d62be203cc07901fe06dc0bb41ad8932440a0d4d1051ffe3fbc08d8ff6830306047f6418b89fe08c427a853880c7018c1c4411f9fd63b0408f8ff282d7053476584cd1d89056667080310ace3112088cab502663212080c1011d89043e7bc8f7d027a3a72080c13d1fed037e06f811b027a3ae206fcebf029a3fa2068c38105820adc4d3403989de082c0f6803881933f3c7ea814d1d65023e023808e817f04e405f80ff038a051a05bc47901bd023e02b81a0810f46940d040838106023a011c2810045020e02b80b701a200d41328159010e020c08880c9021e10443a7902102d6090408083450055022e045845082b3020c0888159021e023c02b80b705d203420acc2410202056404f8258819305648d28258811f0684041c083016e023c1b68100811f062c1a1408383160964047810104be020c0438327006a09942d88193052e08048df86570351023e1ac819304020a5c041808703ea062c12c8327006a099404785b10672043c83e86570cb619dc33f80d1019214dc11e87388107000c0c58082835341ec068418b8666182492882410201061e157825a83033b0c08f8ff4804702c401185f1031644c20bfc24d036e05720b9c2b3057e049a0b4c133016504fe09f8b2705662c6208ac3df09ea045411b86f682bb3e4c2d58f9681ef16a46b340f1839601dc74d40ef8b52124a063c0c701de08cc1178f6881df3bfc1188f06818f3d947b782371e0101f60fa830b0d0208ea001c44b042e067c001815c80ab0ae40f1400386da1824928819906120b7403e844b0006067c142831d05b6085c0778259018e015407e821d2486425c163829d0b5903be1b6860924a20664184807d0006067c14282db063a04cc0f5856f050e03f4921815880ab1a2c13381ea8007067c142830905ba44a422586091c7a076402a8003011a03a407782b901e2070439a40ef824e09540b480770e360edc762407d8c120c2492882dd2252067c142819905b60c7410b844b06da01f4077854b0b5214b414380f701fa18b4324901d02ba060483e82fb018905760f182b9027101f6304830924a2067c142819905b6493410b844b06da15dc2368287058e03f40b5862d0c92193480e845d00fa057487a8077027105ae12c8159857203c2082c3050b861cfc3a3901d0c4618bc059907d044903de082820101a202dc17081d281df16a42d1828721f607ac07b8d68818f0a1c2b781ea816708b4059819f156502ce1608a52812b0b0409c408f860a0c0c043404d862e00d48fa827306420d2434d874b009a09d41a98092809b47d41a4869d0c9615dc3a2862d0e6a141c07e808d05121c2c1eb808e801b00d4139833706420a3c057821b014a15dc088816102ca07d401a8031046a06fc13780c1082214dc3a780b30c96408433b804d010a031c31691090aa603bc01b800c80fb081c04a91df00f5009e03e8026829b0e6c013413d8732009a08fc397004d046e1ca8026821b13ec086411580be0d32000c2d90001)) (q (ReplayFast.packedGroup 6 0x3a403680750026135c26884fb09ea3fcc7f38ee91ff20ee42a181a9041e0082009c01901d201b403a822f00be0014027800f0076004c7f38ee9077209f40f885430352083c0af81e10556010c7d0401380ce0f74380828f0026052a01dc01900260064074806d1fe63bb403a822f00be0014033800f0206052c220828f021a07541f1866f200218d42a181a903920262002c01901d201b403a804f000a3fac7768f211efa3fcc01d808500c200f47e1822f09f600fc096812f045500fe0d3845908a619cc31f81d50266032a01ec6cf0082055c7a74005803203a40368075009e00f478e8ee51ee63f9c04283dd007e3efc034821903b61b3c7cd8229005a01040d2800501da3d1a01fc3dd00c208bc38080cf026e19043588062807b0064074806d00ea013c08d8f1f1dd23de4042803b077201740ab8f4d00821b3c7e081a7045e09f40f8854303520264319863d1df2128200cc07d00320e2a013c08101ca01c401f804d0a8e03a403e854921923c5401e80c90162351c751802700b101c6074838b00f901b602780eb00321d32027c0e700fa00640384027804e1aca01ecfef00da3ffa00cc0250032013c2d68393220a0034044910120c100662ce85a520560062013c027007a3ada02ccfa91e1e3ebc7c481151f59013e1c580590b4a013a041cf7502363dfa040c01f07a60f442a48485004501fe00782fe80fb047c03e8eb702363af203ec11f027a05347f3407ba20a3f0203cc03f0a920164026837480eb3f447ea811b1f9d01ce7d4811b1f4100060d6800080db05ac0004065a2860002024c0490001006600c800080b30b940004057898e000202ac2270001013e0b88000809b13e40004047a09a000201fc4ab000100d62388000805711bc0004029892e0002012c6070001008e2678000803f1264000401b80a62bda00bc00109560b942d0809c802b067c000400f832a0002006c19b0001001e2668000800716ac04440018006042c0018295002e09cc00b80030002019400a4003800603ec0be40038c120004003854b0a0e00340cc8003060e494473e808305b6075c0508d66801b006c006844b057e015a006c00d002e00d4011801f04ea01ec14c83310a06003a00fc1c30036008c006801f038601cc011800d03460664027401f849a05fc0ae817700fa09b2006c00d02561b1c00d8001003e0152011c00103be005c13b801b038605fc011401f801a04ac36381d700361824003854b002e04cc12d801f1c5e06640018129010605d40128254803f00343638257001e005c3a08649203a024200dc00d000204e400d812b02661b1c093401b81fe000409c8331006a0474304801b024e007c0cc8003060e494404182db083e359c2bb80f4803f03fc00081390662006c01a811d0052003a00dc001027200d408e8609007d00360038609000200d400d801f001a09fc015811d0272049c177803f9cfa06640a98503010500ae006801f000e006c01f8135005500fe304800103c6112c73e81c3004605fc0ef402b800e003400f8017000200ac0a781d9018e01c4304817304ae039c001830724a203bc087402b8c12001c03b854b0002112c04b8e7d03320bc4041803f057e03340ce8197076604a2006c01f0c12005c12d81471cfa003200fc017003e0ae40a3401f8c12001c00b828f03b200040a782c90036031c05e82b9027203fc0c186590c3e0acc04d815301ea000c18381fc8037005c0008155016a006c163814f03b209ec07880e7018d006e00b80b502aa18242258e7d038608440bf8190800f0004023801b029e0b1c304800700060c1c92882db01ee01fc1c58f791efa046c7b940078c12001c184834f05ba007a003c01b033214b4003401b808e182400b80010666112c04b8e7d0332020c026801b0d6a04ac0e780f3038e00fc2d182ff005500fe00b803502de008c13c804f034500ae8f38001006a00ac0838f3d007e01e40db833124860472015c01700560a6200dc333012e01340cc86091cfa076c92a82a10036168c044404d85a61b4c0e84047802e011c19980970b220b4c0e882a50292076a023c5430a5a1824023804d0332001c18486752235001e0e18006809b075c00b81990006020c0408092808f18240238e2f00060c1c928801d05b6359c07b807f0b3a02dc80640478332182415681ab000f020c0eb80170052001c15f81a2800f001c14c825706c2027a003c17f000d005e0008017008e0db414a85c10341011e085804703ae06640418029009a015e15c8256809b011c0b94029800204e4093876d02a5005e0368075002e022c14a401780da021c03a8047012a098c014805701aa03640478311002d00a60438095005201b403a804700b200040e680a5041a0594198804d0cae192c053808305c6211439a821b036a02341d982a2814f00a413183111acd0256023810a810f01b403a8095014e0a541b68086814f01b4053853d008e0a4c085409582e6011c04a40a78b4a152a04ac26f0215022e1b68173010f00041638257015a05dc0c8809f0b06196430f808a80db01b414a8609066a447c16a85431a8901b6023916300b2021c0368507238e000439f91730129021e023916300b20cec28380a50152021c0538164810f011c0148119010d029e00081cd0606029c2e38263245d02a60239163014a00040e680590766) (ReplayFast.packedGroup 5 0x85a30b52000c0028015000e011c1e9848b0756002407c8d6902510026004801c800f03a4015838b0b56001401b400380560e2c00280070b56002c2d58005006a00340018037001e440487b400f82ae3d22001c00f0056005c00680110b56168c2d48007000a00d400c80570552074403280130006006c0358a251a22393c32481fb031d006e6838a371a3e1d6c01b81bd04b90066055806b02d232aa00bc1350022003c009c035016601ac1094011801a003c2d585a30b52001c00a8035002604d406180b313220744084806500222ae2009c5ab0b4616a40038015005600d40888a11199e338415481d100d604240328ceb0c5e193436f842502b2452c7af910103b5004609a80b313222abc1fd862f00d624aa003c005000e00dc015807e800b003c01a83792122001c002815a8017020c7bd40058056073c01a90c280070be417b8a3a8003000400180050e4a007c2a185470022008a001c0050002011436780e7004a028c002800121221c940128205000600341d9854b0a0e011436780e7048e002c00a80fd01a21cf421180308007001400090910e4a000c24190ff002600942b682048027000c00280010e4a150c008c0e91b21000e00080050e4a013407480030a920512001c0050002424439290ff0b4a0132000c005000203ac02590c3002e0e2c01290031d9204f47fd400181ca003c0028011051a000c0098375003201e40004013802e000e0098005222a003c1bb81cf000600447644013851a0044072800f003200042a48ec880030ebc00080128033151c2a18d91009900461468005002204f47ea80191cc207bc0f48fa91f8601bc2a24019802204f40728019002a04f47ff8eed1faa016c002801b208a01446c89219009a3f0c2a3841d2001006e09e8fd51dda3ffc107802f04423ea457884e90d6608a490c8fc309f60adc01940198a92400a008cff3002204042a48ffa80233f4428380e51dd200bc002800f0032151c02480290046364482283771f42004403b82290d65006628380250a95004e7608eb31d8a3b1c75e84ff09e60f6c06b86c90e32062c29c8eab045221d2002c027009e0064074806d00ea001403380210026006c7f58fc30432383c0ed81dd00e61c4403f805503da014c0d7401b809e0064074806d0042004c016807500363f9c03d83b9043200e47d0401b809e0064074806d0042004c016800500ce01d408d83dd1f7e086470781db1f36082c0f6801a80433c7478f811b1e41004e00c80e900da00b40108085002500b67768ee502363ba2010c019000a00b415540138032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29966 : (runProg 6 (evenMask 217) (s29966,get4 s29966 0) p29966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h116 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u115 := (R u124 (R u120 (R u116 Z2659 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2665 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2671 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2672 116) 120) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4251,(R (R Z7799 u44 44) u104 104),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z5132,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2095 45),Z5536,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z3304 120),Z6434,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z164 u8 8),Z4402,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R Z5655 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3542,(R Z6686 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z465,Z4528,Z465,Z465⟩,⟨(R u29 Z1508 29),(R Z5326 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2705,(R Z5791 u103 103),Z2705,Z2705⟩,⟨Z3762,(R Z7056 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4730,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1782,Z5431,Z1782,Z1782⟩,⟨Z3017,(R Z6122 u88 88),Z3017,Z3017⟩,⟨Z4146,(R (R Z7382 u44 44) u64 64),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4292 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R Z5156 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5571,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3335,(R (R Z6492 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u72 Z277 72),Z4435,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1406,Z5249,Z1406,Z1406⟩,⟨(R u109 Z2361 109),(R Z5680 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3619,(R Z6794 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z507 u76 76),(R Z4556 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1555 29),(R Z5347 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2768,Z5845,Z2768,Z2768⟩,⟨Z3824,(R (R Z7145 u44 44) u104 104),Z3824,Z3824⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5073 u84 84),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1841 u52 52),Z5453,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u124 (R u116 Z3083 116) 124),Z6182,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩,⟨Z4167,(R Z7532 u44 44),Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4332 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5186,Z1193,Z1193⟩,⟨Z2189,(R Z5600 u103 103),Z2189,Z2189⟩,⟨Z3385,(R Z6567 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z315,Z4468,Z315,Z315⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5272 u100 100),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z5710 u100 100),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3675,(R (R Z6856 u44 44) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z554,Z4614,Z554,Z554⟩,⟨(R u93 Z1593 93),(R Z5371 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2839 u103 103) u115 115),Z5990,(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩,⟨Z3874,(R (R Z7231 u44 44) u88 88),Z3874,Z3874⟩⟩,⟨⟨Z926,Z5091,Z926,Z926⟩,⟨(R Z1946 u46 46),(R Z5482 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6254,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,⟨Z4196,(R Z7598 u44 44),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4370,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1278,Z5210,Z1278,Z1278⟩,⟨Z2237,(R Z5625 u103 103),Z2237,Z2237⟩,⟨Z3488,(R (R Z6602 u44 44) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z352 u103 103),Z4506,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),Z5298,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),Z5732,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3716,(R (R Z6974 u88 88) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4655,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5398 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2953,Z6035,Z2953,Z2953⟩,⟨Z4124,(R Z7313 u44 44),Z4124,Z4124⟩⟩,⟨⟨Z990,Z5109,Z990,Z990⟩,⟨Z1993,Z5516,Z1993,Z1993⟩,⟨Z3259,Z6368,Z3259,Z3259⟩,⟨Z4219,(R (R Z7684 u64 64) u88 88),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4262 u84 84),(R (R Z7826 u44 44) u64 64),(R u1 Z11 1)⟩,⟨Z1105,(R Z5138 u100 100),Z1105,Z1105⟩,⟨(R u109 Z2115 109),(R Z5542 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6448 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4416,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1357 u92 92),Z5235,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2321 109),Z5661,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3550,(R Z6708 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z472 12),Z4532,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1528 93),(R (R Z5330 u84 84) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2742,Z5797,Z2742,Z2742⟩,⟨Z3767,Z7082,Z3767,Z3767⟩⟩,⟨⟨(R u80 Z759 80),Z5058,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u124 Z3028 124),Z6136,(R u124 Z3028 124),(R u124 Z3028 124)⟩,⟨(R Z4151 u100 100),(R Z7494 u44 44),(R Z4151 u100 100),(R Z4151 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4306 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨Z2171,Z5580,Z2171,Z2171⟩,⟨Z3351,(R Z6538 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u72 Z285 72),Z4443,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1410 u92 92),Z5256,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2365 109),(R Z5686 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3635,(R Z6810 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z511 u76 76),(R Z4568 u100 100),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5353 u84 84) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2780,Z5856,Z2780,Z2780⟩,⟨Z3843,(R Z7169 u64 64),Z3843,Z3843⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5077 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1886 45),Z5457,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6198,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩,⟨Z4172,(R (R Z7539 u44 44) u104 104),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4337 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),(R Z5195 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨Z3451,(R Z6573 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z320,Z4472,Z320,Z320⟩,⟨(R u29 Z1472 29),Z5278,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2474 80),(R Z5716 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3689,(R (R Z6868 u44 44) u64 64),Z3689,Z3689⟩⟩,⟨⟨Z558,Z4619,Z558,Z558⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5376 u84 84) u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u120 (R u116 Z2877 116) 120),(R Z6000 u104 104),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,⟨Z3879,(R Z7256 u64 64),Z3879,Z3879⟩⟩,⟨⟨(R Z934 u114 114),Z5095,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1957,Z5493,Z1957,Z1957⟩,⟨Z3196,(R Z6268 u44 44),Z3196,Z3196⟩,⟨Z4202,(R Z7616 u44 44),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4379,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5215,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,(R Z5631 u103 103),Z2241,Z2241⟩,⟨Z3495,(R Z6614 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4511,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),Z5738,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3724,(R Z7002 u44 44),Z3724,Z3724⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4671,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1730,(R Z5410 u84 84),Z1730,Z1730⟩,⟨(R Z2970 u60 60),Z6062,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4130,Z7328,Z4130,Z4130⟩⟩,⟨⟨Z995,Z5115,Z995,Z995⟩,⟨(R Z2001 u47 47),(R Z5522 u100 100),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 Z3291 124),(R Z6397 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩,⟨(R Z4224 u103 103),(R Z7740 u64 64),(R Z4224 u103 103),(R Z4224 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4270 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5142,Z1114,Z1114⟩,⟨(R u109 Z2128 109),Z5552,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3320,(R (R Z6462 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z256,Z4424,Z256,Z256⟩,⟨(R u28 Z1364 28),(R Z5239 u103 103),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2325 109),(R Z5667 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3589,Z6754,Z3589,Z3589⟩⟩,⟨⟨Z491,Z4536,Z491,Z491⟩,⟨(R u93 Z1532 93),(R Z5335 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2753,Z5806,Z2753,Z2753⟩,⟨Z3811,Z7091,Z3811,Z3811⟩⟩,⟨⟨(R u80 Z807 80),Z5062,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5442,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u124 Z3035 124),Z6150,(R u124 Z3035 124),(R u124 Z3035 124)⟩,⟨Z4156,(R Z7503 u88 88),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4313,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R Z5167 u103 103),Z1155,Z1155⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨Z3359,(R Z6543 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z289 72),Z4450,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 Z1415 28),(R Z5260 u103 103),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2420 109),Z5693,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3645,(R (R Z6821 u88 88) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z517 12),(R Z4588 u100 100),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1569 29),(R Z5358 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2802,Z5954,Z2802,Z2802⟩,⟨Z3852,(R Z7180 u104 104),Z3852,Z3852⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5081 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1925,Z5463,Z1925,Z1925⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6218,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨Z4186,(R Z7550 u44 44),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,(R Z5199 u84 84),Z1206,Z1206⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5612 u100 100),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3456,Z6584,Z3456,Z3456⟩⟩,⟨⟨(R Z324 u8 8),(R Z4484 u103 103),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1484 93),Z5284,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z5720,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3697,(R Z6905 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R Z562 u76 76),(R Z4631 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1659,(R (R Z5382 u84 84) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2901 49),Z6010,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3884,(R Z7268 u104 104),Z3884,Z3884⟩⟩,⟨⟨Z959,Z5101,Z959,Z959⟩,⟨(R Z1972 u104 104),Z5501,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3208,Z6288,Z3208,Z3208⟩,⟨Z4207,(R (R Z7653 u44 44) u88 88),Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4385,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1310 28),Z5221,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u124 Z2280 124),Z5638,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3501,(R (R Z6628 u64 64) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z415 1),Z4517,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R Z5316 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2586 49),Z5746,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3738,(R (R Z7015 u64 64) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4688,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1737,Z5419,Z1737,Z1737⟩,⟨Z2979,(R Z6074 u44 44),Z2979,Z2979⟩,⟨Z4136,(R (R Z7342 u64 64) u88 88),Z4136,Z4136⟩⟩,⟨⟨(R u28 Z1003 28),(R Z5119 u103 103),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2035,Z5526,Z2035,Z2035⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6404 u88 88),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩,⟨Z4231,(R (R Z7753 u44 44) u64 64),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4280 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z5149 u100 100) u103 103),Z1138,Z1138⟩,⟨Z2145,Z5558,Z2145,Z2145⟩,⟨Z3327,(R Z6478 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z270 u8 8),(R Z4430 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1370 28),Z5245,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2357 109),Z5674,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3613,(R Z6763 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z503,Z4548,Z503,Z503⟩,⟨(R u93 Z1536 93),(R Z5341 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2757 u56 56),(R Z5827 u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3818,(R (R Z7111 u44 44) u88 88),Z3818,Z3818⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5067,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨(R Z3051 u115 115),Z6170,(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4162,Z7522,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4325,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1170,Z5173,Z1170,Z1170⟩,⟨Z2185,Z5596,Z2185,Z2185⟩,⟨Z3378,Z6554,Z3378,Z3378⟩⟩,⟨⟨Z293,Z4463,Z293,Z293⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5266,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2435,Z5701,Z2435,Z2435⟩,⟨Z3653,(R Z6847 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z531,Z4596,Z531,Z531⟩,⟨(R u93 Z1583 93),(R Z5364 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2810 u56 56),Z5976,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3861,Z7202,Z3861,Z3861⟩⟩,⟨⟨Z904,(R Z5087 u84 84),Z904,Z904⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6242,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,⟨(R Z4190 u84 84),(R (R Z7571 u44 44) u88 88),(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4366,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5206 u84 84),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2223,Z5619,Z2223,Z2223⟩,⟨Z3463,Z6594,Z3463,Z3463⟩⟩,⟨⟨(R u72 Z332 72),Z4494,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1488 93),Z5292,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),(R Z5726 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3706,(R Z6947 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4647 u103 103),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5391 u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2921 113),(R Z6026 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3930,Z7307,Z3930,Z3930⟩⟩,⟨⟨(R (R Z984 u84 84) u115 115),(R Z5105 u100 100),(R (R Z984 u84 84) u115 115),(R (R Z984 u84 84) u115 115)⟩,⟨(R Z1976 u104 104),(R Z5511 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6350,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,⟨Z4212,(R (R (R Z7666 u64 64) u88 88) u104 104),Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u103 103),Z141,Z141⟩,⟨(R u28 Z1323 28),(R Z5225 u100 100),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2313 109),Z5646,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3528,(R (R Z6652 u44 44) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z446 65),(R Z4523 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1504 29),(R Z5320 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2590 49),(R (R Z5766 u100 100) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3758,Z7039,Z3758,Z3758⟩⟩,⟨⟨Z722,Z4703,Z722,Z722⟩,⟨(R (R Z1762 u100 100) u114 114),Z5424,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2991,(R Z6098 u64 64),Z2991,Z2991⟩,⟨Z4140,(R Z7363 u44 44),Z4140,Z4140⟩⟩,⟨⟨(R u93 Z1070 93),Z5126,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2083,(R Z5532 u100 100),Z2083,Z2083⟩,⟨(R u120 Z3299 120),(R Z6418 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩,⟨Z4246,(R Z7778 u44 44),Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4254 u84 84),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u1 Z4 1)⟩,⟨Z1095,Z5133,Z1095,Z1095⟩,⟨(R u45 Z2096 45),Z5537,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z3305 120),Z6438,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4403,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1354 u92 92),Z5230,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2318 109),Z5656,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3545,(R Z6688 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z466,Z4529,Z466,Z466⟩,⟨(R u29 Z1509 29),(R Z5327 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2708 113),(R Z5794 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3763,Z7059,Z3763,Z3763⟩⟩,⟨⟨(R Z750 u47 47),Z4731,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1783,Z5432,Z1783,Z1783⟩,⟨Z3018,Z6130,Z3018,Z3018⟩,⟨Z4147,(R Z7489 u88 88),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4294 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R Z5157 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5572,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3337,Z6533,Z3337,Z3337⟩⟩,⟨⟨Z281,Z4436,Z281,Z281⟩,⟨(R Z1407 u92 92),(R Z5250 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2362 109),(R Z5681 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3620,(R Z6799 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4560 u100 100) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1556 29),(R Z5350 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u120 Z2774 120),Z5846,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3825,(R (R Z7151 u64 64) u104 104),Z3825,Z3825⟩⟩,⟨⟨Z830,(R Z5074 u84 84),Z830,Z830⟩,⟨Z1871,(R Z5454 u100 100),Z1871,Z1871⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6184,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩,⟨Z4168,Z7534,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4333,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),Z5192,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2203,Z5601,Z2203,Z2203⟩,⟨Z3390,(R Z6568 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z317,Z4469,Z317,Z317⟩,⟨(R u29 Z1468 29),(R Z5275 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5711 u100 100),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3680,(R (R Z6862 u64 64) u104 104),Z3680,Z3680⟩⟩,⟨⟨Z555,Z4615,Z555,Z555⟩,⟨(R u93 Z1594 93),(R Z5372 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 (R u116 Z2867 116) 120),Z5992,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,⟨Z3875,Z7248,Z3875,Z3875⟩⟩,⟨⟨(R (R Z931 u84 84) u114 114),(R Z5092 u100 100),(R (R Z931 u84 84) u114 114),(R (R Z931 u84 84) u114 114)⟩,⟨(R Z1948 u46 46),(R Z5483 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z3180 u64 64),Z6258,(R Z3180 u64 64),(R Z3180 u64 64)⟩,⟨Z4198,(R (R Z7605 u44 44) u104 104),Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4374,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,(R Z5626 u103 103),Z2238,Z2238⟩,⟨Z3489,(R (R Z6604 u44 44) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u72 Z380 72),Z4507,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1493 93),Z5301,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z5733,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3718,(R (R Z6975 u44 44) u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4667,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R Z5403 u84 84),Z1712,Z1712⟩,⟨Z2963,Z6046,Z2963,Z2963⟩,⟨(R Z4125 u84 84),(R Z7319 u64 64),(R Z4125 u84 84),(R Z4125 u84 84)⟩⟩,⟨⟨(R u28 Z991 28),Z5110,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1996,Z5519,Z1996,Z1996⟩,⟨Z3260,(R Z6374 u44 44),Z3260,Z3260⟩,⟨Z4220,(R (R Z7687 u64 64) u88 88),Z4220,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4264 u84 84),(R (R Z7829 u44 44) u64 64),(R u1 Z16 1)⟩,⟨Z1107,Z5139,Z1107,Z1107⟩,⟨(R u109 Z2116 109),(R (R Z5543 u100 100) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3317,(R Z6454 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z244,Z4418,Z244,Z244⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z5662,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3551,(R Z6712 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u12 Z475 12),Z4533,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1529 93),(R Z5331 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2743,Z5800,Z2743,Z2743⟩,⟨Z3771,Z7085,Z3771,Z3771⟩⟩,⟨⟨Z776,Z5059,Z776,Z776⟩,⟨(R (R (R Z1812 u100 100) u103 103) u115 115),Z5437,(R (R (R Z1812 u100 100) u103 103) u115 115),(R (R (R Z1812 u100 100) u103 103) u115 115)⟩,⟨(R u124 Z3029 124),(R Z6138 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩,⟨(R Z4152 u100 100),Z7497,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4308 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1149,Z5164,Z1149,Z1149⟩,⟨Z2175,Z5586,Z2175,Z2175⟩,⟨Z3352,(R Z6540 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u72 Z286 72),Z4445,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1411 u92 92),Z5257,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2409 109),Z5687,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3639,(R Z6811 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z512,(R Z4572 u100 100),Z512,Z512⟩,⟨(R u29 Z1566 29),(R Z5354 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2785 u114 114),Z5862,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3845,Z7175,Z3845,Z3845⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5078 u84 84) u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1905 109),Z5458,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z6202 u104 104),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩,⟨Z4182,(R (R Z7545 u64 64) u104 104),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),(R Z5196 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5607,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3452,(R Z6574 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R Z321 u8 8),(R Z4476 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1475 29),Z5279,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u80 Z2477 80),(R Z5717 u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3690,(R Z6877 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R Z559 u76 76),Z4620,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1642 80),(R (R Z5377 u84 84) u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6001 u44 44),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨Z3880,(R Z7257 u104 104),Z3880,Z3880⟩⟩,⟨⟨Z941,Z5096,Z941,Z941⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨Z3205,Z6274,Z3205,Z3205⟩,⟨Z4203,(R (R Z7617 u44 44) u64 64),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4380,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2269,Z5632,Z2269,Z2269⟩,⟨Z3496,(R Z6616 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4514 u100 100),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z5741,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3733,(R Z7008 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4672,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R Z5411 u84 84),Z1734,Z1734⟩,⟨(R u124 Z2973 124),Z6064,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4132,(R Z7331 u64 64),Z4132,Z4132⟩⟩,⟨⟨(R u28 Z997 28),Z5116,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z2003 u47 47),Z5523,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z3292 120),(R Z6398 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩,⟨Z4226,(R (R Z7741 u44 44) u104 104),Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4271 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z5143,Z1116,Z1116⟩,⟨Z2133,Z5553,Z2133,Z2133⟩,⟨Z3321,(R (R Z6464 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z265,Z4425,Z265,Z265⟩,⟨(R u28 Z1365 28),Z5240,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2326 109),(R Z5671 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3591,Z6755,Z3591,Z3591⟩⟩,⟨⟨Z492,Z4545,Z492,Z492⟩,⟨(R u93 Z1533 93),(R Z5338 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2754,Z5810,Z2754,Z2754⟩,⟨Z3813,(R Z7094 u64 64),Z3813,Z3813⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5064,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1817 u103 103) u115 115),Z5443,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨Z3037,Z6154,Z3037,Z3037⟩,⟨(R Z4158 u103 103),(R (R Z7505 u44 44) u88 88),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,(R Z5170 u103 103),Z1158,Z1158⟩,⟨Z2182,(R Z5590 u103 103),Z2182,Z2182⟩,⟨Z3372,(R Z6544 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z290,Z4451,Z290,Z290⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5261,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2421 109),Z5696,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3649,(R (R Z6822 u44 44) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z518 12),(R Z4592 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1580 93),(R Z5361 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2804,Z5958,Z2804,Z2804⟩,⟨Z3854,(R Z7181 u44 44),Z3854,Z3854⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5082 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1931,(R Z5464 u100 100),Z1931,Z1931⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6222,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨Z4187,(R (R Z7551 u44 44) u64 64),Z4187,Z4187⟩⟩⟩,⟨⟨⟨Z88,Z4351,Z88,Z88⟩,⟨Z1212,(R Z5201 u84 84),Z1212,Z1212⟩,⟨(R Z2215 u47 47),(R Z5615 u100 100),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3458,Z6586,Z3458,Z3458⟩⟩,⟨⟨(R Z325 u8 8),Z4486,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1485 93),(R Z5286 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),Z5723,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3699,(R Z6910 u44 44),Z3699,Z3699⟩⟩,⟨⟨(R Z563 u76 76),(R Z4642 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2902 49),Z6014,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3885,(R Z7269 u104 104),Z3885,Z3885⟩⟩,⟨⟨Z960,Z5102,Z960,Z960⟩,⟨(R Z1973 u104 104),Z5502,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3209,(R Z6289 u64 64),Z3209,Z3209⟩,⟨Z4208,(R (R Z7659 u64 64) u88 88),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4386,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1316,Z5222,Z1316,Z1316⟩,⟨(R (R Z2290 u76 76) u100 100),Z5641,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3505,(R Z6634 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),(R (R Z5317 u84 84) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2587 49),Z5752,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3739,(R Z7017 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4691,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1756,Z5420,Z1756,Z1756⟩,⟨(R u124 Z2984 124),Z6082,(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4137,(R Z7355 u44 44),Z4137,Z4137⟩⟩,⟨⟨(R u28 Z1006 28),Z5121,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨(R u124 Z3296 124),Z6410,(R u124 Z3296 124),(R u124 Z3296 124)⟩,⟨Z4232,(R (R Z7769 u44 44) u104 104),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4282 u84 84) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z5150 u100 100),Z1140,Z1140⟩,⟨Z2146,(R Z5559 u103 103),Z2146,Z2146⟩,⟨Z3328,(R Z6480 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z273 u8 8),(R Z4432 u100 100),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1375,Z5246,Z1375,Z1375⟩,⟨(R u109 Z2358 109),Z5675,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3614,Z6766,Z3614,Z3614⟩⟩,⟨⟨Z504,Z4550,Z504,Z504⟩,⟨Z1552,(R Z5343 u84 84),Z1552,Z1552⟩,⟨(R u120 Z2762 120),(R Z5830 u103 103),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3821,(R (R Z7117 u64 64) u88 88),Z3821,Z3821⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5068,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1831,Z5448,Z1831,Z1831⟩,⟨(R u124 Z3079 124),Z6171,(R u124 Z3079 124),(R u124 Z3079 124)⟩,⟨Z4163,(R Z7524 u44 44),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,Z5181,Z1172,Z1172⟩,⟨Z2186,Z5597,Z2186,Z2186⟩,⟨Z3380,Z6556,Z3380,Z3380⟩⟩,⟨⟨Z298,Z4464,Z298,Z298⟩,⟨(R u28 Z1424 28),Z5267,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z5707,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3656,(R Z6848 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z538,Z4599,Z538,Z538⟩,⟨(R u93 Z1590 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2815 120),Z5978,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3866,Z7206,Z3866,Z3866⟩⟩,⟨⟨Z906,Z5088,Z906,Z906⟩,⟨Z1940,Z5479,Z1940,Z1940⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6244,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨(R Z4192 u84 84),(R Z7575 u88 88),(R Z4192 u84 84),(R Z4192 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4367,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5207 u84 84),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2224,Z5620,Z2224,Z2224⟩,⟨Z3464,(R Z6598 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u72 Z334 72),Z4495,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1489 93),Z5293,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2502 49),(R Z5727 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3707,Z6950,Z3707,Z3707⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4648 u103 103),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5392 u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2942,(R Z6028 u64 64),Z2942,Z2942⟩,⟨(R Z3934 u100 100),(R Z7308 u88 88),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩,⟨⟨(R (R Z985 u84 84) u115 115),Z5106,(R (R Z985 u84 84) u115 115),(R (R Z985 u84 84) u115 115)⟩,⟨Z1983,Z5512,Z1983,Z1983⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6354 u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,⟨(R Z4215 u100 100),(R (R Z7668 u44 44) u88 88),(R Z4215 u100 100),(R Z4215 u100 100)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4394,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1327,Z5226,Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z5652,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3531,Z6676,Z3531,Z3531⟩⟩,⟨⟨Z455,(R Z4524 u103 103),Z455,Z455⟩,⟨(R u29 Z1505 29),(R Z5321 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2591 49),(R Z5778 u100 100),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3759,(R Z7045 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨(R Z1763 u114 114),Z5426,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2999,Z6102,Z2999,Z2999⟩,⟨Z4142,(R Z7369 u64 64),Z4142,Z4142⟩⟩,⟨⟨(R u93 Z1076 93),Z5127,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),Z5533,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6420 u104 104),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩,⟨Z4247,(R (R Z7781 u44 44) u64 64),Z4247,Z4247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4256 u84 84),(R (R Z7811 u64 64) u104 104),(R u1 Z7 1)⟩,⟨Z1096,Z5136,Z1096,Z1096⟩,⟨Z2107,Z5540,Z2107,Z2107⟩,⟨Z3306,(R Z6445 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u1 Z195 1),Z4414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1355 u92 92),Z5233,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2319 109),Z5657,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3546,Z6690,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z470 12),Z4530,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1510 29),(R Z5328 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2731,(R Z5795 u103 103),Z2731,Z2731⟩,⟨Z3764,(R Z7060 u104 104),Z3764,Z3764⟩⟩,⟨⟨(R u80 Z755 80),Z4732,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1788,Z5434,Z1788,Z1788⟩,⟨(R Z3023 u60 60),Z6132,(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨Z4148,Z7491,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4295 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5159,Z1146,Z1146⟩,⟨(R (R Z2162 u44 44) u46 46),Z5575,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3339,Z6534,Z3339,Z3339⟩⟩,⟨⟨Z282,(R Z4440 u103 103),Z282,Z282⟩,⟨(R Z1408 u92 92),Z5252,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2363 109),(R Z5682 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3632,Z6803,Z3632,Z3632⟩⟩,⟨⟨(R Z509 u76 76),(R Z4563 u100 100),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1557 29),(R Z5351 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u120 Z2775 120),Z5852,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3830,(R Z7154 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1873 45),Z5455,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u124 (R u116 Z3089 116) 124),Z6193,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩,⟨Z4170,Z7535,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),(R Z5193 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2204,Z5602,Z2204,Z2204⟩,⟨Z3430,(R Z6570 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z318,Z4470,Z318,Z318⟩,⟨(R u29 Z1470 29),(R Z5276 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2468 80),(R Z5712 u100 100),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3682,(R Z6864 u44 44),Z3682,Z3682⟩⟩,⟨⟨Z556,Z4616,Z556,Z556⟩,⟨(R u93 Z1595 93),(R (R (R Z5374 u84 84) u100 100) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2868 120),Z5994,(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3876,(R Z7249 u104 104),Z3876,Z3876⟩⟩,⟨⟨(R (R Z932 u84 84) u114 114),Z5093,(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨(R Z1949 u46 46),(R Z5486 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6262 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,⟨Z4199,(R (R Z7611 u64 64) u104 104),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4377,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,(R Z5627 u103 103),Z2239,Z2239⟩,⟨Z3491,(R Z6610 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4508,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1494 93),Z5302,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),Z5736,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3719,(R Z6994 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4668,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1723,(R Z5406 u84 84),Z1723,Z1723⟩,⟨Z2964,Z6050,Z2964,Z2964⟩,⟨(R Z4126 u84 84),(R Z7320 u88 88),(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩,⟨⟨Z992,Z5113,Z992,Z992⟩,⟨(R Z1998 u47 47),Z5520,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3261,Z6382,Z3261,Z3261⟩,⟨(R Z4222 u103 103),(R Z7733 u104 104),(R Z4222 u103 103),(R Z4222 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4266 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z5140 u103 103),Z1108,Z1108⟩,⟨(R u109 Z2121 109),(R Z5549 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3318,(R Z6456 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z247,Z4419,Z247,Z247⟩,⟨(R Z1359 u92 92),(R Z5237 u100 100),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5664 u100 100) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3555,(R Z6740 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z476,Z4534,Z476,Z476⟩,⟨(R u93 Z1530 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2751,Z5801,Z2751,Z2751⟩,⟨Z3773,Z7086,Z3773,Z3773⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5060,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5438,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 Z3031 124),(R Z6140 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩,⟨Z4154,Z7498,Z4154,Z4154⟩⟩⟩,⟨⟨⟨Z35,(R Z4310 u84 84),Z35,Z35⟩,⟨Z1152,(R Z5165 u103 103),Z1152,Z1152⟩,⟨Z2176,Z5587,Z2176,Z2176⟩,⟨Z3353,(R Z6541 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u72 Z287 72),Z4446,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1412,(R Z5258 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2411 109),Z5688,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3641,Z6815,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z513 12),(R Z4584 u100 100),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1567 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2787,Z5868,Z2787,Z2787⟩,⟨Z3847,(R Z7176 u88 88),Z3847,Z3847⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5079 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),Z5459,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6206 u44 44),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩,⟨Z4183,(R Z7547 u44 44),Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4343,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1202,(R Z5197 u84 84),Z1202,Z1202⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z5609 u100 100) u103 103),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3454,(R Z6576 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R Z322 u8 8),Z4477,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1476 29),Z5280,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2480 80),Z5718,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3691,Z6901,Z3691,Z3691⟩⟩,⟨⟨(R Z560 u76 76),(R Z4624 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1648 80),(R (R Z5380 u84 84) u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2893,(R Z6002 u44 44),Z2893,Z2893⟩,⟨Z3881,(R Z7258 u44 44),Z3881,Z3881⟩⟩,⟨⟨Z946,Z5097,Z946,Z946⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨Z3206,Z6278,Z3206,Z3206⟩,⟨Z4204,(R Z7629 u64 64),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4382 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2271 124),Z5633,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3498,(R Z6618 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z408 1),(R Z4515 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z5313 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),Z5742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3735,(R (R Z7009 u44 44) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z671,Z4675,Z671,Z671⟩,⟨Z1735,(R Z5417 u84 84),Z1735,Z1735⟩,⟨(R u124 Z2975 124),Z6066,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4134,(R (R Z7336 u44 44) u88 88),Z4134,Z4134⟩⟩,⟨⟨(R u28 Z1000 28),(R Z5117 u100 100),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2031,(R Z5524 u103 103),Z2031,Z2031⟩,⟨Z3293,(R Z6400 u64 64),Z3293,Z3293⟩,⟨Z4227,(R (R Z7747 u64 64) u104 104),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4276 u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z5146,Z1117,Z1117⟩,⟨Z2136,Z5554,Z2136,Z2136⟩,⟨Z3323,(R (R Z6466 u44 44) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z267,Z4426,Z267,Z267⟩,⟨(R u28 Z1368 28),Z5241,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2328 109),(R Z5672 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3595,(R Z6756 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z495,Z4546,Z495,Z495⟩,⟨(R u93 Z1534 93),(R Z5339 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2755 u56 56),(R Z5821 u103 103),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3816,(R Z7100 u44 44),Z3816,Z3816⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5065 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1819,Z5445,Z1819,Z1819⟩,⟨Z3038,Z6156,Z3038,Z3038⟩,⟨(R Z4159 u103 103),(R Z7509 u88 88),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1164,(R Z5171 u103 103),Z1164,Z1164⟩,⟨Z2183,Z5592,Z2183,Z2183⟩,⟨Z3373,Z6550,Z3373,Z3373⟩⟩,⟨⟨Z291,Z4452,Z291,Z291⟩,⟨(R u28 Z1418 28),Z5262,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2424 109),Z5697,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3651,(R Z6826 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z519 12),Z4594,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1581 93),(R Z5362 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2805,Z5966,Z2805,Z2805⟩,⟨Z3855,Z7183,Z3855,Z3855⟩⟩,⟨⟨Z883,(R Z5083 u84 84),Z883,Z883⟩,⟨Z1934,(R (R Z5465 u100 100) u103 103),Z1934,Z1934⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6232 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,⟨Z4188,(R Z7568 u88 88),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4362,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1223 u56 56),(R Z5202 u84 84),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2219,(R Z5616 u100 100),Z2219,Z2219⟩,⟨Z3460,Z6588,Z3460,Z3460⟩⟩,⟨⟨(R u72 Z329 72),Z4487,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1486 93),(R Z5290 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),Z5724,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3703,Z6918,Z3703,Z3703⟩⟩,⟨⟨(R u12 Z567 12),(R Z4643 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2907 49),Z6016,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3886,(R (R Z7271 u64 64) u104 104),Z3886,Z3886⟩⟩,⟨⟨Z962,Z5103,Z962,Z962⟩,⟨(R Z1974 u104 104),Z5509,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3211,(R Z6291 u64 64),Z3211,Z3211⟩,⟨Z4210,(R (R (R Z7660 u44 44) u88 88) u104 104),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4388,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1321 28),Z5223,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2306 45),Z5642,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3506,(R (R Z6650 u44 44) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z5318 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2588 49),(R (R Z5753 u100 100) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3741,(R (R Z7021 u44 44) u64 64),Z3741,Z3741⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4692,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5422,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u124 Z2985 124),Z6086,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4138,(R Z7361 u64 64),Z4138,Z4138⟩⟩,⟨⟨(R u29 Z1044 29),Z5122,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5530,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z3297 124),Z6412,(R u124 Z3297 124),(R u124 Z3297 124)⟩,⟨Z4234,(R (R Z7775 u64 64) u104 104),Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4284 u84 84) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R Z5152 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,(R Z5564 u103 103),Z2156,Z2156⟩,⟨Z3331,(R (R Z6489 u64 64) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u72 Z275 72),Z4433,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨(R u109 Z2359 109),Z5678,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3615,(R Z6772 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z505,Z4551,Z505,Z505⟩,⟨Z1553,(R Z5345 u84 84),Z1553,Z1553⟩,⟨(R u120 Z2763 120),(R Z5837 u103 103),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3822,(R Z7130 u44 44),Z3822,Z3822⟩⟩,⟨⟨(R u80 Z819 80),Z5071,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5449,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u124 (R u116 Z3080 116) 124),Z6172,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩,⟨Z4164,Z7529,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1174,Z5182,Z1174,Z1174⟩,⟨Z2187,(R Z5598 u100 100),Z2187,Z2187⟩,⟨Z3382,Z6562,Z3382,Z3382⟩⟩,⟨⟨Z300,Z4466,Z300,Z300⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5268 u100 100),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z5708 u100 100),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3671,(R Z6849 u44 44),Z3671,Z3671⟩⟩,⟨⟨Z550,Z4600,Z550,Z550⟩,⟨(R u93 Z1591 93),(R Z5367 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2817 120),(R Z5982 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3868,(R Z7208 u44 44),Z3868,Z3868⟩⟩,⟨⟨Z907,Z5089,Z907,Z907⟩,⟨Z1943,Z5480,Z1943,Z1943⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6246 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨Z4194,(R (R Z7577 u64 64) u88 88),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4368,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨Z2235,Z5623,Z2235,Z2235⟩,⟨Z3465,(R Z6599 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z340,Z4496,Z340,Z340⟩,⟨(R u93 Z1490 93),Z5296,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R Z5730 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3708,(R Z6952 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4651,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5395 u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2946,Z6030,Z2946,Z2946⟩,⟨Z4122,Z7310,Z4122,Z4122⟩⟩,⟨⟨(R (R Z986 u84 84) u115 115),(R Z5107 u103 103),(R (R Z986 u84 84) u115 115),(R (R Z986 u84 84) u115 115)⟩,⟨Z1984,Z5514,Z1984,Z1984⟩,⟨(R Z3237 u47 47),Z6362,(R Z3237 u47 47),(R Z3237 u47 47)⟩,⟨(R Z4216 u100 100),(R (R Z7669 u44 44) u88 88),(R Z4216 u100 100),(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4396,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1341,(R Z5227 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R Z5653 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3536,Z6678,Z3536,Z3536⟩⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R u29 Z1506 29),(R Z5322 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2681,(R Z5782 u100 100),Z2681,Z2681⟩,⟨Z3760,Z7054,Z3760,Z3760⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4706,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨Z3011,Z6114,Z3011,Z3011⟩,⟨Z4143,(R (R Z7370 u44 44) u104 104),Z4143,Z4143⟩⟩,⟨⟨(R u93 Z1077 93),Z5129,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2089 45),(R Z5534 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3302 124),(R Z6422 u44 44),(R u124 Z3302 124),(R u124 Z3302 124)⟩,⟨Z4248,(R Z7795 u64 64),Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4258 u84 84),(R (R Z7814 u64 64) u104 104),(R u1 Z8 1)⟩,⟨Z1099,Z5137,Z1099,Z1099⟩,⟨(R u109 Z2110 109),Z5541,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6446 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4415,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1356 u92 92),Z5234,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2320 109),Z5658,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3547,(R Z6700 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z471 12),Z4531,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1527 93),(R Z5329 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2734,Z5796,Z2734,Z2734⟩,⟨Z3765,Z7064,Z3765,Z3765⟩⟩,⟨⟨(R u80 Z757 80),(R Z5057 u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,(R Z5435 u103 103),Z1789,Z1789⟩,⟨(R u124 Z3026 124),Z6134,(R u124 Z3026 124),(R u124 Z3026 124)⟩,⟨(R Z4150 u100 100),Z7492,(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4296 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),Z5160,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,Z5579,Z2166,Z2166⟩,⟨Z3341,Z6536,Z3341,Z3341⟩⟩,⟨⟨(R u72 Z284 72),Z4442,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1409 u92 92),Z5253,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2364 109),(R Z5685 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3633,Z6808,Z3633,Z3633⟩⟩,⟨⟨Z510,(R Z4564 u100 100),Z510,Z510⟩,⟨(R u29 Z1564 29),(R Z5352 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 Z2776 120),Z5855,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3842,(R (R Z7157 u44 44) u64 64),Z3842,Z3842⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5076 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1885 45),(R Z5456 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u124 Z3090 124),Z6194,(R u124 Z3090 124),(R u124 Z3090 124)⟩,⟨Z4171,(R Z7538 u64 64),Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4336,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),(R Z5194 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2205,Z5603,Z2205,Z2205⟩,⟨Z3434,(R Z6572 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z319,Z4471,Z319,Z319⟩,⟨(R u29 Z1471 29),(R Z5277 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u80 Z2471 80),(R Z5715 u100 100),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3684,(R Z6865 u44 44),Z3684,Z3684⟩⟩,⟨⟨Z557,Z4618,Z557,Z557⟩,⟨Z1606,(R (R Z5375 u84 84) u100 100),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z5998 u104 104),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,⟨Z3878,(R Z7250 u44 44),Z3878,Z3878⟩⟩,⟨⟨(R (R Z933 u84 84) u114 114),(R Z5094 u103 103),(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨Z1956,(R Z5487 u103 103),Z1956,Z1956⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6266 u44 44),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,⟨Z4201,(R Z7614 u44 44),Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4378,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,(R Z5630 u103 103),Z2240,Z2240⟩,⟨Z3493,(R Z6612 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4510,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1495 93),Z5305,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),Z5737,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3722,(R Z7000 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4670,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1729,(R Z5407 u84 84),Z1729,Z1729⟩,⟨Z2965,(R Z6054 u88 88),Z2965,Z2965⟩,⟨(R Z4128 u84 84),(R Z7325 u44 44),(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩,⟨⟨(R u28 Z994 28),Z5114,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1999 u47 47),Z5521,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3263,Z6386,Z3263,Z3263⟩,⟨(R Z4223 u103 103),(R Z7734 u44 44),(R Z4223 u103 103),(R Z4223 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4268 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z5141,Z1111,Z1111⟩,⟨(R u109 Z2122 109),(R Z5551 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3319,(R Z6458 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z255,Z4422,Z255,Z255⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z5666 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3559,Z6750,Z3559,Z3559⟩⟩,⟨⟨Z478,Z4535,Z478,Z478⟩,⟨(R u93 Z1531 93),(R Z5334 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2752,Z5805,Z2752,Z2752⟩,⟨Z3808,(R Z7088 u44 44),Z3808,Z3808⟩⟩,⟨⟨(R u80 Z806 80),Z5061,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),Z5441,(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u124 Z3032 124),(R Z6142 u44 44),(R u124 Z3032 124),(R u124 Z3032 124)⟩,⟨Z4155,(R Z7500 u64 64),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4312 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,(R Z5166 u103 103),Z1154,Z1154⟩,⟨Z2177,(R Z5588 u100 100),Z2177,Z2177⟩,⟨Z3357,(R Z6542 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u72 Z288 72),Z4447,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u28 Z1414 28),Z5259,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2412 109),Z5691,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3642,(R Z6819 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z515 12),(R Z4587 u100 100),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1568 29),(R Z5357 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2801,Z5875,Z2801,Z2801⟩,⟨Z3850,Z7178,Z3850,Z3850⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5080 u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨Z3105,Z6214,Z3105,Z3105⟩,⟨Z4184,(R Z7548 u44 44),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4344,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R (R Z5198 u84 84) u100 100),Z1203,Z1203⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5610 u100 100),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3455,Z6582,Z3455,Z3455⟩⟩,⟨⟨(R Z323 u8 8),Z4478,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1483 29),Z5283,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2482 u104 104),Z5719,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3696,Z6903,Z3696,Z3696⟩⟩,⟨⟨(R Z561 u76 76),(R Z4628 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5381 u84 84) u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2895 49),(R Z6004 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3882,(R (R Z7265 u44 44) u104 104),Z3882,Z3882⟩⟩,⟨⟨Z957,Z5100,Z957,Z957⟩,⟨(R Z1971 u104 104),Z5498,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3207,Z6286,Z3207,Z3207⟩,⟨Z4206,(R (R Z7645 u44 44) u88 88),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4384 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨(R u124 Z2274 124),Z5637,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3500,(R (R Z6626 u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z414 1),(R Z4516 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1499 93),(R Z5314 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),Z5745,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3737,(R Z7011 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R Z692 u16 16),Z4687,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1736,Z5418,Z1736,Z1736⟩,⟨(R u124 Z2976 124),(R Z6070 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4135,(R Z7339 u88 88),Z4135,Z4135⟩⟩,⟨⟨Z1001,Z5118,Z1001,Z1001⟩,⟨Z2032,Z5525,Z2032,Z2032⟩,⟨Z3294,(R Z6402 u88 88),Z3294,Z3294⟩,⟨Z4228,(R Z7749 u44 44),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4278 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z5147,Z1119,Z1119⟩,⟨Z2144,Z5557,Z2144,Z2144⟩,⟨Z3325,(R Z6474 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z268 u8 8),Z4428,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u28 Z1369 28),Z5242,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2356 109),Z5673,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3596,(R Z6757 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z502,Z4547,Z502,Z502⟩,⟨(R u93 Z1535 93),(R Z5340 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2756 u56 56),(R Z5826 u103 103),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3817,(R Z7106 u64 64),Z3817,Z3817⟩⟩,⟨⟨(R u80 Z813 80),Z5066,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1822,(R Z5446 u103 103),Z1822,Z1822⟩,⟨Z3044,(R Z6168 u64 64),Z3044,Z3044⟩,⟨(R Z4160 u103 103),(R (R Z7511 u64 64) u88 88),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z5172,Z1167,Z1167⟩,⟨Z2184,Z5593,Z2184,Z2184⟩,⟨Z3375,Z6552,Z3375,Z3375⟩⟩,⟨⟨Z292,Z4462,Z292,Z292⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5263,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R Z2433 u103 103),Z5700,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3652,(R Z6841 u44 44),Z3652,Z3652⟩⟩,⟨⟨(R u12 Z522 12),Z4595,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1582 93),(R (R Z5363 u84 84) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2807,Z5974,Z2807,Z2807⟩,⟨Z3857,(R Z7187 u64 64),Z3857,Z3857⟩⟩,⟨⟨Z894,(R Z5086 u84 84),Z894,Z894⟩,⟨Z1936,(R Z5473 u103 103),Z1936,Z1936⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6238,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨(R Z4189 u84 84),(R (R Z7570 u88 88) u104 104),(R Z4189 u84 84),(R Z4189 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4364,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5203 u84 84),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2222,(R Z5617 u103 103),Z2222,Z2222⟩,⟨Z3462,Z6590,Z3462,Z3462⟩⟩,⟨⟨(R u72 Z331 72),Z4491,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1487 93),(R Z5291 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2495 49),(R Z5725 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3704,Z6946,Z3704,Z3704⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4644 u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5389 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2913 49),Z6022,(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3927,(R (R Z7277 u44 44) u64 64),Z3927,Z3927⟩⟩,⟨⟨Z979,Z5104,Z979,Z979⟩,⟨Z1975,Z5510,Z1975,Z1975⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6292 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,⟨Z4211,(R (R Z7662 u88 88) u104 104),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4390 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1322 28),Z5224,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z5645,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3525,(R (R Z6651 u44 44) u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z441 65),(R Z4521 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1503 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2589 49),(R Z5760 u100 100),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3756,(R Z7030 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R u80 Z708 80),Z4702,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5423 u103 103),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u124 Z2988 124),Z6090,(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4139,(R Z7362 u104 104),Z4139,Z4139⟩⟩,⟨⟨Z1065,Z5125,Z1065,Z1065⟩,⟨(R (R Z2054 u8 8) u56 56),Z5531,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z3298 120),Z6414,(R u120 Z3298 120),(R u120 Z3298 120)⟩,⟨Z4235,(R Z7777 u44 44),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4290 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R Z5155 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5570,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3333,(R (R Z6490 u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u72 Z276 72),Z4434,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1400,(R Z5248 u100 100),Z1400,Z1400⟩,⟨(R u109 Z2360 109),Z5679,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3618,(R Z6778 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R Z506 u76 76),Z4552,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1554 29),(R Z5346 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u120 Z2764 120),Z5841,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3823,(R Z7138 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5072,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1840 u44 44),Z5452,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z3081 124),Z6178,(R u124 Z3081 124),(R u124 Z3081 124)⟩,⟨Z4166,(R Z7530 u64 64),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4328,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,Z5185,Z1187,Z1187⟩,⟨Z2188,Z5599,Z2188,Z2188⟩,⟨Z3384,(R Z6566 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z314,Z4467,Z314,Z314⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5271 u100 100),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R Z5709 u100 100) u103 103),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3672,(R Z6855 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z551,Z4603,Z551,Z551⟩,⟨(R u93 Z1592 93),(R Z5368 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2822 120),(R Z5984 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3873,(R Z7214 u64 64),Z3873,Z3873⟩⟩,⟨⟨Z908,Z5090,Z908,Z908⟩,⟨(R Z1945 u46 46),(R Z5481 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3158,Z6253,Z3158,Z3158⟩,⟨Z4195,(R Z7590 u44 44),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4369,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z5624,Z2236,Z2236⟩,⟨Z3467,(R Z6600 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z343,Z4505,Z343,Z343⟩,⟨(R u93 Z1491 93),Z5297,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R Z5731 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,Z6957,Z3710,Z3710⟩⟩,⟨⟨Z618,Z4654,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5396 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2952,Z6034,Z2952,Z2952⟩,⟨Z4123,Z7311,Z4123,Z4123⟩⟩,⟨⟨(R Z988 u115 115),Z5108,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1987,Z5515,Z1987,Z1987⟩,⟨Z3258,Z6366,Z3258,Z3258⟩,⟨Z4218,(R (R (R Z7672 u44 44) u64 64) u88 88),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4400,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1350,Z5228,Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z5654,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3540,Z6682,Z3540,Z3540⟩⟩,⟨⟨(R u12 Z460 12),Z4527,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1507 29),(R Z5325 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2682 49),(R Z5789 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3761,Z7055,Z3761,Z3761⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4707,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1770,Z5430,Z1770,Z1770⟩,⟨Z3016,Z6118,Z3016,Z3016⟩,⟨Z4144,(R (R Z7376 u64 64) u104 104),Z4144,Z4144⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5130 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2090 45),Z5535,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3303 124),Z6430,(R u124 Z3303 124),(R u124 Z3303 124)⟩,⟨Z4250,(R (R Z7798 u44 44) u104 104),Z4250,Z4250⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29966 ok29966)
