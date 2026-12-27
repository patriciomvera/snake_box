import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 1071934784022380558) (lf 57349)) (node (lf 15637880997) (lf 1144046257687216240) (lf 15637880997) (lf 15637880997)) (node (lf 5436448781) (lf 8855392014166615818286) (lf 5436448781) (lf 5436448781)) (node (lf 109412288176133265261412394) (lf 85222083919892) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13490004101) (lf 3342691) (lf 1062931982679670806) (lf 13490004101)) (node (lf 62126769446959) (lf 7527172387765978988572) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 8265060179407863906358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 108864000450630) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3557007381) (lf 1008895937332641822) (lf 1062940778772955174) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 86866653610014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 9298122893429356281928) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 8559955857719852957704) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12684861589) (lf 116559171977280) (lf 1071984262045827152) (lf 12684861589)) (node (lf 1441187619047702576) (lf 7896107278036934131756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 698140414741495816) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3547567) (lf 828753600833699860) (lf 1597587)) (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 954862082686713908) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016382146554406048989228) (lf 972859988789911574) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143932939) (lf 3375481) (lf 1098960780235767830) (lf 42333143932939)) (node (lf 16308920467) (lf 7896161312436369653788) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 109956397858880) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 138005219573878) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822230220957683957892) (lf 954857689941966892) (lf 1062958370958917680) (lf 7822230220957683957892)) (node (lf 1564851) (lf 963857187447881758) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 8855446073854818779212) (lf 6510321693) (lf 6510321693)) (node (lf 860249) (lf 7305658325498614562824) (lf 860249) (lf 860249))) (node (node (lf 1302685) (lf 963880277192015907) (lf 1302685) (lf 1302685)) (node (lf 12027736546106405347334) (lf 8855392013067104190508) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7852597349) (lf 1071941932593037320) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 891789697402585100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 7969885233938512265236) (lf 10000375941)) (node (lf 846771849111306380) (lf 7379481341585722294300) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078771784) (lf 1008905279020580916) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007368016167116) (lf 1062939682415673380) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 734173611149213724) (lf 972867685371478052) (lf 112711552835717)) (node (lf 134702591025317) (lf 7527046288075924013086) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 123151745400896) (lf 5973401685) (lf 5973401685)) (node (lf 7852679253) (lf 129752774836304) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532423) (lf 107214061289518) (lf 1044943977549987910) (lf 118208171532423)) (node (lf 4094074909) (lf 9298239963929923944478) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1135039055815114830) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 1098979473275912200) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12148121765) (lf 1135019267223158860) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 819750793988456494) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 1062934733606715404) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 675618012652552206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 738672805482364950) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 9371756723147742019612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7852433491) (lf 900819985864589366) (lf 7852433491) (lf 7852433491)) (node (lf 140203907735783) (lf 1130537658029604902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722761) (lf 1080971123422527516) (lf 1107975676206120996) (lf 9597722761)) (node (lf 11437512784544503578646) (lf 810734799580200990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 1135039055815114816) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 1099008061853302892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 153937533632520) (lf 1135006073083625524) (lf 1062958370958999622) (lf 153937533632520)) (node (lf 8523358271) (lf 819749695416352812) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 9372081014206750490710) (lf 14967038111) (lf 14967038111)) (node (lf 8523849793) (lf 8781623031379431981064) (lf 8523849793) (lf 8523849793))) (node (node (lf 11745419399) (lf 1144030864524427348) (lf 11745419399) (lf 11745419399)) (node (lf 128107668906121) (lf 7527172397661583638574) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 972862741193359374) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 8781397854696597929998) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 6051207677487115059220) (lf 1138821)) (node (lf 127555698213028) (lf 6346391615862070296604) (lf 127555698213028) (lf 127555698213028)) (node (lf 100344827939109294114947084) (lf 9298122879135705120814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1044920335634071572) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3342697) (lf 101165136740374) (lf 1006739467)) (node (lf 1369155863667154990) (lf 8855337961075482624028) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 48934106488855) (lf 963870381587415094) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 12349038672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 1134996726899245086) (lf 8707836071577133973542) (lf 46732801187861)) (node (lf 12416639157) (lf 1080950779504230430) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 9298239987019668127816) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365750) (lf 675614714117668872) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8117414155484147122316) (lf 123156241842240) (lf 8781695132953935151192) (lf 8117414155484147122316)) (node (lf 5704884297) (lf 918828887218683948) (lf 5704884297) (lf 5704884297)) (node (lf 1990887) (lf 137997836484616) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 891794094777827348) (lf 1409359877)) (node (lf 26941055082509) (lf 774704902110019612) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1135006070465888308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 1062934734277804054) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9076770944255903072278) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 9371900838335818137628) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 1080973869248479296) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175169768) (lf 972886381565771846) (lf 16175169768) (lf 16175169768))) (node (node (lf 3691175955) (lf 1080971124496269356) (lf 130849266335792) (lf 3691175955)) (node (lf 1466539) (lf 1144001175227056158) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 9372026965513663807564) (lf 8389369933) (lf 8389369933)) (node (lf 1007731) (lf 101164196954120) (lf 1007731) (lf 1007731))) (node (node (lf 303139) (lf 1144024267454660680) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 8855401020266358947884) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 1107970729612066824) (lf 7315693605) (lf 7315693605)) (node (lf 3211535) (lf 972854491232206860) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1062930883168305172) (lf 1105927)) (node (lf 8707709974640019669132) (lf 8855220867485170778140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7718215763) (lf 7896161325630509187124) (lf 7718215763) (lf 7718215763)) (node (lf 9298226494919463764140) (lf 91269867372582) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789794827) (lf 810737553593761820) (lf 972878685588357156) (lf 43432789794827)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 963886874261880896) (lf 5973401673) (lf 5973401673)) (node (lf 8389566517) (lf 138004682096720) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191810515078) (lf 1008913530592428078) (lf 127555697705040) (lf 963857191810515078)) (node (lf 8389107741) (lf 7527055302971760164908) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 8855401042256591503444) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 8707754990291166740488) (lf 2089087) (lf 2089087))) (node (node (lf 15369412773) (lf 117658683621454) (lf 15369412773) (lf 15369412773)) (node (lf 5973352521) (lf 8264961095818015064110) (lf 5973352521) (lf 5973352521)) (node (lf 7449927751) (lf 698139315632504846) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 6125057700878335901710) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 7969732112650693017622) (lf 11208351879)) (node (lf 131403384971407) (lf 8264961085922410414108) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433429) (lf 963870381587300406) (lf 7852433429) (lf 7852433429)) (node (lf 140203773452463) (lf 16845832240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9530605704) (lf 774708756708950046) (lf 101166210220070) (lf 9530605704)) (node (lf 101717107957911) (lf 9297969747952281223198) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687688) (lf 8855355999663247949896) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1130537662861443182) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 954863187500105782) (lf 8560262136579375169606) (lf 221195)) (node (lf 4228243487) (lf 9297978762848117375020) (lf 4228243487) (lf 4228243487)) (node (lf 6510288977) (lf 9372081028500401651824) (lf 6510288977) (lf 6510288977)) (node (lf 8523751489) (lf 9076861008551869251592) (lf 8523751489) (lf 8523751489))) (node (node (lf 15503515783) (lf 1080981571400237142) (lf 15503515783) (lf 15503515783)) (node (lf 1044953874296258696) (lf 8855337970971087274030) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908841) (lf 1130534357884059662) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 891813890819145742) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 7969669061156398088212) (lf 1138823)) (node (lf 1400875) (lf 7379409283991684235292) (lf 1400875) (lf 1400875)) (node (lf 129756131049612) (lf 9371954891426951331886) (lf 129756131049612) (lf 129756131049612)) (node (lf 1941613) (lf 1098963531162615828) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3309933) (lf 1107986673470193686) (lf 11476770955)) (node (lf 3557187603) (lf 7822338307344378200092) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 8265105215404137693238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194641) (lf 127555697860712) (lf 7584194641) (lf 7584194641))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 127555697705008) (lf 99516339626117)) (node (lf 417835) (lf 9298059819944828796958) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1135019264605536332) (lf 1728667) (lf 1728667)) (node (lf 974965) (lf 8559964864919107715080) (lf 974965) (lf 974965))) (node (node (lf 10551960965571011592206) (lf 138549404860480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1459221260487163908) (lf 8855355984270085161004) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1925315) (lf 1130512367248523272) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7969741114352389636108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 1098959680723877908) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 7822194192156302082076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843434573) (lf 8855337974269622157364) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 90170355744804) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472331) (lf 3441021) (lf 828753601907441700) (lf 13758472331)) (node (lf 11363716799950764670996) (lf 8855446047466539712540) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002144061571270) (lf 954875276826345536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 1071965573368102982) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 819750800632234030) (lf 1062968266563715120) (lf 5838659591)) (node (lf 2056363) (lf 9371900839435329765406) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1144030862041055310) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 1044909887320358920) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 954875282128011340) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 9298167914032467279916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 738675560435449868) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 8560262104693537964044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 8781623037976501747732) (lf 4764803079)) (node (lf 26941189349391) (lf 7379508363183486566428) (lf 26941189349391) (lf 26941189349391)) (node (lf 16309199059) (lf 8265105214304626065460) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 1130512369261789222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105863866925062) (lf 918823944650850332) (lf 7969885242734605287460) (lf 9961593105863866925062)) (node (lf 9002857884217955877012) (lf 7379481342685233922078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 1144030862041055296) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1108004263508508699) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 1144021519413788718) (lf 1044953873154637912) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 9298239993616737894484) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 972852292208951304) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 138551552344142) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 918829986595995694) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 738668409583337486) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 747680006884605974) (lf 13356032135)) (node (lf 855780147877691534) (lf 918820090991345692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1144014369366474806) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788374702) (lf 118757658394672) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 89620801388574) (lf 972878685722574886) (lf 14161191059)) (node (lf 135802102669479) (lf 7527091324072197799966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 1135017065582280776) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 8707493781512778776584) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 9076843028238220197958) (lf 1269899)) (node (lf 12819292319) (lf 954857684640202796) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 118757658681432) (lf 123709958095064) (lf 123709958095064)) (node (lf 1024065) (lf 8707529812508821061644) (lf 1024065) (lf 1024065))) (node (node (lf 8486322024707295297670) (lf 1080987066810892384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 7896125293534955274286) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 747682760227078164) (lf 15638257865) (lf 15638257865)) (node (lf 3506479) (lf 1071957875914293262) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 7305649324896429572116) (lf 1204363)) (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139655) (lf 8855256909476329340980) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 85222217875478) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624500363) (lf 3482023) (lf 972859988790345750) (lf 13624500363)) (node (lf 12148170899) (lf 954848888547295260) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415315) (lf 9371954895824997842998) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584161841) (lf 130854233006190) (lf 7584161841) (lf 7584161841))) (node (node (lf 810733704834072708) (lf 900814494413422636) (lf 135252279214128) (lf 810733704834072708)) (node (lf 1548467) (lf 7896125284738862252062) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 9298113888429124780108) (lf 1810525) (lf 1810525)) (node (lf 7986815065) (lf 828752500516749320) (lf 7986815065) (lf 7986815065))) (node (node (lf 10671546511) (lf 918844280247222307) (lf 10671546511) (lf 10671546511)) (node (lf 43435608825863) (lf 1008900880974069804) (lf 43435608825863) (lf 43435608825863)) (node (lf 1597603) (lf 1044920334828765192) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 972854491231944716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3391821) (lf 1062950677062189076) (lf 303109)) (node (lf 130303739125901) (lf 9297933718055750565916) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 8265060178308352278580) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 90170356006948) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11611119757) (lf 3383707) (lf 8560036937906308562980) (lf 11611119757)) (node (lf 103916265447589) (lf 9372026939125384740892) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1135019264605519936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 118757658394704) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 900827139535339566) (lf 1099008059235991600) (lf 100615985488019)) (node (lf 4362575917) (lf 9371909846634584522782) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1144031961552699470) (lf 16980353237) (lf 16980353237)) (node (lf 8389501021) (lf 101164197216264) (lf 8389501021) (lf 8389501021))) (node (node (lf 10773348927599370608674) (lf 1008918477656555596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436416071) (lf 9372080991117006307372) (lf 5436416071) (lf 5436416071)) (node (lf 15906676901) (lf 891797947766325260) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 666610815545278478) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 9003074038853966594068) (lf 2617434119)) (node (lf 25841409253391) (lf 7896017197248293535772) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 9298167918430513791028) (lf 16309182611) (lf 16309182611)) (node (lf 69826438094895) (lf 1130531060959739942) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671480967) (lf 963859940924637212) (lf 1044925280483409956) (lf 10671480967)) (node (lf 65424633258023) (lf 8264925058224903012382) (lf 65424633258023) (lf 65424633258023)) (node (lf 794713) (lf 1144031961552699456) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 1099005862830047336) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972860937) (lf 963869287243235380) (lf 1108015263054217324) (lf 5972860937)) (node (lf 1564735) (lf 9371756731943835041836) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9298167937122211463254) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 1098953083654373384) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144907794593103878) (lf 1008922877850550356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 1008901980485582894) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 891797947900542990) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 9002749776382260445198) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188989884648439812) (lf 3514795) (lf 891795194289455126) (lf 1188989884648439812)) (node (lf 1071961176664227982) (lf 1008892084880932892) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854716114) (lf 9298059833138968330294) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584211053) (lf 130852286480432) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 918841536971112478) (lf 8560181054193896308774) (lf 1220629)) (node (lf 135802505322663) (lf 9297978755151535980574) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 9298113886230101524552) (lf 1007699) (lf 1007699)) (node (lf 140204310421719) (lf 666607514862911496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038606868) (lf 112161125400640) (lf 1071975465952673872) (lf 10478164998020038606868)) (node (lf 17114325151) (lf 1135001672419377196) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 1130480481410842632) (lf 876647) (lf 876647)) (node (lf 925761) (lf 675616915288408076) (lf 925761) (lf 925761))) (node (node (lf 12416508041) (lf 1144037461594194016) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 954858784151945262) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 101165472841748) (lf 16175145161) (lf 16175145161)) (node (lf 3244337) (lf 8560181040999756775438) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 8560262105793049591822) (lf 90119)) (node (lf 15637717129) (lf 1144046259834699888) (lf 15637717129) (lf 15637717129)) (node (lf 59928820162573) (lf 9298113871936450363438) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 137998642053140) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 3178857) (lf 1071939182068629526) (lf 13490004101)) (node (lf 62126769446957) (lf 7822320292945868685340) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269854716052) (lf 8855355989767643299894) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856913457) (lf 138001998348358) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704491029) (lf 1008913529518686238) (lf 1071947978161913894) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 954849988058808350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 9371909869724328706120) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 8707529810309797806088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345229) (lf 116561319460928) (lf 1099005860212703312) (lf 14832345229)) (node (lf 1630403) (lf 8855337969871575646252) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 738675560167014408) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 738667307924226060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 747678907372978196) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 6420241642551826022428) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197523471) (lf 963869282075672628) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623227781164) (lf 972859991139221526) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217674763) (lf 3424633) (lf 1107967979624726550) (lf 42334217674763)) (node (lf 8929043885775664726162) (lf 8265096193911231774748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 954873077803057216) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 108862053679174) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087519248516) (lf 963864889196724268) (lf 118753162035248) (lf 954862087519248516)) (node (lf 1564843) (lf 1008893184392675358) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 9298167931624653324364) (lf 6241820749) (lf 6241820749)) (node (lf 1693418338862825560) (lf 747672310303211528) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1843359) (lf 1008916280780783688) (lf 1843359) (lf 1843359)) (node (lf 12027736550504451858438) (lf 9298113870836938735660) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 860261) (lf 1130534357481406472) (lf 860261) (lf 860261)) (node (lf 3195149) (lf 7969885229540465754124) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 8560181044298291658772) (lf 11074117765)) (node (lf 1062952877763674276) (lf 783712102304301084) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473473078755400) (lf 1080962874132250676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368016167084) (lf 1071946881670430756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980775231620) (lf 774708756574732316) (lf 1044925280483147812) (lf 7527046286980775231620)) (node (lf 134702591025301) (lf 7822194193255813709854) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 131948912164928) (lf 6510288983) (lf 6510288983)) (node (lf 7852679221) (lf 129750627352656) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782210711) (lf 954858789453594670) (lf 1062958376059502662) (lf 118209782210711)) (node (lf 8389107765) (lf 9372026940224896368670) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1144046255204073550) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 891787498379329544) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11611185285) (lf 1135019269370642508) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 7379517380278345973806) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 1071941932861472780) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 828744804337893390) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 828752501456273430) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 819740898383806492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933397) (lf 918834384642506806) (lf 5704933397) (lf 5704933397)) (node (lf 132507192058031) (lf 1107976778201088038) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171597) (lf 1134996726765027356) (lf 8560262117887677497380) (lf 1171597)) (node (lf 11437512780695877238806) (lf 7822230222052832739358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 1144046255204073536) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513849524) (lf 1108015261108060268) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269787) (lf 1144013272338382900) (lf 1071965570347958342) (lf 1269787)) (node (lf 4228309039) (lf 7822239236948668891180) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 9298240000213807661152) (lf 17114587295) (lf 17114587295)) (node (lf 1040497) (lf 9002983960264349253640) (lf 1040497) (lf 1040497))) (node (node (lf 15503581351) (lf 1144030866671910996) (lf 15503581351) (lf 15503581351)) (node (lf 127557845983430) (lf 900815588220796974) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577781927) (lf 1044920335231418382) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 101164599607310) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 675621311187435540) (lf 1204357)) (node (lf 127554490237064) (lf 6641539521041959993372) (lf 127554490237064) (lf 127554490237064)) (node (lf 130305886871693) (lf 9371909855430677545006) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1062934734143586324) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3391851) (lf 972878684648833046) (lf 5033271307)) (node (lf 1369155863667154988) (lf 9298059818845317169180) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 47834326425623) (lf 1135007169977630774) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584194665) (lf 16845832272) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626131) (lf 1144003926154002462) (lf 9076861025044543668262) (lf 99516339626131)) (node (lf 12416630964) (lf 1134993975837982750) (lf 12416630964) (lf 12416630964)) (node (lf 1826971) (lf 9372026963314640552008) (lf 1826971) (lf 1826971)) (node (lf 1144050111280234678) (lf 828744803935240200) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302559) (lf 123158389325888) (lf 9076861052532334362712) (lf 1302559)) (node (lf 5167980549) (lf 7822338316140471222316) (lf 5167980549) (lf 5167980549)) (node (lf 1892547) (lf 101165472743432) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 81369229557780) (lf 2483101701)) (node (lf 59926672416805) (lf 7379472334386467536924) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 1144013269854847028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 1071941933532561430) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 9003056025554968707094) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 8265105201110486532124) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 1135017065582231616) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 1044943975603830854) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 1135001675037114412) (lf 134148203872304) (lf 5838659603)) (node (lf 1466523) (lf 8265096195010743402526) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 9372081008709192351820) (lf 6241755165) (lf 6241755165)) (node (lf 1007723) (lf 891787497708060680) (lf 1007723) (lf 1007723))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 9298122878036193493036) (lf 127008023044231) (lf 127008023044231)) (node (lf 958565) (lf 698136016963354636) (lf 958565) (lf 958565)) (node (lf 3244303) (lf 1044912086343876620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1098959680724140052) (lf 1006706695)) (node (lf 1062952877763625100) (lf 9297942725255005323292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839151123) (lf 8265096207105371308084) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007367613317292) (lf 101166211096614) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863667727) (lf 819744752848519196) (lf 1044936279626416164) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 9371720695450234617886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729175) (lf 1008922871206674496) (lf 729175) (lf 729175)) (node (lf 7852564533) (lf 134150821412944) (lf 7852564533) (lf 7852564533))) (node (node (lf 963870386419851410) (lf 1080971124630487086) (lf 129754720993360) (lf 963870386419851410)) (node (lf 12685058221) (lf 783720898397323308) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 8855446078252865290324) (lf 6510338079) (lf 6510338079)) (node (lf 8523800687) (lf 8781541966586139164680) (lf 8523800687) (lf 8523800687))) (node (node (lf 99517413499013) (lf 117660831105102) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094345) (lf 9297978763947629002798) (lf 7047094345) (lf 7047094345)) (node (lf 7449927719) (lf 698140415144149006) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 738668407435853838) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9076536757075279380502) (lf 13355835527)) (node (lf 105015105872015) (lf 8855256896282189807644) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 1008906378532094006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 108862053597232) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1204243) (lf 783715955963707422) (lf 91264834207782) (lf 1204243)) (node (lf 105015777091751) (lf 9371756724247253647390) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 9298077857433082495048) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986896951) (lf 1108016360619688046) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286299) (lf 963870386754863158) (lf 8707836089169320017990) (lf 1286299)) (node (lf 8523341871) (lf 900814488306450476) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 85221278965768) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523620417) (lf 6051171644292049518604) (lf 8523620417) (lf 8523620417))) (node (node (lf 100617059360903) (lf 1135024764781297750) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845983368) (lf 9298059828740921819182) (lf 127557845983368) (lf 127557845983368)) (node (lf 13282160193960349040712) (lf 1107970730014720014) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359023) (lf 101164599869454) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 8781325800401094754324) (lf 1204359)) (node (lf 3154485291) (lf 7526983236581629083676) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 9372026949020989390894) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792478765) (lf 1107970730417373204) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3162479) (lf 891795194960723990) (lf 13624254603)) (node (lf 3691405331) (lf 8265060165114212745244) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 8855401025763917086774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584194609) (lf 138004280049768) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108525670533) (lf 819749701120606252) (lf 129754720993328) (lf 117108525670533)) (node (lf 1007659) (lf 9371846796239801221150) (lf 1007659) (lf 1007659)) (node (lf 2056395) (lf 1144026463994495052) (lf 2056395) (lf 2056395)) (node (lf 7986913369) (lf 8707538817509052563464) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960982613777399830) (lf 138551552344128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1459221260487196676) (lf 9298077842039919706156) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1925283) (lf 85221278613512) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 8707610877302113878028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3293511) (lf 891813891221798932) (lf 106501)) (node (lf 90673421238059478307651620) (lf 7895981168451274506268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412361) (lf 9298059832039456702516) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 101166076878884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537246853) (lf 3506557) (lf 7305658340891777351716) (lf 10537246853)) (node (lf 101716973740197) (lf 9298167905236374257692) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 963882476215304256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 1130534361642156102) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 95668450885678) (lf 1098997064119550000) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 8265105202209998159902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 1008923970718318670) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 1062924286098276360) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 954875284275494988) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 9371954890327439704108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 747682759690207244) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 8707836057283482812428) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 9002983966861419020308) (lf 1543626759)) (node (lf 26941189316623) (lf 7527082315773431414812) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 8855401024664405458996) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 91269867634726) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105864873598982) (lf 918841536836894748) (lf 8560181053094384680996) (lf 9961593105864873598982)) (node (lf 9002857885867424645268) (lf 7527055295275178770462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729173) (lf 1008923970718318656) (lf 729173) (lf 729173)) (node (lf 139104664576181) (lf 1062977065811017832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675913) (lf 98966985769012) (lf 1062968271664152664) (lf 1543675913)) (node (lf 16980091053) (lf 7822230229749414133804) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 9372026969911710318676) (lf 8523604047) (lf 8523604047)) (node (lf 1148555360443678910) (lf 1044909887320621064) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30239724199943) (lf 139651063988302) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028745) (lf 95662746632238) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 85221681004558) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 7969732108252646506510) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 8781397859094644441110) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 85767141982236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007239381) (lf 900819986267308086) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788341934) (lf 127553751547952) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 107212987432990) (lf 1098979475289178150) (lf 12013723795)) (node (lf 135802102669463) (lf 819741998834958366) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 1144024264971239496) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 7305550239107557474312) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 109955995140131) (lf 9076861042636729712710) (lf 1286173)) (node (lf 17114325175) (lf 963864884029161516) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 129752774959212) (lf 843877) (lf 843877)) (node (lf 8389533761) (lf 9002677717688710758412) (lf 8389533761) (lf 8389533761))) (node (node (lf 12416508069) (lf 1080987068958376032) (lf 12416508069) (lf 12416508069)) (node (lf 13758980235) (lf 8265060175009817395246) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 85222083657748) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522863) (lf 1098979473678565390) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 738671708118220820) (lf 1335435)) (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 900818886352961588) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429613) (lf 101165137092630) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 1044917583902015510) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1080949679992717340) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 9298239977124063477814) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129454063665) (lf 138004682702958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 918828892922937388) (lf 108857020432432) (lf 954848892909928580)) (node (lf 1548459) (lf 8855355976573503766558) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 8265105227498765598796) (lf 6510321749) (lf 6510321749)) (node (lf 958569) (lf 7305649318299359805448) (lf 958569) (lf 958569))) (node (node (lf 12819095703) (lf 918844288233209928) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 1135001672419491884) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 1130531058946473992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 101164465651724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 1098979474081218580) (lf 9463472261)) (node (lf 103915460010125) (lf 9371720694350722990108) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 9298077846437966217268) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 137999715794980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758603405) (lf 3408255) (lf 101166076002340) (lf 13758603405)) (node (lf 103916265447573) (lf 9372080982320913285148) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1144026463994478656) (lf 1777753) (lf 1777753)) (node (lf 16309182643) (lf 138003205521488) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 918829992434565166) (lf 1108015258624950320) (lf 118208171532435)) (node (lf 4362575901) (lf 8855446048566051340318) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1080987063388209230) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 972878683709308936) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773348923200854310916) (lf 1008918479804039244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286983) (lf 810743594733699118) (lf 5973286983) (lf 5973286983)) (node (lf 16443547813) (lf 85221547048972) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 9002677718788222386190) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 9076861015148939018260) (lf 4764917767)) (node (lf 34637770711055) (lf 8264952078723155656732) (lf 34637770711055) (lf 34637770711055)) (node (lf 8929188018558074372242) (lf 9371954894725486215220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 1062940781927301158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 1062939679261327396) (lf 11745222791)) (node (lf 65424633258007) (lf 9297942726354516951070) (lf 65424633258007) (lf 65424633258007)) (node (lf 729161) (lf 1080987063388209216) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 1108013062084804712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 153933104447496) (lf 1008905283517022260) (lf 1099009163311087726) (lf 153933104447496)) (node (lf 4362592311) (lf 819749694476828716) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 9371954913417183887446) (lf 17114603743) (lf 17114603743)) (node (lf 1040509) (lf 1107960283043332104) (lf 1040509) (lf 1040509))) (node (node (lf 10847144912192639614982) (lf 1080980469741125716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906183) (lf 1080959575597252654) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1130512367651176462) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 9076536752677232869390) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3162467) (lf 82468741185558) (lf 1122439)) (node (lf 8781505959233624260750) (lf 1080949679992602652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990910679573217428) (lf 9371846809433940754486) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856946257) (lf 134150821412912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946329107) (lf 107212987547678) (lf 8707755006783841157158) (lf 1946329107)) (node (lf 135801968320663) (lf 9371765731446508404766) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 9371900862525073948744) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 828743704423596040) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606860) (lf 112163272884288) (lf 1098997064119550032) (lf 10478164998020038606860)) (node (lf 1144019320927797406) (lf 1144008871808335916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13060808272824844976162) (lf 698136016694919176) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 794689) (lf 7969669056758351577100) (lf 794689) (lf 794689))) (node (node (lf 15637880999) (lf 1144037463741677664) (lf 15637880999) (lf 15637880999)) (node (lf 5436448843) (lf 963865983540903982) (lf 5436448843) (lf 5436448843)) (node (lf 1080992019110461640) (lf 101165002874900) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309873) (lf 8707754993589701623822) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3359031) (lf 9002983963562884136974) (lf 9518673074317735018500)) (node (lf 15637880969) (lf 1144052854756982908) (lf 15637880969) (lf 15637880969)) (node (lf 7315628109) (lf 8265105211006091182126) (lf 7315628109) (lf 7315628109)) (node (lf 15906726091) (lf 972862741596012564) (lf 15906726091) (lf 15906726091))) (node (node (lf 1646729) (lf 3211625) (lf 1107967979624464406) (lf 1646729)) (node (lf 1369155862660497452) (lf 7896107269240841109532) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1761367) (lf 9298077847537477845046) (lf 1761367) (lf 1761367)) (node (lf 7584211025) (lf 12348686363) (lf 7584211025) (lf 7584211025))) (node (node (lf 5704687637) (lf 1080953531370700830) (lf 1107976775717748774) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 963857187447767070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 9298167929425630068808) (lf 1810587) (lf 1810587)) (node (lf 135805189939383) (lf 8781316786604770230280) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 103914386137229) (lf 117658683621440) (lf 1108013059601662032) (lf 103914386137229)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 747682759421771784) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 828752500785184780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3195205) (lf 9002758786880050085908) (lf 1089541)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 1008905279020466228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 1044920335768289302) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888517) (lf 3449251) (lf 8707836062781040951318) (lf 24740957888517)) (node (lf 1482805) (lf 8855392004271011168284) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 963880277192015936) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175186156) (lf 108859906195526) (lf 16175186156) (lf 16175186156))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 127550328799280) (lf 1237015)) (node (lf 1564827) (lf 1080950779504345118) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 9371954907919625748556) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 7969741112153366380552) (lf 1024123) (lf 1024123))) (node (node (lf 1843357) (lf 1080973874818842696) (lf 1843357) (lf 1843357)) (node (lf 12027736550504854511622) (lf 9371900847131911159852) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7047258149) (lf 1098963530357309448) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8560181039900245147660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 972858889278717972) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7822203199355556839452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1135006070466002996) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 1098968479434702884) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 783715955829489692) (lf 891813892295540772) (lf 1171471)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288983) (lf 138546787237952) (lf 6510288983) (lf 6510288983)) (node (lf 8389566565) (lf 138004547862608) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782145159) (lf 963865988708352046) (lf 1071965575314260038) (lf 118209782145159)) (node (lf 4094009373) (lf 9372080983420424912926) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1144052852273938510) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 7969885227341442498568) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15369347237) (lf 1144026466477916236) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 819750794927980590) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1098963530625744908) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 8707538820807587446798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 7305649325995941199894) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 819740899323330588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852466261) (lf 100060793143350) (lf 7852466261) (lf 7852466261)) (node (lf 140203907735727) (lf 12349300784) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171593) (lf 1144003926019784732) (lf 8707836070477622345764) (lf 1171593)) (node (lf 11437512784544503480342) (lf 8264952079822667284510) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159866687700) (lf 1144052852273938496) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 1130538762238869612) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 100066497396790) (lf 1098987168514834502) (lf 237595)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 1144037465621446814) (lf 9372026976508780085344) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1040481) (lf 9076770936559321677832) (lf 1040481) (lf 1040481))) (node (node (lf 12282290311) (lf 1008923977362178134) (lf 12282290311) (lf 12282290311)) (node (lf 118760746303624) (lf 7822320302841473335342) (lf 118760746303624) (lf 118760746303624)) (node (lf 15503777959) (lf 1062934733740933134) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 78070694674446) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 828744804740546580) (lf 1335429)) (node (lf 127555698213000) (lf 6715326497336932417564) (lf 127555698213000) (lf 127555698213000)) (node (lf 129757137707210) (lf 8855446057362144362542) (lf 129757137707210) (lf 129757137707210)) (node (lf 15772246187) (lf 1071941933398343700) (lf 15772246187) (lf 15772246187))) (node (node (lf 80396297311661228071944203) (lf 3195245) (lf 1062950677196406806) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 9371846795140289593372) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 8265096208204882935862) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695761) (lf 118759605100632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 783720904101576748) (lf 12348686384) (lf 117108525670547)) (node (lf 516157) (lf 1144001175226941470) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 9372081006510169096264) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 7305586267904576503816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 34636696838159) (lf 131952334995520) (lf 9076861061328427384936) (lf 34636696838159)) (node (lf 1459212463857270788) (lf 7896125292435443646508) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1892515) (lf 138001058430984) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 8560027917512914272268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73733) (lf 3162439) (lf 972858889278455828) (lf 73733)) (node (lf 59926672416781) (lf 7527046286976412385308) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 7527172400960118521908) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 1098963531296833558) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537246859) (lf 3391869) (lf 9076861016248450646038) (lf 10537246859)) (node (lf 11363464594523139899412) (lf 8855401011470265925660) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804653068487) (lf 1144024264971190336) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 1130531063107223622) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 1135014320024813612) (lf 135247849717808) (lf 3691241495)) (node (lf 2056371) (lf 8855392005370522796062) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1080980466318344270) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 74772159791112) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 112161125417036) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 9371909854331165917228) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 698139315498287116) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 1062926485121794060) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 1107966880113098772) (lf 1543577607)) (node (lf 1433647) (lf 9371729701549977747484) (lf 1433647) (lf 1433647)) (node (lf 12470512451469814947858) (lf 8855392017465150701620) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1957999) (lf 138001058676774) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 89620667170844) (lf 1062950678135930916) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 6715398556030482104350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 1080980466318344256) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852433461) (lf 135250333057104) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 130854232637520) (lf 963870385950048390)) (node (lf 12685058205) (lf 810742495222071340) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 9298167936022699835476) (lf 6376054863) (lf 6376054863)) (node (lf 115457101795695841518534718) (lf 9002902895471056437256) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 123158389325902) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416009) (lf 9371765740242601426990) (lf 5436416009) (lf 5436416009)) (node (lf 7986798663) (lf 738675560569667598) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 828752500919402510) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 747680004737122326) (lf 11208417415)) (node (lf 131404458746023) (lf 9371765730346996776988) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771155) (lf 1080963973643763766) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372026984762366017710) (lf 10402529328) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 1062940778772693030) (lf 10134659219)) (node (lf 105015777091735) (lf 819741997895434270) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 963880277192065096) (lf 778333) (lf 778333)) (node (lf 8523800679) (lf 7305541231908302716936) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302683) (lf 1008906383028650038) (lf 8707908146763358076998) (lf 1302683)) (node (lf 8523341855) (lf 918828887084367916) (lf 8523341855) (lf 8523341855)) (node (lf 15101321433) (lf 90170356359204) (lf 15101321433) (lf 15101321433)) (node (lf 1024113) (lf 666609713886167052) (lf 1024113) (lf 1024113))) (node (node (lf 127005875364007) (lf 1144031964036055126) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9371846805035894243374) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 698140415546802196) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408175) (lf 972878684111962126) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 6125057704176870785044) (lf 1335431)) (node (lf 11745468587) (lf 711654508266242076) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 9372080992216517935150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 738675561106538518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3244399) (lf 8560181045397803286550) (lf 11476787339)) (node (lf 7717969971) (lf 8855355975473992138780) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215052822) (lf 8855446061760190873654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722499121) (lf 129754721378412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136348821) (lf 94568939257900) (lf 130854232637488) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 918821190637289502) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 8265096220299510841420) (lf 1663131) (lf 1663131)) (node (lf 974953) (lf 8781325793804024987656) (lf 974953) (lf 974953))) (node (node (lf 10551960982613777399822) (lf 139648916504640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 137997836746760) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 101164465389580) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 101165002522644) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434569) (lf 9371846808334429126708) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 891802896575283236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988677) (lf 3539325) (lf 747687703466000420) (lf 11610988677)) (node (lf 134702322573477) (lf 9371954881531346681884) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 1008918473160097856) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662515) (lf 1098987171132375110) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832446984211) (lf 107214061174830) (lf 1062977062656868400) (lf 47832446984211)) (node (lf 1548349) (lf 8855401012569777553438) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1080981565829988430) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 1071931485487235080) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 963882481382768716) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 9298239971626505338924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 85221546786828) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 9076861010750892507148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 9003056024455457079316) (lf 2617368583)) (node (lf 61026184060967) (lf 810733700068573212) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 9371909858729212428340) (lf 16309215443) (lf 16309215443)) (node (lf 61030076637231) (lf 972868789379727398) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10671480971) (lf 107212853329948) (lf 8707755005684329529380) (lf 10671480971)) (node (lf 1499191) (lf 783713201815928862) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1080981565829988416) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 1071984265065775208) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972877333) (lf 918833290969448500) (lf 1071975470918910040) (lf 5972877333)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 9372081013107238862932) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443547838) (lf 1062924286098538504) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 56628540203047) (lf 963886879429279828) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 954858784151830574) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 101165472792590) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 8560027918612425900046) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3440993) (lf 9076545764274534137878) (lf 1122313)) (node (lf 1071952929991475342) (lf 954848888547180572) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 8265042165009354391606) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144045712696983726) (lf 138004279394352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 900809546275553310) (lf 891803991053746214) (lf 14161207443)) (node (lf 135801968418983) (lf 8264961087021922041886) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 8265096218100487585864) (lf 1007711) (lf 1007711)) (node (lf 65428660084791) (lf 639585919246123016) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10478020865789331144716) (lf 109962102112320) (lf 1044953867785797712) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 1008900880973955116) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 130852286586990) (lf 876645) (lf 876645)) (node (lf 8389402689) (lf 675616913140924428) (lf 8389402689) (lf 8389402689))) (node (node (lf 11208532105) (lf 1135030262339436640) (lf 11208532105) (lf 11208532105)) (node (lf 15772246155) (lf 8855355985369596788782) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 81372115238932) (lf 16175145189) (lf 16175145189)) (node (lf 3178801) (lf 891790796914212878) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 8707601874500905631764) (lf 1597579)) (node (lf 15772016811) (lf 8855148809891132719132) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 918833285130879028) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 891797948437413910) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3277173) (lf 1062931982679932950) (lf 1155085)) (node (lf 12282388627) (lf 1134992876326469660) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 9372080996614564446262) (lf 122610110881991) (lf 122610110881991)) (node (lf 7583965233) (lf 138005085356148) (lf 7583965233) (lf 7583965233))) (node (node (lf 954862087519248530) (lf 918841537910636588) (lf 972886377069330480) (lf 954862087519248530)) (node (lf 1548443) (lf 9298077834343338311710) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 8855401037858544992332) (lf 6510321741) (lf 6510321741)) (node (lf 958553) (lf 738665111048454152) (lf 958553) (lf 958553))) (node (node (lf 14966579351) (lf 109962102161480) (lf 14966579351) (lf 14966579351)) (node (lf 47834057990151) (lf 1144008871808450604) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 1062934733338279944) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 972878683977744396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 1107986673335975956) (lf 10000343173)) (node (lf 130304812884133) (lf 6715398554930970476572) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 9371864822732938641460) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 972867689868099620) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 3473791) (lf 891802890870849572) (lf 13758734477)) (node (lf 134702859493557) (lf 774706001621647390) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348821) (lf 116553870327872) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 127553751547984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 918841538044854318) (lf 108863999836230) (lf 118209782145171)) (node (lf 8389140541) (lf 9298167906335885885470) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1135030259721961550) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 1044936277747367944) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348927598900822020) (lf 1080976071694614604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028807) (lf 7379508373079091216430) (lf 7047028807) (lf 7047028807)) (node (lf 1099008067021611172) (lf 972862741059141644) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3473693) (lf 6051207674188580175886) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 9076897043945958047764) (lf 4765048839)) (node (lf 61026049777679) (lf 8855247889082935050268) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 9372026952319524274228) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 1071947981182058534) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745353871) (lf 1008913529384468508) (lf 1071946878650286116) (lf 11745353871)) (node (lf 65424633159703) (lf 9371729702649489375262) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 1135030259721961536) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 1130538761970434152) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 153937533648916) (lf 1008913530995081268) (lf 972886377069412422) (lf 153937533648916)) (node (lf 4362592303) (lf 7379517379178834346028) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 9298239994716249522262) (lf 15101321375) (lf 15101321375)) (node (lf 8523849841) (lf 8560262102494514708488) (lf 8523849841) (lf 8523849841))) (node (node (lf 88859811120685952352403462) (lf 1080980471888609364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 1135002771931004974) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 85221681266702) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 747675608838094862) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004103) (lf 3195235) (lf 972859988790083606) (lf 13490004103)) (node (lf 35737416622125) (lf 1134992876326354972) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 918834384776822838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946225) (lf 138005084799024) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190509587) (lf 954852741804097566) (lf 972868784883367974) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 900806791725056030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 8265105225299742343240) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 7305577260705321746440) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663780156267462668) (lf 10939383872) (lf 1108004263508508752) (lf 85837127663780156267462668)) (node (lf 4362592305) (lf 7527172396562072010796) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 1130481580922486792) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8707538819708075819020) (lf 3162371) (lf 3162371))) (node (node (lf 15637733513) (lf 1135039058432458864) (lf 15637733513) (lf 15637733513)) (node (lf 5167996941) (lf 1135002771931119662) (lf 5167996941) (lf 5167996941)) (node (lf 1925227) (lf 891797948303196180) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 972855590743834638) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 1106053) (lf 3408183) (lf 9076861011850404134926) (lf 1106053)) (node (lf 101166211170440) (lf 1144052856904466556) (lf 101166211170440) (lf 101166211170440)) (node (lf 7315496973) (lf 8855401021365870575662) (lf 7315496973) (lf 7315496973)) (node (lf 15906726059) (lf 972858891627593748) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3309929) (lf 891813891356016662) (lf 1138699)) (node (lf 11216124835161333678124) (lf 8265042150715703230492) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426915254343) (lf 954863182198456374) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584210993) (lf 12349300816) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190509573) (lf 1080971123556745246) (lf 8560262118987189125158) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 1008893184392560670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 9371954905720602493000) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365782) (lf 6124994647185017716744) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 121506572181645) (lf 123151745286179) (lf 1108015258624950352) (lf 121506572181645)) (node (lf 1728707) (lf 9371846803936382615596) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 85221278351368) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 7305649320498383061004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3227973) (lf 101165002260500) (lf 872488965)) (node (lf 59926403964941) (lf 6715389547731715719196) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1080962874132135988) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 1130531059885998102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217805837) (lf 3187075) (lf 9002983967960930648086) (lf 42334217805837)) (node (lf 29140480991253) (lf 9298113862040845713436) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1008916274136809536) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175186152) (lf 138001997496390) (lf 16175186152) (lf 16175186152))) (node (node (lf 2080563219) (lf 1008913530458210348) (lf 129749620490288) (lf 2080563219)) (node (lf 2056383) (lf 1134993975838097438) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 9298239989218691383372) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 8707610875103090622472) (lf 1040507) (lf 1040507))) (node (node (lf 15033680028) (lf 1135017070347386952) (lf 15033680028) (lf 15033680028)) (node (lf 127008023060679) (lf 8265105209906579554348) (lf 127008023060679) (lf 127008023060679)) (node (lf 893029) (lf 1130537656016338952) (lf 893029) (lf 893029)) (node (lf 3293453) (lf 8707754992490189996044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 738671712145571973) (lf 3178833) (lf 1044916484390387732) (lf 738671712145571973)) (node (lf 1062952877763674252) (lf 8264925057125391384604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1144013269854961716) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1107975678689460260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603750411) (lf 878297595318222876) (lf 101166076264484) (lf 25840603750411)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 139646433083456) (lf 5973401673) (lf 5973401673)) (node (lf 8389566549) (lf 130852286480464) (lf 8389566549) (lf 8389566549))) (node (node (lf 819742003734659206) (lf 1008901984982138926) (lf 118759604551760) (lf 819742003734659206)) (node (lf 8389107757) (lf 783720897457799212) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 8265105231896812109908) (lf 6510338127) (lf 6510338127)) (node (lf 9335178535360133824700) (lf 8560181037701221892104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148056197) (lf 116561319460942) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 7822239238048180518958) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1107970729880502284) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 8781325797102559870990) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 738672807629848598) (lf 10134610055)) (node (lf 131403384971431) (lf 7822239228152575868956) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385237) (lf 954863182198341686) (lf 5973385237) (lf 5973385237)) (node (lf 140203773485231) (lf 12349038640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155209) (lf 1144021518205829148) (lf 9076861023945032040484) (lf 1155209)) (node (lf 101717107957927) (lf 8855247890182446678046) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374647496) (lf 7822338331533634011208) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 1099009161364930670) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 900819991971561526) (lf 1107994367903793222) (lf 253979)) (node (lf 8523341879) (lf 8855256905078282829868) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 9372081019704308629600) (lf 1843297) (lf 1843297)) (node (lf 1040449) (lf 8707908112678497615880) (lf 1040449) (lf 1040449))) (node (node (lf 15503646887) (lf 1080981569252753494) (lf 15503646887) (lf 15503646887)) (node (lf 127556839325832) (lf 7896107279136445759534) (lf 127556839325832) (lf 127556839325832)) (node (lf 9076870068535266164902) (lf 1071941932995690510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 1062927584633159694) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 675621313334919188) (lf 1597573)) (node (lf 127555698196616) (lf 711654507326717980) (lf 127555698196616) (lf 127555698196616)) (node (lf 120960038027404) (lf 9298167915131978907694) (lf 120960038027404) (lf 120960038027404)) (node (lf 9224444023324234301610) (lf 1130534358286712852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3244397) (lf 1098979474215436310) (lf 9597722763)) (node (lf 3691421747) (lf 918820091125661724) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 8855392018564662329398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695729) (lf 127555698122856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283283) (lf 878297596391964716) (lf 118759604551728) (lf 117110136283283)) (node (lf 516147) (lf 8855337962174994251806) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 954875276826361932) (lf 2056403) (lf 2056403)) (node (lf 1144050110474928310) (lf 675614716265152520) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551816850382935736334) (lf 131954482479168) (lf 9076870070726705397868) (lf 10551816850382935736334)) (node (lf 1459221259950292996) (lf 8265060173910305767468) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1990891) (lf 891797947497889800) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1062930883168043028) (lf 1409392645)) (node (lf 59926403915789) (lf 774704903049543708) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 7822320306140008218676) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 747687708499165220) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988683) (lf 3416479) (lf 747687701318516772) (lf 11610988683)) (node (lf 11363716799950764785684) (lf 9371909845535072895004) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116066455) (lf 112155421147200) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395719213236274) (lf 1062958374113345606) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838725143) (lf 1144008874291871788) (lf 1044953867785797680) (lf 5838725143)) (node (lf 1400987) (lf 9298113863140357341214) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1135023662652096590) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 972852292208689160) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 112163272900684) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 8855446056262632734764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827429) (lf 698140415009931276) (lf 827429) (lf 827429)) (node (lf 3408153) (lf 1071933684510752780) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 8707836061681529323540) (lf 2617319431)) (node (lf 26941189349415) (lf 810733699129049116) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430150867) (lf 9298113875234985246772) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 891803996086911014) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067773902854) (lf 107212853215260) (lf 891802891542118436) (lf 9961593097067773902854)) (node (lf 9002839869819446395028) (lf 783713200876404766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 1135023662652096576) (lf 6510288981) (lf 6510288981)) (node (lf 112434676543674628493180980) (lf 1071975468972752984) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 963870386419851398) (lf 1144009973803499566) (lf 135252279214160) (lf 963870386419851398)) (node (lf 16980091061) (lf 7379508371979579588652) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 9371954912317672259668) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 9076689871766028861448) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8412526040113556504708) (lf 131954482479182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 900815587818078254) (lf 7047159881) (lf 7047159881)) (node (lf 7986798631) (lf 1130493675953225742) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 7305649321597894688782) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 7305658333195195957270) (lf 13355901063)) (node (lf 131403384938639) (lf 900805692213428252) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 1135007169977516086) (lf 119311307530389) (lf 119311307530389)) (node (lf 1080995317913796782) (lf 16844980272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 819744752982736926) (lf 101166210482214) (lf 12013707411)) (node (lf 101717107859607) (lf 7379517371482252951582) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 1080973869248528456) (lf 761939) (lf 761939)) (node (lf 8523800663) (lf 630578719991365640) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269907) (lf 1135007172595253302) (lf 9003056051943247773766) (lf 1269907)) (node (lf 12819292335) (lf 94563235004460) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 10402881584) (lf 15101305049) (lf 15101305049)) (node (lf 1024097) (lf 7969660049559096819724) (lf 1024097) (lf 1024097))) (node (node (lf 127005338427527) (lf 1080987063388209187) (lf 127005338427527) (lf 127005338427527)) (node (lf 5302231115) (lf 918829986730311726) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 738675560972320788) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 1062950676659535886) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 738671705970737172) (lf 1597575)) (node (lf 11611234443) (lf 7822131141761518780444) (lf 11611234443) (lf 11611234443)) (node (lf 129757137707148) (lf 8264961099116549947444) (lf 129757137707148) (lf 129757137707148)) (node (lf 68727060930605) (lf 747682760361295894) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3285391) (lf 8707754997987748134934) (lf 13624270987)) (node (lf 12282405043) (lf 9298077833243826683932) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 9298167919530025418806) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584161873) (lf 138004548485228) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136283269) (lf 107213926957100) (lf 134152767569968) (lf 117110136283269)) (node (lf 1564861) (lf 7822338308443889827870) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 8855392030659290234956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 974937) (lf 9076473698983914684424) (lf 974937) (lf 974937))) (node (node (lf 86441664369572064459407374) (lf 139651063988288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 47834058006599) (lf 954857684640317484) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 972862740790706184) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 76971183046668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3457353) (lf 972878684514615316) (lf 172037)) (node (lf 90673421238057828838834188) (lf 8855211860285916020764) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192783) (lf 7822338320538517733428) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 1130512369127571492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472325) (lf 3359103) (lf 7969741127546529169444) (lf 13758472325)) (node (lf 134702322573461) (lf 9298239962830412316700) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 1080976068271767616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 1107994370387132486) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 1071984262045827120) (lf 47832447049751)) (node (lf 4362575925) (lf 9298122870339612098590) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1135024762163740750) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 891813890416492552) (lf 8389566573) (lf 8389566573))) (node (node (lf 10773132750418740527108) (lf 963882483530252364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 101165472776204) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 6051198666989325418510) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 9076843000750429503508) (lf 4764852231)) (node (lf 61026184060943) (lf 7822230220953321111580) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 8855446060660679245876) (lf 14430134419) (lf 14430134419)) (node (lf 61029808201775) (lf 1044926383417786406) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11745222795) (lf 954852741669879836) (lf 972867685371740196) (lf 11745222795)) (node (lf 30239992635415) (lf 7822203200455068467230) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 1135024762163740736) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 1130534363923857512) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972877321) (lf 954862087988478004) (lf 1098997068683182168) (lf 5972877321)) (node (lf 1135011022027194524) (lf 9297969755648862617644) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8523603999) (lf 8855446079352376918102) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 1071931485487497224) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10846928735012479320070) (lf 1008922875703066708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 963865983540789294) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 138001058480142) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 8781388847497343172622) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899020805) (lf 3473761) (lf 101165136478230) (lf 4899020805)) (node (lf 1071961176664260750) (lf 963856087936139292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 8855337975369133785142) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 129752774836272) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 918823944785068062) (lf 7969885243834116915238) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 8855256897381701435422) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 8855392028460266979400) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 8707502788712033533960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164980977407000588) (lf 109964249595968) (lf 1062968266563715152) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 1080958476085624876) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 698134917183275016) (lf 827427) (lf 827427)) (node (lf 925793) (lf 828744804203675660) (lf 925793) (lf 925793))) (node (node (lf 15637733541) (lf 1135030264486920288) (lf 15637733541) (lf 15637733541)) (node (lf 1053954476615417994) (lf 9298077843139431333934) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 101165002088468) (lf 15638241481) (lf 15638241481)) (node (lf 3211569) (lf 7969885230639977381902) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 9002749779680795328532) (lf 1335443)) (node (lf 8633859947400709554314) (lf 9297870667660967264284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806735) (lf 98961281515572) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 85222218137622) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 24740957888523) (lf 3252619) (lf 1071939182068891670) (lf 24740957888523)) (node (lf 16308953267) (lf 1144000075715428380) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 918844280247222336) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 135252279255158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 94568939372588) (lf 1044943972181000240) (lf 954862087049461892)) (node (lf 2056381) (lf 9371864810638310735902) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 9298122895628379537484) (lf 8389402717) (lf 8389402717)) (node (lf 7852597337) (lf 8707601867903835865096) (lf 7852597337) (lf 7852597337))) (node (node (lf 8191210140077751713934) (lf 109964249645128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027664488512367419398) (lf 8265096202707324796972) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7315726437) (lf 1130533257969762312) (lf 7315726437) (lf 7315726437)) (node (lf 3457291) (lf 1062950676525318156) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 891794095449096212) (lf 11074084997)) (node (lf 130303739076749) (lf 783712101364776988) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220488) (lf 954862082686828596) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127393965) (lf 1044925283906158628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293049477) (lf 3506559) (lf 90165322580004) (lf 95118293049477)) (node (lf 101716973625493) (lf 7379472335485979164702) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 117653516173376) (lf 5973401685) (lf 5973401685)) (node (lf 2007157) (lf 138004279394384) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 95668451000366) (lf 972886383511928902) (lf 100615985488007)) (node (lf 4094074925) (lf 9371954882630858309662) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1144037459110920270) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 1062950676256882696) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 1080976073842098252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528713) (lf 8264952088618760306734) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 1044920335097200652) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 6124994650483552600078) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 6125057705276382412822) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 9297969746852769595420) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972369429) (lf 9372080995515052818484) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192090799) (lf 1098969578946330662) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 1080953531236483100) (lf 1098968476817162276) (lf 783713206178758790)) (node (lf 11437260579116744491030) (lf 810734798640676894) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441764553) (lf 1144037459110920256) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980628) (lf 1071986464089030764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 153937533648904) (lf 1080962877555081268) (lf 1044943972181082182) (lf 153937533648904)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 9372026971011221946454) (lf 17114587351) (lf 17114587351)) (node (lf 8523849825) (lf 8707836055084459556872) (lf 8523849825) (lf 8523849825))) (node (node (lf 12282355879) (lf 1135023665269669972) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147913) (lf 1144009971319963694) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 137998239399950) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 8707610878401625505806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122437) (lf 3309923) (lf 1044917583901753366) (lf 1122437)) (node (lf 62125695688749) (lf 1144000075715313692) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109332) (lf 7896125297933001785398) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584211049) (lf 135250333057072) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946329093) (lf 963859941058854942) (lf 1044926379995037734) (lf 1946329093)) (node (lf 9076653869361651925158) (lf 918821190502973470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 8855401035659521736776) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 666607517010395144) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312397) (lf 13086867520) (lf 1062977062656868432) (lf 10537312397)) (node (lf 4362575921) (lf 7822320301741961707564) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 698139315229851656) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9076473701182937939980) (lf 3187075) (lf 3187075))) (node (node (lf 12416491657) (lf 1135039060579942512) (lf 12416491657) (lf 12416491657)) (node (lf 7315529805) (lf 8265096203806836424750) (lf 7315529805) (lf 7315529805)) (node (lf 7449976939) (lf 1130512368053829652) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 1044913185855504398) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p37020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6140904781805a0e4425b845d21be16cc38746f58bae0e0c1ed83b0810f436c86c90cf00a24afc01680790f3a1e6c40b886f106a1f8404382d5026a42d486382f105de438494d9066826b06ac2e881da810f014401680790f3621bc3f0879d102e20d43cb88a90f021bd4833929b21c2175496b90b50356174496181db0746076485f8135090a093412980051fa2021c06f81a30bf213a237ad0c725aa1bd496652d58f3621bc3f092d7094a42d40a581ab0ba2076485f825325a94b6e22e8390a5b322bc439856aa5af07ec86346f5a1c217440d58e3b0f2e1e743cd88a9102e21bc43e88350fc20e8c0ed81d9090a1bd4126814b0af617f42ff90dd0ba619d41bc85630ea94b560cc8fd0a57f431c95f92cd83f642d295fd0d7219e4afc96690bf218e0bcc2e881ab00a20564265901b074647b4419819910de3f443f092d384a60762968c1df0ce14b3e0d585d103b60e8c16a84850e194b360ab9066a597093406f52c38ba206ac3cb879d0f3622a440b886f10fa20d43f083a303b2121412692c30e194afe86790d700a2438495f882d2593229c3ca92c7805a01e2962c833256a0762961c58f0d5619bc2bd85ff21b94b060bf8041246d4afe2e6848707454af638d90dea577176c38d920521bd4ae68e8882ea56f001c00984770586047a95ac86f0fc14ace284840ca5631c5487052af8b1e19d2956c49f0936145a955d24911054aa612a81d8a54f163c36f44b78b5611941c844b5896a141c25b52a580e247c2951c44f09654a862338390a53f0b74945529d8056009c7c4529b8b9a12341d1419d833a49ea94cc86f0f350c162f0806507650c0e181832106094a2e0d5928aa52f06ac12981d9252b0334949c7df0f57227c3d5529189460eca947c00b000e051a946c00702914a2e2e3805903b50eb61c183aca51301ac1d842d3838e045c167c2d306320b3a5abc4a107591b9e3738c29068e2d32373c33d066e0ce45ab414f8a0613f41b987548297053c009814a8dc703b408c464b8dce160437146478c9615fc32347e991321fa2943c6c90d9a333a942c21304c54a0e17d82f304114a0635886e0a4ff0dbc17e527d8b2e008a93dc0ed029149e640b8888856f0adc08c41bb835200c411781baa4ef03b408f52758c061922387c6b10dc91c2e38585890e1d492e18a924b115549ce0d781f18bc607c2404c8a5101149c622886bca4df06c410b8022a4ab014492a526d802a166a935c5d10741227602e83a2912f225c44e5269852e0cca933c1af0bbe166a932c6730f29498e07a849b08b549461e29250a4c301e43e8c7d124bf22a43cb47f9913e1fe292ec5eb03b2496e3398882a4b3229c3fa5251a49e494403c5257a492211a92ac3a124a701e44169251914e1e526c8c3d707863642429c8a510a5493e0d587db105a076c37983a2a49b0c5440c924b91722032451c1a9239206fa3c5c78b11454926453882ca48f141428a840ea48b06a40dd524384e219ba920c5d30bf548ee398923aa47f168c1e5838ea47b1e943e9523b8d66145a91cc6db0e8548de076811a8eaf158c1bc8756a46b14dc20752338e5e157c3818754a4631d4c1788278a45f059c1b2812d032548b60b3836901960652915c6d70da2166a914c491244f472c3e347458a7a1d12091c72d0e861d1435885b70b35047608e800b02451e0e00287830f01489630483f6876b01bc1da47b1914a1ec21dac383095e17841da522386ee1d62910c5a50375487e1b98752a43b11dc272521b89420eca90cc29f0665485e14b82fea29f451c8a48719229d485625183b4a42700640a45211869e0d4c0e7520f81da05323acc72f0eb148362278516a41708541204893914e224a904cde91bce145a414c86f1051481e45487d0a40b1ac43865203854a0c2a900c5d723fd1f6602282c7023d1e263c487d8813705c404d43af87060eba8ffc383076147f62ee85e504e547c61c191f0a3d7152c2aa8b988f8747ac3e151fb884e47e63c687c8a3ef1cbc3ab51f58c0619aa8f9c72f03e2177c2f18758a3e317941d851ef835e07c28f6c0ed028d47ae45c8870a3d3044c0868022a3cf085413b51e58a6e11ea8f1c383076947861c185e50769477e0d785e503e1477641387a5913e1e9241fc8b9107d223e44f888ea3b71ac436f51d98a62103a8ebc53323ab0d3c8e9c72d0e8947464548824a39f00042d38621071e223c44f882690b322e442c48438f7221ca3c6c78d10851f9e45787e6a39b17e41f5485f90f2217a8e5c78b10b94726414886f0fad471e29e8414a38b200445287ba8ea71cbc3a951c3904a22a444251c1842a09ca8dfc5d50bf546f62c4858f0cd546ee2be857f0cd546e63c788b2a36f176c38451b5836206cc19951b3842a091a8d8c0c504f546be1f98516a35b206c3dcc8af0f7146ae0e091a9869609023ffc8af0ffd469e1c283870a2d469625f844708d5468e2238490a34301bc1d8519f852e466a8cec33d06762a2a8cdc21506960cca8ccc1650a5a05e23c9c79310b2124243dc28f05c11fce3e78673914e1f6a338c6710b0e19ca3c8c7910fe51dfe3bf887b0af51fbe44c87ee8fd722e43f5519781da008a8cac44f08f922b645788aca32720647d7c8b90f851f2e43c87ca916f22e445b47bf8696090a3c7c78f0f7d3eb67d68f970cfa3eba8c8c3f10819) (ReplayFast.packedGroup 6 0x15ea27dc86d09f5213643484fa902b218c27d481390d613ea408c86509f51136426844c862b205418a480f90220c523cfc81306291df64078314811b1e7c04640058efa00123c2c78500091e1e3c38004a45b174402e841d074148962ee83aca423015c978413580ba04d2182c3830609477e1c19288a1c31cc493841bb8b5206ea86fc38724c5435e02e926aa19f0e1491247458e5a1d12863c555245942d60d6921081ef05bc07b46bd8e621af210fc1b1043d1d4639787508eab1cbc3aa43f7870a0fda0c4c16b0311073e0d681ce8c1f1ccc30747438e5a1d0a3a0c72d0e811cfe396873e87670e0c1d942a383660a8a22dc38708b5067e0b6819e8e8f1cb43a34fd186e648ca3abc72f0ead1f8e03891de8e3f015c02e8fc8810f021c86787e300ae1c7a125c26f0ce1021e416824b010d1c7e9628fd08497092c95890d6895f15d432d424b8496021c38c871f218e438486f84af0bc20bcc902506781aa008a125d067218d0916122831b0495419e83381f91059419e83390b525b249e486b52d9905a01643f18087256338e495852c780ca47fa95ec0372579437603290bf8bba47fa71cc3dd0706128418247e3810e433c1de8087260242fc04387e32561222630186408fc738e486387e3010e433c2e2882d03f2129417990b524ba43723f1d0bf219e021c1de9067010e4b1c85a85a3219e021c2e28889102e1f8c09a813325b1467e1b7919ea6031c8486b52ff902e1f8a173c2e7066538e62d180869113021c2e288891c7149760d582550d06497292dd25b0bd54b661d1883310de221c34c85eaa58f20b40fc90c6a5574aac2f552c581ca20b271cce390bd54a761f591fe96af17845ab50dda53a4372428c8af10a14af62d192a0a35b46b41c052bb8bc60bc490241db8356076a954c1ab25e20974962529da576021a0f8c06d035e0bec0f8482d905a49e63908086a42b14bc2b8486783564aa2416c82d21ad217627d885d114a219a86cc5c725a5406e03591e29e3b168c2e086830bd538ee96c88509c731a64043482d810e17a410590d920ce01b441683830bca4852416c0870bd2083c86c906704163c7486783e700a2021c1e385c505de01b40d792bd090a0e8c41688a70f2a4b1c80d80ed093e014471d8e3925be4ab48d39279004a4a740498022a58f014404383c7005201e295ec4e90346052a86cc0870bd2082c86c91a109424ac28f0c8870f3721bc3cd8078a34301c48f050d99e3a054c80d804d010e17a41f390d9005a021c86785c5078e468293cc0870b8a0f1c86c91a1890a494c1d150d9810e139c23b92bc895b1e7493c85ea876349e43ce4087a1b24b1c2eb8383010e0edc8d083b11e39129e25684a6a52301bc948446f88de145a970c5d7256f0e0c98151a1a1b24b1c2eb8383010e0edc95b90d702ae468483352b7a602438496390c725fe01bc833815320364adc97043b180ca0ec2981c3b707614c0604390d907a2435c96385d707060edc5ab52ffa58e021c1db920121b12236454888ca58f433c96390c6912b227c44a52c7a1b2081496352e3845a169c20392e2a5f71cdc31152c7a58e3c7296bc7db0509486e956921b0a2d0a260d58288a59b06640a452c7877e021a406c8b9101a0c52043d0d9010e4b5c0358fd100ca3c74037906700e242d40248017259a42fc1ed85d7258e1e6c43787e125a6173c5ab90e0a5af4364863820525ad4be639b8b92a5af436404390cf25ae42d42e88f1d25f24bec85f52fd86960b4297dc0671fa2012425b92d383564b4a97ccf1d20ce00b496b90cf216a012497bc0790ba21e743cd881710de20d43f083a3026604d297ac6b10e0d4bce2d886030d3e1912978c5c908460e82977c58f0cdd120e1c185d707be0ec223fc47f09fe120a043c0871e3a436410290c6a5db12140a552eb87424ba606887ab106149662bf866e8513076414487dba4b21f6a973c31b04e14b9625282f302954b8e2ff8620a5c31c4486f52918bae0e0c94852df8ade11d4275529187b64a4296ec58b0b1a008a95ac2dd253604d4927d2b51065129e2538516a43715b42744577870617541ed921a810f43642bb8086a1b71ad419945778ae6436c96e857725ae42d4027924e85f30bd417c8332a5bb15dc2b990cf00a24b7c2ec85d3216a437401680790f3621bc3f092dd03b14b7e867805121b600b403c92d7216a42fc2bb85730f3621bc3f081d9049a095486e92d58d3e3e2286dc5a721b54b360ab90d68f0300640614087a1b2021c37a90d70f024b32927d2c70f3621bc3f081d9249e09342eb90bf04aa3e2486e48258c0619123c0c6f521ae4b5c85a804f258e1e5c45488250f02431a967c02d0721493e34f92dd21b93e26301866e90fb1a7c2e9866e8d571a7c8fa4087a1b2021c86790c703f642d401685d1035601447c481d9049a01e492a87970f3a1e544548817114e21f441a924f21c21754967858f0d5615ec32a90dd25931a7c3374f8980a212de96487da810f436486d80870dea435c96b90b5009e431c96387971152209496a802d07220e3c25b84670f02117420390df203643847c482c305ba010493b9066a5bb095485f52d5809e06ac3cb879b115221bc41287e103b6173c8708781805a0e4425b84670f02437c161901aa59b1c5c87052c38f721f1295fc21d0665497e92f88248243)) (q (ReplayFast.packedGroup 6 0x95420d90189f6f00dc7db50b984de419e2ef91ee914f03b4833927a88eb229c244446f88ea11ba859c18b034d42c611c8607012142be0198401087e212442391d1249242c2832c0572422095c974505f852e0b2280ac29f21c13f6e10e859a9fb3095c32d4fd78b0e19027eac60b0123024410f4fd38bb646f27e7c0ab23ba0e3a417c5c7105d3f360c58fc98ace069a7dec3ff247d3ede233838c9f1b14c42b84c8986e60cca590cb21025a32227c3c5330e7d3e0e2ee91e29f030b0c23c40cf810a033a7b5c52f08f5373e02a9238905f436434d926a81a705fc08e40d18a621032067c0cf01a207e47e640d1819e07f404380d11f1a033c069805300c6227c0fc90c5083a20bc6e790652195373e86590c90b8a1a6c1d0883109b24b124d0c10f01ed20be86185c501ce0e847c1882f11534744244c03324c5034e0fc9062819f033c06982051f990c162d58390819f021c0688f8d01a60814182841d00ae418c24490af01ce3e0404488a900661a74067843f024e04bc42489a10f05122602b91f321750c1610293012189034e0698fc901a23ef47c68fd51f96021c9818fcf056e3f6c18292310bb6171c02c8dcf1b9a039c7b584891fa613a4273856f0ada068c8d38f87025a04bc0ed924f07453e1e0438fd51f961a6c58788f515fa1aa438d87710c063f649158b108913122495c43058d36171c7de807b060a3f3c86b88a5a4924052182c5c700b20c1495a8fdb1fae4a7c12a887f0fbe15d445240d3a6063e34068808701a6107494b90d281a73edc02980e71f0e417c06990b925723e02069d279025a034a82fc0530912494482f90b9215e41962e2869b074213a441885672589417e93c813701a53e1e86990b3217a3e1c2e3808920c1222e044888a9f6f419420e905e9f1b3edc043929326023e327dbcfb703fa3edc031889f0e314c4618b83069f6f4c0c0438fb7077242ca7dbc08701a24c0c988820520c6014c86290bb083a17447db9060a6234c0c38cc719010d41861299220a0bf417c02a906523e641825fdcbfb026e2f12987c5070ae14c362ea92f4a61715cc1c752b98066171493192b907454c2623d93078a1a103a982c84b104d4c0e03283aea603019444d52f18ac6067a958c55b0ae138de71a8e370a2d49761948306a3871e143f047ab88020e3a067c057083a3e044548089019e1ea43d591d1106242c61c7857307413e361dc8fce99db19cc09a40d380ae48b441887ab019e034c04482531f0522a62008f80914f470c95e471987724972068c061010e0ebc38c81fd040a42ec8588fcd218a174402a8253083a034238cc061075e021c7c680e70e3207e47e690cb218a42ec02b869b0b8a10741d08ced1062132c42590c9115e110238cc209114e22a420e8fd50e323f4c27481a325ca1c547ed47199faa08242b48cfd0346052c17987191fb533f62658cfc9153434c7e790b3217a22a47c385c700aa094c86c840105121f7c425877b08854aa695e85a3006e22148e88390a52f42cc85e88a90b8e4364935c673202b220c95e4f8d80c20ebc04392a9256207e40738f8d083a4972068c1d90fbe1eac0688fb78112039c7c248a7a02a3edc45392970ace13a49284fb7a15e49ac93c8fb705aa483a94bc4d9114d49ae38f8fcb215e3e0c0d590d724f20224017883505aa1e1c075814c9f1b4aa494b901507861c7c85c926b1f19229e4538fd51f9e3f2434d925721ad229e4538441108e19cc92492f121a6435c85c52f1a1b242cc38f92e38b8a0e8286cc05521b14b662e381d8914f22a434d90b90ba24a244539278a58b212c22052bd8b4617aa95ac5dd07654ac686583c321894aa67ea83c31f9d4a5e85e83c321854a4e1e58fd4a4af495c220528980aa094c0ec929301a549e686b9271a49e04d2935c2530112174491050159f9e3e1c04490b3217a094c02a901501a203b43d5814d0fbe0b540eb5263880248fa92ec3cb21a5494638f8fd3218242dc8f9c5d104a640668f990d6a02b42f47e790b320323e1c0d5825300aa00bc04480d10f521eac3ef81d705aa05340758782815b02b40114fb78e3e405c7db9015247348b42e8825323e546f68de8706a37746ec92052338ba647d2918c41d08363f5a910c0d1252607628f9c83525fe076245cc3c907724342457c56709d122a685e869b21a5229e0c582d50295229644a865a913f17941d9489b8bae0eca44cc5cf24a1222e02a929691030dcc918487f8b8e497243cc5c9255121be0d791f290db012c86c486b8cfa4b8a434c04f25a50ade02e92b481df03bc15b486583524882410c72d247105e60b28178831f059c0c7419582ce065239dc7250e7506e60d481b8837f06a40df41b7835206da0dec1a9037905ee0b2817a82fb05940be417582ca05d20bbc16502ed065e0b381968327059c0c9419182ce06420eec1ab03b9075e0d581d683b306ac0ec474d8e4e1d3240bc3cf25791f3641087cc8f8320843e0481390f2204a3dac8790f691e1e40b87868f3b205c3ce444d90de11323c2c86f0f0920ce43788328f4f21bc3d3408d9132023241dc899107520de44c8836900322944004601915e1802408c8af10211df6457877c907322bc41c481591722052402c8b91009212e44f884a8f4722a43d14005914e0012357c89b0d5d180644586008af722042bd486390fe) (q (ReplayFast.packedGroup 6 0x10229bdc447097e1242412c5b710494de60f5927ea6ef1e1443153758df61c049b9c6330c52166a9adc53306a6156c1b991d30eaa47dc316935aa6bf0d4c9af536d816a4db29b8c1c105914dbe2ec85faa6db02bc011536b8382081a459c3ed081d204e40988b2a6d31ba49b3c5e90e454d962998742a6c70d942a881370de6065c170936190121f1a9afc53326994d76332837704e601a413b535b8bb6048a9acc0db04e14d5e3e08856a6ab15540658196a6a70704165535187de10a29a7c06900454d3631b91d2a65318e405e8246a64f0b0c3255321a3f210a2989c5e107594c0691d86e4a5df04040bc52b785a20ca412151dd88da145a8cbc3970929463609982e0a2e704240be515981ba09da3c8c791108944ee41d87bca0df0fdc28b4fd98f721eba7e7c241043219027dac04526253da60ef82709e0f01bc1d7405b9ed23ed402e805b1e0d3ed67b48f2100b23c327b4c04d009e014483743df87be4c020c3c1871f9e3da47ec9327265245647da92ef227545662d78fb4a1cf19bc2bf85fa9f6b3ed4873510b80ce465a869c5d103b1416e930926a9f6b3ed410091589fb33ed47e791dd1ed13ed67e78f691f6a439c7ec804f269e442a7ecd15920b645cc7ec85dd030e01ac95b8fcf1ed2434c4439299005a4c82869d18d1f6a439c0f9910b0b8e44ec82d917321a646347ec85dd030e01ac95b92bca0b73f3c7b4802d1f9e3da48c683c70b8a4c843ca86732492416c1d1534ba65e0cca966c06921711f6623b87d8a15b019c966505b890a3ed4873934b269a42b482d934f83e6456282dc187221604d416a814b241e416a9a6c13322b204d40f9910aa697061c0348067221642b49a4c13302694c4e0788118a0b74c4c82d53458056498499c4fb59f9e3da47da917300a2463489d90d326653ed60c393451f694d1e0268078a68b46347ec85dd030e01ac95b8fcf1ed200ac0da913b2672083c10587d721724a641778079009a42b23cfc5c7009e4b640ed828f06c6098c3f7879ea68716bc93553418b8e169434d85eaa65b0de42b18754a5df01e43cb920724d63ed60718fb4a30f156c3aa50c380d642fa803c2bf02390c1623483048f371e6c3f04187a64e3f3c7b49007009600b403c87950ce6061c885918722b24c9c7e78f69200e012c01680790f2e481c8e890c3030e442c2b985c70722463422e820121ce06f4152811d227649ac0bf8fb48fcb163c372425b8b4a00ac2e3804b0f2e1e54903867310ca06f443692d903b60a3c19f825904b620343f28234a5430a9408e52978b124bba8dec02907a24a828c3d2d32275430e82d90c3231a461c89d518b8946478a8c3c18722163f3c7b48029200e012c86c87e125324cb403c50c39f9e3da401481872216401c025918b22e6174489d92d30fc24a6494b80789dcb1f841db879a9dc71f440de4187830e46f48c64121808204820c3cfcf1ed200b47ec85df268245cc03892b70b46401c02580790f2e47441c783f90722117490385e91dca3b8c8c384011f6a478c8ff90cf07d6127425190ad02a6430c0c3905aa1873f3c7b4815320b6456408e81f3054a430a9a0c5c51f9e3da41e3913b200e012c99fc02d267b01e494c888726771a6495e53398b4a49aa867c093219d4cde2f486a8a66b1fe414253338b8a0f1c01593318b4a12b2997c60b043d4c562c7857f0dc948e62d285c10d0648e4935518f804e012c03c4fd9a65e3f647da918f262a46342e091870d0211d2256c4ad00f14cbe98a918d1f9e4cb47b4449d893a125c28b4fd9a62a46347e78f691fb24cb61eb9186a6570fe41c753219f9e01e47b44fd9a6523f3c7b480e3200e012c03c80e3200e463c98a918d0b821e5494c8893110e44ec34185eb0aea4c847ec53139f9e3da40a99312a6533f3c0168f68a64b0afc08c52798b821a0420d9278a6470e441c78523088e2136204883b10994c567e78f69262a477602791dca62b461c7e78f69262a00b489d918f230e3f3c7b480790f2e1e548e8867310ce442c99293231f694c963d581f721cd219e2e58866a647038c89d918f1f9e3da48039159264a19cc99181fb22154c968ac93251f9e3da4025879500f24c9e7e78f69079a461a992cfcf1ed200ac10090e6a647172c4345321883e461a98fc06f24014c761fc931b8b5e0e3a962c5cb004e4b123d5c5af0f554aae2e4802725554c661f8860ea62f20ac3ce8078a62b3f3c1e68f68a627066485652e98b96013c962c25d257301e493281d8a557106c92a518b9f9e3da40a98159215a4a448c55297878a461a7e7c0e7010a45640fc910b22763f3c8568059040a46342e381ff21ce3ed4018822910ca1f3c33992d3200e017c0ec8255231e481c44285a3217e45cc8c392938d360f0c2f54fcf9f6a45647e7913b03fe08140fc90e7231a442c2d282290b8e49ac3e992070ff222148c3869b0bd60a141db83c304aa45cc8c784a3244949e695583a0a4d700c41149244a4c7128c981525189fa12ca927c0bd08213f3e7e790e703fe456291cd207110a17aa7e7c0390b5e462c89d80e501ce401c8c38fb5079208a420080891f9d48c64158789037947ce02e85d110cd477688591bd83f6456286bc5af248a47241c850d38d36461a865c323048d120e0328482a18706f48734417a40e06f2208c4110a02105a85ec5d100ba) (ReplayFast.packedGroup 6 0xe3a448c403010d1f6e2348b8a895b05c40b6826f01bd0a1e03a80e88117149c062824d01560a1c5c4808b06be0cec2aa81950f8a1ee4408846302f1031e063824d076212b401287db0cfa22446bb803f27c236c42d38285248a21ae90387f68fb701fc6d044ad818e09341d88025095a4f843ed85a9248a1f4c3fc8693050912b61978325018e09cc13b83b1049a009443588c70cfa246c25688949c670bbc9474895877e225248dc0790f2e474470a486b90d6246a70ac5a727d20e3a48dc91b118d2d261778e80923707cc33e85ff1b6e08b420391ce918f07cc74c486b80a20edc44a889110d63ac244ac3b710d636e2448c67d095b08b4256486b8bca477a3edd3e11b62390c33e84ad850a1fdc446886a87fb05bc0b681531c6638541778146818f0ec418e832f048e0ff49f080c70cfa231c44a8d83095a1f6c71744ad87fa231c44a8d83063a0cbc12383b1018e19f49f08025095a47bc44881fb1c652246012867d1b0612b41078e3f05de3854026889107a601e2448c5c10b3e19f428a850b0a0a14443cc92990ff2221c44885eb1b9a0edc1e391df1c6d12b62df85e50bb238d471f80510b3e0f1c2564895912a0c74197824707620ff406385ff27c219f42d481bb0fa6223c31084030ff222440b8816d01be377244ac31d065e091c1d883fd018e4f846d885a90cfa17fc01288952489231e03f83b0912b1f4c44793e90c41224612b8284818f4f847218dc3004a145428281bb0fa61e942098ec70806145428585050a2205c40b68b49158202ac06380df24110ff61d8831d065e091c28a816b0a0a011420a83fd1b863834203822d145a071c0808b5087fb141428a841507620c741978247008a00fc01281c711220ff23edc2550b96013c14287db03b12246116816b080e169c4358b49145a2d44448825510520e3c1c981091be235fc0fb83d31c110ff633e85ff007e35dc1fe93df1b650ff60b8816d04aa172c02781d90fbe225432d80df1b56107c6dd43b1863a0cbc123851502de0c94282817107fa4fac0d681b51236008c20a838327ea0ec411693e71b8636e46d993e504e619f412a8dbf1296080c2fc8d77077e24e21d8c3830a0a145420a832f02d60c946e08edf1d5e0ec41398e5b04aa24f405388c68763172401981f503ee367476983bf00a201e434183b125794fd618e832f048e141428a841527e94fae18e832f048e4fac9fb93e127eb243c9f7d3e927de37029f0d3f527c237029fbc5150a0a10529fac229045a39029f9d3f304ae094c72e53f38a2a142c28285111ba2095490453f182e205b406f53eb863a0cbc12385150a0a39dc9f58db4a7db037c6e943fd863a0cbc12385150a0a0ff473b8db512364fae2098e31045e243c2018e6c923736d473b851502de14140b881ad004610541c184070b4e00cc735891b13360e3c042882b1b0e1e749f6491b877a0efc73982031b0d0ff61fe851502de14140b8891b045608b46d881ad004610541c18db927d236ec34a83b9137e266c99ec085259717e41f34d7382e205b406f824d2571246e18e832f048e0ff42828515082a4fa4487c16f02e2246c48e802287fb05bc0b883fd00460c741978247035a39046e082290a2a141420a93ef12352106042820a87fb0c741978247267a396c6e0864d02e205b41c18eaf0066174402e83fd1c8208a42d7924510821f3a1fece5b07063abc02e85d1006605c40b683fd1da6080c6ce83bf00f21e54420c67325a607649658de487fb396c1c18eaf00ba17440198d73065e058c0b58325077a168c9f5882910660e441c7848907420e8c29183fd088e15344088841085203141298271118e029c48753eb8ba2221c9498ec0a67b14540b7850502e206bc0118383082a4fac6e08eaf00664fc472081f503ee367476983d300a2171499e53f1845224749f7c4011d814fb60288078a7d7141428a841527ce141428a8415045624749f4c40707fe36ea9f3d3e7045a101c48e53e7a7be36c29f2cdc31b82167c18e832f048e36d40b7832502e236cc139825527c608ac6d881ad00460e0c6dc805d077a21fa9f1c16f02e2243c4868022a7c308ac6d853df83e636da9eec12f0321208629c834f10414f6e053817aa7b3198c8ff53d78c4e18c42cd53d5885e1474053817b22764efa9e9c5b708f14f4639993cf8c12145a9e6c1b1035e09c29e5c52125dd4f2609d814100454ed631a853d089e137c9da8479232248aa9e3c4b50972113c27553c5858e4e929e1c21b04ed4f061c2840ca77f14749be53bd8c5e18942cd53bb8da61b642cd53b98b1215f437253b787d60f942eb91e2a76b17b41d383e2a7673d4c1df915ea7630ee41e68f36a75f08a415853ad84560ac29d5c1df04e94ea630283f6a74f0d543a1537f8a824dfa11ac33904fa08d29acc31b062e07849ac53a58b76073a9d1c1e1040d09e62af875484eb09e41918274846b084c11a53a18c6a10329cfc44710294e763329396a73716d40e753998ab64e5e1bb91f6a72b0274204539388ae03da3c8c4ff0965098e06582630f2210a23f2c5b70fca19129c8c6b708b54e3e11182aca71b0bbc03691ec846f027411b47f18fe2098a9c5c77d100e0b7a3f8c7cb0fe14e269c091b902f94e1e0ef8272a70b16ec2dc8746a707084c13f8234a7031874294873aa6ff0d548e9537d87de)))) (q (q (ReplayFast.packedGroup 6 0x11e1d88e7325f2168c0128db50a2a05ac2828047007e00f47188df31cda103c244840110561e240de810101062a02023c3b11ce64be42d1891b004a39c46c392fb00f239943cb920723a2009438a8e7f25b6011c0228df3060a39ec35882c10dc9011e012816b1c624a8402352dba3a2009496d53478396090297dc16f02da0144027804d1cd6392470c84a302a20bbc732491ba5f200941d88e731b6a000c0b6859d0b7201fc6c3804707a64bec22e839110561e747328079009e013448d52fb9ce6361c1e98e3102d64bec3eb92a1a54206f297dc82925f549f60b781710b2a49f297cc3b11ce6000c197816f063a05c497c8023035a06bc2c28593048239242e38e6d1b6a1454282840f079611d433b8644a5f339b41d88e731b6a14542828383081e39ac1e5840113360f9c34b8489104e212c20083cb01ca10fc20e8dd2876336d4001851502de14140b883b1268e008c1c18e6b1cda103c20083b913364f8473883e11b0e01449f2869f25f239e29f2cdb5080226fc3bc897aa7c312ec736850b0a0a15c42b489baa71b188c3a15347863a0cbc0d682410b2606bc00185b11b6a145428583250a0a39b420784010c8a1a7c73c827323ee24ec4e2865913594bee3d58e6ca5bb05bc0b892dca5f3106c34290aea58b09cc06f4e158b0e19221d8c3b11ce236d403f8d871cda385476fc1591be538561e8802502da011471887ab10561e7403c8157009e399448dce19271a39221d8cdb5065e0c941d885d30bb2175c73c8e4904e639ac48d807f1b0d246e02e817102da0efc96293ec876300940018db5065e0c741d8803d008a361c1208e310d1e39e473683cd25561eac735882b25221e749a38e1890470edc1ed8e6b255639b2347c5b10a2a141434f8603081e19121d8c0030b620ec434f86030d1e0f8492380470fb7070c32243b19be636d473c87db007e361c73683cd25560ec473547db80fe011a347c5b10b3f1a7c2fd43b1a522054c70c40c782de05b40a44003800636d473b83b10b4e101c063822f1c6200fc0228d871be6167c0ac8e708b3f00fc6c380250b3e0e3c4118673008a37cc01f8d8702de05b40a98e191cca4a3c0a481f305aa128c72481351cd5167e1db83d3077e1a3c73940c78a0a145420a80031b6a39dc20383b1063a0cbc12380c7008a39942cf8df30582246c5a8459f9be614142888e7b09021f6a063c5050a2a10540018db51cee101c2d383b1004a0c7419782471c62031c0238e650b3e0b0c3a392f91cf51a3e9008e6a8b3f101c2d3816b023a11741c9882b0f1206ea063ce3102d628b4012803d1be604040b581bf0fae20a470a839280070ec418e832f048e145428280031b8210543478d9d007e4f8406380811d5e3b0420083b916f9031e00183b10d1e367401f8e411b820094063859f1da60f2c760459f80060ec43478d9d007e39046e080250b3d031e9a187d71052031a347c00307623704012868f1da60f4c9f292fb27ce3b7a97dd3f104de4bec72d53e78d06170423a8ec0a7cb000c1d880251b821a3c76983d31bca463c3cb91d109123b02347c68f1c821e961008e948d1f4d0c3eb92990d1e3b4c2cf8eaf00a20efc03c468fa6861f5c94c83d3231e01e491c8de5009e3b7c9f8826f1cb5167e9a187d710524b84063c7ab1d81022e70a8b8a80070ec418e832f048e031c001808b0d1e02042888505007a11ec28a84150b3e08b42038b8b27ca38143d290bf1bf94f960b58e15820628b2347c08b0762000c347859e9ad7022405547a58a2a14141dd841516f91a3e6cb822d063a0cbc12385150a1614142098d93080615c42b48b8e81170c7419782470762031c001859f004a1454282807f0826364c074822d080605b4560816b145a1a546b5816302e2169c34783b7071e209c3d287f901be022c5c584e3034d1a3e5be90c30772363a2cfc0251aee00fc9f08db10b3e36fc1028db68c4716cc2fd459f90ca1f5c4148fbd1b75000e06383b1000638546dc93e51b7e188c34785dd004a01146d683d30b3e36ec7de91d1110a17ac0ac85c323c636f42508dc6a7cb031c0018e151b7217741d880251b761a549f485a7079a0e3c413884b088647fc1ed85691b79188e0018dbb0d2a01d41d8802527c236c42d4862327c9385600183b11c2a0f146dd4e15804a014403c879723a2009470a53e5a7c249146d853df80a205c40b680df04de36cc448c5d11ae5000e9f480028c471f4c3fc8285049a4fc407440038c4614542828413000601d406383b1004a0c74197824702e205b407488911d7a3a8c86183b701be09bc72992fb809e171c6b94891845a22428e7c3b707ae430c75546238a2a14142098003045a0c74197824727d2188c448c6950d522e42311c39500ea3af41e383e716f9000e06383b1004a22442d4800300a20efc82d40038c4616a493587d3111e08b403a802500060edc07490c31d463ad434a840325f5000e2d4926b0fa61e94116905b00064fa405546238b5249ac3e987f90f4a223c116802527d202ac001905b076e16cc2e9822d0bf619dc31188c78ee20a2a448c0c7045a0ec418e832f048e14542828891008a071c100841527d2231a48dc16b020228b2463c16b145a2d440808df8912308b403a831d065e091c28a85051122104c04380e90d2a2e442fc90c316fa0f1471a4895a62e) (ReplayFast.packedGroup 6 0xc9442382711122394a423c0030c06011c3908be1071a1a7c2e9866f04de03a2347cbe1087e3a8c1df8d92895f174492a443f895e00b421f8be10d1e10b42008db9150242e46dc468f895e2f843478db9078a49542e48dc327be03a2347c401087d12be21f84011aed10fe00180470e422f841c685150a0a26646bb868f1b06103c21f92f30d3e06b40b781710d3a26fc97d443f9b1e0ee4019817102da3684344841b0b92419421f8d7b1092211c06f91d111260934257838e8d1f0c7419781b5048226646bb80470452000c3908be1071a1a3c6c78da10836491c5c45239a58a03a26b5c5b11ad526661e689989ad7180c34f85d32472190a4cccbe1133235ac6dc50b98836370a6b5c051008e00b403c87970f324744425838f087e15cc6e19255150310749ef8daa9333011c01387ab008e1c845f0838d00061454197831d0a1614142888a81048238dc95589989503011c3908be1071a2a045fac2011d012a06013805124a6011c3908be1071a009c540443f8d12106c21f4a8180a207dc1008e4b245a17446b98dd493331a3c72147a39c86080474c438d8a2a05bc0b5850502e236fc6cc8ebd1d56009c1e2805108021e8c1148e3f035a103c1f38a811332266c04f8023008a38241c6879700f10e368e8878301fa0e323d1cdbf1b323af47558401078a14540b7816b0a0a05c43d18e3f035a103c1f38a8116fa266c0118045039638240808c2c8f47100402883c5004e05c40b692ab00f2416c76a87970ae61e8c6b58de31ae6037c1378e5697c3011c3908bf51b322f840b8816f070606bc01180251b7e3af43d58e3f03e63a3a3d5c3cd0f553ede1e883cd1d712fd690083db0a0a142c2b8816b02da069a5f0d0b925c242e41c185150a0a2f8420793c497c33edc6c28d932172011c197832504e6368412a86891b2635dc28a8505081e10045f085f917e939560ac8e549f6f011c85c80030b620e0c28a832f02de0c7428281711f6e36cc02793e7081e00b403c87950ce6219c9c68dc2a7d301e49328866a7cf3edc1e68dba9f6f42e49708fb6a7cb0f3472953e1879a3b1a9e2c0030b620cbc0b7831d02e24e327dbc0472172000c2d883830a2a0cbc0b7831d0a0a05c42078fb7271b180c34f8645048206b497dc1c300453ede013838302de05c497d81ad004601149c6804f00f21e5c3ca91d10ce6219c7638e0d08023edc37a8ecea71b4bec0b8816f070606b40118045268b37c40a981591c2e4a4472a52fb804e4bec7298e2f0f574d0c8e487aaa5f7009c02780790f2e1e54903867310ce4d0c72150b98e42011c6df8d991d7a395c027802708020f3403c87970f2a4744339838f0ae621a40ec90b91bc54be67198e24a5b709cc9f8523d8b6219142c385fa815748f40555239863a14149c64db18056009c6d8518f808a4f12702c67310d2378a6e2c3bd1b1d1c863908dbd87a60f2c6c94ce98e2a36a23edcf1d1d9d1c8602392fb0e421f6c6de8dbb0d364f849f38db10b4a00ac9f29299110e17ac2df85c325f24b6a3edc04725f638143ed869927d91f6e28a850502e205bc702840f000616e40d68dc50706008c67486030fb542e612693f099d314542828e05081e011c97d8dc50e4217a485c869b231e0fac2008ce8a31f011c39092fb1c0a42e434d93eaa1733ae4763868327d5381602392fb0e42381485c9345267248e49fb87d727d24a6434d918f1d8d4d1602380870d364d1472185c108e94d1602380870e4238f497d8e052172463c454c8a90f2d3816013817102da17140289255268a021c95593f89b8b011c97d8721000605c40b686771b8a009c70293ed21721714028933324aa021c20d93f9883a390c6e68d7301be09bc71750b98bd2145428585050a2238dc9a29239009e012c0268eb11c9e376470e90b905de083a9f6c5e90a2a141420783e7004e4fb475185c500a247829f6c1ad02de05ac0b8840108ea266c54085c50046071c0228c2d020237f2702d2fb0006011c3908dc50bd214540b7816b0a0a14440b8838327da3ae49fb8e3d035a008c20783eb008a100423d8e051502040c67353f7a68a48e4027804b1d9e39542568de0a7db000c023872125f637142f493ed0d4d4fd62c78648a7d70e0c9fa888523a24fac24481531236387a9facf1d257a16fc2e192f91dd54fb633b93e90706009c30185dd231e1e5c94c91d1110e4fb40d685b927d6166c24492bd060a170c76586b11d994fb62448086a7d705bc0b881ad004601142448e00a31f009c8c78079009e013448d8e17095a372a9f4c22926724d143e9804b009a1fe4142824d12364fc46e54dc58cee36f46dd93e107064f9c6d885a500564f943cb929923a2481c44381bd268236cc0d78677054a36c401585a5063a14141c88f1d257a11743668dc30b7e170c6e2860325b6048c32553e580f201349f253e7a7c20e0c0b78171035a008c0228dad02a64f9648d8daea7c336e42e28051005a47868f092bca667014499950658112108c83252fb9aee1c846cb80471b261a6424491d1110a4af42df85c30b8a36a46c792f98942478a95dc4a125754b6e6e38e47268a48e4027804b1dd6398c2568deaa543011408d4f818c06499a1d8c16f02d61414288811b1f020462023c04707621c84739470f8b6e1c3a023c3b11ce6011c1e58e6c923705bc0b684a30291)) (q (ReplayFast.packedGroup 6 0x38b6019828700d2005400b80750006166c2dc820a9b8f19dc2ed8db71d5636e47278e1d1d463adc01383d70f364a7a6dbcdaf004e36dc74a8e571c4a0adc76d4db78b7e0f1c8f04daf9b7e36bc6d98dc7078e0ada023c033000e38b401380471b6d38b601980491c820a1c03480671d6a38b474a8e5725ee3892716c589000619dc301803300ce01a4024850b064a0f1c2e280790f2a4a643399249110e19d41d185eb0eaa16843588e5f1c5a04cc9454eb59d5636e47278e1d1d46009c1eb80790f2a19cc94f8eb70e361ac475a5061863a1414770c1230a160c943aa4ed38b460e3a434c5d110d13b060f0866e9d5f048c320443f887e0f1c74ac3c51d7910fe21f8eaa9cef37349088e429cb7108c92a4e41806601d46f24e298b96219c0ec825d1ba5382e72b8f1d1cb9379603580e89a87330c3b38d429b831c0c1834d9d9b3a3af26ddc07d16952fee5fd8ad49b3b0ee47554bef863a141432386450b6e1d0a5c8c16f02e216442c980229697039c01948a98bb619ba001c0031d81211e93281d688271fcc92240e182de05c40d780710045000e0708e410b5e00e42828515081a104c6f280031b820c740b58171108e36741e6804b00f21e943cb822123a2481c0618391037a010422e82a51c160c1477091d30c95211e197831d02d605c401d824301851e962d7803924c24912070c0031b8205bc0b881ad008622a472d8b4b0f4a008c1c18eaf00ba174442380e11b3a00b46b94847800637040b8804302de1e9473b81ad00460e0c75788a91cb60cbc1928de504e2211a3d2c7a51c522fbc73b47a58f4a3abc5a588a91cb604942098de5172239da5f7c7a51d5e2d2c4548e5b00ce373c6f24b91865e0c94062841d04a601cc138807d17c51e965a588a91cb601ac6f28e77105e1e925a5cb9117de01945a54bef8006370402181ad02de05c4011838316970ee475748a983e63a52209c00301c63702001c09d000637945f78dbb1696104c3d2c7a51da5104e2098d9d004e013c45480789b77396c034803296972d2c7204bef88262e461e68d9c9697104c6ce80270f5639da209c0031bca02745c84003813a36ec6ce8413083a3abc03280028827418472d80c50a2a141404e8413065e0c740b58325048e39dc138825314862fbc0538b4aa0c336ec6ce809d00c6000a6ddc0c5013a0a1a6d8c25d0b96107c9104dab87ae171c9984d7781b600ca5f0c55703292e4602f800296fb01ac9f84a81878a473a4d6d305071d266603480de928339b4763893f90ce394a49ec50b12770c948fb490d9cda106c73548c790fa107c20e8eb090fb145428585050a223774904841b1bb112267e88674887f0f5c751438d8ff2231a0ddc43f121a361c18e832f071a091c6ce8d771b0606ec3e987f9091235dc6ce822d0a2a14146c984130d2a100c5c844899aee36741168515063a141433b828b1b26104c8e984030ee22e4a1c6cd8710fa0e343438da0871b10fc019838d091235ea43ec43f1aee361c43e8229121f360c486c2011b1521f621f8033071a35ec0348d851b0e01244248da10913174c244484984aa4b5c43347218b62174c2cf44898d3e180c06d866e887f00cc1c68d7b00d6363c0348d850ba235dc6c38d991b261a6c4cc438d818a03a2023c16f02d600a46d893251b5900ce1c6843f006607e47434033871a10fc0d7804702de05c439081fd03ea00cc1c1890e8067122471f8eab080200cc11485af248a0ee48e4838e8913145428585050a221a6c1e5848908ea20ac2e28789267238da390c38d087e07e46db468fa66a1f4a21fc721065e250421f804700060c9413888490d1e4fcc38f887d121a4ce43eb8829091124366f182531cad21f671782531b991c7e301887c8d1f2124192832f04e20c744a0824102d61a3c48688c5014e491c49d468f887e1c7c1c6851502de14140b8840f0d1e243a424c71f071a36e403f92dd010a47fa38fc43f071a011c197816f064a05c4424872104e21c7c6d98dab083a094c49f890f80fe008a38fc32f0e421454424831d1282090421f838d008e14141dc840f0802243c38f822901022df238fce2f0e3e37342e8841d0112094c975490f82de05c4011890f135a08a420e8dcc91230cbc19292da90931c842c8831d065e250412080030b061454282840f0c8a19dc21f8047064a09c4424889127e64bcc49e4999878611d24a0c43f071a011c0018515065e05bc192850502e206b401f840f25ba008c347872104e2212444893f31f1219dc34f893d927a395c6e883c3083a015c857493d8ba2094c1dc84751bc52246200893c909336cc6d58847883a094c4a0472181ca0e32347c383071a011c6dc840101ca0e0c727832f064a09c46ec8253127910fe1c6816f02e210fc75183830d1e06b401f80228d1f394c6dd838d008e0cbc18e83250482021c11480e504e23774129807f27c510fe729838d087e36ec1c680470006174402e817102da037c6ee825301124b4c83087dd0fbe108c90387f91d8e180c347866f0ba64b7475e803f2672021a347c677050a08a404381ff1d0d10fe197832501ca09c21c6c32f064a05c40b6868f247210fc6c98be11d46014401680471b760e3404383bf0b5e416a1c6c0470e422f840fb838c8d1f1a3c0018603008e1c845f0838d0d3e174c337843f1b263a8c028802d065e) (q (ReplayFast.packedGroup 6 0x48b47584287877e0f347514163800e00cc02381630dea013c2eb8043008200940018fb7050e37bc03c87a50f2e1e5411091d10ce64c6c43383f925e63832143cfb7009e010c012800300f21e5c3ca91d10ce6219c14391bd071e38f476783f90f4a088497942878086000c2b985af03b2390c126800d001e16c418e85050c061a7c3368ee101831904060864282c7011c0b182870b4207ec0ac8e8c8b43011c003803302c601040fd8df887fb001c9004287800e1bd20b1c047000e00cc0209344808f01d40238dbd008e0f3475e404782c639cc01682871cae0ff475580470ba2013c03c85a11c0a1e52023c163050e395c0278047005a01d4001825b00f238fc3cb85b9047e073c8e8820d057e0b0470483051db10ff60b182871cae013c0238e73005a000c0b5817107fa001c035825b1bc601e471f87970f2a08fc8e8867301864b4c1fc930a87fb0e0c0b1804702de05c41fe8e3f095b06b4021802287fb011c14381631cae013c01680790f2e481c8e885af04b60e440de8041020a3822143c163008e05b4143838301c20ff4747804d25f10ff60b18047050e0e0c07080431c7e16bc0208e0900e200b403c879723a2481c1fe8390850f00b4001816b02e23aac02882871c7e08fc02180c307f201e475e879723a20e3c07185731bc610fe20e9254850f014412d80411c1216bc028802d000605b403c87970f2a3a3c8e8920724920e4418281bd08ba3b6415285b70dca1ac476d929b25f1096e2d7802d02d605c403c87a50f2e08848e8932b0185058e0168163050e096c256804900d639b421f8e52895b096c0b18e53009e39b42e38d73087f37743cd886c84b7011c143838301c201040b18e01050e0e0c07080470082010c2d1870f02c6000c12d879723a2481c6b68305087e180c73680871d9621942db82210c8a19dc2d2425b8706038402080430b461c3c038807904b612b421fcec71e3a39b212dc04b1bb9058e1438047005a10fc00380410086058c12d869b0d0212b42d1870f1e3a4af47218e0d0b863bac74c82f10efe20ac3c4920303791dfe78e8305102e3b9c95d87da8e1f001c0b68885110e47449039299072201e402683fd1bda38cc6fc43fd90fe0ff2340c69b000e010c020868102da20ac8e8879d110a01e495e804b009a170c6e58deb05f64a3a340c5a30d360e44340879700f2012c02684d31b96246c6f046818b460e449038681110e4a6403c804b1b9a21fc6e44681a40e168c1c8845d00064af42e185a51bde384c0de82a50d9a1c3c70845a5a57a170c78e92070b460e441c18003060a21fc7218e471c8a180c35885b724cd096e023802d087e010c0208e310b4637cc0718dd3009601e43cb91d1240e21fc1c84163808e10fc0208007005a0a1c0b18079009e01346f88e17123639520b1c047087e010c020800d005a0a1c04e9299110e1dfc12d804f02c5096e94c88870f2e47441c180031c92382c6f8869b0c06177418292bd1cbe170c2db8e630d62166a0b1c5a50f2e481c0de8865067e4a6444387950ce6058c9a08dab25b235bc340821304b61e7a3bfce311c5e168c34d85c70bd510fe023802d087e0a1c1c180e10efe0fe43cb91d1247d10fe143838301c200b4023816b02e2030c110843f10ca1f5c94c877f80f2013c02580e31ba110fe001817102d6030c11f838301c238c4717869b009e171c8f04287808e000c1438603087e00b4540890d013a000c0b581711d46014403c879723a235b4061823f0efd35b61fc8ed295032434540879700f201445a4c04b01c63762540c09d000614540b5850b0a0a14440b891d1240e48fc1fc80c3044208fc432877f1c6d24360218041013a05b4486879700f20144027804d1c9e38747198e80921b481c8e885a307221dfc6fe8e3510ff04140de477f8b46058c02885c500f249543ca92992492221c1d1887f0e521cac6b681a90efd10fe0018e6b00a2171401680790f2e4a648e89207110e10fc48685a30bd619dc5f7490d87f248fc736443f8006088411f88651c610a1e023816f02da0a1c21f802d121a3ac478e8887253201e4024804d1c3a2d240a3490d813a058c02885c524aa01e43cb879525324744924888707463c746ba887f8a9a17142d19293071e0fbc991443f9cd639e42e2887f1cd50a1e14385c7087e39ac73c887f921a00b492a45a1809e001c0128d72887f0a1c023843f1d62145428585050a223b1c6e780e3241110fe02785a310fd0a1e0238075000639247278e5d00a21a0c9998e2f0b7208fc021820d039e0b0472f8e530b4249e2023c0331c820a1c0348047087e2a046d98e4f1cba4aac7294a8180660a1c03480471c8210fc540802d0b8e00cc02480790f2a19cc96c8d7704aa39ac6d7c90d24a935de01980490b8e01e43ca867303b60b54924832500ce142c7588e2b056e0e8c775848523ee1c2a540c033009239cc6df8e571daa009c9f44047808e000c3018033050e019c0348e41150235dc6d78eab1cae389415b88a91db536be7208287150200cc02484b71c820a1c0238a811aee000c301803300ce01a47c488a91b5e393c70e929f1d6d36be019828700ce01a40248daf1b6e009c03c87952492371c34d8e531c3e0adc7664dc79c324a6c73f4a8195023af41e38ea2808f000c3018033050e019c0348e410092371c71680db008d) (ReplayFast.packedGroup 6 0x366428ac07b16950c166dd8304896f0174387430580760f9a0b1c305055648c2063c0e31af500ee01d85f9008e00ec1f08d870006031c0b186030ba615d402383e1056f038c0dd40c7808e00ec1f082868077000c2d880c726de031c00185b1248200ea02fc0e7040d00ee06380030b62011c01d805f00f60ada1d2c20304810ade023816284b700e42d7924480bf011c12d403b865e0c941398d871cd6392415b805f006600ec96e85fa80bf39ac02e8e7902da017c0308dd31c523864211825d0fc22b54419812f0749031e001869f008e031c25b825b9122096c7358e6d1cf239246e9805d077221e212dc25b006512de0fe828783f6362a063c0030d3e011c1978325018e0a1c03180691b0e363c6c98da11af609dc46383b904ae2f8a143c25b01ce361a12dc0e702c7363c6c98da11b0a0ee485e40c7808e01ec0dd404782c6011c14340c188463a8a023c075008e3794019404781c6000c1c180c101c2011c197832504e214540b183b7008e4c7c1c180c101c2031c9f98325065e09c40b183b70a160cac9f28fb727c22d5c3ac8307079a096a257c2dd1789096e70f8ecd05ba1d2c5e64163896e058c02384af0aee07dc71a80c11692096a2bbc163096e011c5fa84b702c6393c02780c7095e000c0238e35005601e43ca867310ce3ac4301869f0ba6038c2bac32f064a490a25bc4af01c60e0c06080e1096e013c0258dd0896f0c941c180c101c20cbc13880c702e205bc2ba8023035a2e4425780470006175c96484b68aeb12bc02380030706030407080c7065e05ac1928171009201ac138851527e612dc11f80c307f200b403c87970f2a47443398893071e25042b981d91ba239742ba869d083e196a28ac5d725a912de2bb8515096e25022bbc16b02e2390c01587a500f208843cb80c323a24c7228ac16b02e21a2428a822101860fe42bb859f896e219a2bbce2f00564c5c98d451590921e9471744af80ea00cc6f280c702c600cc9238049002a005c00180470b6201d46dc802700f21e5433980e900d2393c4338eb10c061a7c2e984ae82c700b40b144af8cd612bc32041638a2a058c0288395018e0304023857703ee038c03c8795249239dc2cf887d118e4844763459f80a201e43cb91d102d605c43ce8221263a030a2bbc0e3056e0e5492a887d118e16847294515808e174c001869f0c06058c02880c100ea0cbc0b5832502e201e43cb91d10cde093407182710a2a030c0fb83f926360e3c6e6882d0ae610fa28ac0510006058c03c87990ff2031c110823f050a031c03a85150d3a20b228ac0510f490e7e00b926c82c7000c0238033002e00540b186030d3e174c340839e895f180c830439f8066000c0238163073e01a42d885d30c061a7c02880790f2a19cc197831d0c860904337824d21a60804725439f8ba6180c34f832f064a490c2e9869f0c063b04019416380a2031c0238163073e15cc2e48dc320b61e8a1cfc5150a1614142889255073e482420e8ec6873f106c2118ddc82c7014403c87950ce600cc0348163073e106c49f439f80a201e43ca9249006601a415b83a300ce19cc72e93491c550ade2e485d11cb9058e25792550b923972063c003008e16c40b18e790ba6031c2cf4163805a058c73585770b9236ba063ce6d0182058c7358577008e00b406385d50dea4b72063c5a5008e00b40b18e6b0aee031c1cf877f1ba601a472485d1056e005400b80030b620c7428286030d3e166c09186b10c82190c73d83f9044208fc2d58e31071e4724922477f802a005c0168e6d0006058c735857700a2011c2d8831d0a0a107403c92550f2e15cc2e491d1071e39e41fc86030d3e3aba1cfc047018e16940168e6d000603040b18e6b0aee0144197832524fa2e4403c87952492038c6e99211083a39e41cf869f0cde12147b4870c818f00b40b18e6b0aee39fc2e680c7056f36bc73c40c782c639ac02880030aee39b4023802d0dea031c73f85cd0c061a7c92a841d0cde09bc6e940c79cfe17340b7816d1c920adc70c80c7090a0e8c0a3883505aa4bfc09a46f59cfe1734028807924aa1e5420e92491ba6019c6e345a5808e16940018515065e0c742828db5081e208c73c92f30482080473245a582c601d41f24577878a39b20b1c5a502c601ac1c180c101c239240278047000615dc73883db0e4239e425b8e288aef058c03786f482c70e0c06080e1008e05bc0b880230b4a058c2bb46f582ae38622bbce651ce20ec476f41639c920c94195857725220f6c73f83071c320b744b340c182c603042d2c3cd1cd903060b18047018207ec73240c182c6169473580070066009402380031c92030473c92e901c6374a060c5d7000e030401945a5800e00cc0b18003008e16c40288e6503f61bd47248e79112221e46e94163804a011c0b185a50efe0a1c3cd81fb1d023a646ea85c91cb51e763cb8795240e49241d085730b924914721479b800e1e2607180328eff011c2d285d9000e00cc00180c18b62180c34f80c08b4b16940b180070066000c02385b10dea001c72783bf004a397444885c91cb637422d2c163000e00cc00180470b620a1c2d286f58c061a7c2e980c18dea0302387c5d120311bd6301800d001e1a0618e85051dc219aa2d2c1d1004a001c44885a11bb2377485e8de68b43013c0e880790f2a19cc92488671282))))) (q (q (q (ReplayFast.packedGroup 6 0x38ce107820900c649ca718c06320cd38be07c82d09b4b0ddc6d2430182860c02716c12d05c12f3629d8bcc9c5704941834e298aae48ba70bc0f91c2d389610c82429bcb1dc46f240698ac60de403440ed853203b41644e1f86520b4270ec7030eb138661a78de29c2f02740ba4e13a35a05d2257c637095d3846374864d0e99382e0e082449b4b19a43338da49c130704702c639048937e63bc8b3a9be318dc9bf4defa34e048a6f5c1c7059136ee3bc8c0c80d301a46dd8be29bcf1de46b24de58ef2358a6f1c6350e8937860d98da89bbb07b48e04dd98e6608641994da182ce3ebc3f58da1101937560b782992335374e3b68cda9ba312942724235846a373e3f487bc9b9b03141824dcb8dbe0b326e3c10b0222008a167c6df059d37162aa922e9b8714dc20641f18c06090a034c1f110de01a41824dbf90323ebc8638d3a9b7b15f492c4dbba59a21bc036819e9b7304cc0ae4db7813a119a6dac32906360cbc6c74db3992204bc57a4db18a4a1cea6d7c29b0d7936ae49289270b35207e3da881e93e327c44f9859a9b530a640114da58696466c8da829b0b351fc686383690fe1368612f82d7031d36761f78cc096fb1c045be4d99869a05ac14b8d9786ee1cbc38086fb1b1f46d47ed83329b170d7c1ad8af49b0b0d746c24d878382082a6c2c35b1791360e14d83329b0304dc0c74d7b8b0215f43864d7785360b426bac333236a08642cd4d73839a09126b7d193070135b600c814c9ad71fcc0de4cfd8d6e166a674c3eb07c601948f14bfb812a087a5fac1cb04892fbe159833297c7158c1bc8758979b04540c44b918cd2166a5bec6fb0b352d5e228847896971afc23f4b4986be065256ac66726312a062e08ae4933b0dc419949678f9a14424a0c1370aa2064a49fc50d0819246e0e4820e921f086c28a490d842a1efa130c64d04c122960da820e913f085412148938cbe198c2cd4891877242ba43fc0551b6121e61a293d490db0f0c93c48658b8a4a4a23ac3cb08e912f62a284bc8aeb15d46ce47ab80561eaa41ac42f277d20ce2a893dc905f0d04977472b86964d4a394c03921ad1abe02a92d28c031ca435741698e561802046c169011920b61a2877e88cf0d24233482b80724c6a411c05d21a5205e030927a8fb70d1c9c047a387062d5a172c5b905c91e7e2a093a68f3b01c444f479b86ee19a40f191c08eff14ac9ed47218a5646b49ed470f8226062237ac1df24fd1a2620684110a1a027424080f902e91a062ad83730ea9196e891815720f5170e0f186632381170633287568b4b48a40c945a186460c5c12145778aa204bc0c944bd897a468a28ac36f1ed114461f7852309f512be1948319095b0704121408f84e609dc047934e88cf14b40bd43fd80d249ca1eac63f0e890ec63b78caa86570ddc3328752860b0de497842e5808608fc0e742e385ca0c3c17141858aaa47ec0c84121808206143c08120856f013c96c428780c2483a0ecc4db09b233f20ddd0050e36400a0b1c16f02e212b2070c5dd0cd5031e92d81d8808f019c06f403b80060cbc1928047007614546c38d97018e35ec6c980e102c6363c2eb83c9050e36141388253056e06ec5f142b7883e4b546d041bb808e14546c380c71af60a1c6c28253064a0cbc13881631b1e0e0c070803b02de0cac0b8816d03760adc0d68201004601bc1d48d8105fa2fea15bc0470076145419280c7065e0a1c1388d871af6361412981bb056e0ec410342b79b2e141428882b68377361c6bd8d8504a60c9419782710376365c282851100820ade6bf847b08ce2fe2143c0470a2a0a1c070416381c214540238d93018e35ec01d8d971b0e0f046e782871b09038628a80471b26031c6bd803b1b2e361c6cc869b07aa03846c7841d00ae171445283a081c300ec02385151b2e364c6cc83d51b0e031c6bd838302c603844178d8482c7365c6c98d9907aa361c00383eb105e47c46c240c7808e145415b405380a63aa41e48ea280a70eec1dc8eb88077014c01d80651695014e001804700a60edc01d83db1b32168c1c180c701c200940dd80411afe010c6c181631b4a16dc03881af1b0e364c34d816f26da02dc1828da10b823c74954888508ba481c0de82a50dca163c3538bee860b011c0dd803b0706014c06380e100060edc1ed8d990b4600940208d7f0086360c0b18da50b6e180c93386b119d1031e1ed8d991b0e364c34d83b71b0a171c41792bd1af6220c0358673018e17745be91e3049a128c0ec80591b01031e035889080a7011c0638d99121e011c0dd80e3008e000c01d80c71b32364c9488d811b0e06ec1c1832f064a0cac6bd80531ad6368413b841f04ae48045ab80711b520c1c2578d8480a74a446c08053000600e42d78383044202d492280e10f9e361433988670e423682063cdbd008e06ec01d8003018e366407183fd1af6364c6c38383065e0c940708d8504e2094c3908da1083e2f8a063c0470376364c6c3803b07061a6c06380e11b0a038c4178d7a818f168c0038577110a3c742f58da10b864ad42508da8807714540238305007606ec6e285a31b1e17146c38d93252622144419249018e15de90391d10b4600940208043072235fc43f8d82818f011c0dd85770092031c1d045778aee031e20e80c68aef05bc0b8899d133e008a2bac3cb077a3a8a01dc03b008e) (ReplayFast.packedGroup 6 0xef479b5415877e447aa00d40528023d72798cf31077a3caaa09c34f0e8d5046827822d1edd03c6078811aa80706b4a01540f8a821d1aa06c34916f1502e3f1820c979b0d345e649a188a626829f4c29b27d126760b6899ca81318dc8cc428984aa0a22a03c33b02f550161e983bf22d1500e0d88242a8030ef47a253ff8a3a146c65853fd8eca32b2953c6110075172e2db92a70c910a262e58288a7f7147c28d8ccea7f3040c0ae53f7880e3d529fac34f27761d1a9f9c58127e94f960d693e4a7e325044c253ed816e008a9f5c29706e60bf24d0c299134138562be8e14a7d31b5487051dd8daa0b42239c47323b935d61a58d74a7cf101c8a553e5835e081a95bc34b256d4f8e190831705a14f861b986fb25894f7e19d8339067a28e25f7c7c303250ae615c8bee99131cbc14b8c88a7bb0ca418d82d0a7b7130c2678cc8a7ab162422d53c58d8e45ea9dfc51f0a3a32e29d3cfaf245d36a68da8da906653e667cc822f2181372e88790f104aa4552166c2cd0d623b2c6e5538da0fa3cbc0a9902c8cb7196c7964f29a21e3ca40ac9026a70709f48874d6d802235b212cc36902ce09629c0c5950b061b92151c37905454de61b0835f167d1dfe05386190efd490e0b28109248648829bbc3690aed03ce0b680f3033d20963cf882526fd4d8629c922b0e854d4e26592e9825e3b542bb52038d9a480a12ccfaf100a20340c7825905bd42f60b593529b6742f46d952b5a56a4ba29a9c5411bdd38b61b28e2ca66716ec37052d3a6664b4c62c53338d924cca079c0f306654d2e00c829d26954d3e29d847a9ed30de40b5872f06aa3da29a4c2f3061503ce17b80f299fb469c67e85169dcf06cc00f801502920c1a151c16d0e5e46d477340f381e61ae41515345851e48261b29208a2e70d0429391728e1f14ec1a880bf0e1d4d062a784470a22330294fc101253d4cd62b092a2a6671b1c6255331851e480a997c337055d4cae11282aca64b115428b532383c600fa98ec24f05bd4c6e08291a4a62f38a43788e2d8f8e2024716530b84260cfc3be4e2d851e38b297dc07502bd4be61a1873aa5ef15f42dc8eaea55f162495752f189ea48ba977c7ff055d4bae3f3877d055208ca974c6b517214b861a98332a5bb07141224e418bea390296dc2410c0616e432052038682480c91052d9812e0fda96bc3790e5e05b48da91d30c5a398a96ac53709014b4e3668d4ca59302741204db98bd201d41054803899636e23fec34102ca1ff4401880d0f1e13c4417525382020d040b29211055a13c492951c5a38a20ba908c3410202484441752c5853e0bfa8e0c1df06de470295fc45901ed4aee39882a106654ad62ca802105454aae3b38c24a53f041455143d586a60f5294dc1ad035e0822901c10924054a4e31a873ea4fb0d6c1b08c98a4f304bc0ae52738ece316a936c7b902e949863bc8c56a4b717e43544e1d8e92399201fc209007e0832365c3731c391b0e36186cb0af5496636682aea4ab175c2cd4e8d8ece2ad26e7c3711d191dfe9c18dcf0efd494e400880e84630a9c118524780ba470c41142699d9e1eea04ac2690129490e3db87bb101a20049c7403f807e4e923dac7b51005088e1118314a47f0d7c1c05239853a0cca918c6110d5148b62da8244a453184420852218682149c084817892830d944a052118f762004156520f82663012906c0130231482609b855105c24d840c9421184222032901d1c5055d391629683491c8a119a8f8c6f10de6356a5c8c667172147be2fc820ea3c304fc18251cf8ece32628dec0070235468e2ab836d032546661a786db0a721d1a5f0c36d17c120ae1db882a99eb136c2698cf4903f207c0af518d874e0fa286bc35b0701434e2648cd2a17b04cc0968b32a177163c2c3870ca1731ec43e350af89be113c8f250678bc61c32832c5e3041941860d881af04e5416e0f5937900ce09d280cd113217608bc7ca4fdb83c609d27ecc733257d3f2e22784df1f6f14dc23c4de5827e04e40114d838e62360a6e9cde51ba63372770c5372419025604a932e9d833b047704f69a36a3baa6a3c4d31a8d3bae2a0816b26fe398c30187569dcf14f43a2862b1cc537360928dcc9dc3359c3b38cdc9d831d6c7604edf8de6463276dc44f090137ae22b851682230d340888dea9db3386c3be426183a2098276ac7c71d9f1ec40ae4ecd81f246924dcc9b91376008a765c2c90b760b32760c77119bd267614b899c9d03084c7404e4f8aa213047274ebd9fa2355a75bc5290c2a1cea75ac7cb06293ac645f874c9d5f0824107806323dd3aae7f3822f1f953aa601e811a9d4714f431a87469d3317e410641d383aa074c9bb4e9580ce051a747c561033d39966f38e6486030a5c1804e8d8ac2050c0cf4e818ca61fc273fc6f3088e12fc09b84909c8b1f047224e7b824a05726f3c7671bcd39e62b191a69c7f174c71f4e778de6111c2d2c5510b4939ce7ec81609cd7149c7354e718a4e0cec735c10302f1399672f8cda9cc71cb499687570ac6176c6f74e5f8ec6337a72ec1032349396e2c585910cd5395e0078021023539561a586d90c7a1d02723ce470f8d394e1a491989c9f111c2d24e4b8abe4e5a724c3bd1e85391e3d8815e9c8b22d439d4e4380c2051a720c5ef0b3538fe2ea87589c7b0ca41204e37900a1eda71ac8510f5d)) (q (ReplayFast.packedGroup 6 0x14cc72cc5590ae139360728ffc9c930ee48a34e278456096a70fc0e71f4537a61c18d7922ba0f2c8b48205227d376e1148fb29baf0ee41de91749b4f0efc88e4da387a250126c4c55f0a2d35e66bc8d88914700e44514d91879e3d1a6c6c9cf13a61da44bf4d89870636247a283b91ea136261e68383077e45726bec531278135e61e88383112130f61e98e48912b008400b800f003a10b421989b891230f241dd8f42911f0d2c0e08e1f2355221e14b834b26e1220e1c1933c90db15bc432c72f0ab6469a413d1b91ca51bb62ad8f8c8d3711a41c942eb81ce3ea4043822922450b9e17582e68c4315f42c386448af31abc2bc86208d1b505479846838b5a08a4347926a8c3f474c9bf8533034d177e0b981a68b8b107420d8de88b3f013c6eb438f8b3e0e3a2dfc41f1bb5167e92f94488af7013c95c457393261d6c4cb451380ae1074448450f93a21d6c4e9447580ae107497143278e621cb436f42b781720472137c1ab248d08fe3418055109103860d586ad05ba15ec97f81dc80030adc00083b7254a15ca000c2b7000207cc7454001835a0adc07085bb064e000428940e1847e0adc0fb80e1035a09bc23a8573064e16742cf85bf0d1a17ac44291d10a1d16fe713802d07fe013444a459f80e217948c585e500e24a722b9c001056e144e0f98e828a1f00b47de4475856e07cc23a85b91d2d11d600082b703e606b474183278e661cc41c1941884df0adc0fb81f3000208fc2df80e1035a09bc39987311d2e16e42cd83831d0509be13786950d1a39d2137c5130a06184420685bf0e661cc41ff826f1236166c1c183e7133509be28985030c2210342b98579005a0ffc1c78827111e187c74e86c70d92140c397850f187a30dc61686ed08f2137c1938ea0847f0adc0f980e11b190006070859f1b2a0adc0fb80e10b3e366c2d18d910b8a362434d886508ea22144418d7923a249244368da3047e515c00085b91b3d08fe2ef87330e5e107433a826f1af900062e287330e5a4b8ca2b80011b3e08fc769486d856e07dc070859f1b36168c6c488651106492444291d10d36171423a8d791b221ccc396841b10da515c0008d9f110e3b4a11fc23f1b4d364615b81f701c2167c6cd83951b2236522cfc2b703ee167c0f98e929b4f0fe4324459f878e171402882b703e64cfc73443278e621cbc2f18706856f0c9c2cf82b71cfa1c6c73042b781c20c9c15b859f1cfa1c6c6d34c1398261d9c5ed42b7856e1f8494c859f07a62542443c3f90b7208fc32442b7809e167c15b83b707ae0f1c73790d910ce3b2475390c31bbd0ade19387310e5a3934193859f1cb20adc443929912a10ade2d1804f10ce171c15b824d0bd619dc756802d056e0a04a24879723a23a6c9674ead8e5e19c47744e9b8e5a1cbc363876319c939f6398872d1c993966398872d0e3639f4726c2c12665254601694488b3f3934193820101c2366c72c804f1cea25442cf8ed692a30c9c1008e4d1cb21ccc398872f035a25441c185dd0b3619ac2dc86a892a308040708ead1d7e254474d4ebf840203842ed8e9b9dba3ab46cd8ebf005a0172726c327040203846cd83cd1d7d375e33e884892a31cc439787070e12121416a889c929732a43b68caa913b49c444e49398e661cc41c19254896f175c106432781c208340708d8d1bae3a0c1df8e4d06620c9c39781ad0b6a39a449c85ef0be2174c1398e9b04aa12dc5f6864f17d124e67348e4d0e660cc439883270e5e166c78e82731d36095425b89511272193c2fc894a9e3b1cb43978f1d0bf2269c3ad89aa9e3b1cbc72d4dd78e661cc40d683831bae3a4c2da92549baf03842f4820c81c3375c07081ff07963a2a728c4a31e0d375e0ff82031d2503860ff82031d2603940fa81ff01c239a43398e4d21b2375a070c1ff1cd2220c0ff81f504063a4c72887330e5e39342e38f1d257a3a6c33b80e09ca34cec2e285c71ca112de12a84b6935b3ab41df8d9a8b4f0ffc2d389ad08851fce2e886af0fe6096aa2fc22b2489517600883f6818f015412980c6a8b708ac7c5486b90d60a2aa2cc5d30bbe082aa2bc3b907fe169c1d08001071d4c1e29b93070901031e2e380c6a8ab0d7c19b828f0702096440c54538aae0dac86386590f963ac2a28c10304d239aa740c0cb1d0136963978da4a89f04b476a922e914716bc451544d8696466c6ec866e99db1f3c676814aa89702ec2084ced85aa33b2a24c04f00f122762e8889ca39300e48e45447872e3312a22c3bb1e55510e297930f08f1228e4518392a37b004c8de5441817a09128e4d1c907253d7e7af87371ec550fe0bb943d908615aaa1dc531256615c271dc51b0a8a38ec8d251958a5e13748ca54399ca64b0c0c95437905e4b0c2bb543586ee1d4aa19c5d707594c663159318a643032c9905431868205e2a17c36d032d50b63778494a82b0f4ca0a4eeb86aa3baa73fc5511cfd503619d940c9b030d946c04ad5843a2b529e5c34127954186197803b0c220c7412348a78056021a047d061011d226603388a680bb017444c4721868a1c8295dc16f2575506e251941aa85350a40614f5d87963d72a15d17b079a3d8aa14c0190235509e1a2817aa81b0d14a0654258022001c0615423905a2d6aa10c5490a96151459c541f9e5a0efc88d541d86be15daa0dc06f076550662f2859aa82f) (q (ReplayFast.packedGroup 6 0x396c73480d113ca12ec0108017082a15d427184e11cae05242b788650b1610c447c89b3136e04bc6f6458b9396271c47d897f025e268a2bac9e51cb603440fa84150aea10d421d89ae8aeb279472d80d103ea10544cd8431133d10564df8415134a190c2c58583070614bc2fd857510c9190e1c489dc882b241c7348021002e138c2708e5713ba05244f48103025e37b443641f59cb6240c4f240d18c8607d472d89e5001e0e1400e89cf1cd2247420a80d1018524762998dab063a474a48bc8cf122e20b44bd464383ea16442c186430c22396c4f88183007636aa20ac72f0ab615bc2c885830c860e148d38415000624744ff892d0c32270a0face5b03ea39a44e74dd1818a027407441f59ba2060c3bb81f49ba307d472d89e50ade21947368693007536ae2998864939f27c40c141f59cb636ac0c188e113ca12ec32685910b1619bc4e78547042a0ddc290876f0ad627fc43888731dd20d4c41f87b9137e0fbc21480c504e207d404e817b0676263a0fac0e903ea09026d5ce5b13ca16442c5866f042a0ddc4fb80e304e221b418e803b0c22090c0f98e8693ef156c3978017006627da481c56f120527ee000824293ef15bc8d3477f868a1dfa4f2c9e5070639d24f8c77b1d1527964d381831bae1ddc4d249ab8a42210a4d1c33b28a125dea1e9220929339ac0818e72870f0ddc1c3490382da240a43bc77b10ed22be3dc8e6a910713642b54877910623cc4a4897f115e25dc0b68903135612ec2a385670ede264c74b8757265a25ec32683ef13460314214878d10ee15aa4d1cdd1060925de0b689a31205220e44188af8a3e14744c98e9712f5220e4578dd7110625da457c4bb13ca157c44188ae93cb25fc2a38949273a24d43e1c7c3218d268e29c89a293b30414a2748438ad6210c9e547c38f8615aa4dcc369286d25264a48e9713471dbc4c9498b826651424aec10102b9252674e897a92071cbc73c48dd8c6a4dfa2ccc5270d9a46922cac1190901127e1a986370e81060e0078021003a005c24f89f71d2e26e40c1853913b2220c1c489a28307166446e898b12ba060c19d800f0042007400b849f13ee3a5c4dc852b02f21ee440d85910b16160c2ca83811206252413e8dab13770d4c9a6490393163b5c2cc88dd131625740c1833b001e008400e8017093e27dc74b89b90a5605e43db8faf273a17042af89030aee27924aec9f1093d16664ae898b13ee16643cf849f1da64e0476e88831d7e13a24aec59913ee127c007879f0042047c23b8dd71106268a2ccc98b13ee20844ec84d3001e008400e8017137626e476985990ece27ec775855f120627942728149025e388c4ae4ebf8abe3b5a74bc53d1d2d3ab69108d79a6ae11aa4f9d41d025e3b524f8c35d06c20d7c4a489fb0b82240a4e6c27d0fe3084c06587f093770e1429f89678176103a4aec55f139a22544f2492788624df2346c0bb1799127e4f9877913150e1e33282768307127c4b381830bd203e41c1838713b204144ae834d0312039c1f389a309d635e21c3c98b1e6203e44c581830bd2160c1c1800f06aa3ef40c480b901ce249c0e783e713463f84346830b04fa082c0ef89488307127c0c180f9070e2764082895d069a039c0c48967a1b2262a44ac55502ce111c4b3941c870f060c07c83870a7612042c1859501ce462c0c483550dc1060e0c1849f931623740808ead12b9060e93880f9112a2764082895d069a26b424f89f10a82060c8dc85910b0626ec70588830c8126ee4dd85910b063afc3248ef108023d524f8c0f9112a2764082895d069a26b44dd849f0b22162c2c18595031202e44c589272372220c4f886450506471a8dcc89509d526b629f80bb0311225695e80f924aa13a407c88951f7a27da44ac3870a7612042c1859523721b8224fc16b01f2162c1c3815324e24a744ec853b09024af44d1849f0c4627dc4d1853b02d60e0c1c283870e5a486c74b89cd112a0efc849449f87060e144d6847309d2127c1df9094a57b16442c585830b2a220c95c898aa53b49c41c1929d07ce49c44c5929d0b22162c2c185950bf24ae63bc89f0a53b117427552718706375c1f289a2a4ab0e1c9a7524786aa06228e3cf2d07fe3cca8dcced30abe3b5c4c5518b8db627da86cc5411e613ab607c8ead1f7a3cc24fbc9f70ee2262a7f0c3d3282d3ef61c386db0a721202798c77113ed3c7614786f324113ba61c2863f017a471a76ec3870a7211ea76bc76713f53b4e396816b0a82469a75fc9f70c3a249a756c10313b126ce08189b29d43040ca1f4e8b8eee263a4d5c9a7131626ac467853b0a8214fc4bd8e8b1d3b10bc4bf4e8b9326260c4d3898b0b06165436f84cf278926ae4d3898b0ede264c29e853912f6260c267898302e6375c4bb838307ca395c081904501ce10047b749a79d16269c2fc89aa9d371d9c3b88a069d2f0e149d04e938a5650da745c9ab0b16160c1c18e750bf53a0e4e9876712fd39f673e842308363f7273ed103083a3f8273ac08507c939a60b5853510c926ae1c183e3134d239e470876911cd269e6eb89771bae269c3b389aa934f375c2ad85710a661dc44d349298a664ac248ec91d137e1874494491d8c2a185c48e475f8ebe264a724c3f9072537a62d4945e9baf375c6bc838307760f3c1e4915f040a44f26ebcd791bd2375c1028e489cc3) (ReplayFast.packedGroup 6 0x6bc0d8827504e21a7c18b861e92db04b43b3890a92d306bc18181b1034625a473a827d0e120dd413849698ef625b2384c77b128d0bf69f283b701ca039c2c6929b0b0a17ec03a81af036206cc384851505fa375c381831706b20dc44b4877b0ee21d9c4fc894f140a069413e8de311ca1c844e249698dd22654478893311fb514c4be47098b1a165c0d6870d0e120c1447e896511e204b473c48fd8672157c0d684db0ef61dc49ce8e77034a39e447e812d12de232c494894909ba25a247ec8c11212252449484dd11f939e683b906304523dda73bc96d1202251c096827d20ed39d688c907705ba43a2734c0850bf5258e4b186cd13c1396e33a86a49caf393c4b086cd13bd393e36486c712ad390606e82709c1f433488982291f3d18fe31f83532805383608088d69bff164c2c687551bfe1d4237bc6f710f5380e260898a9bff0ddc3374dfd8a5e39626f6c103020a23226f2cde5077e0f3481f4de59dfa0ee477f484d82ce15544264de1a7e22592426c3ef1099377e0b5872d06aa46d26ebc58d035e165c0d982fd06060dcc3834dc9922204044614dc78ab64e726dbc54b0aae155469f4db58ece24ba307c77b0ede2642280c6250a0247dc27e850923a60c6c3074501862e0c8c8e985010c1d36b64bd921e9b571bfc4fb4da988624d426d2c6650eb136662eb901a9b2f077c90b478982de05c401187892799363e844903502a63ce26c6c277120609c26bec2691ca535e625f8e769aeb14bc8ec84e30a1a11ea6b7c77118d927764ee87b697df087498c4b91834a32545bec77b18d9281e2d991da9407115c09d84b293ff1bfc37c8582938f46944e3857683eb08548f38271236607d412049fb89a651424fbc55f0ea127c61af89e99daa064a4f2cd7902f1278e1a7874293bb3ebc86349d38ab614cc3aa841723ed274699090c6939f149c0848eac939704bc72749c790a61f1a209c02b009e104c0ed48858baa1ae42c145eb8ab619c21c7c02d079a0e3a20bc5db23a6180c0914035806a17ac9548885020a105a4e1c06b075d26fe30185dd0b050b162a58bef0ad508ee021823b058a4e924dbc60501260fda007c00f221526ce0078d74935f003c9fa49a7801e37824d2c00f1b51267e00793609337003c6e34997801e37924c9c00f1721263e0078da49307003c6c7497f801e36d24bdc00f16f924ee0079374926b003c6cb491d801e3662047c00f011d240e0078f8091f7003c9b94893801e224a47cc00f2791239e00793bc91ab003c9da48cf801e4f5a44cc00f277521de00791e890db003c9b64865801e4d6a3b5c00f113116fe007926e8b37003c9334591801e48aa091c00f0245160e007859a8047003c01144758786495c23a457b801e4f947204573a616206a2b2c86d1d89143e013857a882b113c26e847882ef040c0bb43858692029c9c4438386520c6c16440b3801e02c49f640ad801e02cc0564017a7b6005a0fac00f0b723e020b1c00f02c600ca0c1c00b251903463b2877b1975030635892c48043003c9f08b90803b007420383ff1f5100768bb84011f65005e66584c119a5003e00781a311cd003e00788fb0306269c2b7856d10c9003e0078017003a137420a8182803b269c47340178042007400b856f0ada15cc39691a70f1203047414021934e00760c181a70aca0072007c877001e1dac0c1401d9da607d2007c87701a216442c18385134e15bc2b68865001e469c396850f003a038c35288f9081e192200ec0d10b7d003e4d3856f0ada2194010800f034a046c43b86770706005c00e88cf0f1203044e988d51206271c0818e9726be37246fe8e010186144c6d649038ec22742467c021001e046c1c18983119e25fc08189351bfa106c700486581a2219243bc0d110ee239c4d3856f0ada219649d886491cf23ec0c148778042003c43b89a7034a15bc2b6811b120625ec473891d02061da44ee497b870624d44c791a71bfa25ec700498f8706380c6ff897b8836363249ac0d11269240e010800f023603444c188cf1206040c49ace0d1c1e469a496c37522b1247608189e2922f156c3a8490790421392481c98f132e193c4bf48fb8ed627c2479c37323ed238605c8240918f0d14735487790ee060a43ec36d0aed21de3bb8765140521b60008087045639ba2e2c33113f516fe2df85c51d92108c6ef45bf81a20e0c75985bf1d4d03060688383118e21f40608ec6902b192435240d190da060c0d280d1102a21b40c18d7d1d2e14c4308803b10ca15ce74d8572902b21dc467886d030603444708665126a25fc0d188f3218e1f143dc891726be264c6db881491c321dc4cb875b11c2264a43bc87711c23a6a47cc9a70ade038c00b8033234e0c7c1988001048123864368183134e15b42b780d1002e003c00e872d26be469c061803290ef2384068886d03064d7c43b89a70ade219401d83ff0ee2270a470c86d0306003c00e80c31029234e2008f9290ef003c00e8877018603444368183134e15bc432831d065e00ec30886a904860804743487790da060c40ac9f7134d0fee22383fb102921b6068876b90ee10523afc11f0311190e6b7941c8b1745241de913c8aeb134475044158ef61d944cb41f583ea281c3ba899683eb1dac3af40d1939e034472d8e69082a07d447088d30862235220ac5311afa4a9c43241f583ea)))) (q (q (ReplayFast.packedGroup 6 0x66c48a81a70a66188c25d84cb1cb22612311c1a7119a0d14478872d0b1a16140d7800d0362005400f8597036606b44eb89530dca0c2c08c810111fa24cc28a836f0f120394071898304161cf44a3881f1dce4c34a088dc709c6188a47ec8cd12a6040429983450d7e0da447e8905128e24924ebc3090db625944c089d5825a51424a3c5850b2e255437249258dd2261474386ef0d022652482c1af035a1c8c2f4820b00ea25240b089810f5a25d47d78577130923f64508faf218e25f2179c8c90d7e066c0d781b3035a068c17988cd13121364720830906e2254c9e581010f761ec43c5815d02c2049403a830726d2082a179ce0d034605b4464819b0b2616340d7800d003e06b447e891f06f2158c15e8755061604648fb82f3120a067c072820b0cde17e427481d912034e343bd892504fa251a47ec1a30ef6236e3b389f8919323f4464890103422754488800d003e06b40d18e0d124a256c46d8119128e04040b2835d04fa084c80b8df520620e04154924c93ab232448081a111fa066c18481a31c1a249446d8947067209f473a881b0f7239c44eb8821123124161b881af0366050c6e049018ef623f247bc53d252523be1af835b11dd23ae13e8720919323f446488e90ef61dc43b38779120224244858905034a14cc4b792931b8e230447b88eb06ba1c824e3c66504e525be141827d12dd25d62ac84dd0ae125be4758dc71209258e34f820a92ab13746fe48c99192069447e879f1231232647e819b002a007c0d388c90612051c4aa895f8a5e16342cb87710ece1de4410892b12de28144fe812d0ab6371c2b8894d09ba09f438689eb0de642124aac00d003e06cc0d6811b05a20cd41a788e30ee225bc4ef892f825a27ea464c1a711fa066c006801f061604644648709126e24bc26989f512be2752497c19b11fa1c2449b8911003e003408c830b12aa258c3b38fd1125d258e47e895f801a06b400d87710ece1de47e88a0112c62814818901f0a661cfc114863501863dca4aac709003e003408c81af035a256446c89d512921b3403a90530ef2082c27385f913cd24de26589f2919323f4488801f001a04640d3835f002a06b48ca81491246255446488d9283a04bc26587670ef23ebc6da88e511be20642b6939d070209f446249239b9224dc4f9892292ab46542978955020225d425d930f08f925564ac941d0ee21de43e2896112be1ee4949882d12a925d68ca852f06be06bc0d689f312ea058403a820b138e1ee440d83810ece1de413e89ed13ce371c4a249c7a32a14bc2c68585105a394c0ba89b513d602746ba92930bf525d63d787b9105a394c4da89eb0ef24a4c4f348fd8336003400a801f035a245473b88f111fa26240d288cd068a3a0c1848953023204044ba9195130a052409784cb201640240ae822924da1eba4bac8cd0202260490184d30a4e2524366830f20a6271c4c2904b09c20f344ba4e83868a23c400a801f12ca0c2c0a3812d1d0627ec4c04e8392ca04b42978e8301f21054743c965130a378485c88029d0725942c68597036606b41689195069e1c344c28de113221bcc3e2852d210a41ac3dc8229284d23f62b388fd034d39e612e825721d539de0d781b3035a068c0d08989119a1364720830906e2254c9e581010f761ec43c5816102ba1dbc03a81251322082c18385e90dd21c8c36687770eca26044c689950a721d5c34f873e9c8305b41858765132a247c1a7860e9c1b06bc0d883751c81244619b8339122137b6072820a9b6b404485382ab20d11dd63ba896093eb134c49049a98ee21de44fe496987ca08141f148e38ee2238a4abc4cb13d524de2658922923f1cbc1bc91b492331dec3b889f491fb1e7c307481fa02e3db4117902e8e1337b4706895685fb1dc4484419ba7ca066c17e808512e90bf60cd82fd27ca4a6c2c68585035e021407380e50bf61c2413e893704ea19943b389a88e1306bc0d690e9221a3e5480c8fe301121a7c43f911485fb4f94042891883374f9403a819b122a136c384881f05fa23a240fc81f025a04bc48989230e0636d240fc35f103d1c2617e88e906be1c2440fc15f0f5a3ebc0c98555123d1c260d78125025a0c0c48942fd83461dec492419ba7ca039403a81af036206cc17e812511fa0ce440f81a3033609c44b482ff09b6057c3d8881d1cea09f43844e7587021dec6c24969876e1c2413e8e75094a13a240fc12527ca00540728075035e06c400f81b30292051c28a881f05fe12943818969129d39d626d910e92d3136c9c1481f86e6207c13e894f8ece253a40fc3590672136c40f838091fb0bf409293e5002a039403a81af0362007c0d984db12d205240a388f10a2a24cc47e82ff06e626544b6ce47234523f6374870311fa26524b4c4db076e03940d781b1035a062c0d1819b131209c4499896912da050c27482eb086625f24b6c4db01ca16340d78597035a1c344b284a5221e0bac8788fed0866075494449698eca4cb44ca42fda7ca0394073929b035e06b417e830312d2259473c812d11e2068c182896b93121d944ca4969835e0c0c2c68585076e17ec0d68e7912d225b44b58e75025a09f4475866504e925ae0d68e79035e0c0c2c685850bf60054477812f12d6157c73b91ff278d39de0d68dc70ea224c434f827d203125b64b6876712e1375e2a09246938b) (ReplayFast.packedGroup 6 0x27430888db0036238c722899080bf066c0d8805f061246ac006801f01f2207c0bf811b0346006c47884151d0d017e0d8819b235606bc0d6805e82a3066c0a8835311a2188c0d681b10482500c30881af01ce0b3c10546238e12235a167c03b0b26156c4e389891bfd0af646688f11302040c7434151833616142cb860f0c4626a4167801b132206940a8834b057a1b844de88cd0a5a24cc0cd81af001a007c08c810111c240943e08253116a3eec071899482a32334397819b036206b40a89403048223c4308809d0076391423391b5138e1afc3db88c512aa3ebc6f048418bf221024dec6c912a526560d881ad235609144a986110d924be24c6c34f0dc9188e4ca86231321006e0d2801a91af235c4c649898b1a16142cb89290e1a13842fd45938b2626343bb89888b271dec2c9858d0b0a165c95c497992f21de44de4235814e08d441640ab811202aa471c8e31199271e3978373236926a64d4898d0eda26424cac6230eb626524b5c52f12d5246622784dd0965183e30789191311227e0e2889e938b011423f49c1814e39124dbc6a70c061aa24dac1cb134d26c614e93928d1f37a4115868e887f0f1421f49858a12141c91a8e1723c90426293810908d525fe29483ef09f525f629c896e92e30d54a07496f8b6616c439f496b89c615c24b2c00b000e05324b0c16f10da41820fac36f042a09c40f5872d06a607d4436816f247107d61a9872d06de0854830921903e9257e81b81531e75256e2a7942c92230544488478986ca1e220bbc52702ed0e1629583848b3304242cc469b806e1a6a448c3d1112125661e58c3c92af09fc7404867809e219a442c1b31109253e2b08a02929b0ddc6d244158a5e10524a3c5b3250125162ab942e92030c8c4804943972229aa498c40b136d171618f85c483030aec0c0811c92570d149214925867e4baa0e9c1ab03a5248e1b18da092431cb46f746898a6e1a2248fc72d217924560b7934a922706cc95a491182da398a485c365262d24262d892f68573000415c490586a64b5a480c33112fd23fe2af922317de27fa47ec55f13fe1d5247ac29f0d7923be229847a91db0d344d648d186a62342474c0bd1c09239639692e091c314b40d881ad08ce20bc04e91a912a5237e1bb833291b70d4447040ab806202ac922438f8b5e0e3a46cc58d0b0a4a6c73493e491af1d8c4ca48d18c6e500a167c1af03620b3a465d1ad02f5207e161830a8eeb1de446f47098ece1de45004707867614ac0bc42bd857a254a167c377138d0af600d877512b5006e383801b0e120af42c2800d003e165c0d6811b059d1c2600d87070b0a003400f85970dc204648ca8e570e110af615e86228f231e442b8401b8e0e188c7e8830b0e0e003400f88cb12aa046c40f801a919716142cb89550dbd11d620e84748e0f1dc438348c5803e003408d81b3035a0c5c1b982d10616393c384c7092075207e0d981ad25f91c1e40f896113d6238c4ab810113e61c1a461c447139d207e4f5862311c6207c1a581511212230c46288c98f6e3ebca0e48c5938214ac19d81b1035a4b240bd48c3903e0d2c0d881ad017a0902460c3091b2d207e311892b118227ac471833b1352371c4a6835d103d2306141827d13fa371c4a6481f870220647d7941d0e0f068c48446238ece1dc450242bd8a5e1374958419b80360694464819b0b0a165c15e86e10616377c1b9896b11b6006c0d282bd119216142cb86e103360c2c6ef83730ef625aa15ec01b034a0684464819b06120b0c15e89ad0c4625944c488f112f2136409683650a3a0b14217897c8c47006c0d28919035e06b40cd88c9057a006c16185410312039c10580e30db6068418489ad034a164c2c2937f0c8a17e44e284eb003e00540a3890105fb136467a42f384fa0e0200dc8c90d7e066c2c68585035e005400f859700361b8436f8309057a0bcc0c581a7028e0bf448a88cd132225941a2852d025a188c3ed876d0e762634308861b12aa1aa44c29205040a1bcc78b9075071e428a311c96511563ebc917855512f90bf62c285970dbe257c37042f385e623c40d1815112d50bce17e81a3123105460b6891e803723240cd858d0b0a003400a801f0b2e0bcc31188c302a20c240d386e50232006c47488c111da23fc08087670996242c4b7902d09c640ac1d988f5077240a200dc62303360544184891111860bcc46486bf12460d7c00f80150292069c00d837306de253c13e838110323ebca0e90c71391006e2c681af0b2e06cc0d683070dd21c1c2ad91f70ef2006c13e881f283a04bc26587c70f621e2c0af8db90e45207e4f386651289006e1af8015035a006c1c0881910363ebc3dc941d11b225644f38721020219944da8175128a037c4e4863501963aaa0a8c8c30c460bcc464819b11de0c2c15e86db02a2230446588d711b21e260968d7882a3007c00a8151034e23bc30f87670ef2207c47487891215230e31182f31192066c00a801f034e251c18482bd0db623bc0a3861f0ece1de440f88e9121623043c4c96f0f11207e3968611007646d4006801b103e230c46588e511be04b41bb8de3118a030c468827d1eea100483d481f8676241447e881f06ee25c449789e0920b244c49089f513a923f613e8788903f24c449789428f130cec390838110361ee473889db1bc626c2311c2f31192)) (q (ReplayFast.packedGroup 6 0x54c815515983363902899c54726a1442e2fa81ac8ebf0a7c18344b5868225220f8c21903e109e633888a904f112c625a84b1251e113c3af50e9a3a61d0429c93b8a1b70d8c4784d898e5e362286cc5b124590e9e1d385d50969433627e92b28cdf3e2433746cb8abe1b2a774c097275126c610b809a8cdf3b7433748f588aa23d21eec3db07b912de95284b687bb0f74a054641848e4214320413d827a26c225bc4b71dd123d637e88f49dd3083477482069dd73bac89950bda63e12c27ebc57d1fad3f3e7e78244a17341147a881532131421612385b9048141d63b78cb8a0df1dbc58550678a0222640d6866113ed418e1a1834114f9412e3b78cc4a0631dbc5ee49778ede30a2266c521099a25da814c28f02020aba80fc77b203d40966138ccd14f62784636501f8eee1dbc67050178eca1ddc671501198ce318c1c48c60a013157c9ce493f89fe24fa7f0c49f1f7b14044d485829f774a3c91b4fb7913227da7d9c6dd1f6d3e5622784b100de4a8a7c9c36106b62bea7c0c35b06ba2f127bac56106f21d543ab8e550cba22627b9c53d10d93db636684f3139d3cc638488cc93bf157c4ef451f8a3e148453e4f098a42146c53a4eeb88d240b2774c5b50bf53b5e2508ed69dcf29c460e89e118c537ae0b78dea9dbb086412348df8e5e085446f4edba54a43f276bcbe321860c12150c2a127253b56316931512e139ee73d83049da7182496c4ec9915247da763c145027a008a3dfc1c10f7d3b069438c290d8e308275fc3790c5218cc4674eb386a205ac1998dd9042a19d2756c4ff24a11c1614b8306873f1c1437e839e88d71b1c2354eab92b24eca3afc4ff08ae1d7a35ec4550d793a9e00c845720dd3a86004811f1bad3a7631e86e49d3718dc8d9429d853a239274bc3f726013a2e49885169d0f1b841954e838026001c08f4e818dd205326a3c4d91a8d39de3b38bac9c2704047094e6989c60f92731c7671abd395e184870a84631f9c19b835d042608c49854e4f853a008a722c653250903d635b80f508b5390631e862d035938de3bd8cd49c5b194c6d44e1799b21bc46344e0d86de4e1a702c76d19a90be617c86b920cd37fe8638cbe9bfb1cc490c4df58dc24cb26f7c5551bc104262698108989304040818c489bc30d940968ddf820650e21f1c3e30bc233a26e4c52d105d370631c84109b730d8c43d4db58aaa34ca6d6c12d058936963e287c70efa202498e4da18aaa35e26cbc353112535e632980cb218e47e46d4414d9c5a48ba036c06d029935d62ed872d1152513414b90ba99fb14dc059930893f317844fc4c3d9132267a617c9e703592c4e20b88c509612a0e2af8317063a47dc9e888ce94d7157c22785390e5a1cfc8e986d7062e0c7446793cf23ed28162ea86a6940716cc3544a018be61aa24ffc539035e1cfa4fec4330ad527e68f183b500d60c124ead0c7019627524fac5390e861cfc18c863b0c561b8446590e10e1127b619586650e021bec2c886a493d70dcc37d875893cf11546d746238e5e47dc49e83170c46145c30291d293c30a3c90145018cba14024cdcbe3089e158c182899b0965277e381894c93b7037418240f381e64cb24ebc351017206224ead1f90855274e2b08593033d272610c821720dd271e44c88cf13ee0ddc2ee866e937f24c424e4115889e14ec36d8115090126f62a08eda935f4dfc3cf8625035e26a63308daa933f157c22783790b262f8c0cf9335133712e426f90c286030de43818300932f036406a8022932b19948e049938cb21d324c8c6bf26cd262671f85fa9233156448c497b875a4c4c4bd498186ba23aa4bdc661122d25e619d91ad105d2586192831d1125254e1bb8892927714cc2b849398d9a273a499d3571cd524863e68192923f155c3a641378de60d9409b85a491ff21843e6887c91fb0dcc449441385ba104a47dcec10ef63b043b7876519c923e636a81ac91e320bc71b887a91cf18ac0d648e380d6226a470c5330e8d121e243908691b3068c58948d781ba09d246ac8d50202041454148d594a2040c61741d784a601540eb41f58b6e18140d6400d801a07d2468c00d12c1233e00688fc919b003447f48cb801a36b2462c00d137d226600689fe882f003420b4893801a274a056c00d015902ce00680b280430034010400f801a003a43bc00d127121b600689ae90d7003467e4865801a267a3f8c00d13351dd6006891e8ed700344cb4709801a264a370c00d12f518fe006893a8c470034490460f801a23ea2cbc00d1125164e00688f88b230034473458d801a23522c2c00d119d160e0068898859f003443b42bd801a21b20d9c00d10c906c6006876a835f00342c84123801a048a0d6c00d0b05008e00680228337436c3a1415186321cf435e405fa68608a4435401b8cb21fc200ac15502b23c22006c00d033600544688592802b183c006c1a5001a066c468858d0b0a06b40d781b106a60904073820b0bf623642998015003615c44b4801f8ab2478a00dc19b001a18fc0d681b106a609040d188d111b20544a018611007606cc472858d0b0a06bc073820b0bf6006c184882106b2027427082bd12f21dd4295833b1195006e18589c70c4500362c2859700be1b840a8801b1322254c4de81a5001a007c4718119020240c202fc1b303360d2c0d6805f05a21afc0d887bf2356) (q (ReplayFast.packedGroup 6 0x198c8f2405f9f463f247c8877b10e23ebc2a5922f00be0b3e3b28c7080bf471c21781cb06de159c47d937f0c4a18bc308879f24ce0d542a0872d0cee21cc41c816b238e20d404e8dd7231e0b3c2cb8417053e066c26c821b04ce0fdc18392ad00bd0b3e4388faf24de0b3c25385f90d4d49be5f08ddd818a4eaa0f7c1ef04e9044e1b7816b06a2085405c91b3210a37f430785971bb900160028794821b044c086926d81ae036c011525d83be495692e85149c9f15049bf86211f7926f61b7816b042a0034472870f01ae036c72744a799a20e2465640ad8a821cb41b7816b1bae04f407180e7015a07ac0a2827500e60c1c86784a6859f0d542a089bd01ae036c07182cf031126f61aa89bd24aa198c32f8864a4ab0dbc13a93c303d60b3a4decdd7137a04f436886d724aa02b2933c0b91d35495e16786d70da2036c92ac1eb0b2e09d2928c33d0676287a918c77b1611405e1bb855f272e199c46787550df219a41a98e41113d3e8e3bd90169f231d943bd8b0c9d7f3afc53f4f8b8bf248c25d2c51d1f1620843b28f911f4620b45bd8e7117493e2e28e87651f223e2c7d1c7b910e615ac217877b198d3e463bd8a7e89a3152c2684b6790e221cc7d787b9245e2d9a7c5c82f105a2d626d6c12d06ca36b2131c27f04260da41f7865304c5017e02f8086806b3e8c7b78f8b1f223ec42e883bd006910e641684392879493609689e8a48f0404a2742d785ae0992922c42f287948b603f820aa00310bc4d54fe5868a2522268c4d113b13f767e88c9a9ae718cc6b94fa98bea1aa202fcfa900be448a73cd0011cf23f9412a8fdc8c1b18341fb522b81d201cc15e4b67928620b45b351e58bda1a9a825d42501d118363068332a00344a4881825320010b5e16b831493a7274c8f2497f8ef6412a084c6cd02110386392897e80b301640705133885e44ca76bc4a31dad40a61a090288def0d9c37b4dd3a03e374a831c33720c53e4e1af8f929d370d4c74d48c1842a145234dc36f1181168e2d5869a806b168c01a40e18b9e038271dc4c51c751bde09986f68eeb0d543ba521b86ba0d7c56952198a020d3c7de858309fe1d043178591113236ba0e5c77b03953b9e07181889b5b0404a1c41cb839636b483a842f20952dbe4168b6e9b5b36b4773876519753ef61a785830e853b9e0e58dad1d0b10bc8e34dad83963a146d68fd10ace210c7de8aff18c648b426c812d0f8e1ec40ae8ee7243232c2773c103020a29c47738c1c9f7b159c4218fd1085e2c0426c8c65245e04b43e387b102ba3ef465e9219935e069a7dec103020a29cc60f8ee79f7a1e7a742c1cb06f236b47b48501119e3f443178a6b24063a14658842f19793a16742842f1dcd3a16539921918c936b60e58437886e32dc2178cc2886f10dc21e8cae83971dec74281cb17a22b3c28e921b1fa22f041b28dac9d0b1dec74293bf0396159c83788fb06d23f446d68e898ede31ba742ce851d121d9465d851d0a961364922856a9d7f20b45bd4e899fa23a141b48e8923b6318c26c812d24560b12744ce8503963a226d6c4d91b593a2626c851d1fa20da42a582c50ad604b44388faf1d7d3a160e58e850eca2c32742c1cb15fe3f4457683630a3a13643bb8b091f921e7c9bf8df10b6e2af4833821310861b4c2b58adf061621c4147833f1d0a3a24406524590e23ebc8638cc6a48702e45e65239842e08641fb522da45e318a915c52127fe26bc5384ebf95da431c63248438a8e152c58046ff905a20bc5a64279a846298a0e5c77b0395092699686f90dfe1d5c1bc816d06a6274c42189051c821d0413c85390c164c546ec82b50491210e4e983790a02479424f85bb119d072e0d088432096210c83a8843039613642a393bf0ad621cc3dc8c3d9eea20b42bac76f16f1072e421856711f6136442193bf203e151c2b588730f72072c7ba93bf105e25da0e5c9d3039615d24e9c379016a02bc07189d283970d2c75f91e5048e072c0e68217043230f22bac8430aea3f863b78cce8aeb4efc2ba8f758ede29f22bac34b1d7e0de42ba809d23ca091c0e68b478432233a421c1a1168e29c46578fe10a8e148426c856b108621cc60e87b901a23dd45b68821118e32c27f0d1db168f3f8451f8b4724371d945ef4b4797a6151c28e84d90ad621cc3dc882d168e210c5dd8f7523d31ddc5ed4fe1a3d23f8490d92238eca29fa90dc4d90a3a471c2a3856b108621cc3dc882d0eca30ac5bd94090c6e33440bb809d1c1547a680b8fe186f247a42808fd1265a233c37f862f13fe480c7f08a7318ca32f490cc9e1183d480e1a786d90e813f861bc8501119e18bc99686ff13fe13643ab864d0dd214742a3856b10e221cc43a883f100a1ee43d89133018a0c140928fd11fc2298c1b1887b02ba0b8452780f9051a0d3c36c81c905a13f86417882d1fc24fe45b84fe19fc20574610c103184147a699687570dfe3e2453591e90eee330a8f4c4d90eae193428e85470ad621c443a883f0f6244cc0628305024a1ddc53d93f91999479e1a785830e81479675f8244a3b71ddc65b46518ca2330a8e3c765198d46068b183bd230146e63f88dd68087073c02280431bad46d63f88eca8dcf4f7c83186e6a353137c95151a782861c0c4cd51958dfa4b1276ec1ad1c823b72209c5cf08254566396937f0a8245628c5cf2d20f6) (ReplayFast.packedGroup 6 0x3dbc1168b8894a701b452941cb8ef6072a548c77b1965294e3bd9074843f4cb410f870c937b04bc134c269105d1e4e2778792936704cc0978af090eb14047de87598afa21d2130c3730eb2098418349118a021d5c9968661121f1bec37085912405241e4408a53020a2a42440c101020630da43ac66111951d0696188c68c8b0d9437985a487f70fec3db41cb839629c225ec06d01a1129e19b838080db1dec036442f808250a2179d19304f30ce41ae82f280db01b40d082c480db1ddc03682790a3a017c53d8cd516ee1514262842e80db1ddc25e82c504f2017c66a84c51f4633544828539199a111c3ab932d06f229ec0b68939184e01b46ba442f905a1ee443984a687f721649bd42f587f61eda162c279058a1ddc58442c584f210bc7e484bd26fe1e7c2db835502d6017c3a086450c0e180c3bb8cd5086e04bc262854b0e5e14742b582c510e22d9c1ac83691f5e487c1998bdb10660bd48d847418eee09e47e484bd00be33543cf86bf0a3a10dc05c8dd701f204bc26282c51c760da41b28ccd17b626f463646ff830649da25ec279203d129e21b856a885f09e47d14269820209a213cc741094e12f442e805f094e12f426c87411ed24cb437487570cc219742e0851d11021c3410f834f10ea1514483842f0ad621c443988050f721bfc13c8b59149d241e5e98a73183e436c632488189b2147437d86e10b2227fc90188750a8a2204217856b10e61ee442886ff149e244453a488194e6307c65e8447127121d665f85471d0921763ab86610cba4cb431b849f17c627fc3588a030dc9210e5b78a728e83129c25e805f265a1ba43ab86610c9a170428e84d912fe151c217856b10e221cc43a883f100a1ee442887b1226603141828125034230f43a0870d1d121ac435c89b312ee0d2c092815d038238ba3a0c7570cba4cb4370813f02720af46b9890f0e8225da10fc7570cba1704996837902da1cbc35886b9093e087c199477588de046a10fc21f17f6312225ec4a700be159c7e48843253a13143ba85010a824dfc41089071f7a18bc33088cb02964a6c7108e231102151428e8b0116062bb437983ef088e217425e48819102495c41a9010910314741b282c5085e1e2465e477580be129c7e48843253a49e4332832b098a15141a6816b0e5e1474837897f025e10bc2b582c510e20d947d78e8910661dd414b891d018a086c440905b236949e602f84a724f2210a92bc51d1782495c6325279a4f24a762b38b05253a052c634812d0ede335c48384d9197e10bc84c484380be129c7e48843254e1514954927906561ba44bb8e89029a41ba954d29b23cb052c262856706aa1404185908b09ca13a4432866123c94a9e42184c50a8a14749538665065627b4374897f20de10bc097856b10e23ebc42c8833092a0314211827505f6427a953c37302d61cbc93c8df10a020d549bf862f1d43232c330891510ca16446fe8fd51d42087a93cc4c50a3a40c44bf927920dd210e5828c230a964a74634814d0dd20cac421529d9f2227b4421c4d910854a6e099812f15d9436e09990daa00317bc3534843908614745828cbf17ae10bc3e14f918ede335a742ca771846400465f4e35829e280c37043fb82ca0fea5d2c64d04c9129e5d281a100be50843b28f9100be4a4c26c91db174a4dfc312879f1c6a30ac41085831d0a04bc28e82c506d22f7c41a84a69c6b147494d8cd1020a244471a9016a5371e7c9bf86250a3a06bc742812f0ad60b1443883691f5e2f7c41980c50cc52e9602f929b23b64a4c2a284c517494a6e02f929323b626ec29c849f0d7e18dc9bf876514fe33440818e851c754a4e3b28cd8a4f304bc92bc369085e0b128edc56711f53f6e0998af89d0f1404743862f23a536e685d94349adb0a0451b406d86f205b439782151baa03748cf830500da09c2624cd6d060902fe0048007017e46e2550c1331b7129666248a59020a2a82087c1c1021d2f8e24f8501265a1d5c2ed8582870f1cbc1bb8dd5042a0d2c1c3935d01ae234415e934713492d6609986f313674f2c43d8363147d043e397834b133a085c1b9829702da376408782d10daa1b744d986e10cc22f8a087c117021e1dac4cb8304800b001403c49118d9a4c6a3a0d3cb1eea0d4c280863712221d0429c86bf263629d2487ca77105e308a3f8c339066e2d621c1c3550a2a198c10e8864821b04344878fda83cb02e418481c123560e0c10b87f100f607949b550258dd21a6a80bc4c524f128b62178cbe839720bc60e405f80be072c068855f273a220e3bd91da90f30ce419d8a2c887b4bec074405f80be21e4217843d251121e60e5805f085e40243bd91c680bf017c0e5888306ea037474781a11b9e159c7d18dd3265a1d5c80b86f9094a12ac384877724ae4a1c81292030c224a2443c928d8ef629ea944c77b198540963bd9024a50f1dec5bb52578a724f4c53548838396017c0d0900924ae1d943bd82210a3a152475f87b910e6220a92bc37501ba3a3c0a0813b0eca1dec804856716f6495c47d52818c32338292cc33f051e041492c5271838e083a2a4c5470a92331a937c08501d1495e15e8e9a9fb7495c3cf46638cc63f6a934c7650ef62dea3bac36f24d1017e0e585671f92017c2af83772012392c3aa8dd30cce19a43ba405f80be3e443bd854b0a3a1364742856a906b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18842db87e50da224d448082f904e509868b98cb482571de444a812b0ef22ebc13d8d2104c2325432a8b3b01ba06841828ab1024a1b0c56a8c568d8705941ad8339051e040499686e910f623c4403880909e21ee43ff880f265605d232bc35b06720e04492881a8cab34ec2aa8377236a355c2af822f0eaa3a0462b42618ef209ec690812b04c2314459d42ad855a1042130c77904f6348409586551d7a24dc08182608cab1de413d8d2115620d544d680f9126e3af2130cd4b026323344fa862b0c761b4438488ca82571de40958c95175e303495a835d06722a4c59d81a1156209e440d87b9124a231c8d8412b9bce1de46df8b3b181a4ad45d7827b1a42068456a8ab104f2206c3dc88c71a96469c6ab84cb103a1e2c3d888190fd605942b182d504260d7419c89ef18ae0404118895d1a760894052809f024a04c4095828d060a09843c18787018a1ba43ee928504be4a2c32a86570d861c8a6dfc779175e3034549cdbf04f124960b28924894f2a4c0b284a698a30374182837105464cb418d82fb04e12b561a782a2924b04041478224894f2a4c61c8c810202129c147892493cf0c2c9548c50924b089440d4903869e105c8e98903242d233656a89f513fe1b5c33488ca855b480c99642318f72509c0ba84f1046108be117862b0c763cc444c86d313cd08be29e941315aa3dcc36c8669119908963ff87b902f205d415682af09e208bc11289249b6b15446da52b983be497420b8274a40718ac31d86e084cf0ccc13383068447059419c8101044535c626094509acb206427a93a6930713f40cf460b8aee4ae213dc779112a182c3bc8c9506b62ebc19c827b16760684558882d0e421edc95a8805181a4cb406e86e9060a049443d8c57104227ec6a549138616010c10748958ece3592305cde704f63f443bc8baf1676355c19c81a109962ac4295882d0f72206c13c8c0d01ba0c14092826928a246c213dcde707f2182c13d8779175e325462b8d3b0aaa48bc3e28faf0f7220648da882d04f2355c5588c0d1c96199c727460b9bce09ec1af83f91fa21de45d78d3b18ae355c19c834f104204bc2658d4b09ca51444e588951ae22ac43748c891c9e182c90f42f382d63f64727427b9bce062c2ef827b054a0fe439682f306ee1de44a18ab1236a05ac1aa937f0f3e480c6ab86210b6e1b4472589131305495e20b875485e70a943bc8baf181a0bcc92b52b999223714699525782ce250c9789256a55330146488ba7029636cc70d857284f70d7c13d852b286e36ee75e8de684f7379c6dd836f07f20a943968fd10ef22ac46ab816b0a820d549bf879f2406132c31085b70da227cc4c189010e1203e490f818905f2038c13d525d86de4972021c3550a824e140214dbb9bce36ec95492b5850209f45d752a986be129c40c8faf0aee3af63bc8ebca44f217443a8ae4a4330d4c31b85011376127c27e8539244e160c3309218a44f305c6208c4b218e1e243e28c510f722e2404e92a89cff39fc9138d80a56732649988d4e9407280c46752a9848a091c0e28323119d38d64dd8539054a127c98a86371c693636190832986520a6c6c650658f122e7a2eac32b252e17548324a819502316a94ec665253a0caa953c3550f3e4ee494b529d940a4a5e280832b273a13f4091527987de41d293bc7671765486635087509547286c5348aa30f122aaa80ac50113fe06bc31790150b2126a617990c6921f26a490c48758a0221d40a78701121d495e6068baf18ae15cc64a524b986e33028b9cbd9131f368466042238a56029ca1387bb10021e3c14782ad04461c82436c7c102f9023e1a98215048646cc1bb872f1baa073404786690cce263c282886c8b3345cc9ab85989c5b032c7165203a6fe1f943cf4b13962636aa8f2c89913cd46d63c48f1d2363352c4108c56a327436c665513ba1b6352a899cb75014e29e280ac6e12029436e22384bf127111ae223846aa0eb15349cf504f86120b2a820d1f70eaa4a5c2ed88a90e1a12649e85011869e224a350c5d50d41098e218855504c53dbe92587da9d6b3ad48634ea18a5e11f2743c2bd04893a1631986a88c7f156c1b9868123ee18fc37d87010cba442c3544e3b8f9a0382711c6e10d013886369859095e32bc41d64d758cc60dbc0ef93ab0a2a197c194831b02460c1a631c34f0e86474c36c86d30b2e164435385d904e931264b786a88ae70d74147857304f130f63dc8b8893bb27744164c378a561864053882d2276249a5f1c3790eae4cb40b68e55131e09246ba4b898a56501a136c21503c209b495d82bc96df24c40744b6786a618f42d9874696b345d41e88f52913f0d4c31e889e853b08541b7829c95e317743ce827501b60eba488c3eb0bae0f92440c00701bd0bde17b89348917072c25e8a530a0215042458fbd09f71984800448b80da12f40e58a5308323da402f8a911366479220cd37f0c5e37c42a0850106aa05ac397837310ea3a1c75041cb80da220c03681cb0ef629c20e5c4bd00da017c7e487570cc2294c0e58419069e087a20cc5211522131420c813304d21dec60e44198ef6318a0e5ca5300be3f2425e932d13f21d5c32e86610a420594036856712221bec54881cb10ba16442a284c50f761ee43e089ff0f6221cc272811d110215ac820904f02ba381c092848b060a13ec071902d0832) (ReplayFast.packedGroup 6 0x3a341ccc501265a29ac3178898870729a41c185c1239d0e0e6c28bc904fa1c846408635055e473a179c11d253e37dc6fd82f306b60a3c2b983830b82409c746892b0ece353a1c1ca4713c22ffa179d29f023a0cfc5348c8d0d9a134c9108949206e1eec03a84eb100217e445282b0855f140499687570bb627fa156c03f034d0a4619f87ff271e1df2111cab50446349201fc355007e0a445ba80ed0ece4a745d94291807e017407681a116ca2d545ba8ac502ce1d9c78e8bb313ce26bc8f58b9f09a62762021ca05065500fe02e835501da00fc14880432556316a021c0ed00ba0c2c0d0803f00861e7c9bf86d70da218940d685ef26450a4618592970baa03943314043a54e010c3b38c6b12162c1a021cd4f167e326408284d3025a49643da815c807f017418581a1007e309460b8bbf15ca0ce4109827904fa206473389230196310201fc0ed00ba0c2c021879f26fe1b5c3688625035a17bc489803f1c621a9a021c0ed00860174185879f26fe4ee475785f90d3e33d4275910f219245541148f9d02fe038c81b8fed020a095c5ff410d8c6a370a056c5010eb2405202ec0ed00ba077c056810d0522037446b86630a2a373c32f831b10ca0ab2148c0ed00ba02b408681a6832b0db40ca410d93da337c660855303be04344f68cdf03422c1c1b683550a8230941b78ccb020a134c4f481250f3e4dfc98a93b90b22048c3af40ad8ece02b20cacfaf116e2f848d180c5024a4eac708925c815b02b402e81df01da27b462d8ab5032a037446b86630a2a373c32f831b1ab6436c4328d4e832b069c056c05d0ece02b2086c3550a8204347738382815b03b44f681a126f22cfc46e89ed18b60a4449b8d5b1b6e0d542a0836f03be1e7c9bf86bf0c4a06543e287ff265e0a34056810d1a9e4ee426981231c5627a20cac195032603140928d7485230d542a089ed01f204140c48d4f01c60e0a11bc0b3082108c653c91330a5605f20a1c7110f8a1ee43ff93af02e90296312886480bb08dc0d3816d04621c9c07682d50e5a1d9c4c38b75184a2f6453c833f06d6084c08082af090a050c6e78561018a036466085530cb2017429c844f0a2e0fb4052874d0dd246a425c90c324021a9a052c16504260cfc45d88bd0f721df43f7878d02ea0a44132842b013e029444e81350732470a02eccc10cb2154c6e780c506d629e4612811d199604f436684d3129248844cb89cf0f6e009427b88b70fd620fc214874d04ca017421542af984a29e4080836b067e334c2a786ef198219643a688bb0f7220b40ba82f919690a9e08082af02b908de0d0823105aa03b41798b75184a2f64583821306d6155c11b8cc10196196486387c911ba1fbc3c68cb504ca0fbc4e8842b085a227211bc16706d60cfc10983550a821c9c43e93530f8a03e43f3930b26fe06241538611046d0bce3b38230855b3094669919314f108c607682f319be30445d98c5b0fe20d7413e827910360ab459f81a1156a059439082311a4a0be604e863508210bce28084190eb2069c99686fb0dc216447d442ad99be04ae4d48d3e81db03b40958cda84ff131c8cb413f889e3622076c12b16ea3994076813f069e0a8c13f42258de604cc2658edf100e202c3be885f09f2124209fc12b184a03b4112830b055a03740d08dcf14f2334c26582f9198204fc73242ad844a04ac5ec82f31cca04ac0768c2506163f440d08cc114f2334c265813f01c60ab209fc54d02020c14092813f0272057413480b30f5a13bc42c848f072e49bc653422582563094076822504fe1954732477f8636105a32ac1a114f2037419f816d0e5a158c1828cc1024a27ec6658c5118d619146698ee1028204ec1f980b3004601fc07446458202132c40186f30a9a0abe13487930f5909fe076812b196a068432242259cca04ac61280ed17b20bcc0d08a7902020594109827f067e1954635828f06c627843fe822519960abc3d787ed0d7e200c6698fcb1982329c72284db018a39ea32ac0ed0ac604ac61281a114f2040429e816d0e5a195466990db0996332c9968757240622a439f83f108e6443a32ad1a7023a409a179c0ed025632d43bf81a114f10b2e293829720be0b2c07c86bf13c909ee917814d289e1f1438987e484c7231c4168d1481db04ac72f812b01da2dd208ac4cb1a8d03b6076827b02562c1c6358365025a098c5ec8115196a14f411782f319a504560958619022a19169258a78822b04ac635812d06ca191466981151996148c2698cc107de10c42aa922f13d21f1407c8839272a375a322c541025a0d94179c4cb0f124d4c3228ccb01f2111436d848084c704ac5838957198103b613d812b04c633040d38b0712ae2f6411780ec84c704ac583827b052e0dcc1a78cb51982098c61b8bd905e629e2076c541052e0d3c34d830903be247420b93eb20b60724076814884f704ac5ba827b025619543c38c248fcb1ffc8144787960e31ac0d3828f067e0d544d680f919821554917814d289e1f143ff8713055d19562ef812b160e09ec53c8cc112ae2f647e88355135a03e405d853d19a604bc265815d0f5a3ebc41980c52572205c074427b82562dd4095827b05f3492c65a427b825629e40958b0704f6309465a8c6b104a3304131855517b20534374943484f704ac1308a791fa20dcc396816b06aa20949bf879f286a)) (q (ReplayFast.packedGroup 6 0x7a40d64209808600fc05f8be31cc907a62f780e728b21a9a0a0ce550c6e050424f418986462d1a085c33b129103ce2ed81ac817f00fc02180f3034e070405c8dd7017e4dfc3cf810b11b618b440f85830b7e01ec0f4936a81e7069c02181e5007d03b6282850b24ae24f204ac0070231010e01f8043012a499c0d38e9b042a0d4c49680dd06ea197c138826d113e166a04ace65012a010c1bb803f042a0d4c39681a701ba158c07940958086399401f821502d60d4c3cd837722b1010e04a804317b232d4076818914f214ac6128c6b031229e401f8637051e0d8c1a9820919be1c9c080834102ca48440bc81b50f6e08441214209807e18dc1a9885d0c3d03b604a804317b232d4076803f18d6336c53c852b184a29e40808341051e0d8c1a9817913c21edc3dd8ccb100a200429c87631dbe40a466f8cd30d7e113c3a3862d0c7a22640d3899b024a11e425d826881db336c0d0898f160d010e04a804324c2062461c8a5b177e49cc01f885d24322b92021c095007e0c2c0218df1093e26ec35f853904121d9c9598ab480870254185803f008603b46f38df9120a14e4104c03f023a4a7c0d3824909ca045481b4123810a0832076d0b3008703b401f80b91bae03e42a081a1012a0c2c1a980430412379c9bf879f0c5a11c423b81af0da224dc091855f1625082631e86d712e1048e6028d570502052c6d98c91180a386ca2a4043a6fe00fc04a81a10172375c74191ed1daa03e42a0830b06a6379c3cf93b902463e243a889f70a8636cc02191e313e2121c8484095807e025431b8209043e2f646128cb5160e068442e8a7919be33041a081010a5620bc32c855306d61edc3dd88b710021d34377871119a60ac46e781b501c6091210fc7670412025401f821f244e316a10fc095007e18dc1a9849f137643a429c93151cb638d401f4209812a42cc0c4cdf1007d025670e80950312337c66d8bd9184a32d46608b070ca6068453c852b105e1edc41f820919a6373c8d380c5199636a42698f6c841314ac41787b7107e132c2a682691b9a36a20c4c095007e03b46f387791d7a315c59d8ab1120a14e489d40ed834237e204ac09504c2336a04ac35f012a379c3bc8ebd1a42315c7498ab0812b00fc05c8dd701f224dc6dd40439a6636d46028d571af2346a01fc0ed007e0d3c6f1804316ea03b401f927710ea243c0f3882116ca2e9c8328ac4808700fc0768043031232d40f388211996134c04a8c6b0412068453c83450206514401f81a114f20d1411887b70fd61e3c0b280ed03ce337c1b38727043e031406e8cc117b2196410982d6843f049401f81a114f20d1411887b7116e03b40f38cdf0de20d9c747837517b233042a989928413337c63586f11996134c29187270e16334c272854f0266111c768937b10b636744084095807e208466580ed03ce337c1a7872d0342267453c8165068a040c11887c10412025466942098e4e4d020f3c875041106263b38188812b373c06e8bfb012a18943524189807e208419c804301da06240d0820924fa353c64c8ab503ce09f460880dd06ea27ec09281331d1e356a104c34f0eae243c330821e831300fc410833901da06841b88875156a34946a7882d13f61ee4092881b04f2304406e898318c5050635286d30b2d010e021826317b205046358b070412337c65a803f01da38a43e287b9105a062453c4263808605046358b070412337c37894531981082601f834f01da243c4108cd3199639fc0628cc101962f641958665252e178c13a412b86da1bbc4e54043807e03b40a080430ece362c19c88210256286c59f8b2b121e36cc4fd412b8256326455a892f1a9d04ae4878aa30c164b0c1314043828204ac3b3804283131e7c36c86d30b2e4dfc8008590808715046c5803f069e03b410488210f3e4dfc36c86d30b22165c0218b3f1932353c09684d31b6e27a407c818901c6318a104cad918222f244878821180a1e245ff412b8ece00fc07688210f3e1b64369812b20ce36cc6c5827910323ebc42c860b15ea2c8c5958b330a9a1bcc9bd4141834e00fc076879f26fe1b4c0a0859083cf34943908ab4828315041a7830903ce17bc104820d231e039c0c4412b82562cfa09dc6350a02378c4ff83170cc21a843a9405d868a24ba01fc05d01da00fc09d814116ea28d45b28b55034e49dc1cc8b99174e088e0998644828304ec5aa803f146a01745b289e1173d04ee01f805d01da04ec6128a5b182e050462581a70ece062c52d8c1706b60ce462d8a81055e2efc308863504fa08d42534141867227ec463812d0f721d9c40d8a8104f22efa09dc13b007e29e4080816500ba31ac14782ad067e03b418589e1199605042e080dd06ea337c39383670de2088c747812510f6201c1488924844731ac66f86f106ce1c9c147870b19a6446437b8291100d050653c810102ca31ac147833f01da2f64109836324a606d40a08cdf0e4e20343db823102ea32d404e82290c6a40620a0d32d0eae0abc34f8e3282770ab401f805d01da0c2c17987670706106406e84290cae04040b283750b820d6c2488e8f024a04ec0a084ef044618d411b44ef851e0c4c27887fd11e21c448144491851e1c2c8f88d5b1d3e200c14887ae885317047464419851e106432b827d0ece30443618399241d10661ad8a4704f220644028edf1556) (q (ReplayFast.packedGroup 6 0x4c6c7f042678ef60ec20f7d44f178106763bd84bd0f361ed49bf879f0b6e0d541bb872f034205ac2428567058a0f544d6862b03de1244261921d025e1f9409886e111961b9474187550d6a067413347e582960c2c84547c38eee3332162c7b503420b1444147b586aa4a723cdd01f097a4e7427e850912ce122a25ec56711f612f42b388dd0e891e4e37786f314d90dd61cc83748f0f392c33388ce811f1cbc1bb85471baa023c93686110c7a363401d919a87071d241c1427f8a9a09fa136c26d1ba511ae292846a8edf1dec7ba475f8aaa2742005c00700151d662938e5c8ea718c450043719c320dc23a3c58123c91d167d18e648cdf0d7c3374547816a151a076c31d01d91bde2a58db4853b161c3ac416f82de0a72277c2a509dd10de152843680db0fe403646eb86c6369236cc16f1d4d002e0058cfc8c47188c3a8419b8e62066a361c6c31f3208b4a2d46c3a1ca376c89846c18a8a152c58246a38c3a4a02350c3cd1e9919be1b6836917bd19a6147936283db09dc0f689008cc737fc5eb436186c22ca232ac373060d19464218cae89bf1c042c2448fa29608ac88642f385e6137a210d0bb0c9106360c68421091d19163638a748c870b044e2453fa81a05e2194cebf19750c06180834b054a13bc10a856706520f549948dd28653122c28d421b8e5e0ddc6ea834b017a086c83088de84370d2c10a80bd0436151c12390850652008a180c1ef09160c0429f81ef1c320a94277856711f64e74284896683df07bc52981ef054a13bc1a784bd0c860a5c1bb80ed1fb2393c0e5464383de12f402f82a509de072c72788251b7107be2b38dd3054a13bc1a787450a7a18ac7de821b060202ec7d191b90cd2036c0f7430186023f2210dc21b01ae0fcc058809a8653036c1944637a32219aa305c615124d181ea008da307763642300d1fd203517c603f92708bc734b40818a9a8bab039c20745938be217dc0d641e383c617c4106458395e24572180c30109160a94277830101ba159c136834f0c6a3a8c36c86d30b2e2fbc13a86a30bb2160a180c5670602374a2b9d29503b9151e10a834b268d0c060d083010395147671d821e8a17490c0d344ef89de10dc25381f50ace069c2858369091615dc3e387b111da03e480b450b8a16122a277d01f09de0f5428d44efa03e3e8c0fa8567034e0d3c21b81f502d61504248879f26fe1b6436984ef06e6322485886071bae232c161890289df1214410879f069e052c277851b80da220a277c9ad01760b1c242856709ca136409784ef1ef641a41148777250d13be2b384d909ca41f2248c77724610b161fc82c4886f1dec21b851d0922129c0fa8b050a961dbc66b882127b637fc7d78871145a15aa21bc491086e2a42248c05f086f1dec24884370ede386466b44918a3610dc25384ef1c32159c47d85470ef638644bf854b218e1f147d787b910e212422a3c34b265202f46b98188892338647ba851f281a05e407c8491215e1dbc26ac4d513fa32aa248c4911ee913be70c856711f63f443bd8e191d1213641a683690a9613ba26ac4d51955146e21b81f50a17386427cc77b20dd13c633a85d30d51133e34681a6886f129c0fa84370eee38da21bc77724621dec2b38dd31042333428d84cf09e2152c94484370f8513c62b38dd306d23e8c7e88c6d1042333426784f114f60f5494492870e82431a278c54b069e017c277c9ad025a03e44f444498d82112437582950c01129e253877b1775129e253877b23d1137e51182831491129e2538e19095f1dec81844a78ef601b45e841f583ea1dec214877b03ea129c0368c1c894f07d43bd84a706e225da253c1f50ef60d9a214c777184d0d9e3b28c2a85471b1c52b41f585461dec0d081cb03ea0d9c0d08291039507d60d081cb0ace07d4214836b0342072c2538263827202cc13144a78342079c15784d90ace3c242728f75281a25fc3ab932d0a8e197433086e109221eec3dc885310e615ac21984a7194a328c655810308d5129e2f98ce8892339ac7f041f58342072c2b381f508532b546e941f580d206840e585630e5e05b40f38f751d121d5c9968521281a197433084910a6e07d426c8d7b0e1a21ac35882ad01f2045c0bc84290f76049476744918eae19740d08f7503960de426c8487119e1dbc667898b19ad121e3188fa8855b143496a41f58ac60de4397816d1dc20ab41f983f109be3b5c243800b000e02dc08b8237260e18c436a81f5113238fc33085e6890f164c21443fb87f639aa214c305083326844cb43998cb219421c1c6ef1c2d0dd63298cc68547476c1a782a309790dc6996853d11ee04ec31a86b118921b921b5c0d923c10d9e05e834b265a1d5c2ed866e86030d3c15142f384fa35b216bc09d082104e609c89a0855f0c2418042ad8ac61cbc0b68ee107e60fc42278fb31132267c7ca894f022e33f2151c2a31bc63e8a128d2451059063e0b3812d1b4a063c129825127150a4605e8dc085030d7c321426d8b8223ea131d32d04c31c0437d82498b0a104210fc36926a9082610f820884630c64988421f87920f3c5ac421180ce484c02342099eba3d4203ec0091101010e040807d004500fe01f83d5008500569c680152016055c77c41e9a1a6329a05fc0b517e9010e01f8043038202fc0b683531caa082431b849f095e382c2d086d31bb2) (ReplayFast.packedGroup 6 0x15540c584a7090a132c09785770dde1f1c3e594530b4a472c45f8bdd088a256c3a688350836108c84c917d1ffa019c93d92f508f9135e0d28a7c899b010c2598ce5094e33740958cd70ab213842b844b38086129c66e855b034a371c53e857112d62f742708ccf06d2335c08184c4894f010c6628cdd0a6214d42978cb914fa333c26a8b0b0966335c2538ce51b8e2f740818369099912ce0218cc509aa2c2c2aa8cdd0a5e333c29a8a7d020612cc6728dc71fa22f74637836909a64932259c04319ba14d453e84d5161614bc6678103198a15542988cb907de1414281836d09a612cc3db8177244239ac614940d249a31bc8cf8bdd0cb210043af44b380861354585836d19ba1384662855509fa13fc7d788b71c52431c5f091a318de2f74062812506de20d425986e90dfa1d3432686a704ee17cc48044d58086068c66e44d18f96155c75844cd808633742978ccf098b154409784c113d1130e02181a519b912fe097895a896316c444444a78086337425384af83462c2a253c4470a9e1c9c0b3836d0a221f342bb449196161d74584448b8e621ccc0d6443797822f4c51f8def17a910ce19d91ad1ce110a61bb9186873f0c5c86543999c1e08ac1168f8486cf010c1b343718ece35821b3c03f11f50d8e2a890c707de0e5c21680cb23f5082610483d3079a2d62128c77104a10d566708b790c3232e2180c7710eda1d6c67142cf859e1d8c3b38ce0859f33943bc8d6884cf010c6358f1d160d09463b38c5e845f1dcc3b08b4283eb1d6c58641ef8c2e18545b641cb897e11aa0a0c399028106763b48b2c82832f6c3278bd281a304140808aa8819f059c28e406180c20522036c33721ad017e07280ce80871dec2b3805f11f61d141338e1911ba23dc1b392230d7e4f2c3dd8801205201b402182ce80db017c2b3874511f6067494982670a92237491180d10b1a135c9fe404380be159c3a288fb04ce23749118e1906ce06749498549238e23dc35f853d0c6a1d4c08e84d9262a01b409e89cf27fa1114866840d08220fcc05b80b300863b1c1d484b907ce17cc1cf405f8ef6159c02f8dd3033a05040f781cb085208bc21b41ef833a017c0a08fd103de07d4248854b0eee1364946924716f907d60f7856700be374c0e5853d054a06740a08fd10abe05b49968379061607d4535811d09b2150481b9041094a276a0fac63b0c5622620f7c1cb0ace017c6e983d5054a06740a08fd10abe06841aa937f017612444d6863b0c56152c07c89c71132233c2588377097607ba0e5c05f0a3505063bb8cd480bf1dec0ce830103960504804890f03ea129c60f8adf218e1f143dc805f02760f5446e8635169a293c78487648283308c21b85c10282386441087b50d822dcc65993db197e094453b4301833a0c04280836300be378c47b8635062e280a1b1c05f02760dc446e8cc9160a29dc91089e10f6e31a47d789ed0cc50c06152819d1f2240247e884af1d120a3c1b182670602147c831876f02ca48449e581b50f761ee43c788e9100221cc2ba902904261afc76083151f961c9427a84d512fd0c06133819d1f223f447449009095e157c397816b034213e42a584d1029a3f843748ee113ee1d544bf83ed0c9a0c5c3af89ad0ad203e4a274267833a017a0e5c48b1f22402421b406d8866133202fc05f00da32ca0cec56704ce1d143bb819d04ce0c043bd8c26831b0d24392812f02ca111c0818e6b28721edc7d7885920ea0634419419d8396099c0ce87770ace374c28d83d5251a4a1c2628b7d02624a242b38dd306ee15142618251110614f429088c30d7e1cfc3a1863b2406487c3aa87090a0e0542290c77b0f850946290825089df2c0461b8abc898b148426241cb8eee1dec0e544c5898a12f20e5c4ef0ad6099c0ce8567184e29ec5ed84c5039614844dc84bd161231b43a2816d0a7a099c0ce8a7b0ac64cb43ab836b0e02480c86d873f0f8606bc11b845327a11b8671691f9043d15ae133901e893f35bc64d4267833a1b841338e190395099e3bd86e104ce06742a284c32446127c0e580d18a7218d439f80d127fa46440d785ed0d5110e62a08c2081a314e44dd9269087203442b58433238d15ae29c86350a4226ec934856b10e61ee43b2c2d7284d10e629084388b331bbc3798c70893f1b84133819d090a127c29e86350e7e1afc9ed87532446111c3b2449f8dc2099c0ce848527b61d4c22392230b3249a424f86bf0ecb273c1b34599833a099c911875301a2029c3b2859918551d4e3b28cd08dc3159c13388fa846706d491482328d6b406c07445418202041453a448b8ef625da1d8c5850d49099e133819d1f99099e3bd819d0916099c1d881ca84cf067424585210a8a130c27c81cb0b821d5c0fa865d12fe26ac25e84331d12099c3a98df4897b04cc134448b941e072c1b8876e876338641b8813b15be436c58142c593f24cb20cec3b10ace1d141628f69033a13bc1d8937f0f3e0d542a084850ace122c05d89ad09224874262812f0fca0dcc90187550a12103a0f7c1ef097a513c63244bda89e2e444ab8b5a8917146c1d8c2c511ba122a162d01f0ace23ec0ce8a530176068425784ef05221dec27c83690aee1f14428812f090a25dc2ba8213067e0b1491a850907620dcc1308754876325dc27c816702963a24185828f1db10b164bb8ec127f6)))) (q (q (ReplayFast.packedGroup 6 0x1daa01ac0e7246e0bf401a81bb038e42dc8608719018e438a0e3c03f037603741758229223a11d489740dd8a7a1dc428f40d98cba226433285f512121aa206ac0e501b24cb437c80d50eae19742bd40d9a65a0de42b080dd01b221bc072820d01ab0374034819901ca035406c830b0f6a082c15982bf038e4e4c01147b58bea226432e87568f3f0d2c19989a5136a02d418c8e3c8f3700fc3b5c76b0d811dee7d78777a18e13e23b7c55503251dae3b8851a8ecb1dc42d3c4d5218e13622a4c3cd0b4d07a65638ba10f122ea2091c5490246068c57341c58aa204bc6ef4123838a2974613835f0316152409184bb03d2314c2a8812f0aee1f143e387b90f62472c7388c4d09c630c43b38c5d02be1d9460c814b06161bcc84483c509291d962a486810dd209fc62141e98a92071452e8c270676255462689fb0ece04b462e8fd11831048e6138765184e071452e81e9189a39c43db8faf283a314c7e88c19024648ba0f4c5490a5e309c0f487658ece31720f4d2b10a91010e02181e8807f010c01f475380864b4a23ac04308e9169e02185a68e9b010c6d947458086362a399c043181d1c260218d628dc3010c69146c180862aca221c0430885110602184408ccf010c63a465f808631aa329c043192d191e0218b2a8c03010c66545c3808635322d1c04319a516360218d588b07010c58345758086261a2b5c04319b915a60218cb48acf010c65345538086336a2a5c043184915260218c568a8b010c62c453d80862ec2290c043171d147e0218b748a3b010c51a451b808629e2283c043150d14060218a5a89f3010c69e44d98086330226bc04317e513560218bd8899b010c69044bf80862ac21aac04316790bfe0218d0485eb010c6b3423d8086341a0e2c043034a315a091c5551885020e53180830ef2250a041c04314d229940918a6d0106371c51e41238ece298a041c04314d21f1c86381a314190086510941d155d007646080dd038a021401081df238212fc00e81c501060bd41a88215235623041b78355040249b40d383e70c0204f44aa811c8107070c0418354804307140ef80210386020c103402186de077c25f91c1003a0bd418c82ff24fe0714460812321b2008406b8ec71fa5048e0ef8122838b12fc8e0801d038a174c86c85fa838b12fc00e91c105ea23040ef81c5047a37b20e2c4bf048a071400e91c105ea0d4446080dd034e0b3c3338e22899315b428b44c3898225221aac35504890d8e82383bd207d0a7e22f84b2803b077c1b784bf20c208548e084c30b2e37f400e823d0d3e082c07288c0803b230406b801c81831d9c1b1401d897e09140e1836f20c208548e084c30b2e170c2458995053e3acc32f86772356230476981df0442093435482010bf2080c96280c1232a49fc861876b001e069c00e856f0ada21aa00ec47f1e520a143fb87fb23a24a642668de514b21324a15801d0b45133646a8efb12a24082261c63325b912fe07188c086031dc43bc8ab6859f0c0416744b394fa12be3ad8a7e88bf1d9c3b88aba86c71dc46864355911216c410542f5842a4b6c8d9408181020bd41674081808633742578043198a33741aa808119ae137466784c314fa0d8c4638b790522117a23ec009000e151c06f4363808633741aa808119ae137466784c314fa040c25d82f519ca154c1b6924d18de1edc7d790c7032a2f7217ac04319ba068c58583550102335c26e8ccf09763f446628c6f0aaa0d94926810309ad02060218cdd095e02046559447198a010c09782f519c215441aa8cdd08fa33946e3836317ba21843e6821e88fb0d5425d88ff097d0bd617a8cc486c7010c25d8cdd092a1ba437786f319ca1a0463742f5825e12140408cab072e10d41b18f07075a177417a909e86c702046558435223619dc34986990d0e45848af91630b6249021aac04309aa2c2c66e836319721bb4672836d06aa335c662808119560e5c2bb847d025e129e3e391cb12b50d8e26a8b0b06aa335c0408cab198a0e5c216836317ba160c23ec08109b632aa17ac65305ea2f7222fccb9008633741aa84dd199e02041c48caa86ab010c66e8355010232ac22f85310086396466e445f999e0e2465c43558086255466e42f580863374326864f27323392053c5550dc102060218cdd034a010c66e82f512aa010c66e82f509c215647c6804314fa333c0818cdd05ea138423e8ce119720204662843109a64112040c11d199e29f4040804309a6337417a84e108fa068c585812d18de331465c852719c210c46d080a71d763ae48cf8bdc8103010c66784d31972337417a84e108fa338422f8043199e134c08e8cb919ba0bd4270847d258248dc040804507d6007432385b106963f3a17ac04319ba0d5466b84d51616154409782f509c6333c22384bb034a04dc53e8c6f02061a0426286e9061a0fea17ac04319ba12bc0218cdd06aa156c17a9215199d0bd60218cdd034a0d542ad847d0ae2010c66b84c114fa04bc6708cdd0a6232e417a845fa13210c466242f58206149c260845d0aa2062c0a581830d0248dc37490451c0e272c17a830d02f10d5623e82ce814f32e4670843116f250341aa8647014e3b0c4939177109a20f422f886c88fb010c66e84af008633742668ccf08fa255466b42778b2e240413b447d808633742668ccf09c612cc672836d198a) (ReplayFast.packedGroup 6 0x23e1a5872f070e151c1bb821b042a023c6ea926d04e20fd40f0822484ff1db453d426f8ee2330a112c8d10f3d05b619e83470a3d05760ae854b067614020aec3370682146a046c03f0119026604c8332811b15ac04683550aa608940d086c102ba1d9c17a415d8ca61634099816d06b6158c3ab932d0b8201a432e866109f21ba4399827f15420b842a2828d055a14f413781c1069621640ae42ad8676194c1ad858d02661cbc6b885c304fa09e4390881d0dc21ec429b8d7b0e1a200c43586d501f20ab213fc1331016202442f881d04f214f413782230a8909be0e0884104fe0bfa112c08d06aa154c01a88fa831f4714814408d8aa61c2401f88fb007e194c096808106b6063c126939d20120cac2a1858d0dd213e491784cb26a604dc90487c90f8e13dc22583110f6220248e5815f05c6125413f8029073609bc28780c90119063e01f80810ca61ccc112881904f2063c29e833b0d8202e45e68d730b861e242c68259831246aa0c7c03f0102194c3998225103209e4096835b031e0c44146877701ba1f243e381c106961fbc404815d0dd21bcc16c858d09f227dc0658ba482bb22843d6803f05c6074442082ff09b605740af80f900ea0b444c8820a844b00fc3bd418f807e1ccc3298081044a04b41ad818f04b2206473a4225807e1ccc329812d01020d6c0b3831309ea48bc11287c71f5e16343d888091032157c16f82e104f20744374871701ba07044fb875502be168403a89628e1300fc040865306b6062c2a98545051e0cdc185890b1e3a0bd42c690090abe1ccc036818f04fa13d406e814d034e02e4374871513ee1d54748871f073d154e38487710aa5010e2d1854d0ace010c8cb489d9fa2168a44ac20f26de081a407c3cb101d224e097813315e51ffe3ff89b318fd22263668aa6910f040408280d10eb62a9a441c6c90d9a3542440c1010206313a43dc533007d0e661cc9018904b0dbc92a44898c5212222a0c72d104906f62d781bc887310e42a08a4e8f6b048c08087b48de3299c3788aa890e70304655875b195921c663b8a89195233dc1ad843287fb082c10782f107f921be2f7910a90db44fc84381571e6d13ae89e83bf1e71066e3a191d303363a7217ec4eb05fa455a430c63b11cd217618488868cc715643318b0490b71d8c586484d92aa34d23b4c7691689210e6528a6f0aa204bca1c483da1123ce40ab914690730dcc16748258e5e0b3a1bac0cb147d05061ba814119c51fc64ac87f0903f04bc66c4811825e29da407d09b077242520e2caed14c62f046338369038a31a2403d14b08023e7a3ffc9b3025a2c620f4c1e91a911ff61178b408ff71db415947f19d560f341dc8f468fdb1db458447eb8ef21dc45a047e58f46489448b47458e8a13541b4858286eb05041ba8bde814f32a464f8bcf1942029c57e47cd865e2722320c2b3099b1d8c65d43f5842e02bc04d83f50c8104c653d813115590ace65b84cd0fca12ec3f687eb1a2e137468e87cd16360acc4f947eb8fda133473887b71f5e1fc468e941d0fd51fc63f6833b0ece34a426681a31fa22c6c4978c828fdb2a540d284cc8fcb1f943b38d288fd7068c58d47e5899a1f9468b852f25611f963e68b1b0fca13347e881a519062a543f3c33b125d1f9668e813103d21f3458d893705671dc41598d268f9b068c26647c38676384a10cc55b0646085410c8ec9230d07a609884bf03d21f0c3b38d528f8711ac3b5c103126d07a6098846b0316121419d89370206132c097941d050204043b887c7024635443d888090f16404434d815f06e60ddc35f8075191e3004379827d05c61c8c0f481d10ed511ae25f87c303462cb450e84cb0a3a1d9c738810303622d0c86d87bb06e6048c429901108d62d023e1c173026304c425fc03f1ba504c625f813112861f0c0d28a1c8f873c743c48123034a0c044108aa4826312fc0d28a1d126e132c3b38ab906e60c0480881310f6b048c0828aa4826314bc1b9855b0e5e04bc1af89611126365c3aa88f3066a0c6c37482810b4a0bcc22281310a2e3b4c28a44bf8346068425f4709807e1c223b5c5e91b0d1c6615384ed04d11bd62278457023d1a6e29989e28c6f03e46be4599807e19dc6e9457b8af65114797457b87a2369a1c1c3830b32336221ac435087632ba2b0c1a3007e0bfc3b985668a7f1de43b18cac8a3b0cec4fd4475807e14f2196c4c106590ed61da8a09034614721daca290a7e28c428e83b509ba28bc23a8a3280db04b40368d6528a914fe1af8767147614fc51987711472134c2b08779146d15867e88a27121e2894517855513b111d61af851d025e50743e391cb0ece28ec29f8a3109c628ac13f86e90de611d229fc51d13961e2437484758d02289a1daca29076a1dc451c43b594521474494876714750cb608289f285ef0bdc5da875b176d0bde3b1876d17710ace080882102450726846903902a63cfa0e3cf0b2116056480641bba3ea18da0d8c12f02662bda0adc03b1be635fc70086950a91000619680010591036614b866503be1bd434d89df05ee09d40d88eca806b00d499640d5839230ba01ac0350ead031e2c28236806b0de42b080d5033e12ac25283b5024a19dc0d0803f0cca197403488990b3a036418585f50392274c105807500fe021435485b7006a11e423f851901f2056c3d787b90a7e)) (q (ReplayFast.packedGroup 6 0x88c65583490ace00bc189892f05c500be0608005194a08f47e88cac800b03042b382e3018232842a6823d195a159c002802f07f212140a6806d044632ac296855b0316132c097818d194602845e780a7218e0da44dc87c51086306c47987b901f219744168e23039a2daa050c0c1047a32b42b382231b8e252a002c31301821bcc265800503ce2bf2002c0c1029a01b41118cab0a5a04cc6be80fb01fe00bc1a489730aa225043e287c70f721ec48e5817b02be12540508051000900be0608c9f05fe1f143e387b1239603041118cab029a01b43dc8dc918360d24296817901f605ec017809d047a32b42b3876d19520e041cec2610d010e0606084cb013a32842a68973029a01b418986f3026612540af839d070238245b54381813e001217fc0c11942159c11e8cad05fe371c0d18bcf218e2bf217fc0c11296088e0a6806d0182088c64f852b0ace08f465682ff1042306c1c084bb09ba329425e89bd06262bf4056841885ff0304651844b05fe306a225c0c10446159c11e8cad20220ddc1b9837906262bf43c48ca5121e04b405343818182159c11e892919590bfe060823d195a053403689e121b60c4c7e88ca4844703042b3823d195a24a40608ca10ace08f465689610a66156c0a6806d05fe208426e8c1b194a088c189868111e6480c380893f27a227fa17fc0c1194612ec11e8cad029a01b41c08c1b0896111c6528fd105fd112e0a6806d01820e0449c8c1a870303046508567047a32b41ea8b6b1c324044654837706f22f3c4ab8afc85ff278418942f9a3aa047211ec0c10ace08f4171c1a315f908f617c823d06261d24060890b05c621ca17cc0c10ace08f4189814d00da328c02e84f4847b1d2443980c103ce2bf42ab814d00da08f4652812f0dde04ac26582a719460b8e4108c1a847b03042b381e715fa156411e84dd194614cc0a6806d05c626ec5b588c70f6e3ebc5f082f9179e032c65042f983ce030457e81958aae0652171c0c119521d2429f423d818224ec2b341e78182068c2b341b38202048a0bac10126a5053606081a50acd03063bc80c1029a1d9c17f81e702ea2fb467d835d034a10cc036417583ce0b8c06082ff036624a40d284e700da3f4419d83130702206c3dc8871121e140446a882d02ea0be422541e785fe0b8c11e81b3018225540d181a500da0cec1c088191f5e079c67f8577161d079e17f81a500da20840a6935f027602b418985010cae079c5de423d85fe14cc3b3897504790b8e06082ff05c6068c0d2919d12aa1dc458882811a010b8e171877119f10b8e17f81a500da10cc0d9c35d0a0d03060d982e3029a03043b88bea8a0f053417f835f03462b42060c2ff0182156c397827d0ee22e1431f83130a1e141c35384ff0d52198467586110c66183c678803b0ac222643a786b71a02068c58887891e3a33e4619852f06961f346c1456185fe0694036855b265a1d545888323218e1f143dc8707171202748d581011865141e17f850f0c7e0c4c0d2806d0ab6141c99687550ea233c4588831706461a7c8639329048e1f14675809d1879143e314865d0d49141e37485f50bde0bfc0d68899110a1ac468081a3162225049a287c718661ec41a581c11c5e200a0d9c14d0ece0bfc0d9935f0a0e0c4c2878b8704fa2fb2287c929015a3f44273450785fe068c0a68501067209f456881a500da24bc5f2882112aa2ef478e8be68a030bfc9af81a3157e0694036833b125e2dfc4108955169e3c745c041b3829a1d9c17f8be91a1609f44948b830346069425d81b307aa2c3c0368313056604b4295851d04d233dc4108c30829b1de417f81a500da14046e3850719de1554280837705fe371c0a68c3120220b8a0a6c50106ee0bfc2ad87550dd2371c2838101029a24dc1898fd119fd14063b3850f1a1a0bfc299823d0a0e140419c895519f6069403688c7125e14743db8313024a3ebc0ef8cf30aaa2d24062827524ba1dfc28a450f8e6a0302283c7670a0e236417f450785fe068c17f8dc70ef22c3a280c7670a022e1c43982ff0ece4d7c3bc8d0a8a030bfc6e385010ef22e0a280c77105fe0ddc6cb8dc70ef2342227fc6390d510bfe01f877105fd13de27b87110e36415a27bd0550e2a417227ac7490ece1d8c4398b6b26be32a2225cc2d2442339a11ecd03089601b4656823d11b21dc449b876b1a1a040467d88211869112e0d2823c8833158465443f589fe4c3a1cdc5590f210d8e2c88f86867b0cf41b14387834600fa1add35f007d0cf61e583b920850cce407909b077a424a13ccf87007d079e5a788eb185901b6537833d06662a2c2838a6f0ef22a246e3935f14820ed413e835b0626079c542890f14a201b40d18a1083cf0d6c189850706662a2c537877915124d7c1da8dc7148209e440c88051f5e1bcc4a08aa11422079c528435b8a0e0ccc5458a6f0ef22a249af83b51b8e290413e8fd110ea02b454288d5023a139c265902c867b1d9c54643338ee229ba189cc6106261dc463c431398c2199c0d18aef06260ccc63b935f1b8e2d745e189a918e50cce3bc8c60862731843b38c7a86230fbc3af42f59aa61d9c66642e38ee23422170c8ab116641d216fc72507de204c3ed42d181c62f32156c1a30b32154c38180348333066420c42258ee213520e6c633039a1b7495b421b80d63e0a0f0c8830245) (q (ReplayFast.packedGroup 6 0x1f3407284e7093a12642f3806300fe0e020a0c58b066610ec3ff40ef801a035e0ff8506816b13d453f406b807e24a400680e501ce068c03a81a526be21ec1ea85710a1215644d8807f00f60214011800500d6208447780f9102e136c037853f0ef210d484c406f82620acc091852b1ce650c2035c2170ef21d8c320838919a100be3b18cd8802b0bd4303844b0f761ec42698160801f132c0af400d807e21ec007800d005e0052029c1c712be05540ab8efa805f21ec007800d01ee00fc9af820916ce01ac22e81a3034a0d4c110873500de035c017820103f615340029433237e22e4029845308e248ac0f385670b5a046415281b90faa225c36784db0d5a0f347b24053801a21ec00784790db6082401f802f0402068c0d2835300a603a40e1920b058e0462029c87b001e003423c803f034a0d4c05a80ef23a6003436d800f041221ec01f935f005e03dc2a680d728660014029857b00d6068c1ea81a504721a7447282b3024604c41ac842d0a562134a1b8b2481ef1b445ab402f807e003c03780d7001a21ec1048b67034a4d7c1a980f7005e163c2c385fb1dba4edc05a920c805f08240a084790da206bc2c985d7005e00120a0c4511f6a164c44a40f7807e4d7c43d91990db60704395862d08f2225435d85a080d7003401f895500d601bc006845d001e0824110883d0402021c07b8141076e50cc44841418e52021a07bc2091ea2426402687a5076e0efca19915c80df035c006803f034606941a9818302961b8c36d82970382413a035c00d10f6003c01f801587ea11ea006c87b001e08245b3803f034a4d7c03585d70bf6035c9db91a100de46f400a800d01bf42e41f5815502b23c3a00ac35303824dac2a686d31aed003606b800d001e01ac43d820916ce00fc9af85d70bf64edc03783d5034a46f400a81a312520d4c3a186bf0d3a0acc3da82f50896148c3dd8853234a398a06bc00f015f21ec72c803e801b003c43d820916ce00fc9af806b0bae17ec1db81a312520f540d293b71b32012403791bd015e003442e8671028210e42b0905102ae404a057c22107061c2c05781c10992124c3ff929b086232fa057c439061640f2035c35310f61d0c007820910f62d9c01f935f07ca17ec2e98097000a15ec49481a527724dac1618de50ae215642758606801f00fc007887b06a6474c07487430c2200ec2b6872d126211cc28b863d24761b9431681ad21be01ac04bc5e50bb2029a035cd87029a175c2738deb2455003e00780df012e01ac06d88d101ae08541ea887b06a602d42a39085236618b474b8742801f003c04b806b01b6234406b803f042a03ec011816f01ee0c2c057814b09c2128c0bdc17b000902be43d835301c642143a180af257e1b9207bc06b01b6035c01180df012e23441a9821507aa21ec39689a504d603dc36c83f709ce145c22c814d8b26361a07bc06b042a0d4c31684ac801f037c04b806b01b6234406b821501f60f5401f81a510f60d4c396811d08fa269c011800f01e2145c1fb860511c203dc12140df8ada00fa057c35306420a640cd409780d6036c06b803f07aa4d7c43d84dd09c62bc40538b670bf6161c1fb856d11a221ec1a9872d015d01ae01f806b09ba138c4e1887b007e01ac1a9814d11a2068c39680df012e15b4057414d90f6029c5b3803f00d6138c9af85fb0b0e0f541a9872d00220fdc071856d20c202be239874280d721ec1a98743070e0dec05780df00d62664023803f26be365c33882c700fa21ec0538b67015e00fc6cb83d5034a4d7c1a9872d01c615b408d906123a618b41fb85172476116c37284e109321c140028de5029a054c2ab84eb05660ad47bf84012145155ea0f83c520f10ad615982b502060bd215ac3890de105360a684eb042f0acc1c482f4815f21ec1a98171015e085c12088e50e860ad40cd437b807e21ec1a98323064a0dec0578097210a15b43a1923b23561b921bdc387058e01f406f806b06f5132683587a51e2d0dee1ea8325014e155c264837a8aaf21ec5b3803f06a61cb42ad91d30c5a1c7c1fb87510a2e22649c844c98aae0c94264803f034a046c42e460785ea040c09844c9807e21ec0538b6707aa1cb437293150d660fdc26442c78032004c06f40f78a1a0fdc07b82c72629170679f903902b2454a2d0c593041d159e05a85668387070c2b3d20b00f915867b08f0502aa3c522abc87b06a61d0a2a6c3530402164c3168e2487d7411480781571dfd082610483eb000914fe3bc8763103e2c32283c5070d321a5c8864507a2921a748884501856604c4091852b04d113d60818cd089e70cf448387b50876162a275c69d0d0e3d5c1df9162897b1a1434e9114892b2c3466c8c2b197619bc7494493961204bc66a41e983d23332225c2b3026214ac383817908332c2466a830d26a50fa620193e687830344530439788a612021c0c50d08ae26c401142f9a6fe0be2189c39700090bfe265895c85c704040818b5283c702140f1426d910e094211ec6310b0a122c99242239e3608a477641e783ce1a848b241e787720efc7ac41cd905e0404739417ba76213aa0a6cf2b07723cb207fc3e90c0e001207dc1a3007e09b2060c80707fe3e6a053c3e70fe20012050c389000901b624a84f3092500be436883d07820f1479d40058182159c0028ca512aa0304651814d00da) (ReplayFast.packedGroup 6 0xb8c1da42e1a2ee4584a0d909c8597098c14e42af88020a72131c0a104c50a7611c80810eb632ea131c0810eb63342119c75b016908763b38d548397131c89183c91e5d067e14e921f0df60ec20bec4d704fa129a0aec5f5123504e604e814081df199439282e109fa25344f584df0821031e07780c6821f383410e886f0d4d03be07d81a6818f0dcc3cd80c7097e03bc0d38563007e15147e88757265a0b1427c858d0a721ba42658719024a067c07280e304c21b8405385f3039503be087879b018e1dc42c1854b01de3722087c4bf0f3614b4063815d0ee2152c6e486c90f761f043c588b51fa24cb439d85a30dd2184426593370e45031e25f879b021e031c0d3877106d600fc29e873304fa0d7439084330dc2098c2e140c7834e043c3cd803f281a15ac28f84d504260abc0be813906d60a743ab932d058a136429c86fb0466031c2b442338b46132c2fa80a7010a072e1e6831309d245720bec5a3099614b430084e50206072c363885510ae214c1c2829d265a1fa43e088b10ad21bec0be873b0b0a027411682330d85043e01f879b02ca0b2c2b587250a5a42cc2c182af0382043c2d188e90c0215a40e5884f24f21362165c79b007e1dc41658355007e3f442c68561126d0b2e01f833b06960abc0e0810f0b1a170c08a844706120b2a2b0c0f910b90f1618983c500d9155e0b38eb48a9b45241dc913c8a930c5c9734547883610747f844a7894e15a229cc65d1be90cf634a833c8a67163c0488d828a4731c43ad8c6e8a430f3c7ff451b87023d3a27ad16707763d6a279cf4d07023d62276ce21053113ae711865d11e5099e133854a89b7489405344c9997a028465744c783860f4479644b1801a3f5a256c3a11062212c1ea44ab82fe46f2253c08b08fb1dc423e800d0dc111f60d187710ef20acc9af8b1d0ece34ac6e38bf7034a2a5c68890c70f8a1f1c3dc91cb0c7e3214738847d1a321bcc4aa8d1e88fb1d9c3b88d2b0ab639c40968d1912d625541e58d1f08f70c4c036408b8a4206942908779056621e41da87670ee22e545c98dc7070e2b0490d847b01162e2c49b892f171a3f445af447b8a4225544108b8d02ea2d4223cc41f0836129c4a2425d84ba11e412b825320e511e67df82551f8d0976836908304ba3f02238cb770ece2eda22dc40127ed116609780ce8397040c0e5444383863cea220c4e11cc10b5e0ce8b2d0ef22c0a0cec2d716621104561819d160511062218b0285af2c0c16b8ac30c8e4d7c220444b8612077c199444385ae1d9c59842d78c8e06946e38a1715ae0d7413e84410e422c5c70c863515c60b5c3e144418ee22cba0cec64708824d7c0ce44418ec22cba21dc599011910d63b88582868f0d241a383b4885b3ebc3b2428186720a020cbc51f09aa18042c184d90b461b1c292816706d21bdc065812f088e065c16f87c50ad2214476689ac882f1d6c04040f38d6203ca1f5c63b0b761cfa1ecc5ff00b10ede6a28dc717f901e61db807887af0edc22143d5876e11021c8c3b707210e8e1db83a287430edc1d0400587b2001203bc07700090f461e8800487a70f4c00243cf879e00121e6c42d00090f2e26d800487930f3400243c7879600121c5c38b00090f16263800487870f1c00243bf878a00121dec3c300090eee1df800487730ef40024389877600121c0c3b900090dee1eb800486630cc43e64035834600d2067c555019d0d4e294860a867b00b42a44333810a3a6207bc53901ed0c7e34f84b08607163c3a342b590f63ef207ac4ab01e9000618f800085331a6c01f40ed864a03b213dc87b282509ae245886a84831d6c66342398ece1dc469541eb842e07ac10cc7670ee2305210bc7670ee235120f5c76703ce26a43b88b4483cf1dc45dc4095802602520e3c1830dc5070e1e480048373160c2a584d90cbe146c2aa8dac81b7051406d81eb104906ce2d38582835f01f4163811a83374a8c22790bc831f04041b2812d031e13b413d418f831e09a438988f082df474c4c6873e82ab08ac2d48253050a1fdc3fa888d0ce615e20a6c60d0a2d05062b5858308ce03be96185a680e3361c185401f8bca01c400f40d7814e430c353406b8ba614cc4b7856d09c617ec34f873f13fe11b49e8406380fe01ec011403d8032046200ac4e308ee0014981833c801b003403a803f034a4d7c43d83530e5a039c03584bb0ada474c1ea87430c5a03bc06b801509ba208409881b300dd005601f806b07aa4d7c396835310f60034073856d0e86474c31680ef034a005412081ff010a001427386d90fb201ec0e084f3277247fa00ac72d06a621ec01f935f001a039c035856d07aa1d0c8e9862d01de035c83081a300ea069491c82192476390401e84e1002900f63e682150ce248e4159800509ce1b6424e84990bce018c2df803d067a178c1c4842d1802354c32c918081df41841f0820300fe01ec12085bf24721b6423984e681af01ac006835310f600fc3a183d523a618f4316856d01ce41840d1872d01de105c06b84dd09c61b442399303000a166c91c83f70482004400c81ff02920c0c0a040d7801a0d4c01f80e726be053410c80d704810536077835310f600fc3a191d3001a039c9af91f50ce24ee410a91aa81df0034042835310f600fc035874323a615b400680e720c21cb41ea80ef048248e4239923b1c82))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc432f84d906ca1b1c1c587c50f921f2c3dc88ad0fde11242338e530e76027407e81070c224e7426a80cb013e147c1a58d7305f9027e04f822d0c36184c11381d304bd0e2e9ce85a686871dc430042fd8312091a12bc55f273a0ab439a87530c963f4418582fd222e0d0c7f9822504a6095c879915b1c621f8c965434380fa0b1c08f8e952076423c0a980e51e810ab6996867703420ab43cd80c7011a0d243b886010cbe380c2d143378ba6439a0a6c09902990cbe19b83430ad50c5631c831485730c7418d831704160ae410640559ff6015487d42f7809e3b9443342e1805601e215ec2bd22da0e048bf42bd878e0ee48b042b79df60eec81942438cfa037a0e5d14707a23ce20bfc5a91ead05de15b8f2280df15f42fb806f0b6a072c10392c702ee021c2d885f504861f3c3e986730ff2452c15e86930cf243ac88d817f22510af6886822b050a09346de90ef04aa45320e5c17700de17dc0fe92a50395090e247825a839744f41dd8f38828b3c641dd90c4827b4724713406f828a07ec10281770b6a16c42fa85f7010e13cc03783151bd21f3c339824280df072c1ca813d097605dc2d885f70afa0af403782e104df054c824406f82ee07ec0e59291057a04f42da84f3010e05142d985f70b3a37a411587d7105201bc1c9845d09ce128417b846904dd0bde811900f0826413215ec1cb027a16d40bb8205010e05142d885b31eaa3d6477f822b055611a403788a2839716d40bb820509e6021c0a281fb0b6216cc2fb859d049e072c7aa8f511bd211943eb88290579072e15483d122ee1a4c0e542a985520f441dd915c85533d0c1c48f50827b04f415442bd80de0e4a154c5b502ee021c0a2820509e617dc2d883151bd21f3c339814503f608140bb85f50bee090e12185f70bea16c40bb85b509e6021c0a281fb05520ade1dd90f48553219c2d48dbd049a208c8b086930d1d090e7a18f23024205fe411824d1b7904f62fb92df252216c42fa85f70afa04f4208943323fe1e8c25f8919095504f62fa85b102ee090c0bf813c84871cbc39685c50aca0bda0bfc5b502ee021c0a285b1063a0cbc01d8243045601bc323413d8bee15fc2be813c828b08140bb85f7098e39b48918f2d1cde037c948907b02a640ac96f8145040a17dc2638177224616cc8958f2d01be4a4483d8153205616742fa85b103f6449c2be84110f4605fc8ef943323fe44b415491bd237610544cd81a6855343ac73c83d9225109be0a990a0849f3d641e8917a828b15fc2be84c722463cb41dd911b027b50cc8ff945d093904860908f431e4647cc7ab4121877616a443390f481bf3cb41dd911a80df037c2d985b104f609bc03740df849e16d40bb8087055201bc2fb80a107f208142d885b3082a037c18a84df080e185430c83e9028a04f409082b717450486006812111c10516627800d16a504f62f282ab07763bfa06fc5b3055210540bb806f0bee02840fd82050b6217d42be838b080a101c30a861901be430c0718fac81bf03a40d2811d061604f40a280df04ea39e47c38c02828b04940a282bd076a2d4c1e5826881bf15fc2be80df09422094340866c87170e541028f5507a20b840a99049034a04721bec5b10b6609e2154c1770b6217dc154820528660c568b083bb1ea90aa62fb9433061601bc203861905aa17dc0fd820502ee16d4043825b0f9e19cc1f480e305520eec09a8f2285533fd488d81d721e9093e2fa84be80df17d42a985f70b660814050863d0b623e1c2cf8177082a068c1c583f903f616d404384df288612ec0d2864102ca14ac2c08309024614048318101055220bc249806f0f1e0eec88d90f522c23a94347837d049e0c522c0c57d0b021c3438884f48c7b17d42a985f7014216c42d9857d1f0e154c1d684150b3f18f46a841cb83963d4487e822b0d1e167c129917921863ff2329d2a51e49191e0458b6c88f718e434a867b07923cd20bbc5b10b6617d425f8f8702ee09be3b68779010105de2fa84bf0b6216cc7c385b50bee05dc25f82cf0ab609bc1e682b303463e3420884bb013a512c320846708f61eda320c30114f511ee7d78859059e11ec3f587ec88f712fc3b88cc30aaa431c9178bdb18da10a47e886e9092611ec66a4177897e3e1c6a083cd0566512ca2081a3156e50345a08ce1059e0d7c0bb87b71f5e15dc6e28fdd1ab905de208809d02ee1a246a8463d8ee2333231cc38107923d22316cb05025a31a230bc6a70436029a306c08523dd182e54b84331a31181e025807886eb29cc1ba8a0e8bff1dc454e8a1f1352292a2f3cf01077a3bf22f2d03f055645922f1c5e307920f1c79e45e39e720f4c8a445bf8eda02022dec3c9213516ee3b38ab88b530eec1e491628b431d9c510430f8ece2d1217fc12f0aa2132c0ba810105fe0a9c18787af0e224bba2cdd2c31cd508be11787690ff912462488b0c8b1f0eec849458b9cd61eec2bcc8530af21d621f5c63b07d61b5c4be85bc86e31dc41b8457b8ef2216a2bcc6bf0531137e26f916507763d622b3d17f07923d9a2b0c3c707a63d5229ecc230d9a332229cc88914bd026604c851689fb16242be862102dd13ce01c8086847308e41e6821689bf0f2427944d788720474760903a87d33bbc1dd8fa08183201c1f480c083df02040f78b7706d7185c35182b286730cec19c83b485c7) (ReplayFast.packedGroup 6 0x44e2b6800a821f174c03440fb92aa002a06ec82b24be0b8206cc1a30015033e0608906818f069400540bba1260ee484d409f845e1242046c273043609c203ec3af014d01b6734800a80d301bc2fd404389a63baa01fc5ad1dc5002e00584be806b0ddc3c340178bea3a12005c06d006a031c1b38665007e010c03e80170cee01a4046809f0016160c32f84d90a9615a419786c9051e032c29493630b4602ec308873b085a22aa05dc55f0cba1cbc35485f50bf221bc467889906420c941cf90e10336433c239406d806a031c1b38665007e010c03e867700d20234392809f0016160c32f87450a9615a419780dd02ce1b2414782131edd00d604f80690cbe010c06383670cca005c33b8069011a027c29b803f00fa1c94005858309b2152c0dc830b02ce032c197828f0cd200d40b580ba8087036406383670cca193433b8069011a1c9404f800b0b06197c26a874509b2147c0b681670426032c01a821f0f8a1f243e3877d0fde472c13282d9019e168c02184cb0bf20214036839507cd033e06383670cca027c26a80690cbe002c2c184d901961d1406c851f0426193401a821f0f921fbc13281d502ce19dc046872502da1f143be8293052a15d400b845d090a033c2678568819f087c3e288ad042618741f780cf0fb605a422686c510c5036606383670cc21974332801700d2027c921865f01b206b436a83030b46002c2c184d509b2032c6c087c70f621e6c01f8803028203e404e888e81b30d9c00b92430f36031c332809f001600fc09c8d72818f0d9c04f80690cbe005c352861100761a9c2d8800b007e00d42fc83cb018e069c29d80d90b46052c27486f304ce42a43468420818f1a9c2fc8069013e00d400b86a50b62002c2878fb70296031c285830a81b304fc4fb86051131031e0ec84e9211502ee10f85a30dd604fc83b8fe307e6011a05cc4f10d49006e19f90c728a6050c00d406986ce01a404f803f010205b4392851f018e002c2c180b909aa0da410980fb0a961b2406c864d09b206cc06585570f8a1f243e3828d115a1fbc3d887db04ca15a40e880bb04c2195444e8125001612142658211087903660058583007e020436585a326ee1f1445680d881f7031c0b58017179a047c7ea90b10d4902e606380170cca02e42a582d1275502e601f8fd10b46199428f80810d9202e406cc7db033e15a205cc00b0b0622ac7d78ddd106501a61b38017013e002c01f8583018e044c92180b90a761c3c03e89d706d203e49a985a30abe1b2c37a866109121044034409f8cee002c01f8367002e1dc41aa808d018e14ec7e884f90b1a24dc07c89d701ba26a4399866506561bec087406981720d441988246806b002c06c865e80170d9c08a85990aa6027c07d803f055a158c0348379044a00d4005818b1c7e4cb438686d506660b4c0ec819921e2443c7f6825300f9062e2cc855303160ccc2f8820d03b2066407390f1221e45447f68f9d0b8e222a005c09f0b32154c01a8115044a10ec15681a10f3614b41a4800b03320c14092822700ea0a1c04281d902be1ebc456822d0c222d2c39d422d8b32154c11382050d51089e08a85990aa60ab40058199060a049404f8035044a06843cd843b045a17e411381d90c6d08b616280fe844f0de42b18e3f265a481423f400b813e04542cc8553006a00fc11282ad06f203ec0348563022e25940058643245a0c144208e3f265a038c0ec870d240a223c9f986c301b908962cc8553013e00d427485f9010a0b141f34115813e03ec01f807d0b32154c21d830b06ce01a4199803509d207648788dcb221e451c1299225022a3fb489f932d128e1a7c07283bf1ebd079635388c5014d074e1c08f0c808b081c10680452735065e83d869720fd05f638887152155053e0e1824e822b45441de913e822301bc8df4107820e01bc1bb91bf066e1d42083c06f131103f63b88c8a81df15540968e47245d03660968582813f0d9c0d080c680fb08943994017829e041c1848107018e027c08a84e5228e0d340b5829700fa005c07e82ad022203640cb9153221e512c1ff817c80fb184403e80ef029f027c15680fd086a1dc430085a30f12197a077c01701fa05b404f82ad018e1dc42c186010b46147c26c81670dee149422386c705be1cec2b480bb01dd01f603e8107069a0ab404f80fd002e1dc40cb411f99120d34063410781fa027c15687350ea6192c27281150ee2160c30085a30a9604bc08290a70dfe414a03ec2ad034d005e04f82ad002e1d3427281150296422c18581c120d20a9407e907d044219dc03e879b01723dec01881b7071a1f4a03ec2ad0bbd005e0638017020e088407e809f055a0d4408989ad0b0618042d184d909aa129c2238458802f031c04f84e5020e03f439a82ad022601f42c18601002e136426a80cb0d8e40149938fec820f1dc407e407d82260b1c03e81e5023d03f601f8677011a03f4156809f020e031c2c685c306aa0d7c49b89cb01f21ba40a789d681fb03f4083c03f0ad503f604f803f0b1a170c156835508ea03f41af8677011a09f4399832d139640942a240fd850211d204fc677013e3f44046409f8ee2095c04f879b01fa02e46b9825881fb147c0b6809f0f36402430086c70a4a0ab42c185a70f8a22b439d87db0c22512c2b4409f8686095c156843502e6031c29683490abe)) (q (ReplayFast.packedGroup 6 0x452c889869d07ae0f54060841d01c63fba0c3c037033203640a582d50f2a4924339805103f64b940c385cd0742062489390ed083a07747f3824d0421062601b82d50f32212c3ca8673026a440421f869d1fbe0f5c07188d281b705640a98051005200dc8a990a501b207ec88485d100f21e543399249026a0e8c16a92ec80ab3d2402a815922d501568908f4922c200dc0cd819900aa3e9c20880d9018e044c3d5840121aa241c0a9869d0b6a0b6484b82b3053a0b440a54055833200a489081532286425c06c80e303f6052c7fd90fb00aa0b54129884700f100de18a80370ac2159a064c19f039e192c10388f50615022e3df81c1121a062433a4037806e050c01a4037806e10b4900801128660684001824102d212741fb86090d4900de2169201000e50cc0d085d723be4c7c95281a70822464407d87a30956022c01b896f23a60b6485a82310616081a045c3c904de427201bc18701f612ac0248ef71e4e3c4c78185cf05ba00dc06d932d1fa209847998253178a022c0648acc81b7061c79382dd0b9e3bdc02480d91e6602e4032825301b6022c06484048483367c1e48ec480270ebc1d6801327a908fe1e383812085085e2f38efe83eb07d41e3837883eb45c41c09184839713d41e4851a83870e3489241ab87860ef477f414f8ef21d9c091813116860bfc6af412782962684185401b8036049c094c7671a71049e3b38c0b167226a45d6401b99b22f5c53b8b0516e632fc00d8c22819b29cc58082ff183d02ae06c81f50101025e1b8841719b1019610b8241010100d61e5809700ca00d407284830199025e04b81c3012e082403280e50a41025e10480651c9a082403280e5078e400a032c03501560c1403281270796025c094834d011221fc85f83c7231104a60738034815700d4241832b006a080c09383cb07020bf40558e1e824f04a41e59123006a025c1018087029e049c8ae414f8252120c01a4129812e0f2c01a8305258e448c8ba85dd0bc245e411f914f03fe0baa093c2eb0fe500d601a8209085a0aa204bc127012e070c01a83cf071243fc21690f4812f025c0fe92a50609025e01a8209012e01a2093c1271db6049c1e38129254a441a094c1270792120c32940ab8b5e08a40554127824e0aa40948304824f0aa409390fc825317a41c08351024f07e419640cd9fee0e047fe408b8116049c0948572811706ac3c287830fc21ea40ee812d019900d601a80e7029e022c102832c806b072c04582a9006a50ca0e5c355049e039c15494330115053e0458355029e03a401a83de829f022c07282a9006a238a045c305041201941e84035879617d41668035086a053c06c8273018e02bc0e5921b0ee22fdc23e8771011609f430541cb9fa2031c05785d703960b2c18543038ee2300a166c435029e02bc14e80a1043b1dc410e41cb8396451c20080e71f390b2e21e82cc829f175c21a8273059602bc063843d059a053c10284d6859b0684181886f0cba097c8fb8321062e4f8c10082cc887b46f48ff42cb815e0b2a139c0af086a281c98f8272887708cc6be443581f650ca216c5d700d110a695292c70415108668980a11a61105641082ce8827060c0294107820e0b3a207c133025a2862203c10309ed006e080801a880b2be43ad8afa854f1bbc3b1849302620a9c09143f58ec6331a1f3cd5d168227cc04043d981f60eba1dcc20901f601f44e180a6874f003443d80a7077203a406b83a68773031c00694250772029c1e8d0bf0d4d0ee643d9425014e13f48ff407d801a031c0749425033e01f21dbc113018e003439683b701d20104061801902e2024c3ba43b7814e003443d80d71386067c1d3c4fd23bd0e7e43d82f8848711ec0bf831508f6090a1cec45309cd0e2e1c583c7070245ba1b1c363208d0e6e12a868287273c3c1e38f10871b0ee488d438ba3060ee48b24379a2ce0ee48c24377a2be449487f87f31ffd0d9e2a4920a86c70ee481f409b81ce039404d806281571004055434d878e3ec2197ce1523fd0c161a6830486570cbc1954355827e103c284816885530aa40e182a906aa0e047a2435587920aa21a8d107090643da1a6c34d03860d42112d2cd04490d461c4915e869b0f3c182434387ae4c144154337827e05c48d743338fd61fb4585424f8342069a0e5c1cb0792110a0a7c64b1d82093c0a783c91ec50cc61d3918c865b0cb40e1838922790cbe0e1838922350cb689f8381228d0cae88e838122450c16182915d077245d2182c381078e45a217ec08707024342005c36300150b668eb800a85a70e7400542d189d6002a163c44100150b167b5800a855b0edc005401f803e002a035c06b00150a5e750800a852b4d9400542939c46002a00ac01500150a3e31f800a850f0fd400542738736002a138c7e50015099e331800a84cb24ec00542618852002a12fc917001509664bd800a84af23f4005424792a6002a117d2b1001508b64b5800a844f461c0054225a732002a10fcdc700150766376800a83ab17ac00541d19252002a0dcd443001506cea1d800a834f3e3400541a58d02002a0d1d1d9001506862ac800a833f1374005419b89c6002a0ccc4e10015062e297800a82db156c005416b8aba002a0b4c5710015050e2b7800a828314d4005413f8a62002a09cc4b10c41047e00588f30c06388a08ad0bb0ea1) (q (ReplayFast.packedGroup 6 0x684063800d25e61cb413d91e7069e1b6c30482071bd6092c0749425085e417c0a38052808b003497982d90ba601a400692f30006036403382030b6a07dc0e780450825019e063800d25e6174c034800302ba019c08e85c11e52062481a833d1df5057600692f301ce093a033c00d25e6174c0348003059a021406c800d00a6060c0a5806702ba03a2033c87b0e5a3b4c0718067215a00cc22982070a2e077c0ea42cd801a4bcc01e824f8732093a01ec041007a030a15cc3ef0aaa10944908844835f21ec16691d282bb030ca129212809f173c0278ee503b5010e2fc80428283107c7f441378836108c7f540438086050409b81a506160ae209bc1370086496c0b6830b05e20b442dc8840826f05040cc804324b6021430682e5035d010e06c8043043e17e4042815d057204dc03887e3014d04de042815d026d0ae604285f9043e0f74053415d82da0b44184815c826f496c27d84ed02da031c0218199045a087c09b817d010231a453b8b0519920d1c497417d8ee22eac69b8b371352302209bc0430332052c92d84fb09da17e435389b70c2200ec042816d018e12ec116821f0e5e04dc1c4926f1262050c28b80a706c611147c191a10c6216148de82b904d614cc91d84f706b205f21c4c043033217e4042861682fb1dc40e2812f02fa16920e2c2d70206287a09bc1990bf202140b680c7045a087c04081c50c2e17e435389b709f6496c308803b010a05b40638199097608b4397926f1262050c28b80a706c611147c186310b0a04dc8de826b24760b5c2038a0e86f705b416893f31c2a49d4386825e86f3031c16f43638d4e029c0d78343a84a3e0a0d7c61701d1010e92d80430c6618a40d788990bf20f8a0d7d25b04be1a7c0a0c0850411010e0b68169028214640ec81d124b61844116821f01b2010c1a1821f02da08b492d81d902d203640e885cb0282134c0d7940d129201d48e641af89a60ed42ff808106ea191482981af20090d0e16b834314ea1dc4553404383b2010c16fc2d70c22087c16f834386860d8c6588bd513ba32f21b1c303046b08d44d48d0e85bf087c53a8a45153226a41da404381f207642e5821f02060ed402182df065b09f419642df810229c45078a730c8a059c2aa846305bd0d5616c800286a33ddc84490870a263f0a1a6ca9d0ee229ca1a1cb710ee22e8a196c77114950cae0408439104e1cea18ac36d09a221f2187cb450aaa351217ece7d07410bee4c281a685d71dc418742e389921d9c21042dd878e45c2166c317044d0b2e27682d885570e2c155823e855f054c1e99046836306c4649812d166903d68448381210d02ee15780ba81b740d41c0903280ab015434b869101b5015607a80548577174c35541d383a6163c78741d38792074a15bc69d0d0e05fa157c3c707024252150ceff077640fa0dcc19b0371085e0d0819902d106ee09f85dd037506ae10b81ab20860efc82341ab842e06ac1bd903e847f08fc1b1428387920f1c6cd427387260f4c2de41dd83ba1532137c13105060ed2120d2250d4d061e15d848081bf061c06f41c38482070a127c0c10c8d09361578fa484830e041e3911e84771814324420f89b61a9a106c00d010107c63b88d5c83bb0e041e39140828b07240018187016200dc063811d07020f241ff89071df902c600180372896104492780b1016e034c9cd84e703ba3b1c18582b7028a078611582e283bb000c866813f09ce493c20880b72736034c8c8893f097204440ee81e105421be405993a301710786437811083bb0c2c37e886e8393000c2eb929100d21a9486180e90286139c25081c9249e464405b92a52736081c185925d1fa202e20e4c0030bae01a435290c309ce12840748143018e4a440e492010006139c2509425219e00342e2849d0c96135c1928227047107262eb80690d4a0c2c10081fb0462474c32588f510de07c4a1291fe830f0e041e48f2a81eb1a2c349912481b71a7489a4055a24e1a648bf4003800606640cd84bb24b60364063805502461ed409881e90a4e0d04134882f1292013424987bb0f72200440d8057247e1b3401582b080af11ac59a40558d26066c063811d0d2240ac3bc8438805700ac6f487d105c1000e0cd808500aa000c799805701ea40bc35483db01b5015e325913903c2031c760811d06021dcc440902e8007066c02b800281eb066c02bc0c70239000e0cd80550c96021492d80c70006015c0c387b502a61a7484e400381b2496c02a8199029620e40cc80d90296044c0a1925b00aa0214001819b03920b3c47987550df603d417d93d10b2608320e4d25b00aa4d2411382ce830f412482c869d03c10156006887b010a06640cd84bb018e0e7c8e9827924b60c6c35f93b900aa0c2c0e48187205e10e43bc87b4830f031c0c481868393080411d86b5014d062621c87b505060b8a0c3c0c72092407434e812303d204c44618ba919aa08a413e8f71180e038c28a405584f2066c1cf80d9001a02140cc81c903064e9410783db00aa40e202bc03703323d54799869d033607a4063813101b212ec08189491e060d241cf83e680ab036c02a8f3f006e3d5478f8f330d3a0d0c22d8ef101c63bdc02b841d095a17440fd8f2681b701540288029006e01e406d815300521e6442580370312061c84e90810d3a0f5c1ea8401083a3df40718fc48313) (ReplayFast.packedGroup 6 0x3640cb82270f4607040c7828f03ba0c241ab8915053a03f40218035038205b40b886a901b2063c168820f00fe16e402f86a7136e065c11380f50f46031c08c82ab183a1dc461d41c1853a03f40218035032e089c3d1816d018e03644db86a9043e1cbc07d88990c66029c323814306f21b64754823f020617fc538419782da05c406c86a90c2200ec35389b7008600d419183730e9e063c04d83d1092e00440a183f71b11026e01a84b9014e143408b809a831f09c43ff80ba82e305b43978043006a1aa44db816301b239440a580a71c86050c36c416382da0b440d285b9250504a60cb869d0d32426a07ec2b30ef21fec65c40f58b6e03ca066c0cd0d0a1a5c89b40cda24a19fc89440a58222043c12f40198a721b2415140178252005c066801902d6019200cc019019a331c00b80d91652029454f833b02c604a425d8d310ee21dac7388103129210cc6a28d390f7601d41ad8e190c6a23dc0cc8801006e2e7462386bf2759033600b80f51c3204a402180cd09ce3f4414880c701b20d34a0681cf01fa05c43b88d2e82e31dc40e340f58252010c06684e71fa2005c14880c7043e036408e830b02e229946328c8716c22f1408180f482e305c452a8c1f187e1f9c570417182e22a640c782d682e327840828a7314860ed407ac27d204d03360b68017090e0b440b8830b01f603640a5804304b2033407a417181f6005c06c816d0252121c168814b09f6010c12c89a102e2061e021816d0e5e039c031824902920cda0b8c1d3019b224c59040a5830e005e06380a500ca087c0e08bd301b22c041b480c7014a01940e08129008629cc0408349039e139c27d80d91602033465f84bb25d215dc07c87c50f721944233850f002e02740b841cf81f63f4406c8cbd18ca24bc58041c1808600643b88a9d055a344419d835d13022e6c287828f002e13ec64581ad038203ec06c8d2f038f24bc59341c1825212ec06c84e71a6e2c9c97482ff0de6482407c8c45051a07041a591dc814b031c052821f00860d6c06c81c7195e2f4c3288b010f6e0da47d78577197e03ec0508cbc838f03640218129038e139c12c8821015a00240e4c30b03b9071e1ad8339043e010c07d8fd11f02071c6878a8f18fa24bc58a41c781422a645cb88eb17f102961ad80c7003204a46638d13153e2e7441683870f6e2ca47d7941d1a7203ec0cc842080d714ac0e64019803201ac0e34019814a036409f8019018e1d2409481a10332071c70c8de30c6a23dc98a83350d4a1aa405c896f10de4d64079814927b212e409281c9039e468c3b387c5115e29ca0e7ca150a3a2c020e4c767197902963a4806510f601ac10b80190e920b8a035c019070e1d9c5808cbd025632fa00cc0c7025203ec06c81c700121a9c3268767160232fc3778314801305ac07d801d0bde002405286a480130c740b588210e5a044c0cd818b00d617bc35285910e7a052428b93a9001200642ca41c78e9201920b5cde30c6a0c74352806b0d5103360668cbe825300d40218129015e0192094c16b006a010c0948cbe82d7031c0b5803500860a1c0e38cc716522a7c49b876b01f20b1469841c78ece031c0b58035008629cc580836d025601940ba8cbd1042307a0b5c035008605ac1328064830f2374032417191f2223a0b1c35f06c105760ae83c907763fd20aecef507023bca0a4c45508a2139a08bc4570739030624d8148817f1d9c565402389ce00d200ec03d063e174c0c5815d0336044c037848b003a030410281fb02c60c240119433017e1144236870d09be1c440e540bf81b2074c03987ff1da6038c9f78516804702fc4d08309040208142e9806f091603640c5889b1d0e008c0e3817109be1c440e58e570e1a1d3c35c8451030e026205fc309040a03640c585d3000e02fc08b889b038e120426f84510e221c340e541c7840a0c2403785d30daa48144378597039619740f5838282c70574037811301820c2c1688205003a066c06c803d02c6074c04b8189825e02ae17580aa82c705740cd9432818305740cd943302ba00f418f80c10406039c067c245049d03060cd817a80cf1d6c5bd401d807a0c7c0ae819b252201bc08980d902960b4400e817b01ce030414e401d81b2052c0638309040a071c01b8097003a019c06d82390541019e06386e7053a020405584af0c3a0bfc5a6401d853a031c06c801d019e036c040875b00cd036e128810108bd033e1ff82a0807b21ec00692f3007a474c18e80cf00d60572067c0cf001a4bcc01e85d30596036c0aec5f90069036e00184e6819f057400692f310f600f49bf85d30596085c05780fb073e033c94890dd0392363a067c17b01ce033c06d415d801a4bcc43d803d23a60c7418b831926fe174c165837d061617e4102820103f600dc01a806b02de0be427381450dfa021c183929101be0784150403d801a4bcc2e9806906aa174c034887b042e00f2033c49514fd00f6006803d0ba608140348969276e086c07480c72849014e2bd8b08808b331c5bd8a7f19c630dc65d403d807a080c0ae403d8ba601a4022819903a20684063887b0e5a00f41f2866b075218240b18deb27a2113c25492a100a500f603385d300d201140cc80d903a20034103803d049603a201ec199018e00f402992d1028f50949478781028d019e43d85d300d201140cc80d903a2)))) (q (q (ReplayFast.packedGroup 6 0x2b400280bb01b212ec03a802100c20c2403580930d4e0254086800f025e08a41b8800d030d01ae159806b024502b634c869d02f9003e354800f025e02b2030c30b0e161de40d8814d0d4d008600280bb060a139c05381c3000207740ff805f03f20dfc07380d901ca07d4010830b10421de438a81b102fa024c353814d049900860638309034a2094010812f06e2003400d4021812a053a002c305038600040ee80c701b212ec0538075024a205c0a592e502be08fc18481a50f5a036c7d7800d0042040402a80050af6048a02ac15f0f5a3ebca0e896d18a90086137802123460012000c305018e0364000838b00c206ac38880bb03ea4b940ee4001860a139c08980c701b212ec053807508ee08fc02a80bb0296000450781dd12da0bb4972875514fd01560d581dd020200cc184818e80672b7c0978c2280030c1427380d900c20e2c23b823f0202044c0a58245000200cc04986a90d4e26dc2db816301e630ac377817880672b7c2a880c709760a9c0918c2b00aa16dc08f4001860a11b423b80a700f6039c01981130316208442e83090dba000428b823b057a1aa40f742459966308c410885d0dba025c0408b7305a20dac4e04061860a139c0c580a70d7e091405d8817072e0182122c3050976029c03a8245196618b429581dd039a0c246114245860a12ec0538075025e4a6c57f852b03ba07341848ade835720445074189814e0c1427380e701b24c1c0b58817012e062405d417985ba459a09ecff9078e3fd2086cfa1078e3e92049c10d072a029c1dd8381072a043406f80230316024c0bc86a5027a007409d8087052224fc8c892d5016e4e9436a886e82f3043401a80230702024c6c9806f0bde122c0c58179035612040a485910c1e005c1bd8313012d06ae0118035022611cc30292d916dd05e634f80350046024c0c585ef02d605e42c280170d620c4c12f8096827b16bc011845d006e1a9409e83f90039024e0868381072a00d4011847709be16ac089806f0bde122c6c9846f01be117433b80c7035603a40ae8041012609140bb85d10d5e094c3ee87df23a21fe40bd8285040208842798e49018506ae0868395004600d423b838101c604ec0d5824583f605ea0d5c39501be06ac043820102f5083e8388153204506ae33b8f571eb23c8c1cd8eee830f39dc5b9410d821a005a0bec37704523eaa086c17d0d4e0394086417d81ca0c4c0118035072a036408686a903ba07e403a81ab015a20841848097024e13ec0c3814c815b0c2c0568097043e0a3c0be40ad818e0d6c056862f0036165c2a486d1052906ae06384bb14ee2c140778c690612308c0e6852b0a5a32cc0b58080821b008c01a80e7018e07f409d80170012043209dc69f08220072086c31304ea0e0473c8bd70ee23022007c0950086031c011840f141a02b43b88a1e800b01d404a80bf0976031c50c8a13001e1eb43d9801710b220dc18983cd078a1c540024095817e19dc086816d0086008c27d80950276121c13882d1029606ac10780e501ce061c0938350841f04340218023012a04ec0b680bf090e0b440d5814b04e2074a0d5c7711fb62cda0bcc5850292120204ac10d00860cec05f81ab012a1a7c912814d039202fc086833b012a053402181ab0d3e008c25d80ad01fa083c2958075039a1dc4574414d808648940d5869f0c2200ec27d8143004620840a6837b0dba0e2c0bc830903b905e66bd81738e2207d20a6c04302da1cbc1a5860f053605249f4874f029902560d586110076010c27d8143004605b40b984bb0d4e097c47991f700de42ec386826b062e0c8c432814927e61ac41f680fd090214ac07c81790f7a1eec41d87b1012a46ac04e84090792058204ac0f9061602540b083b300ea05ea0d5c04300461a9400e86a8821b1d9c0558b39067602fc086819b05ae39ac86d87bb0af22baa086c35b159605cc05f84bb004620840b58aeb163e04044c0852b15ba06ac0e640bf806a010c05580350086031c103816506b602bc1328543002e02fc5828abd161a0d14393810d05ae39ac22390db0f822b7c2888e1915fd043601a80c70086081c05f80af160a132c1ad82650a1204344108aff15be14ac0e6807503db17e41b140bf84ca1424057835b00861d9c0f680bf048a0b5c0868b1f13022b7441a85f919d1091602180af1672130c86d807515d6244416542078b42283a0d5c07500122bc41db81aa83db0ce41ad925083c32abc1408a2083bf07a409889a328a2040c20c41d5869233820e7c66f0edd071e13a836f03d9065e09f8216831f4a6c3164171868e4f7c040411987ca0aa207ec0fd053a010c08c803501b205c40cb806f028e27dc49e818f0d49051e037804301f63f440b680c7006a1a7c32e886f119e226422a832106460c9435e864b0f7e070425c8143028e48ec76980e88383430c82590be832f0a7407e804302e203ec06380d9023200d40cb86a50cba120c7e8816d00de0814101886f119e226422a8321062e12e435e8fbb0592192a0cbc611063e16c401d89f7031f3edc24c8605028636220b8c29d02da03f406c8119008600d410f8023028600742f7806f23ee23cc12f86a5062e0c8c1ac814b0ffe1c3485d86490d6e1ac4240817103a6039c1d2417181f21e74471825d15a64d4c5f8411981fa0a740b8821f0e5e010c01a80c70d4e) (q (ReplayFast.packedGroup 6 0x2ac04180e302ba08e41fc80170196107402f81550d1e01dc7904083806e10441ff80fc80ff002c01a819f006e037c0bb808709e608ac0db868f0fa6094c3fc815d051608740718411014203f203ec00b006a031c0a2811d054209b421c4063822600d202cc21d0b362d22018c20f1e45004e005817b0d4a16c407d801b001e031400b8031034618d4313850d1f6e02ac02c84df01be00d4100886f11ea0c2c1528daf094a016c02e8121010e13cc009405d870201741e48f2080bf0f2478d405d81be19dc1c083c91e96088c42440598aaa143401a81130976281c25c812503221f1c3d8815f07920fb41dd81848063005c3528611007600d40898143001e3ba4018872d0c4a145c0a4886e8063002c0bd80df0d4a184401d85b101f600d4089814301fa172c70a8649079a080426f848b0bfa05fc0bb80870b5a145c95682550932074c02c81ca8037038c00740138b5a35aa007c0350016044c06c80e9001e23cc12f87a30026006c011814b00e605ec09380b2803700d412f87a30016044c0a18dab09321be431183b1020e029a009c03504be002c3d1893d0e5e044c0a180130932145c0538b6f0d4a0292009c03504be002c06387a3022623cc01190bb1af6029c05280091029003e007801700bd003e13a800f059e002c06c800500ba150401a8113028603a40188611126218ac31d803b0a2e052408b81ad0166006c1d5842d0026082c41082e4803709d406f815d056e006a018c00b01d209d402e80b705b209e49d2820b085a00c202ec00b003210b491e80318486057400dc0cb1825006601a807d074d003e01a800b0226050c06380d904ea03a433b86a70d4a18442d88931007617bc24585170292045c2c2859101fa50940f5832f079a030406f817f02ee016c144400b8002002c073820504061044067400b81ca006c000869f040a120c00b800b227a04dc8a6400b8a8e05048a2400180361aa4042800b0b6e017400080fb064e0214079800b00ba070c0ee801b0d4e1aa4308803b00321cf431a800d000203ec0898143018e036400785b7136e1b64754823f006202ec25c81490b2e1b948338063025a0c2403f810318ce2f1c11a8b6280ff0ed4531827d1479018e0ce8103040d00c624d8e4300c60bb4174809880330214079800b00ba000407d8113018e03640ee801b0d521a9c00785b70d7e184425d80750c961b7c9938149047e12e4092815f06121eb43d78faf115a006427f801702e200c411383590ede06746d881c48063057c3d68faf018e0364055896d0aaa02d47c98192803303cc005805d010a0004089801b0d521a9c00780fb0b6e1b7c0a484b901b2192c0ee83091c86050c4db86d88017006c353808500164374042838a80170214079800b24c6006406c92e502e50066079808524c60772005c0d900361a9c042805d00320a6414a81c90002077447a81f90016176c118401980ba006c4db86a9010a03cc06684e70342031c01880e7028600643978fd10db20724754888f047e11a416f4019810a006c06680f309ce0684063803101fa1aa407280e703ba07fc0fc80bb00fe1a9c25d8075003202ac184812d010612e404d80f127b9020e32686e9236e4fcc1b3888f0cde03e40b087ad0f5e1ec445b87b90106247c729870719c9033604280fb000101ee055812f012d00c600d84ff02e21aa4318813f136e1a9c04280f3097601d427381a10baa005c28684b90bb622642c28031015623d40778949043a319a02ec07b00361a9c04290be8063117c322808080333b0400c8251096a087200dc08501e612ec03a805d00620294167800d0036031c085401b810a00c405282cf01b20014006810f03fa017407d80e51042031c13a81230262006c3378174806301ec080805d010a03cc25d8075018e0334006810d03ba00c4085c2f502160ce44a485ba819b12ec320859f019a2522086c0f3010a139c006805d021a33345d087671aa63f44018830b03860d3c13e824718010436063805d001a021407984bb00ea042c19c89490ece2ae47e880310616070c1a7824705e5042e53d8fe516ed033619d81d480bb0214085850703fe07e402e810d019a43740e1410d8d321a74043808501e6039c072803102f9040604280fb0201042e102810f097a4434343914c80bb0b3c006807b010a141c02e802302030f64000405d81e603642bd84bb00ea03ec063810106121d8c3bc8a7f18e22dec02e8cd082031d8c3bc8c2b14fe2dec668833f129103d60f4813101ea077a055c0d9015503d6085849281e7021401a40ad8ba2173488240a983b604cc1d1408984522122035c1bd010d01863e8807880bf350c3bc83f4806305b471c90dd0ea100863a091a2802b24cc3ac400f8c0603d2002c0530af61d9c5a1400183ba029c182800109ce039c0d183f300c60fc406380d901ca070c0c584bb00ea07e40ff812700be0c2405680050262048c0e68101068214b411f83e7102e0fac05d8293029e124a002c30509ce0364053800101ce068c1f98063024e0c240ff805f018e070c04982d3052205ac0868189045200541da810101b62d32000c0a701ce031c06c80e5038607740fc81ff00be001405d80ad000204c42078093027a04340448229006202a43d087a70ce61f5c0eb933921f100060e180a7060a139c07280e7000207740fc81ff00be) (ReplayFast.packedGroup 6 0x21c45382a5058603ac89585ad003a1e5c03c401d8352001c8e892070f0620ac0df83f90442028c2178f9680270044092800f00a201d400380250cb6462c0cc819b008203a406c80c703020474161912b052a01ec0218333025a1c44896801d21d63b9409a4011805a001c007805100f21e5403a81570036004407f81fb21f90046003800f00a201e43ca801b02a649240118797240e01d40cd801301d2031c01380110239009e811801d2099008e24685cd07450076003819903e60bc40fd83fd044a1c2a00dd2490ce61744054401382a6003c028800700f21e54339801301c63ee44349023003301d40fd80a68027001c0cd805100f21e5c90380d300230a9415f806a801f001c0058f43001e038c7fa804b002240fc009909302ae44f48ae819b01a60a9416182bf22ca021c453803f05c1004e008903f0016003c003806d2581004600780e31fea03640058f432236001c0ac81530052457489e909303324b940a582ef22ce43d42e786af24ca181a007c0d900163d0c0038fa1004e00240cc913d014e003c81f8153212607ec972814b21ea459c16a804e801f002c0538009227a001c0cd81991e863e8401380c701b2446c8de820124f6021c84985af24d60134030400980160462003c00b018e002401a80d90026003c00d842d000e0064250814713ed001e004801b0bae0eb401a819f0012006c94880130156003c07e842d0cee01bc43b85d702864804952806523be00440038049237a0f3407480c31b1e462c01882210402212404384f306221a3c01d89bf006d006e0078013006a050c004801b059e02ac06b86a70d5203a42ee8611283600ec139812f012e067c4df8009006a506c139873105063654307842f055d006e01a85e3001e002400c84a113ee3f4413087e300e2070200cc03504e20022007c013006a0024007801b04e2006200dd433001100660048241059d003e009803502860024031800f0bc6006416780d70d4e1aa407485dd0c22102c01d823c803300d400484a1092e050c031825f034a089c2ee830b064a10a49e882c101a9003e01a80090942125c0cf8013028603642f4806f085a175c14891df2402005c952817101d2001c007809d0c9a1a7c8c8840d10de0fb40648daf0d7e006410f8fd1119e0d640b88009072a00d425d801b010200742aa89d5086d007639282d7159e2af45078aed0426059423394510f6e1eec406878b05b61c8a00dc01b05ae1dc45648a1f15b609f4219401b80361dc45b489cd1795006e2aa922f025a1f247d7878d103210ac03f923e8033005c01a8009094612840cf80b90156497400c821d0ece1dc464e892f157500662aa84bb0102148c3ad8365016a4932009c03502860024009801911ee386431a84871bc624fc0b586e50d521a94900943315064d64957401980261cb401a814300c600642f7803d0d4a184431285910076052428b92d9006a004c00c85ef01d200f4352861100761cb403181430b220524745401981ae0062009c013006a00242168e51254a1e8c25b820b00360b9418580470462270c8ef8295033e4ee200dc2c10531004e01a8009085a003400984e7074e128420881af254a06ec00d4013806a0024216800d033e0ee43ce8411244a006a004c063006a0024000806f00d2043c2c485870bb2004c09c801d0e5a21ec00680d90c3e05bc13c800f063a4b64239401d8012000405282ce8027008c023800900020fe403485d900c6007407280a501be041c34e817b001a0804009838100b608a4238405b9dda0e3c7c7401d8046011c0048001021e044403180e5014a037c0bf81cb020e1a1c3a5817b001a2edc100801d04520fa2023c00b01d1008e05e8001001201a42ec810f0035002600480018002029a00ec08700270e0402f4009804600d4004819f003a1a7c005817b03f6037c063806f0976004c148862901fa3edc023812504c608741bf945108bd011e01a801d0bde002c0bd81fb00121a7c009860f029201bc3148fb70046067c03181d309721bf450384df008e04b405540478a4608743b386c71939008e004801d0d3e002c0bd81fb001a004a004c0c7006a008c004803501b2007434f800b02f6018c06384bb008e0c2c47980ab012e0a7c03b812f0102074c29692e5137a072c3778c2a808f008c06c801d0d3e002c0bd81fb0bde01bc2458309024e052c0e9805b008e1ffc02e80e32456006a02ec0e9012600d401186110076018c00b8ee9079a11bc15081531e85011e049801d0d3e002c0bd81fb0402037c33b8291003601740bb808702fe02247d0401d801605ec0fd806f006a1a9401b80470046007406c813b031605ac8c8809d01c621bc03e8309024e052c039823680fb00d406384bb06160a4c0558097255e0a7c03b80810e72119c4de87b7032a30aa03bc4bb01b627ca023c6a5006a067c023800b01be00d416c80b10079011e01a819f0d4a002c0bd80df00c6031c2f7806f091612ec03b821f01b23f4432e8899119e0c2c00b808b10de0d640b88149097204940a383370822011c04e815d00fa01fe03f84bb28a20cb41da407f85ae032c181407d81020dd423387b71f5e1dbca2882d680ef00d40cf800b006e018c063806f00ee020439b84df0dbe281c0a484b9024a12cc25d843a80ef19dc005817b040207ec01a819f00fa0a9403f803701be))) (q (ReplayFast.packedGroup 6 0x2dc4260818c804305b40048021001e3332010c005005600760048005000e00740118021198633542aa819903a202040148ccd1bc23f44636402980220072011c01d0012000c0038cb30332074407e4021803a00240038023186e009c0108b72804f10c4000839507de00146d0855502da0034040800f0016009c72987b70f7a20fc41d84271ba20d4a013c0c702062f540478438804700740048007197e00860cc81d10b7d00760048007003a3354671821710f6105a00ec003000e008410b80fb10f6020400e80fd069239ac3e088b5000a059c3ae8eb7198e155423080e08043000c6598cbf19b230dc3ae820d16e500763ae8cd08033000c07e40098ef2002200ac16d00060364003887b001a07440cd84fd002a052c00c82d9056a180c08a40198016000c063811d0616363c283803d09790056005800d02da000c06388f3007a029c10d8343008d0026002835f00060364159852b0ece0054004812312f250dc6af872f02da003c6a4801d0a3a134c49c887b001a03b40d88445175223cc12b851704fa3b4c18d8515180d005619d8005000e03ec10b887b00263f442cf892f093d004e003821710f60b3a004c767067600140048d5f025e35c420a8d528013031c06c816d001e00740e8834f0976095c004400f845a001a002c005002a004c06c8007017e066404a4005800a03641994005802a003c06c8005000e006402b81990ece07445a14019802a004c06c8007058e025200ac00f0026036400282d7000e2c2402180bf161a06643ad8b050102436c0068adf157a0a641a286bf0029003e00180d90ef22bfc33b8013001e0cca009c0c701b2283c00987791439004e06380d9141e001c02185a0800b001c0cd801303a2036405f800480270364003819b017e027c008c0070336062c117400f801a13ba001c0d9000e0064001800f1606066c05f8010801f006400780d900062c1401480130102006e1a4801a8007000c00780190026020470280030022003c014801900260204015876d03d100460098007033607641674003801e00a400c8013010214b400180070086008466c812f099600ac1348cd11856066c01386d500221612010c019082e004e0038197000618d400c802103a2004c66a8019005d004e01081d1000618d400980290032008c018802b825e132c08184c5061a5142011c0030c6a074400c80d900a5008601180d9002600340148019005600840168b03157a2c341a2854f0dde0fea016c0030c6a004c00c802d006333343b18cd0805b000c31580290032001c08190db02561e242628c2b18e219bc15a830903c50086009800d0052006406c8b0516e633240108cd88057008c001863500320364249802f00260034014801901b204bc5818abd21b60d142c580328047000c315863b0032036401182930296063c003812907b60004342869d20ee420c18585d3056900a600c8003018e036450780290c7618ac0098a75001e29dc095878914fe0a4c5314029818e006400380810052010c2574029818e006413f8080804b031c22f4019804a001c06380030c6a010c00c845e804f06e4003402580321de40638007032e04c200cc7790032008c00186350026001c0cb80d900ae07a473887b71f5e50747314023800618d4009863b018e0364003816d03a212ec0cc811f0011006600c813f000e085c19d80ab012e01eca0e8d710f8a1ee410e819b05f5006609f8007042e1de40b68043034e066c00e40138006001c0cd80f710c200460428910800700440d980070332066c00182d9002600643bc801d8676036402b81e91cd61edc7d7941d03e1006600981b3000e000c16c819b0332004404083490032333466a801b8d8e005200cc1b3000e000c16c85be8027001c00881b300060b640cc80c7026216fc00881b3018e001c00182d90601004692d8006801f065c00340098362077a000c009002200040058f0f001e3ce4003819b033212ec06c80c706123cb408e8eff14b210e4097837f05ae04144a48a0a801f3c3c003819b033212ec06c80c7001e010c07a8779031d003e003870b0a7e3d6c0d887150bf23d4a000c007002200040428f38800300440078001000e0f840fd8f231e5a0664100808700263bbc06c8ced2685004e00385f907c204940cd81990976036406392c102964b9407a81a51dfe0c243b1857b0872034402a401180ea046406c801b002600440078019003a001c0cc80510402021c45380790f2a19cc924802325ca052c0d280ad05aa0c2409a80030576038c17e4023800e01e43cb920720f641c401580dd04b60bdc84e83f904424bcc84f40198032004a00ec1fb000e17e402880070332008c063819b097600740ef4023800e052c83d8f79040200b404380790fa24d0a00ec113004641ec349802d213a00742d8811e80474b940d2801d0402229a00ec2d500a2001c03c83090f2a000c3399233026a43ac3439102803701d40534013802201d400780a702324224003819b033203640638183029648dc16a8051000e40d401480790f2e1e548e88673026a43bc0fb8087002616bc0828390802700b4003808705c216bc7714011800e049403a8011107a066c6c780c7023a0a940078051014e00b403c87970f2a481c00d90ef03ee01aa008c00f00a20044009812500ea001c32d918b0336031c803811d0236) (q (ReplayFast.packedGroup 5 0x3e0078011000a00041af80070012010c06380d90ece2aec554800d058e134c1da8aaf13e6078413e89cb078229342258792801f0024003800f058e003400580138006031c0f6400f80021d9c19d80110016001c0048043000a03646aa8e710ed6147449787b706e2049464e8faf0332085c7568331002e0c3c37e90c700b20864062836f001d00463b88000801f09dc2f98208800300140048001002e003c0038199015e020400c8e530f6e3ebc8638003002a35f40968011042e141428180fd01f6010c3ad852319a22f7c363919f070a004a00cc009000e00040cc80af010203ec02180c7046500560018009000e00040cc80af01fa005c1f780050aaa003c0408349042e14640058e530f6e1f0441f88b50e3a1cec30886a507ca19341ca83ff0849004e00480070002066405780810086019a008c00f0012001c0008199015e02041a482170a3203ec0638ec11f160caa000c0130016001c00480110102000416582d90b1215f42f681e48003003c0018011010200046648103001a002c0038009008633640028cb316e620b43db8faf17c2031407480c7085e03648d1818f0f76214c40083450e5a00cc29e81090562111401c81b524b617e40ca884102b61834317862503ca0244178815105cd004e003800900860044040800119b200140018cb3001e00345b9882d0f6e3ebc06c91a3031e08b40ca82668003003c003800900860014001812f099600ac0008cbb19a214ac4108269185500062658005025e002433b800710fa1bbc4b687c7062a472c4ad83950b9201440008479095900463ad800f0692001c004804300061cd403d80971ae203f4296800b000a031c06c8cd105fe132c0cd8c2b1afa0a1c00b80f9052e1afc36e86d500221f143dc88ad0652119c39d834b013a100c30880e9213246cc1084011800a15440038009008648bc41981cf18e203142cb81c6801f001406380070012010c53f836d01b21d6c04082c714ee06ac43e812b09961bbc9a987c714ea0c542d280f90f16066c3268445052e26443534009818e001c004800f0022004c53f876d010221ec10b801480271d8c00740118ef2003e00480c7000e29ec0988199001e0744180400f8012031c0098130801300140018009003a003c00882b319c621f43e287b9105a2ddc00684168023003c0018009099a002400e800f07ea000c002812f090a031c6d083ef086200041ca91a1030a0314008804517be085413a808d0c9a0d6415c4011886200041ca800506da193c15c400f803a1214004816d0042005404080110036003c65e4011801200742428021002a020429680050aa2004400c8c37004e) (ReplayFast.packedGroup 2 0x480010016001c163800d00250006007818b0002001c0048043000a000c0088015004a03f410b882d11920dc2008c011001e062c002800106be001c0048043000600943b3877101fa094410b8e931ac1005600080070012010c3b381e68023003c0c58007033605a40058009000e17e46c3801f014d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37020 : (runProg 6 (evenMask 217) (s37020,get4 s37020 0) p37020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h28 h34 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R Z7148 u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),Z4718,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 Z1937 34),Z5568,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2705,(R Z6202 u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z180 72),Z3774,(R Z7338 u88 88),(R u72 Z180 72)⟩,⟨Z1210,Z5148,Z1210,Z1210⟩,⟨(R Z2187 u98 98),Z5675,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2846,(R Z6498 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z471 12),Z4234,(R Z7607 u104 104),(R u12 Z471 12)⟩,⟨Z1409,(R (R Z5260 u96 96) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z6758,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z709 80),(R Z4526 u96 96),(R Z7804 u104 104),(R u80 Z709 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5467,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2508 113),Z5966,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7216 u28 28),(R u65 Z32 65)⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨Z1990,(R Z5601 u96 96),Z1990,Z1990⟩,⟨Z2757,Z6265,Z2757,Z2757⟩⟩,⟨⟨Z256,Z3858,(R Z7374 u104 104),Z256⟩,⟨(R u93 Z1299 93),Z5172,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,(R (R Z5709 u96 96) u103 103),Z2223,Z2223⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6528 u28 28),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z510,Z4342,(R Z7655 u88 88),Z510⟩,⟨(R u93 Z1489 93),(R Z5286 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5807,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6809,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4565,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1788 u33 33),Z5490,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7001 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,Z7258,(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5105,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5627 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2781,Z6382,Z2781,Z2781⟩⟩,⟨⟨Z292,Z4122,(R Z7505 u88 88),Z292⟩,⟨Z1348,Z5213,Z1348,Z1348⟩,⟨(R u12 Z2246 12),(R (R Z5727 u96 96) u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z2949 60),(R Z6610 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z556,(R Z4392 u103 103),(R Z7699 u28 28),Z556⟩,⟨(R u29 Z1506 29),Z5308,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R Z5833 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),(R Z6836 u28 28),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4614,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1823,(R Z5521 u96 96),Z1823,Z1823⟩,⟨(R u49 Z2576 49),Z6082,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3458,(R Z7056 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R Z7308 u88 88),(R u65 Z116 65)⟩,⟨Z1170,Z5126,Z1170,Z1170⟩,⟨(R u34 Z2144 34),(R Z5653 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2818,Z6440,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z380 72),Z4176,(R Z7544 u104 104),(R u72 Z380 72)⟩,⟨(R Z1383 u28 28),(R Z5239 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2273,(R Z5748 u96 96),Z2273,Z2273⟩,⟨(R Z2994 u124 124),Z6678,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4462,(R Z7771 u104 104),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),(R Z5446 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z5862,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3268 64),Z6865,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4670,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1864,Z5542,Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6142,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,Z7103,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7174,(R u65 Z20 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5058,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6210,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R (R Z7345 u28 28) u104 104),(R u1 Z195 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5153,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2198,(R Z5681 u103 103),Z2198,Z2198⟩,⟨Z2850,(R (R Z6503 u28 28) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z478,Z4246,Z7613,Z478⟩,⟨(R u84 Z1441 84),(R Z5264 u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z5784,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u124 124),(R Z6767 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z722,(R Z4534 u96 96),Z7819,Z722⟩,⟨(R u34 Z1723 34),(R Z5473 u103 103),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2512 113),(R Z5984 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z6951 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7229 u88 88),(R u1 Z37 1)⟩,⟨Z1107,(R Z5091 u96 96),Z1107,Z1107⟩,⟨Z2001,(R Z5606 u96 96),Z2001,Z2001⟩,⟨Z2764,Z6274,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u8 8),Z3868,Z7381,(R Z268 u8 8)⟩,⟨Z1316,Z5177,Z1316,Z1316⟩,⟨Z2230,(R Z5713 u96 96),Z2230,Z2230⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6574,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z515 12),Z4356,(R (R Z7663 u88 88) u104 104),(R u12 Z515 12)⟩,⟨(R u93 Z1493 93),(R Z5291 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z5813,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6818 u28 28) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4586,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5495,Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z6022,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3384,(R Z7009 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7267 u104 104),Z88⟩,⟨Z1146,Z5111,Z1146,Z1146⟩,⟨(R u45 Z2089 45),Z5632,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2785,(R Z6402 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z315,Z4138,(R Z7515 u28 28),Z315⟩,⟨Z1354,Z5220,Z1354,Z1354⟩,⟨(R u12 Z2251 12),(R Z5732 u96 96),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z2959 60),(R Z6616 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4404,(R (R Z7706 u28 28) u104 104),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),Z5422,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z5839,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z924 84),(R Z4626 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u34 Z1829 34),Z5527,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2587 49),Z6102,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3464,Z7082,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7313,(R u65 Z126 65)⟩,⟨Z1190,Z5133,Z1190,Z1190⟩,⟨(R u34 Z2156 34),(R Z5657 u96 96),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2831,(R (R Z6452 u28 28) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4194,(R (R Z7567 u28 28) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1389,Z5245,Z1389,Z1389⟩,⟨(R (R Z2293 u76 76) u124 124),Z5757,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,Z6692,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4486,Z7776,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1567 29),Z5452,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2452 64),Z5871,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3273 64),Z6876,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4680,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1869 u104 104),Z5547,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2628,Z6156,Z2628,Z2628⟩,⟨Z3531,(R Z7119 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7181,(R u65 Z24 65)⟩,⟨Z1042,Z5063,Z1042,Z1042⟩,⟨(R (R Z1973 u98 98) u104 104),Z5580,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2734,Z6222,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R Z7351 u28 28),(R u65 Z226 65)⟩,⟨(R u29 Z1260 29),Z5158,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2212,Z5693,Z2212,Z2212⟩,⟨(R u64 Z2854 64),(R Z6511 u28 28),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z502,Z4318,(R (R Z7637 u28 28) u88 88),Z502⟩,⟨(R u29 Z1477 29),Z5275,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z5794 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6773,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4546 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5477,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2516 113),Z5996,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6964,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7235 u88 88),(R u1 Z41 1)⟩,⟨Z1116,Z5095,Z1116,Z1116⟩,⟨Z2033,Z5613,Z2033,Z2033⟩,⟨Z2772,(R Z6354 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z277 72),Z3876,(R Z7490 u28 28),(R u72 Z277 72)⟩,⟨(R Z1333 u28 28),Z5183,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2236,(R Z5718 u96 96),Z2236,Z2236⟩,⟨(R u113 Z2921 113),Z6586,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z521 12),Z4374,(R Z7668 u88 88),(R u12 Z521 12)⟩,⟨(R u93 Z1497 93),Z5297,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z5822 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6823 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4594,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),Z5501,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z7016,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7274,(R u1 Z92 1)⟩,⟨Z1151,Z5117,Z1151,Z1151⟩,⟨(R u109 Z2115 109),Z5638,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,Z6416,Z2796,Z2796⟩⟩,⟨⟨(R Z323 u8 8),Z4154,Z7532,(R Z323 u8 8)⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨(R u12 Z2255 12),(R Z5737 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2978,Z6645,Z2978,Z2978⟩⟩,⟨⟨Z564,Z4420,(R Z7712 u28 28),Z564⟩,⟨(R u93 Z1534 93),Z5434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z5848,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),(R Z6856 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨(R u34 Z1833 34),(R Z5533 u96 96),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R Z7087 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7324 u104 104),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R Z5139 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2172,(R Z5662 u96 96),Z2172,Z2172⟩,⟨(R Z2837 u103 103),(R Z6466 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4210 u96 96),(R Z7581 u28 28),(R u65 Z441 65)⟩,⟨Z1395,Z5249,Z1395,Z1395⟩,⟨(R u45 Z2300 45),(R Z5766 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3006 60),Z6726,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4510,Z7785,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5457 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5927,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6912,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z988,Z4694,Z988,Z988⟩,⟨(R u109 Z1905 109),Z5553,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2664 84),Z6182,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3542,(R Z7124 u28 28),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7206,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1978,Z5594,Z1978,Z1978⟩,⟨Z2750,(R Z6246 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7370 u104 104),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),(R Z5165 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2218,Z5701,Z2218,Z2218⟩,⟨(R u64 Z2858 64),(R Z6518 u28 28),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z506 u76 76),Z4330,(R (R Z7641 u28 28) u88 88),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),Z5279,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5800,Z2329,Z2329⟩,⟨(R u60 Z3060 60),(R Z6795 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4553,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1772,(R Z5483 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z6006,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3353,(R Z6975 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3672,(R Z7243 u28 28),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1131,Z5100,Z1131,Z1131⟩,⟨Z2041,Z5620,Z2041,Z2041⟩,⟨Z2776,(R Z6370 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z287 72),Z3881,Z7495,(R u72 Z287 72)⟩,⟨Z1344,Z5189,Z1344,Z1344⟩,⟨Z2241,(R Z5723 u96 96),Z2241,Z2241⟩,⟨(R u113 Z2934 113),(R Z6602 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,Z4384,(R Z7679 u88 88),Z550⟩,⟨(R u29 Z1502 29),Z5302,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R Z5827 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3172 64),(R (R Z6831 u28 28) u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z905 u20 20),Z4602,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u34 Z1819 34),Z5508,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2555 113),Z6066,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R Z7045 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,Z7284,(R u1 Z102 1)⟩,⟨Z1160,Z5121,Z1160,Z1160⟩,⟨(R u109 Z2128 109),Z5645,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2807,Z6428,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z331 72),Z4166,(R Z7540 u104 104),(R u72 Z331 72)⟩,⟨Z1375,Z5230,Z1375,Z1375⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5742 u96 96),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2990,Z6662,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z580 12),Z4446,(R Z7725 u28 28),(R u12 Z580 12)⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5855,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R Z6860 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z959 u20 20),Z4656,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1843,(R Z5537 u96 96),Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z6134,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,Z7092,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3763,(R Z7334 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R Z5143 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2183 u98 98),Z5670,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2842 64),(R Z6478 u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z459,Z4220,Z7599,Z459⟩,⟨Z1404,Z5256,Z1404,Z1404⟩,⟨(R u45 Z2307 45),Z5772,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3037,(R Z6752 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z694 u16 16),(R Z4518 u96 96),(R Z7799 u104 104),(R Z694 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5462 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),Z5956,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6924 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4706,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1924,(R Z5559 u103 103),Z1924,Z1924⟩,⟨(R u84 Z2673 84),(R Z6190 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3547,Z7139,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,Z7152,(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),Z4720,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1940,Z5570,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z6204 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3793,(R Z7339 u88 88),(R u84 Z183 84)⟩,⟨Z1216,Z5150,Z1216,Z1216⟩,⟨(R Z2188 u98 98),Z5676,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2847,(R Z6500 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z472 12),Z4236,(R Z7608 u104 104),(R u12 Z472 12)⟩,⟨Z1410,(R Z5261 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,Z6759,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z712 80),(R Z4528 u96 96),(R Z7805 u104 104),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z5974,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z6947 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7219 u104 104),(R u65 Z34 65)⟩,⟨Z1096,Z5088,Z1096,Z1096⟩,⟨Z1996,(R Z5602 u96 96),Z1996,Z1996⟩,⟨Z2760,Z6267,Z2760,Z2760⟩⟩,⟨⟨Z257,Z3860,(R Z7375 u104 104),Z257⟩,⟨Z1304,Z5173,Z1304,Z1304⟩,⟨Z2224,(R Z5710 u96 96),Z2224,Z2224⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6570 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z511 u76 76),Z4346,(R (R Z7660 u88 88) u104 104),(R Z511 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5287 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z5809,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z6810 u104 104),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4572,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1789 u33 33),Z5492,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6016,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3373,Z7002,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,Z7259,(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z5107 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5628 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2782,Z6386,Z2782,Z2782⟩⟩,⟨⟨Z298,Z4130,(R Z7506 u88 88),Z298⟩,⟨Z1349,Z5215,Z1349,Z1349⟩,⟨(R u60 Z2248 60),(R (R Z5728 u96 96) u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2950 60),(R Z6611 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z557,Z4394,(R Z7700 u28 28),Z557⟩,⟨(R u29 Z1507 29),Z5309,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R Z5834 u103 103),Z2382,Z2382⟩,⟨(R Z3207 u128 128),(R Z6848 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4616,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6086,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3460,(R Z7057 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7309 u28 28),(R u65 Z117 65)⟩,⟨Z1172,(R Z5127 u96 96),Z1172,Z1172⟩,⟨(R u34 Z2145 34),(R Z5654 u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2820,Z6442,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4182,Z7546,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1384 u28 28),Z5240,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2279,(R Z5749 u96 96),Z2279,Z2279⟩,⟨(R Z2995 u124 124),Z6682,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z618,Z4466,(R Z7772 u104 104),Z618⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z5864,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6866,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4672,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5543 u103 103),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2616 113),Z6146,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R (R Z7107 u28 28) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7176 u88 88),(R u65 Z21 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5060,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1960,Z5576,Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z6214,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3803,(R Z7346 u28 28),(R u1 Z201 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5155,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2204,(R Z5685 u103 103),Z2204,Z2204⟩,⟨(R u64 Z2851 64),(R (R Z6504 u28 28) u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z491,Z4250,Z7625,Z491⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5266 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2321 109),Z5785,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3048 u124 124),(R Z6768 u28 28),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z724,(R Z4536 u96 96),Z7825,Z724⟩,⟨(R u34 Z1725 34),Z5474,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2513 113),(R Z5986 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,Z6952,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R Z7230 u88 88) u104 104),(R u1 Z38 1)⟩,⟨Z1108,Z5092,Z1108,Z1108⟩,⟨Z2003,(R Z5607 u96 96),Z2003,Z2003⟩,⟨Z2768,Z6278,Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),Z3873,Z7385,(R Z270 u8 8)⟩,⟨Z1327,Z5178,Z1327,Z1327⟩,⟨Z2231,(R Z5715 u96 96),Z2231,Z2231⟩,⟨Z2893,Z6578,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z516 12),Z4362,(R (R Z7664 u88 88) u104 104),(R u12 Z516 12)⟩,⟨(R u93 Z1494 93),Z5293,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z5816,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6820 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,Z5497,Z1811,Z1811⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6030,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3385,(R Z7010 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7269 u104 104),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5113,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2096 45),Z5633,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2786,(R Z6406 u28 28),Z2786,Z2786⟩⟩,⟨⟨Z320,Z4142,(R Z7516 u28 28),Z320⟩,⟨Z1355,Z5221,Z1355,Z1355⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5733 u96 96),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2961 60),(R Z6618 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4408,(R (R Z7707 u28 28) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5423 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z5843,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3216 64),Z6852,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z926,(R Z4628 u103 103),Z926,Z926⟩,⟨(R u34 Z1830 34),Z5530,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2588 49),Z6106,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7083 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7318,(R u65 Z127 65)⟩,⟨Z1191,Z5134,Z1191,Z1191⟩,⟨Z2159,(R Z5658 u96 96),Z2159,Z2159⟩,⟨(R Z2834 u103 103),(R Z6458 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z406,Z4198,(R (R Z7570 u88 88) u104 104),Z406⟩,⟨Z1391,Z5246,Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u124 124),Z5759,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3003 60),Z6694,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4490,Z7777,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5454 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),Z5875,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3274 64),Z6887,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z979,Z4686,Z979,Z979⟩,⟨(R (R Z1870 u98 98) u104 104),Z5549,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2651 u20 20),Z6162,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3536,(R (R Z7120 u28 28) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z7184,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1974 u104 104),Z5583,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2743,Z6226,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R Z7362 u104 104),(R u65 Z227 65)⟩,⟨(R u29 Z1266 29),Z5160,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2213,Z5694,Z2213,Z2213⟩,⟨(R u64 Z2855 64),(R Z6512 u28 28),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z503,Z4322,(R (R Z7638 u28 28) u88 88),Z503⟩,⟨(R u29 Z1481 29),Z5276,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2325 109),(R Z5795 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3055 60),Z6774,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4548 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5479,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2517 113),(R Z5998 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,Z6966,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3649,(R Z7239 u28 28),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1117,Z5096,Z1117,Z1117⟩,⟨Z2035,Z5615,Z2035,Z2035⟩,⟨Z2773,(R Z6358 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z284 72),Z3878,Z7492,(R u72 Z284 72)⟩,⟨Z1335,Z5185,Z1335,Z1335⟩,⟨Z2238,(R Z5719 u96 96),Z2238,Z2238⟩,⟨(R u113 Z2927 113),Z6588,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4378 u96 96),(R Z7670 u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),Z5298,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z5823 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6824 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6050,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3436,Z7017,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z7275,(R u1 Z99 1)⟩,⟨Z1154,Z5118,Z1154,Z1154⟩,⟨(R u109 Z2116 109),Z5639,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,(R Z6418 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z325 u8 8),Z4156,Z7533,(R Z325 u8 8)⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5738 u96 96),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2979,Z6654,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z567 12),(R Z4426 u96 96),(R Z7713 u28 28),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z5436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2396 45),Z5849,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3259 u128 128),(R Z6857 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z953,(R Z4648 u103 103),Z953,Z953⟩,⟨(R u34 Z1834 34),(R (R Z5534 u96 96) u103 103),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2602 113),(R Z6122 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,Z7088,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z7328,Z139⟩,⟨(R Z1196 u88 88),(R (R Z5140 u96 96) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R Z5664 u103 103),Z2174,Z2174⟩,⟨(R Z2838 u103 103),(R Z6470 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4212 u96 96),(R Z7585 u28 28),(R u65 Z446 65)⟩,⟨Z1396,(R Z5250 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z5767 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3009 60),Z6739,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z671,(R Z4513 u96 96),Z7789,Z671⟩,⟨(R u93 Z1592 93),(R Z5458 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z5935,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3279 64),Z6914,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4696,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1906 109),Z5554,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,(R Z6186 u88 88),Z2666,Z2666⟩,⟨Z3543,(R Z7125 u28 28),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7207 u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R Z5598 u96 96),Z1983,Z1983⟩,⟨Z2752,(R Z6251 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z244,Z3840,(R Z7371 u104 104),Z244⟩,⟨(R u93 Z1287 93),(R Z5168 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,Z5703,Z2219,Z2219⟩,⟨Z2859,(R Z6520 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R Z507 u76 76),Z4334,(R (R Z7652 u88 88) u104 104),(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),Z5281,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5802,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6797,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4556,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1782,(R Z5486 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6008,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R (R Z6984 u28 28) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7245 u28 28),(R u65 Z62 65)⟩,⟨Z1138,Z5101,Z1138,Z1138⟩,⟨Z2042,Z5623,Z2042,Z2042⟩,⟨Z2777,(R Z6372 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z288 72),Z3882,(R (R Z7501 u28 28) u88 88),(R u72 Z288 72)⟩,⟨Z1345,Z5192,Z1345,Z1345⟩,⟨Z2242,(R Z5724 u96 96),Z2242,Z2242⟩,⟨(R u113 Z2939 113),(R Z6604 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,Z4386,(R Z7680 u88 88),Z551⟩,⟨(R u29 Z1503 29),Z5303,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R Z5828 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z6832 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R Z906 u20 20),Z4604,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u34 Z1820 34),(R Z5510 u96 96),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2557 113),(R Z6070 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z7050,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7285,(R u1 Z103 1)⟩,⟨Z1165,Z5122,Z1165,Z1165⟩,⟨Z2133,Z5646,Z2133,Z2133⟩,⟨Z2810,Z6430,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z332 72),Z4170,(R Z7541 u104 104),(R u72 Z332 72)⟩,⟨Z1376,Z5233,Z1376,Z1376⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5743 u96 96),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2991,Z6666,Z2991,Z2991⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4450,(R Z7727 u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),(R Z5443 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z5856,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6861 u104 104),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4658,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1852,(R Z5538 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6136,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,Z7093,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z3765,(R (R Z7335 u88 88) u104 104),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1200,(R Z5144 u96 96),Z1200,Z1200⟩,⟨(R Z2184 u98 98),Z5671,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2843,(R Z6482 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z460 12),(R Z4224 u103 103),Z7600,(R u12 Z460 12)⟩,⟨Z1406,Z5257,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z5773,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,(R Z6753 u28 28),Z3038,Z3038⟩⟩,⟨⟨(R Z695 u16 16),(R Z4520 u96 96),(R Z7800 u104 104),(R Z695 u16 16)⟩,⟨(R Z1604 u96 96),(R Z5463 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5958,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6925,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4708,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u34 Z1925 34),(R Z5560 u103 103),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2675 u124 124),(R Z6191 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3550,Z7140,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3572,Z7155,(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1035 84),Z4730,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 Z1941 34),Z5572,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2713 113),Z6206,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3794,(R Z7341 u88 88),(R u84 (R u72 Z186 72) 84)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5151,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨(R u64 Z2848 64),(R (R Z6501 u28 28) u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4238,(R Z7610 u104 104),(R u12 Z475 12)⟩,⟨Z1411,(R Z5262 u96 96),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z5781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3045,Z6760,Z3045,Z3045⟩⟩,⟨⟨Z714,(R Z4530 u96 96),(R Z7806 u104 104),Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5471,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z5978,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6948 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7224,Z35⟩,⟨Z1101,Z5089,Z1101,Z1101⟩,⟨Z1998,(R Z5603 u96 96),Z1998,Z1998⟩,⟨Z2762,Z6270,Z2762,Z2762⟩⟩,⟨⟨Z264,Z3861,Z7378,Z264⟩,⟨Z1307,Z5174,Z1307,Z1307⟩,⟨Z2225,(R Z5711 u96 96),Z2225,Z2225⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6571 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z512,Z4350,(R (R Z7661 u88 88) u104 104),Z512⟩,⟨(R u93 Z1491 93),(R Z5288 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z5810,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6811,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4576,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1791 u33 33),Z5493,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2526 49),Z6018,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,Z7003,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R Z7265 u104 104),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z5108,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,(R Z5630 u103 103),Z2083,Z2083⟩,⟨Z2783,Z6390,Z2783,Z2783⟩⟩,⟨⟨Z300,Z4134,(R Z7513 u28 28),Z300⟩,⟨Z1351,Z5217,Z1351,Z1351⟩,⟨(R u12 Z2249 12),(R (R Z5730 u96 96) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z2957 60),(R Z6612 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z558,Z4398,(R Z7701 u28 28),Z558⟩,⟨(R u29 Z1508 29),Z5312,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R Z5837 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),Z6849,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4618,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1825,(R Z5524 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6090,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,Z7063,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7311,(R u65 Z118 65)⟩,⟨Z1174,(R Z5130 u103 103),Z1174,Z1174⟩,⟨(R u34 Z2150 34),(R (R Z5655 u96 96) u103 103),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2822,(R (R Z6450 u28 28) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4186,Z7547,(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1385 u28 28),Z5242,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5752 u96 96),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6684,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4470 u96 96),(R Z7773 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2433 u103 103),Z5865,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6867,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4676,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5544,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2617 113),Z6150,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3527,(R (R Z7110 u88 88) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7177 u28 28),(R u65 Z22 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5061,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5577,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2726 113),Z6218,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z218,Z3811,(R Z7348 u28 28),Z218⟩,⟨Z1254,Z5156,Z1254,Z1254⟩,⟨Z2209,Z5688,Z2209,Z2209⟩,⟨Z2852,(R Z6506 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z492,Z4314,(R (R (R Z7635 u28 28) u88 88) u104 104),Z492⟩,⟨(R u29 Z1468 29),(R Z5267 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z5788,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3049 u124 124),Z6770,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z741,(R Z4538 u96 96),Z7835,Z741⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5475,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2514 113),(R Z5988 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z6953,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3642,(R Z7231 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1111,Z5093,Z1111,Z1111⟩,⟨Z2031,Z5608,Z2031,Z2031⟩,⟨Z2769,Z6282,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z275 72),Z3874,Z7390,(R u72 Z275 72)⟩,⟨(R Z1328 u28 28),Z5179,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2232,(R Z5716 u96 96),Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z6580,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4364,(R (R Z7665 u88 88) u104 104),(R u12 Z518 12)⟩,⟨(R u93 Z1495 93),Z5294,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R Z5819 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6821 u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4590 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),Z5498,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6034,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,(R Z7011 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R Z7270 u104 104),(R u1 Z90 1)⟩,⟨Z1148,Z5114,Z1148,Z1148⟩,⟨(R Z2107 u33 33),Z5634,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2787,(R Z6408 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),(R Z4146 u96 96),(R Z7517 u28 28),(R Z321 u8 8)⟩,⟨Z1356,Z5223,Z1356,Z1356⟩,⟨Z2253,(R Z5734 u96 96),Z2253,Z2253⟩,⟨(R u60 Z2962 60),(R Z6622 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4414,(R (R Z7708 u28 28) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5432 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z5845,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3237,Z6853,Z3237,Z3237⟩⟩,⟨⟨Z927,(R Z4632 u103 103),Z927,Z927⟩,⟨(R u34 Z1831 34),Z5531,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2589 49),Z6114,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3467,(R Z7084 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7320 u88 88),(R u65 Z128 65)⟩,⟨Z1192,Z5137,Z1192,Z1192⟩,⟨Z2165,(R Z5659 u96 96),Z2165,Z2165⟩,⟨Z2835,(R (R Z6462 u88 88) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R Z7573 u88 88),(R u65 Z434 65)⟩,⟨Z1392,(R Z5247 u96 96),Z1392,Z1392⟩,⟨(R u45 Z2297 45),(R Z5762 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3004 60),Z6722,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4494,Z7782,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5455 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2468 80),Z5899,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6905 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z980,Z4690,Z980,Z980⟩,⟨Z1871,Z5550,Z1871,Z1871⟩,⟨Z2660,Z6170,Z2660,Z2660⟩,⟨Z3538,(R Z7121 u28 28),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7202,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z5065 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1975 u98 98),Z5586,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2748,Z6238,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),Z3821,Z7364,(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z5161,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2214,Z5698,Z2214,Z2214⟩,⟨Z2856,(R Z6514 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z504,(R Z4326 u96 96),(R (R Z7639 u28 28) u88 88),Z504⟩,⟨(R u29 Z1483 29),(R Z5277 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z5797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6775,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4550 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,Z5480,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6000 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R (R Z6971 u28 28) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R (R Z7240 u28 28) u104 104),(R u1 Z43 1)⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨Z2036,Z5616,Z2036,Z2036⟩,⟨Z2774,Z6366,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z285 72),Z3879,(R Z7493 u104 104),(R u72 Z285 72)⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨Z2239,(R Z5720 u96 96),Z2239,Z2239⟩,⟨(R u113 Z2928 113),Z6590,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z528,(R Z4380 u96 96),(R Z7673 u88 88),Z528⟩,⟨Z1500,Z5299,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z5824 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3158,(R Z6825 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4598,Z883,Z883⟩,⟨(R Z1817 u103 103),Z5504,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6054 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3437,Z7029,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,Z7280,(R u1 Z100 1)⟩,⟨Z1155,(R Z5119 u103 103),Z1155,Z1155⟩,⟨(R u109 Z2121 109),Z5642,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2803,Z6422,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z328 72),(R Z4160 u103 103),Z7534,(R u72 Z328 72)⟩,⟨Z1360,(R Z5227 u103 103),Z1360,Z1360⟩,⟨(R u60 Z2259 60),(R Z5739 u96 96),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2982,Z6658,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z569 12),Z4434,(R Z7714 u28 28),(R u12 Z569 12)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2397 45),Z5852,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3260 u128 128),(R Z6858 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z954,Z4650,Z954,Z954⟩,⟨Z1835,(R Z5535 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R Z6126 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3493,Z7089,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7330,Z141⟩,⟨(R Z1197 u88 88),(R Z5141 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,Z5667,Z2175,Z2175⟩,⟨(R Z2839 u103 103),(R Z6472 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4214,(R Z7597 u104 104),(R u65 Z447 65)⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨(R u45 Z2304 45),Z5769,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3015,(R Z6740 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R Z692 u16 16),(R Z4514 u96 96),(R Z7797 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5459 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z5939,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3280 64),(R Z6920 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4702,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1917 109),Z5555,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2667 84),(R Z6187 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3545,(R Z7137 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,Z7210,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5069,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,(R Z5599 u96 96),Z1984,Z1984⟩,⟨Z2754,Z6258,Z2754,Z2754⟩⟩,⟨⟨Z247,Z3847,(R Z7372 u104 104),Z247⟩,⟨(R u93 Z1292 93),(R Z5170 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,Z5707,Z2220,Z2220⟩,⟨(R u64 Z2860 64),(R Z6524 u28 28),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4336,(R Z7653 u88 88),(R Z508 u76 76)⟩,⟨(R u93 Z1487 93),Z5283,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5803,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6798 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4558 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1783,(R Z5487 u103 103),Z1783,Z1783⟩,⟨Z2522,Z6010,Z2522,Z2522⟩,⟨Z3359,(R Z6985 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R Z7246 u28 28),(R u65 Z63 65)⟩,⟨Z1139,Z5103,Z1139,Z1139⟩,⟨Z2044,Z5624,Z2044,Z2044⟩,⟨Z2778,Z6374,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R Z7503 u88 88),(R u72 Z289 72)⟩,⟨Z1346,(R Z5211 u96 96),Z1346,Z1346⟩,⟨Z2243,(R (R Z5725 u96 96) u103 103),Z2243,Z2243⟩,⟨Z2942,(R Z6606 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z554,Z4388,(R (R Z7697 u28 28) u104 104),Z554⟩,⟨(R u29 Z1504 29),Z5305,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R Z5830 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,(R Z6833 u28 28),Z3202,Z3202⟩⟩,⟨⟨(R Z907 u20 20),Z4606,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u34 Z1821 34),Z5511,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2574 u98 98),Z6074,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3455,Z7054,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7290,(R u1 Z104 1)⟩,⟨Z1167,Z5123,Z1167,Z1167⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨Z2815,Z6434,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z334 72),Z4172,(R Z7542 u104 104),(R u72 Z334 72)⟩,⟨Z1380,Z5234,Z1380,Z1380⟩,⟨Z2269,(R Z5745 u96 96),Z2269,Z2269⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4452,(R Z7769 u104 104),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),Z5444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5858,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3266 64),Z6863,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z962,Z4660,Z962,Z962⟩,⟨Z1853,(R Z5540 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z6138 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,(R Z7099 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3767,(R Z7336 u88 88),(R u72 Z174 72)⟩,⟨Z1203,(R Z5146 u96 96),Z1203,Z1203⟩,⟨Z2185,(R Z5672 u103 103),Z2185,Z2185⟩,⟨Z2844,(R Z6484 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z466,Z4226,(R Z7605 u104 104),Z466⟩,⟨Z1407,(R Z5258 u96 96),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z5774,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z6755,Z3041,Z3041⟩⟩,⟨⟨Z696,(R (R Z4522 u96 96) u103 103),(R Z7801 u104 104),Z696⟩,⟨(R u64 Z1615 64),Z5464,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2506 113),Z5960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z6927,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1025 84),Z4714,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u34 Z1931 34),(R Z5564 u103 103),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2681,Z6198,Z2681,Z2681⟩,⟨Z3563,(R Z7145 u104 104),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7165,(R u65 Z19 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4732,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u34 Z1943 34),Z5573,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2714 113),Z6207,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z3799,(R Z7344 u28 28),Z194⟩,⟨(R Z1225 u8 8),Z5152,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2197,(R Z5680 u103 103),Z2197,Z2197⟩,⟨(R u64 Z2849 64),(R (R Z6502 u28 28) u104 104),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z477,Z4240,Z7612,Z477⟩,⟨Z1412,(R Z5263 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z5782,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u124 124),Z6766,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z715,(R Z4533 u96 96),(R Z7810 u104 104),Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5472,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z5982 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z6950,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z7227 u28 28) u88 88),(R u1 Z36 1)⟩,⟨Z1105,Z5090,Z1105,Z1105⟩,⟨Z1999,(R Z5604 u96 96),Z1999,Z1999⟩,⟨Z2763,Z6272,Z2763,Z2763⟩⟩,⟨⟨Z267,Z3866,Z7380,Z267⟩,⟨Z1315,Z5176,Z1315,Z1315⟩,⟨Z2229,(R Z5712 u96 96),Z2229,Z2229⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6572 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4352,(R (R Z7662 u88 88) u104 104),(R u12 Z513 12)⟩,⟨(R u93 Z1492 93),(R Z5290 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z5812,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6813,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4584,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1799,Z5494,Z1799,Z1799⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6020,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3378,Z7004,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3689,(R Z7266 u104 104),(R Z87 u98 98)⟩,⟨(R Z1145 u88 88),Z5110,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5631 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6394,Z2784,Z2784⟩⟩,⟨⟨Z314,Z4136,(R (R Z7514 u28 28) u104 104),Z314⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨(R u60 Z2250 60),(R (R Z5731 u96 96) u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2958 60),(R Z6614 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4402,(R (R Z7705 u28 28) u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5420 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z5838,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3209,Z6850,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z923 84),(R Z4624 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1828,Z5525,Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6094,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,Z7064,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R Z7312 u104 104),(R u65 Z125 65)⟩,⟨Z1187,Z5131,Z1187,Z1187⟩,⟨(R u34 Z2151 34),(R Z5656 u96 96),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2828,(R (R Z6451 u28 28) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4188,Z7559,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1388,Z5243,Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u124 124),Z5754,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z6690,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4474,(R Z7774 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),Z5450,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6869,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4678,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5545,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2626,Z6154,Z2626,Z2626⟩,⟨Z3528,(R Z7113 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7180 u104 104),(R u65 Z23 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5062 u96 96),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5579,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2731,Z6220,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7350 u28 28),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z5157 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,Z5689,Z2211,Z2211⟩,⟨Z2853,(R Z6510 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z495,Z4316,(R (R Z7636 u28 28) u88 88),Z495⟩,⟨(R u29 Z1473 29),Z5273,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R Z5789 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u124 124),(R Z6771 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4540 u96 96),Z7844,(R Z745 u16 16)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5476,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2515 113),Z5994,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,Z6962,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7233 u88 88),(R u1 Z40 1)⟩,⟨Z1114,(R Z5094 u103 103),Z1114,Z1114⟩,⟨Z2032,Z5610,Z2032,Z2032⟩,⟨Z2771,Z6350,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z276 72),Z3875,(R Z7489 u88 88),(R u72 Z276 72)⟩,⟨(R Z1330 u28 28),Z5182,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2235,(R (R Z5717 u96 96) u103 103),Z2235,Z2235⟩,⟨Z2916,Z6582,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z519 12),Z4366,(R Z7667 u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1496 93),Z5296,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z5821 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6822 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),Z5499,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6038,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3433,(R Z7012 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7273,(R u1 Z91 1)⟩,⟨Z1149,(R Z5116 u96 96),Z1149,Z1149⟩,⟨(R u109 Z2110 109),Z5636,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2795,Z6414,Z2795,Z2795⟩⟩,⟨⟨(R Z322 u8 8),(R Z4148 u96 96),(R Z7531 u104 104),(R Z322 u8 8)⟩,⟨Z1357,(R Z5224 u96 96),Z1357,Z1357⟩,⟨(R u60 Z2254 60),(R Z5736 u96 96),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2971,Z6638,Z2971,Z2971⟩⟩,⟨⟨(R Z563 u76 76),Z4418,(R (R Z7710 u28 28) u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5433,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z5846,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3255,Z6854,Z3255,Z3255⟩⟩,⟨⟨Z934,(R Z4636 u103 103),Z934,Z934⟩,⟨(R u34 Z1832 34),(R Z5532 u96 96),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2590 49),Z6116,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,Z7086,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7323,(R u65 Z129 65)⟩,⟨Z1193,(R Z5138 u96 96),Z1193,Z1193⟩,⟨Z2166,(R Z5661 u96 96),Z2166,Z2166⟩,⟨(R Z2836 u103 103),(R (R Z6464 u88 88) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4206,(R (R Z7580 u28 28) u104 104),(R u65 Z440 65)⟩,⟨Z1394,Z5248,Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R Z5764 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3005 60),(R Z6723 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4506,Z7784,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),(R Z5907 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6910,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z981,Z4693,Z981,Z981⟩,⟨(R u45 Z1873 45),(R Z5551 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2661 84),Z6178,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3540,(R Z7123 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7203 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5066,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5593,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2749,Z6242,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z3823,Z7365,(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5163,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,Z5700,Z2217,Z2217⟩,⟨(R u64 Z2857 64),(R Z6516 u28 28),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z505,(R Z4328 u96 96),(R (R Z7640 u28 28) u88 88),Z505⟩,⟨(R u93 Z1484 93),Z5278,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5798,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6777,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z750,(R Z4552 u96 96),Z750,Z750⟩,⟨Z1770,(R Z5481 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z6002,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R (R Z6974 u88 88) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3656,(R Z7241 u28 28),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1120,Z5098,Z1120,Z1120⟩,⟨Z2038,Z5618,Z2038,Z2038⟩,⟨Z2775,Z6368,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z286 72),Z3880,Z7494,(R u72 Z286 72)⟩,⟨Z1343,Z5188,Z1343,Z1343⟩,⟨Z2240,(R Z5721 u96 96),Z2240,Z2240⟩,⟨(R u113 Z2933 113),Z6594,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4382,(R Z7674 u88 88),Z531⟩,⟨(R u29 Z1501 29),Z5301,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z5826 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),(R Z6830 u28 28),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4600,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1818,Z5505,Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R Z6058 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z7039,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,Z7281,(R u1 Z101 1)⟩,⟨Z1158,Z5120,Z1158,Z1158⟩,⟨(R u109 Z2122 109),Z5643,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2806,Z6426,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z329 72),Z4162,(R Z7539 u104 104),(R u72 Z329 72)⟩,⟨Z1374,Z5228,Z1374,Z1374⟩,⟨(R u12 Z2260 12),(R Z5741 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2989,Z6660,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z574 12),Z4442,(R Z7715 u28 28),(R u12 Z574 12)⟩,⟨(R Z1552 u96 96),Z5441,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2398 45),Z5853,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),(R Z6859 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4654,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1837,(R Z5536 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6128 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,Z7091,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3761,(R (R Z7332 u28 28) u88 88),(R u12 Z156 12)⟩,⟨(R Z1198 u88 88),(R Z5142 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,Z5668,Z2178,Z2178⟩,⟨Z2840,(R Z6474 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z455,Z4218,Z7598,Z455⟩,⟨Z1402,Z5254,Z1402,Z1402⟩,⟨(R u45 Z2306 45),Z5770,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨(R Z693 u16 16),(R Z4516 u96 96),(R Z7798 u104 104),(R Z693 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5460 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z5954,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6921 u28 28),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4704,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1920 u103 103),Z5557,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2670 84),(R Z6189 u28 28),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3546,Z7138,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,Z7212,(R u65 Z31 65)⟩,⟨Z1091,Z5071,Z1091,Z1091⟩,⟨Z1987,(R (R Z5600 u96 96) u103 103),Z1987,Z1987⟩,⟨Z2755,(R Z6262 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z255,Z3854,(R Z7373 u104 104),Z255⟩,⟨(R u93 Z1293 93),(R Z5171 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,(R Z5708 u96 96),Z2222,Z2222⟩,⟨Z2867,(R Z6527 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R Z509 u76 76),(R Z4338 u103 103),(R Z7654 u88 88),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),Z5284,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5805,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3066 60),Z6801,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z776,(R Z4560 u103 103),Z776,Z776⟩,⟨(R Z1787 u33 33),Z5489,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2523 49),Z6012,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3366,(R Z6987 u28 28),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7257 u104 104),(R u65 Z64 65)⟩,⟨Z1140,(R Z5104 u96 96),Z1140,Z1140⟩,⟨(R Z2053 u8 8),(R Z5625 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2780,Z6378,Z2780,Z2780⟩⟩,⟨⟨Z290,Z3885,(R (R Z7504 u88 88) u104 104),Z290⟩,⟨Z1347,Z5212,Z1347,Z1347⟩,⟨(R u60 Z2245 60),(R (R Z5726 u96 96) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2946,(R Z6608 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z555,(R Z4390 u103 103),(R Z7698 u28 28),Z555⟩,⟨(R u29 Z1505 29),Z5306,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R Z5831 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3205 u128 128),(R Z6834 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z908,Z4608,Z908,Z908⟩,⟨(R u34 Z1822 34),Z5516,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2575,Z6078,Z2575,Z2575⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7307,(R u65 Z115 65)⟩,⟨Z1169,Z5125,Z1169,Z1169⟩,⟨Z2140,Z5652,Z2140,Z2140⟩,⟨Z2817,Z6438,Z2817,Z2817⟩⟩,⟨⟨(R Z352 u103 103),Z4174,(R Z7543 u104 104),(R Z352 u103 103)⟩,⟨(R Z1381 u28 28),(R Z5236 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2270,(R Z5746 u96 96),Z2270,Z2270⟩,⟨(R Z2993 u124 124),Z6674,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4454,(R Z7770 u104 104),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5859,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3267 64),Z6864,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4666,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1854,(R Z5541 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z6140 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,Z7102,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z3773,(R Z7337 u88 88),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1205,(R Z5147 u96 96),Z1205,Z1205⟩,⟨(R Z2186 u98 98),Z5674,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 Z2845 64),(R Z6486 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z470 12),Z4230,(R Z7606 u104 104),(R u12 Z470 12)⟩,⟨Z1408,(R Z5259 u96 96),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z5775,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,(R Z6756 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4524 u96 96) u103 103),(R Z7803 u104 104),(R u80 Z708 80)⟩,⟨(R u64 Z1621 64),Z5466,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2507 113),Z5962,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z6930,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1029 84),Z4716,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 Z1936 34),Z5567,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 Z2682 49),Z6200,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,(R Z7146 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37020 ok37020)
