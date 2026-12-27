import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s39556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 936831191234412566) (lf 57349)) (node (lf 7046832169) (lf 98967589650476) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 17181925403) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127639725) (lf 1062963871671484496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004103) (lf 11544059948) (lf 1044926379994775590) (lf 13490004103)) (node (lf 3691421747) (lf 6641602578033813061672) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716052) (lf 1098963530625744908) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980549861) (lf 675614715459846152) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704687637) (lf 864786796906020910) (lf 972891874627551300) (lf 5704687637)) (node (lf 2056383) (lf 7379517379178834346028) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 137998776172566) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 738667307924226060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 1144031966183538774) (lf 1153051261475323992) (lf 1400995)) (node (lf 6912811079) (lf 8265042163909842763828) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 140748629696550) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 1153040261392826382) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1153051257046138902) (lf 1597579)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 6375923727) (lf 85221278515208) (lf 6375923727) (lf 6375923727)) (node (lf 909359) (lf 1108004265991782488) (lf 909359) (lf 909359))) (node (node (lf 9887797112474035109892) (lf 13691805772) (lf 8707800042780114944038) (lf 9887797112474035109892)) (node (lf 134702859460757) (lf 7084360464600666636328) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 891797947900542990) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086116386390070) (lf 747672309497905160) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5838659603) (lf 1008913530995081268) (lf 140753058463812) (lf 5838659603)) (node (lf 4094009373) (lf 9298077842039919706156) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 140754333909014) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 7969885229540465754124) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 139648446742556) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 7822338321638029361206) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 134150821412912) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7674593213570546450452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 891802890871013412) (lf 10000343173)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432137) (lf 1098963530357309448) (lf 14027432137) (lf 14027432137)) (node (lf 7449944113) (lf 1130537662727225452) (lf 7449944113) (lf 7449944113))) (node (node (lf 7527046286980775231620) (lf 810740302842593320) (lf 936857579513495600) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 7527136365566029725736) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 738675560972320788) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 972852292208853000) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972877321) (lf 918839888039215168) (lf 9076770970644182138950) (lf 5972877321)) (node (lf 4228309039) (lf 7379517380278345973806) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1130522264732368932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3187075) (lf 675618012652552206) (lf 3187075) (lf 3187075))) (node (node (lf 96218610196615) (lf 7084360458003596869660) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 8265060184905422045248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 129752774836292) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 1153030366190682132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 8781587017975575740452) (lf 4765048839)) (node (lf 131404458746023) (lf 139651399532616) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158341) (lf 85221546786828) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 630578719186059272) (lf 16577880275) (lf 16577880275))) (node (node (lf 1712265) (lf 810742501865848876) (lf 1108004263508508720) (lf 1712265)) (node (lf 532521) (lf 9372080988917983051816) (lf 532521) (lf 532521)) (node (lf 778323) (lf 1062934734143586324) (lf 778323) (lf 778323)) (node (lf 140753999036632) (lf 1153035862943596552) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1279038238836817932) (lf 954875276826345507) (lf 8781695128555888640080) (lf 1279038238836817932)) (node (lf 581699) (lf 9371909855430677545006) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 140747018207246) (lf 3178765) (lf 3178765))) (node (node (lf 2751782949) (lf 9371900838335818137628) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874766045320) (lf 9372081008709192351820) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449976939) (lf 1044943975603830854) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 7674737329858134196246) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 112161729380396) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 1130481580922486792) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1098992668690514000) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490266249) (lf 12080930868) (lf 140748628820006) (lf 13490266249)) (node (lf 12282388627) (lf 7895981175048344272936) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 140754333827084) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 8707538817509052563464) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283283) (lf 918829992434565166) (lf 1098992666072973380) (lf 117110136283283)) (node (lf 1400987) (lf 7527136367765052981292) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 8707601870102859120652) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 24741763391493) (lf 92369446043676) (lf 1153051262549065832) (lf 24741763391493)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 108862053597232) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 675621312529612820) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3449251) (lf 7674593222366639472676) (lf 1089541)) (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879407022094) (lf 936833943771676680) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 140203773485231) (lf 1062977065811017832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472331) (lf 14362894422) (lf 1153049059096592422) (lf 13758472331)) (node (lf 1098981675319574676) (lf 8264952085320225423400) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 972862741193359374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113039213249465437307715638) (lf 8707610875103090622472) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 118209782145171) (lf 1144013272338382900) (lf 140753461166148) (lf 118209782145171)) (node (lf 12953559213) (lf 8265105209906579554348) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 137999715532836) (lf 1040479) (lf 1040479)) (node (lf 9408965512754617893054) (lf 7969930265536739541004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 7379454319987958022172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964745) (lf 9371864823832450269238) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 17181138992) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 1071938082557001748) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 1062939679261229092) (lf 11074183301)) (node (lf 1062952877763625100) (lf 139650191573046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 7315529777) (lf 1099009161364930670) (lf 7315529777) (lf 7315529777))) (node (node (lf 11745222795) (lf 918826688060915747) (lf 1107994367903711280) (lf 11745222795)) (node (lf 1107986125593821334) (lf 7896107275837910876200) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210438565960) (lf 85222083657748) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577896681) (lf 140746615717896) (lf 16577896681) (lf 16577896681))) (node (node (lf 729109) (lf 963877535526600768) (lf 1153049061244076102) (lf 729109)) (node (lf 12953575599) (lf 7379562416274619760686) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1130533259848810532) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 738668407435853838) (lf 3318163) (lf 3318163))) (node (node (lf 127004935774343) (lf 8264961085922410414108) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 9371900858127027437632) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 134150821412932) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 9002947938064399990804) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 8560262117887677497380) (lf 13355786375)) (node (lf 1071952929991475342) (lf 139651667968076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 891797947766325260) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 7969633025762309292040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 900827139401121836) (lf 1099008059235991600) (lf 5570207763)) (node (lf 499739) (lf 7379481350381815316524) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1098963531162615828) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 9002983960264349253640) (lf 1040507) (lf 1040507))) (node (node (lf 12684861589) (lf 1008918479804039244) (lf 9003074071839315427408) (lf 12684861589)) (node (lf 1663171) (lf 7379517383576880857140) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 972868789379727398) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 1044913185855406094) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663433) (lf 95668786282536) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 9298167937122211463254) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1071965573368102982) (lf 15906726059) (lf 15906726059)) (node (lf 3490139) (lf 747680004737122326) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 8560226081394077073430) (lf 1335429)) (node (lf 127554691580068) (lf 138550008840236) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062970472097464460) (lf 1130485978969063432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1067481769849749676) (lf 140754334384208) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 12214362166) (lf 1044926379994939430) (lf 13624254603)) (node (lf 1482805) (lf 6715398561528040243240) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130485979371716622) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 738665110243147784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 1062968266563715140) (lf 117110136283269)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1130531059885998102) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 936825693676109836) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 100066027552796) (lf 9076897092324469669996) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 118757658394672) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1153003977911222292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 90164517273636) (lf 4630585349)) (node (lf 33538393350157) (lf 116560312827956) (lf 33538393350157) (lf 33538393350157)) (node (lf 663629) (lf 972852294557827080) (lf 663629) (lf 663629)) (node (lf 131407344877742) (lf 1099005862830047336) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13758472325) (lf 16912449603) (lf 1153055656166457382) (lf 13758472325)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130533258372415502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 936823494652854280) (lf 17114783975) (lf 17114783975))) (node (node (lf 117659959222418) (lf 918834384642531382) (lf 8781587036667273412678) (lf 117659959222418)) (node (lf 12685058205) (lf 9371954890327439704108) (lf 12685058205) (lf 12685058205)) (node (lf 139653010940118) (lf 891802896575283236) (lf 139653010940118) (lf 139653010940118)) (node (lf 17249067233) (lf 8707836057283482812428) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368103) (lf 9297915703657241051164) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 138001997414468) (lf 7986798663) (lf 7986798663)) (node (lf 3195205) (lf 936830091722784788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 61026184060943) (lf 117660629778496) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 698139315498287116) (lf 16309199059) (lf 16309199059)) (node (lf 1657385143260282928) (lf 140753461534830) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1171597) (lf 963877533915988008) (lf 1062963868517138480) (lf 1171597)) (node (lf 3691421737) (lf 7822338313941447966760) (lf 3691421737) (lf 3691421737)) (node (lf 123709622509769) (lf 891797948303196180) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577798361) (lf 8707754990291166740488) (lf 16577798361) (lf 16577798361))) (node (node (lf 237595) (lf 1144021520621748288) (lf 1153055658313941062) (lf 237595)) (node (lf 17114325167) (lf 9298023799943902789678) (lf 17114325167) (lf 17114325167)) (node (lf 17248821465) (lf 1107975678689460260) (lf 17248821465) (lf 17248821465)) (node (lf 3449251) (lf 8560027918612425900046) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298439) (lf 7896071240443822080028) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013001) (lf 9298167925027583557696) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 17180426267) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 9003074038853966594068) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 918841536836894748) (lf 9076861023945032040484) (lf 11208417415)) (node (lf 35737416622125) (lf 139652204838996) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623764) (lf 972862741059141644) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724904574675183108148) (lf 7305577260705321746440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 936857579513495620) (lf 12013723795)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 140747891441684) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 9076842994153359736840) (lf 2089211) (lf 2089211))) (node (node (lf 1581213) (lf 963886874261880899) (lf 1153052360450097232) (lf 1581213)) (node (lf 46734412128261) (lf 7527136372163099492404) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 1062940781927301158) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 8560181040999756775438) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 109962437656616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 90170356359204) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1107994370387132486) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 1153012774138593302) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1153040261929697302) (lf 1335431)) (node (lf 127554691563656) (lf 105564793733166) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436399631) (lf 1130494775062216712) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 1130533263338471512) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 12885450816) (lf 8560181054193896308774) (lf 42333143932939)) (node (lf 64324987297813) (lf 7822203205952626606120) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 85221681004558) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 8560027915313891016712) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 954862087049461892) (lf 918841538447507508) (lf 140751984590916) (lf 954862087049461892)) (node (lf 8389140541) (lf 7896107278036934131756) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1130534358420930582) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544365527102) (lf 936825693676273676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692598437) (lf 116558702215196) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 129752774836272) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 7674584206371291693076) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 1044925280483147812) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 139650057355316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436448841) (lf 1062934733338279944) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 140753058881640) (lf 7449976937) (lf 7449976937))) (node (node (lf 95118293049477) (lf 774711505823563816) (lf 127550328700976) (lf 95118293049477)) (node (lf 65424633258023) (lf 8264961092519480180776) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 1130538755930636302) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 1098953083654111240) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675913) (lf 1135007169977540662) (lf 8560262136579375169606) (lf 1543675913)) (node (lf 16980091037) (lf 7379508373079091216430) (lf 16980091037) (lf 16980091037)) (node (lf 193520556818520) (lf 936838892849070116) (lf 193520556818520) (lf 193520556818520)) (node (lf 17249050817) (lf 6051198666989325418510) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811084653856798556166) (lf 7822194192156302082076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 9298059838636526469184) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 118757658394692) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 140747421024276) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 878294296783290396) (lf 1153030367264423972) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 112163608428616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 7852679251) (lf 140753864188020) (lf 7852679251) (lf 7852679251))) (node (node (lf 1712271) (lf 1144006675268616232) (lf 1044953867785797680) (lf 1712271)) (node (lf 450601) (lf 9371864816135868874792) (lf 450601) (lf 450601)) (node (lf 15101272277) (lf 972862741596012564) (lf 15101272277) (lf 15101272277)) (node (lf 17248887001) (lf 8560226073697495678984) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269907) (lf 963880284506996808) (lf 9002983999846767853648) (lf 1269907)) (node (lf 17248559293) (lf 7896161322331974303790) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 91269867372582) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8781397854696597929998) (lf 3178761) (lf 3178761))) (node (node (lf 8486322021408760414342) (lf 9371846795140289593372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 972891882211819656) (lf 8265096218100487585864) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638241449) (lf 936857584546742342) (lf 15638241449) (lf 15638241449)) (node (lf 3424597) (lf 6125057705276382412822) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1135014318951071772) (lf 91264028901414) (lf 1122313)) (node (lf 3288703017) (lf 138553498501216) (lf 3288703017) (lf 3288703017)) (node (lf 990910679573217428) (lf 1062934733606715404) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16443662549) (lf 8707529810309797806088) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946329107) (lf 1144021519279570988) (lf 1071965570347876420) (lf 1946329107)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130494776001740822) (lf 1826971) (lf 1826971)) (node (lf 1711436586065756268) (lf 1153052355618258952) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 303139) (lf 1144030862041055299) (lf 1153049062452035672) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9298023803242437673012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1098969578946330662) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 8707800029585975410702) (lf 3522845) (lf 3522845))) (node (node (lf 2751766537) (lf 123156577386536) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162629) (lf 129752774959212) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 972891879123910736) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 1071939182068629526) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 972859988790247446) (lf 155653)) (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688531386380) (lf 698134917183275016) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900154029) (lf 1130533262801600592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342520453) (lf 13087637548) (lf 1062940778772693030) (lf 11342520453)) (node (lf 12282405043) (lf 7379472340983537303592) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1130537656284774412) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 7674521149379438624776) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 1044949469739221060) (lf 46732801187861)) (node (lf 1466539) (lf 7527091331768779194412) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 891797948437413910) (lf 1663131) (lf 1663131)) (node (lf 141304224719037) (lf 7305649320498383061004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1153052360986968152) (lf 1466531)) (node (lf 6912794631) (lf 9298059832039456702516) (lf 6912794631) (lf 6912794631)) (node (lf 7852597349) (lf 140754334040102) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 9076861011850404134926) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3277175) (lf 1153052356557783062) (lf 1335443)) (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (node (lf 7449665551) (lf 137997836648456) (lf 7449665551) (lf 7449665551)) (node (lf 8523735147) (lf 1130538760896692312) (lf 8523735147) (lf 8523735147))) (node (node (lf 9887797121270128132100) (lf 14227767363) (lf 8781587019075087368230) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 7379508369780556333096) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1130512367651176462) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386258998) (lf 7674593206973476683784) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 5838659591) (lf 1135006073083625524) (lf 1071986461069115460) (lf 5838659591)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 747687708499165220) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 8560181039900245147660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 6346436651858344083484) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 7896125297933001785398) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 138005084799024) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 81368424251412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 936838887815807012) (lf 11074084997)) (node (lf 1062952877763674276) (lf 117659958689846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206733) (lf 1130537656016338952) (lf 15101206733) (lf 15101206733)) (node (lf 7449747505) (lf 1108015261108060268) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171471) (lf 819747502097350696) (lf 972886377069330480) (lf 1171471)) (node (lf 855784546461073558) (lf 8265006128515753967656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 1130493676355878932) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 1044909887320522760) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 729111) (lf 954868685058244672) (lf 1153040265150922822) (lf 729111)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 1044925283906158628) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 8781325797102559870990) (lf 3195139) (lf 3195139))) (node (node (lf 127005338443943) (lf 7527082315773431414812) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311039013063) (lf 9298077853035035983936) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 138004547862596) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9002947946860493013028) (lf 9597689991)) (node (lf 131403384938639) (lf 117661435084876) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 137998104920076) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 7674476113383164837896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358739894408) (lf 819749701120606252) (lf 140751984590896) (lf 114358739894408)) (node (lf 1405158271735988264) (lf 6641611587432091074604) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 778315) (lf 1130533258775068692) (lf 778315) (lf 778315)) (node (lf 140753864818904) (lf 8560262102494514708488) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1279055281468424212) (lf 954875284275494988) (lf 9076843033735778336848) (lf 1279055281468424212)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 891790796243107854) (lf 3195149) (lf 3195149))) (node (node (lf 22542605918217) (lf 9298167905236374257692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1130531063107223622) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 8560027923010472411158) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 7969885235038023893014) (lf 1106053)) (node (lf 128104447402121) (lf 116559775957036) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815690) (lf 698139315229851656) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812293645844612) (lf 12080144436) (lf 891803990382641190) (lf 900812293645844612)) (node (lf 16308953267) (lf 8264916056523206393896) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 698139315632504846) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443416757) (lf 1153003977105915912) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626117) (lf 918841538044854318) (lf 1107999865461932100) (lf 99516339626117)) (node (lf 2056363) (lf 7822284272944942678060) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 972862741730230294) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 1153011673955860492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88253503491431971867082756) (lf 94568469331996) (lf 1153052362060709992) (lf 88253503491431971867082756)) (node (lf 127008023044231) (lf 7896161325630509187124) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 138001997414448) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 7674521155976508391444) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3187075) (lf 8560036937906308562980) (lf 872488965)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1130533264412213352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835723) (lf 15033172035) (lf 9076861025044543668262) (lf 112711552835723)) (node (lf 1098977826827436180) (lf 9297969753449839362088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783987) (lf 1153012773199069192) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782145159) (lf 864791194952532022) (lf 7969930297422576746566) (lf 118209782145159)) (node (lf 12953559197) (lf 9298122878036193493036) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 90170355908644) (lf 15101321431) (lf 15101321431)) (node (lf 17249067261) (lf 8560226075896518934540) (lf 17249067261) (lf 17249067261))) (node (node (lf 8412490009117514285188) (lf 7527028272577902870556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 17181925424) (lf 7986864231) (lf 7986864231)) (node (lf 3522881) (lf 1098959680723877908) (lf 3522881) (lf 3522881)))) (node (node (node (lf 738671712145571973) (lf 116561319460899) (lf 140748494766116) (lf 738671712145571973)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 140754333794312) (lf 5839167571) (lf 5839167571)) (node (lf 7047094321) (lf 1130537662861443182) (lf 7047094321) (lf 7047094321))) (node (node (lf 11745222791) (lf 918826693899681832) (lf 140750776483888) (lf 11745222791)) (node (lf 1107989974220062870) (lf 8265042157312772997160) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 137998641790996) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896665) (lf 7674737322161552801800) (lf 16577896665) (lf 16577896665))) (node (node (lf 729097) (lf 1008911880586788928) (lf 9076861042636729712710) (lf 729097)) (node (lf 17114341567) (lf 7527136368864564609070) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 1071946881670430756) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 7305649321597894688782) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 7379562406379015110684) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 138005084799044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 1153035863748902932) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 8707836070477622345764) (lf 10134610055)) (node (lf 1071961176664260750) (lf 117661971955796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 5534689829625983565832) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 1108015258624950320) (lf 10134659219)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 9076770936559321677832) (lf 1007731) (lf 1007731))) (node (node (lf 14832345237) (lf 1135019267223158860) (lf 9076861048134287851600) (lf 14832345237)) (node (lf 1728707) (lf 7527091336166825705524) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130522264866586662) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 140747018371086) (lf 3244303) (lf 3244303))) (node (node (lf 57727649128487) (lf 98967321215016) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 85221547401228) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 747680006079299606) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8707800033984021921814) (lf 1597573)) (node (lf 1044928033423917192) (lf 139649520484396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472298815628) (lf 738675560167014408) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930401964) (lf 1044953871208480856) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 140748628983846) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 7084333443002902364200) (lf 3557072917) (lf 3557072917)) (node (lf 103366625961301253300994070) (lf 738675560569667598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 7305649318299359805448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810733704834072708) (lf 900818892459933748) (lf 1071975465952673860) (lf 810733704834072708)) (node (lf 4362575925) (lf 9371810775139363586092) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1062934734277804054) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544902529118) (lf 972854491231944716) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414894044026257412) (lf 105563585773596) (lf 1153055660864077932) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 7527136373262611120182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 138003205521456) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 738671705970737172) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 891802890870849572) (lf 1409392645)) (node (lf 59926672416781) (lf 117659824472116) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 1130522262853320712) (lf 6510223433) (lf 6510223433)) (node (lf 139654017663150) (lf 1130537662458789992) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11611119757) (lf 16913031292) (lf 108856349327408) (lf 11611119757)) (node (lf 3691307031) (lf 7527091329569755938856) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 1071941932995690510) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 972852292208689160) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 963870386754863158) (lf 9002947965552190685254) (lf 963870385950048390)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 891802894427799588) (lf 1843297) (lf 1843297)) (node (lf 17249067201) (lf 1153040261258608652) (lf 17249067201) (lf 17249067201))) (node (node (lf 30239724216359) (lf 6641602571436743295004) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 7527172407557188288576) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 114359611818052) (lf 7986798631) (lf 7986798631)) (node (lf 3227973) (lf 972858889278619668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 8707755005684329529380) (lf 2617319431)) (node (lf 25841409253391) (lf 123158187999296) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 1130484879725854732) (lf 14295916691) (lf 14295916691)) (node (lf 1657385142991847472) (lf 140754334629998) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14026924173) (lf 1008898686447255592) (lf 1071971067906097200) (lf 14026924173)) (node (lf 450613) (lf 7896125290236420390952) (lf 450613) (lf 450613)) (node (lf 15101272279) (lf 1130512368053829652) (lf 15101272279) (lf 15101272279)) (node (lf 17248985321) (lf 9002902895471056437256) (lf 17248985321) (lf 17248985321))) (node (node (lf 221203) (lf 918844280247222307) (lf 8560262142076933308496) (lf 221203)) (node (lf 1581121) (lf 7822320302841473335342) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 1130538757407031332) (lf 17248821457) (lf 17248821457)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023))) (node (node (lf 6715398561535624495238) (lf 8265006121918684200988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035209) (lf 9371954901322555981888) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 17181139012) (lf 15638257865) (lf 15638257865)) (node (lf 3293523) (lf 9076861015148939018260) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 954852741669879836) (lf 1153051257985663012) (lf 13355901063)) (node (lf 3288719405) (lf 123159664394326) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771093) (lf 1130522263121756172) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676543674628493180980) (lf 7674512142180183867400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 972886377069330500) (lf 14161207443)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 140754333892628) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 1153049057083326472) (lf 2056435) (lf 2056435))) (node (node (lf 1843357) (lf 963886881576763476) (lf 1153055658985029712) (lf 1843357)) (node (lf 97926681115943860034904130) (lf 7822284277342989189172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1153030365788028942) (lf 3440925) (lf 3440925))) (node (node (lf 3288670245) (lf 112161460944936) (lf 3288670245) (lf 3288670245)) (node (lf 59928551710789) (lf 137999849668635) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 1130538759688732742) (lf 8389501035) (lf 8389501035)) (node (lf 3440993) (lf 891795194289455126) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 8781695096670051434518) (lf 1597575)) (node (lf 3154485291) (lf 109962840309806) (lf 3154485291) (lf 3154485291)) (node (lf 6376005647) (lf 85221278351368) (lf 6376005647) (lf 6376005647)) (node (lf 909419) (lf 1071975468972752984) (lf 909419) (lf 909419))) (node (node (lf 42333143932933) (lf 13087801408) (lf 1153030367398641702) (lf 42333143932933)) (node (lf 99517816152213) (lf 8264925063722461151272) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 137998239137806) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260727) (lf 8707601867903835865096) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957683957892) (lf 954862087988478004) (lf 1062977062656868420) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 8265042159511796252716) (lf 4094074925) (lf 4094074925)) (node (lf 9298167940976408625308) (lf 1130537656955863062) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457101795695841518534718) (lf 972854491232108556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063557) (lf 117658213859356) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964805) (lf 7896107283534492270646) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 138004547862576) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 8560027921910960783380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 1062939679261065252) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 105565330604086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 1130533257969762312) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 140754334580840) (lf 7449976913) (lf 7449976913))) (node (node (lf 112710479093893) (lf 878296496611885096) (lf 129749620391984) (lf 112710479093893)) (node (lf 65424633159703) (lf 9297978760649094119464) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 140747891392526) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 140746615554056) (lf 16577650871) (lf 16577650871))) (node (node (lf 188437) (lf 1135014320695902262) (lf 8707836089169320017990) (lf 188437)) (node (lf 4362592311) (lf 7822230230848925761582) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 936838890701586468) (lf 193520556818512) (lf 193520556818512)) (node (lf 17248821441) (lf 1153002877996924942) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811120682653817520134) (lf 7084333436405832597532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 9371846814931498893376) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 138003205521476) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 7674737328758622568468) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 7969930278730879074340) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 116561655005256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8929188018558074372242) (lf 1130493675819008012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 140754334679156) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155209) (lf 1144021519011135528) (lf 1062968266563715120) (lf 1155209)) (node (lf 4362510377) (lf 9298113868637915480104) (lf 4362510377) (lf 4362510377)) (node (lf 14564368585) (lf 1130522263658627092) (lf 14564368585) (lf 14564368585)) (node (lf 140753999134952) (lf 8707800026287440527368) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1269899) (lf 1008916278633300040) (lf 9076770976141740277840) (lf 1269899)) (node (lf 140750441922748) (lf 8265096203806836424750) (lf 140750441922748) (lf 140750441922748)) (node (lf 827427) (lf 137999849750566) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 1153012773601722382) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 7822338307344378200092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747592) (lf 9298122893429356281928) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638012073) (lf 1130517868967493702) (lf 15638012073) (lf 15638012073)) (node (lf 3359063) (lf 738672805482364950) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4899282953) (lf 1144021518205829148) (lf 891803990382477350) (lf 4899282953)) (node (lf 4362477613) (lf 139653010145376) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 1130533258238197772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662517) (lf 1153002877594271752) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509587) (lf 878300895061114926) (lf 1098987168514752580) (lf 46731190509587)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 85222217875478) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 1153055654153191432) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 319523) (lf 1144030866671910996) (lf 8781713147352444665944) (lf 319523)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1130537658029604902) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 8781587005880947834894) (lf 3178789) (lf 3178789))) (node (node (lf 7046766629) (lf 138549740404776) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 130852286586990) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130522267685158992) (lf 7315497005) (lf 7315497005)) (node (lf 3539297) (lf 1107967979624464406) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 1044917583901917206) (lf 90119)) (node (lf 7046766601) (lf 105564659515436) (lf 7046766601) (lf 7046766601)) (node (lf 12249124497688531337228) (lf 1130480481410842632) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104127590605) (lf 1071971070926241872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004101) (lf 11677491246) (lf 1098969576328527910) (lf 13490004101)) (node (lf 12148170899) (lf 7527046293573482151976) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1107970729880502284) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549813) (lf 7969669054559328321544) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 900815593925050414) (lf 1062963868517138500) (lf 99516339626131)) (node (lf 1466523) (lf 8264961094718503436332) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 7674584201973245181964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 1144037463741677664) (lf 1153055659521900632) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 10402431024) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 1153052356020912142) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3309943) (lf 747687701318516772) (lf 1597587)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879407054918) (lf 891797947497889800) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735143) (lf 140751985139800) (lf 8523735143) (lf 8523735143))) (node (node (lf 10537246859) (lf 14228676692) (lf 8560262118987189125158) (lf 10537246859)) (node (lf 846776247694688404) (lf 7527082322370501181480) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 936833944174329870) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 7969741112153366380552) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838921751) (lf 1135006070465912884) (lf 1108015258624950340) (lf 5838921751)) (node (lf 8389107741) (lf 8265096202707324796972) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 1130494776941264932) (lf 778327) (lf 778327)) (node (lf 9445881521099733975230) (lf 8707754992490189996044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229436549) (lf 6420223628153316507676) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 8265060179407863906358) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 135250333057072) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 972858889278455828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 972867685371641892) (lf 10000375941)) (node (lf 1062944631225090188) (lf 123157516910646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 1107970729612066824) (lf 15101206729) (lf 15101206729)) (node (lf 7315726417) (lf 1130538762238869612) (lf 7315726417) (lf 7315726417))) (node (node (lf 3154239495) (lf 900812295390167080) (lf 1044943972181000240) (lf 3154239495)) (node (lf 1107989974220161190) (lf 7527172394363048755240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385289) (lf 747682760227078164) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 1062924286098440200) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 172041) (lf 954870336271843392) (lf 8707908146763358076998) (lf 172041)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1130531060825522212) (lf 17248821471) (lf 17248821471)) (node (lf 3219847) (lf 1153003977508569102) (lf 3219847) (lf 3219847))) (node (node (lf 100616656707719) (lf 8264952078723155656732) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 7896161332227578953792) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 130852286480452) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 8560226080294565445652) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 9076734923155465437220) (lf 10134560903)) (node (lf 855780147877691534) (lf 123158993305676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 85221546950668) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 639585918440816648) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 864785697394393132) (lf 140753058463792) (lf 1204243)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 778267) (lf 1071941933398343700) (lf 778267) (lf 778267)) (node (lf 2056315) (lf 8707836055084459556872) (lf 2056315) (lf 2056315))) (node (node (lf 1279055281468424204) (lf 963882483530252364) (lf 1153049061915164752) (lf 1279055281468424204)) (node (lf 680003) (lf 9371954891426951331886) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 936839992360697894) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 936826793187901454) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241189) (lf 9372080982320913285148) (lf 57727112241189) (lf 57727112241189)) (node (lf 630859) (lf 9298122900026426048596) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 1062958374113345606) (lf 16040960235) (lf 16040960235)) (node (lf 3440987) (lf 9076536757075279380502) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1153030366324899862) (lf 1138821)) (node (lf 128104447385737) (lf 117659287601196) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769868) (lf 1130484879457419272) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135037413930598604) (lf 1107999867945271376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1006739467) (lf 13087703092) (lf 936839987327434790) (lf 1006739467)) (node (lf 16308920467) (lf 9297933724652820332584) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 1130484879860072462) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 6125057697579801018376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 140751447654468) (lf 117108525670533)) (node (lf 2056347) (lf 7896071249239915102252) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130522263792844822) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 76970377740300) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608610) (lf 95667980976156) (lf 9076870070726705397868) (lf 88255274414894044227608610)) (node (lf 1035945575462789314) (lf 8265096207105371308084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 114359611818032) (lf 7315693605) (lf 7315693605)) (node (lf 3260711) (lf 7969669061156398088212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8707610890496253411364) (lf 1409359877)) (node (lf 26941055082509) (lf 109963242962996) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 972852292208517128) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663206) (lf 1071984265065775208) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10537246853) (lf 15033983072) (lf 1153051258119880742) (lf 10537246853)) (node (lf 9002857884217955877012) (lf 9371756729744811786280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1130531059349127182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 74771354484744) (lf 16577880279) (lf 16577880279))) (node (node (lf 100065692762246) (lf 900819991971561526) (lf 8560226107782356140102) (lf 100065692762246)) (node (lf 16980123837) (lf 9371909854331165917228) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 137999715696676) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 8707800028486463782924) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526037914533249156) (lf 7822176177757792567324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 8265105215404137693238) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 108856349327387) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 140747420860436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 117660831105059) (lf 7674737337554715590692) (lf 1105927)) (node (lf 26941189316623) (lf 112163071557696) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438002440724053245970) (lf 698136016963354636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657385143260479568) (lf 1108016360619688046) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95667109314694) (lf 918841537642201128) (lf 972891874627551280) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 9298059825442386935848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 85222083821588) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249001705) (lf 7969885227341442498568) (lf 17249001705) (lf 17249001705))) (node (node (lf 1261056275651919880) (lf 1008913531800387648) (lf 1153051260267364422) (lf 1261056275651919880)) (node (lf 12819292335) (lf 7822284274044454305838) (lf 12819292335) (lf 12819292335)) (node (lf 141302345441489) (lf 1130534359360454692) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 7674584203072756809742) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 7527136358968959959068) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 9298122889031309770816) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 135250333057092) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 1153040261795479572) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 900809546141335580) (lf 1153040262869221412) (lf 11208351879)) (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486623812) (lf 936833944040112140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13724936101522781798452) (lf 666607514862911496) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 140753326932016) (lf 12013707411)) (node (lf 516123) (lf 8264925065921484406828) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 1107970730417373204) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 1153040260990173192) (lf 1007723) (lf 1007723))) (node (node (lf 103914386137229) (lf 1135019269370642508) (lf 1153051260938453072) (lf 103914386137229)) (node (lf 46734412161093) (lf 8264961099116549947444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7674737325460087685134) (lf 3424537) (lf 3424537))) (node (node (lf 2751782921) (lf 100066832859176) (lf 2751782921) (lf 2751782921)) (node (lf 15772246155) (lf 137998641618964) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1098987171132375110) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 7674593214670058078230) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1153035863883120662) (lf 1138823)) (node (lf 1044928033423917192) (lf 98967723868206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436432399) (lf 1130493675550572552) (lf 5436432399) (lf 5436432399)) (node (lf 9298226494919463764140) (lf 1130531064315183192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 12885426211) (lf 7674737338654227218470) (lf 1155085)) (node (lf 7852171301) (lf 7379481348182792060968) (lf 7852171301) (lf 7852171301)) (node (lf 103367511432038939215151126) (lf 747682759824424974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 7674584199774221926408) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954848892909928580) (lf 900827139937992756) (lf 1098997064119550020) (lf 954848892909928580)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1130533258909286422) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 1098955282677366796) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 109961632350236) (lf 1153056760375722092) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 7896071254737473241142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 127553751547952) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 738671707312914452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 936838887815643172) (lf 2483134469)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 663625) (lf 1044920334828765192) (lf 663625) (lf 663625)) (node (lf 139654017630382) (lf 1108013062084804712) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13758603405) (lf 17046683715) (lf 114354578554928) (lf 13758603405)) (node (lf 7986405415) (lf 7822239234749645635624) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348821) (lf 1130534357884059662) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 1044909887320358920) (lf 17114783927) (lf 17114783927))) (node (node (lf 117659959222406) (lf 1008913531129298998) (lf 9076734941847163109446) (lf 117659959222406)) (node (lf 12684992669) (lf 6715425586424339398702) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358772929) (lf 9076861010750892507148) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88858040197222780681601030) (lf 7379472334386467536924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 138002668585028) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 1044916484390289428) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 8781541981979301953572) (lf 4764803079)) (node (lf 34637770711055) (lf 138551351017536) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309215443) (lf 698140415009931276) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1108019659154571380) (lf 1990771) (lf 1990771))) (node (node (lf 1171593) (lf 1008913530189774888) (lf 1098992666072973360) (lf 1171593)) (node (lf 4362526761) (lf 8265060171711282511912) (lf 4362526761) (lf 4362526761)) (node (lf 14564384969) (lf 936833944576983060) (lf 14564384969) (lf 14564384969)) (node (lf 17248985305) (lf 1153030365385375752) (lf 17248985305) (lf 17248985305))) (node (node (lf 221195) (lf 918844288233209928) (lf 8707836094666878156880) (lf 221195)) (node (lf 1441187619047702576) (lf 8265042160611307880494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9445746397716005191888) (lf 140748495478820) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3514795) (lf 1153011674090078222) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707362447522) (lf 7527172387765978988572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906121) (lf 7822338331533634011208) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257833) (lf 17180876868) (lf 15638257833) (lf 15638257833)) (node (lf 3342675) (lf 1153052356423565332) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 1153052357497307172) (lf 13356032135)) (node (lf 3288719401) (lf 138552827412566) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 1044920335097200652) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101521842143284) (lf 7969660047360073564168) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7748434236364146507923) (lf 1135001675037114412) (lf 1044943972181000260) (lf 7748434236364146507923)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 738675561106538518) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 9076861008551869251592) (lf 2056427) (lf 2056427))) (node (node (lf 1843393) (lf 1008922877850550356) (lf 8707908156658962727000) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 7896071253637961613364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 1071947981182058534) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 7969930266636251168782) (lf 3473693) (lf 3473693))) (node (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 10402881604) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 140750777180230) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473761) (lf 972859988790083606) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 1153049058022850582) (lf 1204363)) (node (lf 3154468875) (lf 112161863598126) (lf 3154468875) (lf 3154468875)) (node (lf 7449747471) (lf 137997836484616) (lf 7449747471) (lf 7449747471)) (node (lf 1040495) (lf 1130534362850115672) (lf 1040495) (lf 1040495))) (node (node (lf 42334217805837) (lf 13423370312) (lf 7969930279830390702118) (lf 42334217805837)) (node (lf 134702322573477) (lf 9371729708147047514152) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 85221681168398) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1153011673687425032) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519248516) (lf 954870335466537012) (lf 1071984262045827140) (lf 954862087519248516)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1130538756467507222) (lf 1826911) (lf 1826911)) (node (lf 141304358953199) (lf 140746884153356) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229469349) (lf 123155772080156) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 130852286480432) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 8707601874500905631764) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 1071946878650023972) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 109963377180726) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223433) (lf 1071941932593037320) (lf 6510223433) (lf 6510223433)) (node (lf 7449976881) (lf 1071986464089030764) (lf 7449976881) (lf 7449976881))) (node (node (lf 112711552835717) (lf 783718705078321192) (lf 130849266237488) (lf 112711552835717)) (node (lf 100617327796375) (lf 9371765736944066543656) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 140754333843470) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 891787497708224520) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972877333) (lf 1144014371850010678) (lf 8781623065464292442182) (lf 5972877333)) (node (lf 4362592303) (lf 7896017207143898185774) (lf 4362592303) (lf 4362592303)) (node (lf 193520556769360) (lf 1130517866685792292) (lf 193520556769360) (lf 193520556769360)) (node (lf 1157564759124213952) (lf 6051207674188580175886) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88859811120685952352403462) (lf 7379481341585722294300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 7822338327135587500096) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 127553751547972) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 7969885233938512265236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 878296495806578716) (lf 8560226089090658467876) (lf 2617434119)) (node (lf 91277957943850287122137102) (lf 123158724870216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 747682759690207244) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 140753998405750) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026907785) (lf 783720904101576748) (lf 1071975465952673840) (lf 14026907785)) (node (lf 532533) (lf 9298122875837170237480) (lf 532533) (lf 532533)) (node (lf 15101272265) (lf 1044920335634071572) (lf 15101272265) (lf 15101272265)) (node (lf 140753999134936) (lf 8781587002582412951560) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1153040265822011472) (lf 1286173)) (node (lf 1597507) (lf 8265105211006091182126) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 91269867536422) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 936826793187737614) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 8265060165114212745244) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258696) (lf 9298167929425630068808) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1049465172316979368) (lf 972886381565771846) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 7305649325995941199894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152082650513412) (lf 11275624488) (lf 936839987327270950) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 139654889193596) (lf 4362477609) (lf 4362477609)) (node (lf 1098997070630109332) (lf 1071941932861472780) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664576213) (lf 6051207670890045292552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3557007381) (lf 819750800632234030) (lf 1107994367903711300) (lf 3557007381)) (node (lf 1564843) (lf 9371756731943835041836) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 137998776008726) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756220) (lf 5534689831825006821388) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1351843) (lf 1008923977362178134) (lf 9003074076237361938520) (lf 1351843)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1107976778201088038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 8560262105793049591822) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 138005084799003) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1044949473161969744) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162467) (lf 140747555078166) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 140747555242006) (lf 548871)) (node (lf 92919941079177) (lf 109962706092076) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 698136016694919176) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130534362313244752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110512261111941) (lf 13087653934) (lf 1107976775717486630) (lf 110512261111941)) (node (lf 16308936883) (lf 7822194198753371848744) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 140747891376140) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547861) (lf 8559964864919107715080) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670547) (lf 900827139535339566) (lf 1071971067906097220) (lf 117108525670547)) (node (lf 2056371) (lf 7379562415175108132908) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 936833944711200790) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 7969732107153134878732) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078370853) (lf 1144052856904466556) (lf 9076861061328427384936) (lf 29140078370853)) (node (lf 127008023060679) (lf 7822338320538517733428) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 16844881968) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 675621311187435540) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407054862) (lf 1130512367248523272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523735087) (lf 140754334449752) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988683) (lf 14362001475) (lf 1153040263003439142) (lf 11610988683)) (node (lf 1098981675319574692) (lf 7822230227550390878248) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 1130517865209397262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086115580952630) (lf 8560036922513145774088) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832446984211) (lf 1135014320561684532) (lf 140753326932036) (lf 47832446984211)) (node (lf 12953559221) (lf 9298113870836938735660) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 90170355744804) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 1153030365653811212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6641602578041397330052) (lf 6641584557038233780252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745223) (lf 9298077847537477845046) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 138005219033136) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 1062930883168043028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 1044925280483311652) (lf 11074117765)) (node (lf 1062952877763674252) (lf 138550679928886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159329734856) (lf 1130538755527983112) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315726385) (lf 140754334613612) (lf 7315726385) (lf 7315726385))) (node (node (lf 1215997189164187654) (lf 900827139132686376) (lf 1062958370958917680) (lf 1215997189164187654)) (node (lf 1107989974220161174) (lf 7822320299542938452008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288969) (lf 1130494775867523092) (lf 6510288969) (lf 6510288969)) (node (lf 17249001717) (lf 1107960283043233800) (lf 17249001717) (lf 17249001717))) (node (node (lf 5972860937) (lf 963875884313002048) (lf 9076843028238220197958) (lf 5972860937)) (node (lf 12953575607) (lf 9371765740242601426990) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 1062939682415673380) (lf 15101305049) (lf 15101305049)) (node (lf 3293443) (lf 6125057700878335901710) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 7527091322972686172188) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 8265096213702441074752) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 138004682096708) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 8707800032884510294036) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 878301993364799516) (lf 1153035864822644772) (lf 11208302727)) (node (lf 1071961176664260774) (lf 138552156323916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 137998105083916) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 7674485120582419595272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 900814494413422636) (lf 1071986461069115440) (lf 1543675923)) (node (lf 499755) (lf 7084333445201925619756) (lf 499755) (lf 499755)) (node (lf 12765696389844098957338) (lf 1130534358286712852) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1024123) (lf 8781623031379431981064) (lf 1024123) (lf 1024123))) (node (node (lf 10537312397) (lf 1008918477656555596) (lf 8781713142954398154832) (lf 10537312397)) (node (lf 1630403) (lf 7084369478396991160372) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130517866820010022) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 972855590743736334) (lf 3293453) (lf 3293453))) (node (node (lf 3288670247) (lf 94569274638376) (lf 3288670247) (lf 3288670247)) (node (lf 614411) (lf 9371909876321398472788) (lf 614411) (lf 614411)) (node (lf 15906726091) (lf 1130533262130511942) (lf 15906726091) (lf 15906726091)) (node (lf 3473755) (lf 1153011674626949142) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7969930271034297679894) (lf 1204357)) (node (lf 92919873962120) (lf 123156845821996) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062963875027697804) (lf 698140414741495816) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135037413930598572) (lf 140751448268880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 12215148598) (lf 972868784883269670) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 6641611585233067819048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 698140415144149006) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 738665108900970504) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136348821) (lf 819754099167117364) (lf 1044953867785797700) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1044920335768289302) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 891789696731316236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 98966515908636) (lf 1153052362329145452) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 9298167918430513791028) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 138002668585008) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 8707538824106122330132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 1153012775078117412) (lf 2483101701)) (node (lf 59926672416805) (lf 112162266251316) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223437) (lf 972862740790706184) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11610988677) (lf 16912769148) (lf 1153052357631524902) (lf 11610988677)) (node (lf 1098981675319459988) (lf 7084369471799921393704) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002144061472918) (lf 1062934733740933134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 891787497708060680) (lf 16577880247) (lf 16577880247))) (node (node (lf 117657878806662) (lf 900827140072210486) (lf 8707800060372300988486) (lf 117657878806662)) (node (lf 12685058221) (lf 9298167914032467279916) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 891802890870751259) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002305) (lf 1153035863212032012) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113556504708) (lf 8264898035527627112476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9298167919530025418806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 108862053597252) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 891794094777991188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 139651063988259) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 61026184060967) (lf 116561118134336) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 1130481581190922252) (lf 14430150867) (lf 14430150867)) (node (lf 13577299093589848621104) (lf 1130538762373087342) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 9597722761) (lf 954870334661230632) (lf 1044949469739221040) (lf 9597722761)) (node (lf 4362526773) (lf 9371846801737359360040) (lf 4362526773) (lf 4362526773)) (node (lf 14564384981) (lf 137998641954836) (lf 14564384981) (lf 14564384981)) (node (lf 17249001689) (lf 8560181037701221892104) (lf 17249001689) (lf 17249001689))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1153052359779008582) (lf 1269787)) (node (lf 17114325175) (lf 8265006131814288850990) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 1130537657895387172) (lf 15101272273) (lf 15101272273)) (node (lf 3416479) (lf 7969732108252646506510) (lf 3416479) (lf 3416479))) (node (node (lf 127005338427527) (lf 7822284264148849655836) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668971721) (lf 9371909865326282195008) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047028777) (lf 138005219033156) (lf 7047028777) (lf 7047028777)) (node (lf 3408207) (lf 1153049057888632852) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 8781695104366632828964) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 138552693194836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544182333624451366932) (lf 1130517865075179532) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13724936101522781667380) (lf 666607516205088776) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14161191059) (lf 954870334929666092) (lf 140753461166128) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 7084360466799689891884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1130538756333289492) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 8707908112678497615880) (lf 2072827) (lf 2072827))) (node (node (lf 8117414155484147122316) (lf 1144026468625399884) (lf 9076870055333542608976) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 7379562419573154644020) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 7969885230639977381902) (lf 3375389) (lf 3375389))) (node (node (lf 7046766631) (lf 105564391079976) (lf 7046766631) (lf 7046766631)) (node (lf 1053954476615417994) (lf 137998775836694) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130537660177088582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 8781397859094644441110) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 8707836062781040951318) (lf 1204359)) (node (lf 127554691580040) (lf 100067235512366) (lf 127554691580040) (lf 127554691580040)) (node (lf 7449747527) (lf 747682759421771784) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413527748780) (lf 1062968269717995608) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 24740957888523) (lf 12886237248) (lf 7969885243834116915238) (lf 24740957888523)) (node (lf 7852171285) (lf 7527055300772736909352) (lf 7852171285) (lf 7852171285)) (node (lf 135804250415303) (lf 1130494775464869902) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248530) (lf 918833285130903604) (lf 1108004263508508740) (lf 954862087519248530)) (node (lf 4362575901) (lf 7822320301741961707564) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1071941933532561430) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 140746883989516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95119098552453) (lf 112160655638556) (lf 1153055660998295662) (lf 95119098552453)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 138004279394352) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 7305649324896429572116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 972867685371478052) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 138550545711156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 794705) (lf 1130531058946473992) (lf 794705) (lf 794705)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758734477) (lf 17047249022) (lf 118753161936944) (lf 13758734477)) (node (lf 7986405399) (lf 7896026211044618059816) (lf 7986405399) (lf 7986405399)) (node (lf 48934106603593) (lf 1098963530759962638) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 1153035867104346182) (lf 963870385950048390)) (node (lf 16980091053) (lf 7084360467899201519662) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 936838887815544859) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249050849) (lf 1153051256375050252) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811120685952419553314) (lf 7527046286976412385308) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 118753161936923) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 1107966880113000468) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 756694358065217564) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 61026049777679) (lf 139650862661696) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924169) (lf 1134999476013858856) (lf 140751447654448) (lf 14026924169)) (node (lf 532535) (lf 9298077839840896450600) (lf 532535) (lf 532535)) (node (lf 123709622493385) (lf 1130517865612050452) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443580633) (lf 7969930263337716285448) (lf 16443580633) (lf 16443580633))) (node (node (lf 1286299) (lf 954873085252239432) (lf 8781623070961850581072) (lf 1286299)) (node (lf 17248559295) (lf 9371846805035894243374) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 140754334023716) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 7674593210272011567118) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 8265042150715703230492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044953874766045382) (lf 7896161336625625464904) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638241481) (lf 17181925444) (lf 15638241481) (lf 15638241481)) (node (lf 3391829) (lf 1153055654958497812) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7305658333200028598407) (lf 1008895937198424092) (lf 1153055656032239652) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 139652339056726) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269854716114) (lf 1130531059214909452) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980549875) (lf 8559955857719852957704) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 1135014320024813612) (lf 1062958370958917700) (lf 1220629)) (node (lf 1548443) (lf 7896017206044386557996) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 747682760361295894) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1153051256106614792) (lf 2072701) (lf 2072701))) (node (node (lf 15033958556) (lf 1135023667417153620) (lf 8781695132953935151192) (lf 15033958556)) (node (lf 97926681079912863791333380) (lf 8265006135112823734324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1130534359494672422) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 8560226076996030562318) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 138003205521435) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 140754334302278) (lf 8389501005) (lf 8389501005)) (node (lf 3490145) (lf 1062931982679670806) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3211639) (lf 9076861016248450646038) (lf 1335435)) (node (lf 11745468587) (lf 116559910174766) (lf 11745468587) (lf 11745468587)) (node (lf 5033746447) (lf 74771354312712) (lf 5033746447) (lf 5033746447)) (node (lf 8523735087) (lf 1130537661385048152) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652997285959254020) (lf 13690830915) (lf 8560226090190170095654) (lf 9887652997285959254020)) (node (lf 103915996881045) (lf 6715425583125804515368) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 137998239301646) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390102) (lf 747672308155727880) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1108013059601662020) (lf 1237015)) (node (lf 8389107765) (lf 8265060173910305767468) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 140747891458070) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 7674737324360576057356) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905424130181) (lf 138548935098396) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 138004682096688) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 747678906567671828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 140748494602276) (lf 9463472261)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 1130534357481406472) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449944145) (lf 1130534364192292972) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552966797) (lf 878297596123529256) (lf 17180426288) (lf 112711552966797)) (node (lf 105015642742935) (lf 7379562412976084877352) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 698140415546802196) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 936823494653018120) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 188425) (lf 900827140743299136) (lf 9002983994349209714758) (lf 188425)) (node (lf 8523358271) (lf 8264952088618760306734) (lf 8523358271) (lf 8523358271)) (node (lf 15101321433) (lf 972867689868099620) (lf 15101321433) (lf 15101321433)) (node (lf 3162371) (lf 6124994650483552600078) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 7895990175650529263644) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 7896125303430559924288) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 138004279394372) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 8560181044298291658772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 8707800041680603316260) (lf 4764917767)) (node (lf 131403384971431) (lf 138551887888456) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369477) (lf 1130494775330652172) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 140754334695542) (lf 16443662515) (lf 16443662515))) (node (node (lf 1712269) (lf 878297596391964716) (lf 1098997064119550000) (lf 1712269)) (node (lf 434217) (lf 9298167911833444024360) (lf 434217) (lf 434217)) (node (lf 1008925627905638600) (lf 1130531059751780372) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135256306680024) (lf 9076734907762302648328) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10478020865789331144716) (lf 1144024269602144328) (lf 8707908152260916215888) (lf 10478020865789331144716)) (node (lf 565315) (lf 9298122879135705120814) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 137999849914406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 972855590743572494) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663461) (lf 7896161312436369653788) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 9298167931624653324364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 1130522267014070342) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 7674584207470803320854) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11342520455) (lf 13087604776) (lf 972868784883105830) (lf 11342520455)) (node (lf 11215908654132681343016) (lf 6420241649148895789096) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 1130534357749841932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 675614714117668872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704491029) (lf 878301994572759086) (lf 140750776483908) (lf 5704491029)) (node (lf 1564827) (lf 7084369473998944649260) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 85222218039318) (lf 1728667) (lf 1728667)) (node (lf 1711436586065690684) (lf 666609715228344332) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1368227) (lf 1135024766928781398) (lf 9076861052532334362712) (lf 1368227)) (node (lf 5839069255) (lf 7896107282434980642868) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8707836058382994440206) (lf 3227941) (lf 3227941))) (node (node (lf 3288670217) (lf 95669054717996) (lf 3288670217) (lf 3288670217)) (node (lf 59928551661581) (lf 138005219033115) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130531063778312272) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195235) (lf 891795194289618966) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p39556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1274282531f893604ca90ec3670b720f2490e531d8b1e418a98dc62d0d5615f298cc05525d520963d088268d5316c41b092cd09221f0435487ed10491ede0bf81d88cd700c423392d90cd61d263a487b6a62f20ac40e5315905a1ec496c90630da6419a989c14120b54c4600e80c0a61f05ec02992a18b664a82986c5e50c214c2e1af803106f14c262f28630a5e7015497986d100fa41943ae82b50fda1e3c97d53078b6e18c2982c483056204ca974d2e920c94c0e113830ea5174a2c3d846a782da046a351c6a70aba1a8a980c03125b14bfe2dd836707920e4297ed05d25f212ba97dc17b0b6a06ea97cc6d920cd4bde41987f10a6d4bd603e92f38062410a978c24d03714bbe12580cca5db059c0229262a5d70d842d8848707094ba63669066a5cf47c43de52e5827e3f7a971c7ed0f1d4b8627a840aa5bf00c41bb52dd8b7e1b142b98636a5b7093c0dc52d986be163c2338378895f052c82d44ad895a13cc25752d780ea197a96ac44f09554b4e2348378a5a30aec96052cf805e00ac78252cd8b6212441c252cb8fda1d72964c06501150b2e2e2806907250b2616482fb05954b060bd92c0904305ec12681b9018e1e2c3b5c8210ed54b1e24c8392a58b003c005812ca587002c09752c18b5201740dd438d86ce0e32157c06f07210aae15782f3055547be03a91eea57f125c1c647ff8abe1a7c3ff882d103d04d627784e9069e1c92098c135002e04c291ec6b524794af60be8047034d185e07581128c27185c2b18612a57710fc2848412a57320dc3cbc8150f2d4ade2d385d0a56b0d3416152b381d604ba958c7a11015063e0bc8035046a063a957c0eb02314ab608782a8a55743448698639219d076e0bf85c703b54aa61a49206a54f114433152a5905a205a951c1810442009a950c2b503754a7e1258630a53b00642be529b86c201841c246738b22064c33992998f0220664068818a52f0a0c187529585ee0c24120529382fe170c2be529180a6015484c528f8c6a1d62946c07d0efb1df4945c82d0eb54a2631a8804a50f01f43dd882b0eb14a161de83a3184d4a0e10f8264a5030a4c675527f88da20d43ecc8290fb146c637391b08cc315f437986610a0920c60bc91e903251d3e418874f24fb1fc429c527b86321bea93cc35f06ed49de41587baa4eb13c4281840ca4e70ad4558527182f2063a37dc6e70df549be1328630a4db1b9c18f86fa8cbb1bcc32e526b86be16141d78376a4d31d943bf465d8cba1412933c58507661742932c6910e15498e07581148e6b1cd429c52618a1e103291ac33d2469497e19185fd0dfd497629d873586aa1fdc3fc87a88e1b1bc41a5852d0e6a1c942df832d0a161c342f2811ca4ab14b492a525b898214d292cc6ef0a221a0c38752578bee46c292ac6f10e6a494e1a58726a4a31454386524f886e18748b8411d8dde1c2c386865b0b3615f208bc117001e04723a2c0090e8a1d0a926c5eb07dd49160399244a4971bc4355872509e6198a924c53b0e32491e8d687ee8edb20a43b6524586ce12942e28394a4870d4439452418b3208242ee523f8b0e063a911c367244548f61a78722a43b125c1c94007800e000490e523b85160c3a91cc68b0dbd48de14182c4a46b0c641aa5233803a04ba90dc157243548c607581328e531bc4394479d901a1e721c7c367071d206e22785048e931d2440d522f996a32cc282522da452201a915c7ed0f6d48a6416877c871f12641e1838ea44f0f14912c5bb242d488e24c83c307254886076830ea43f03ac3c2c049054604623a6c74d0f09024e0ad8092a43b16142e891df06f1486e28282f902dd48661b3838ea42f0d9c1c852158b8248462e48266a36b05fc8da465f86ce484214ec29d0b3e197c34a51b583b216f42e483dc8df31b9c37c47d1a36a1f42909c5e50c5948462e48390a41f171c0ec520d82fe076a905c0eb02591f363e6883f0fdd48260868107004d481e10f826aa40b143c23c520386ce0e52900d1eb0a7547fe1b385c9072947f60bf85c903b547ee284843f081947e63d9876590421d928fbc83f0f9947d6284840ca3e71bbc38651f1905a1ec28f7c5c903b11f6e41f87daa3db1dc43f847538ea61f423cac8330f2947ae8d787f08ea31d443ee51e98f6e1fb43c151e78a2a10428f2c3292399478e2ed83e08fbf1ec441687de8e471bc439151e1800e00042c283770ba2477e3d8882d100d47762f2860ea3b7203c32851d98b7e18b28ebc21f04cd066610f86090332090a8eac5610ac618b28e9c755107120f604a85f12399194e329880f907a20fc40748138ea6204a8ddc3212375474637485290c3a1c4a8e7c18103060c3a8e6c21f048d468e374861d2345472e3c3882b0f5d472637783370c161c3a37ec6e70df9471e3d2877190661dc28e2c19523870cbc12051c186d20dac28251bf889612528dec0f70cca11ea8ddc5f90dfd46e614191b7843e0cbc187416382a2058a3fed1af0f491eae3bd863590561e1a319c6330ad618d23abc7570f551d063a087fd0abd46d640a88448f3320fc3cc51b3889e11ea8d8c6510dfe20448d7c833106146b641f883ca357025412351a985e60b128d3c331054d46961978242a3470cfc294871923430d543bbc83d107e1e8a3aac7550eed467e21b919d8a4214ea8cdc151062e058a8ccc3e90815) (ReplayFast.packedGroup 6 0x17be37a85ee8e171bbc38547098dde1c22383c6ef0e0d0e4e1b38392851f060c14741a782fa069a251c6ef0e1d127e19286fc88eb01c490743958b8a41721c8c07523f90dde28a91c884930c0c17e82c481230244826837700b63d320ecc44f094d02460ec90350402202c124806507224cec0ec924520ca16942e48367072a120c8218585072e17444038805105a20ac3d8881d01221a9415880891049024612483910b920d9c4058065072a128c24f924520ca4cec1e5905b02923e64075817f0082009c0ec90430b0a0d7c1cb8d391a7a195432b906308ea14141f680910afa3c142cd803720bd11d60b5847524c534ee32b867087230e4481481d91016410c2c283970b520924922906526a20164998439186ce202c12480650722170469d90609e9b4d4c7a64d3ba0ce07621bcc3b306f106ee2d4817b251206ea124c80b1fbe4c4c033824901aa3d3402b865f06ed09267ef814320b6202c1e58d3b00be4132122c24505ea0922969c3b325a54c4e7ef902900ba34ec989905aa6771724405933980d2485a8dcc03b25a534ee405837703b234ec83090678c8240d269dc3cb1a6f01a440bc5c1242d1eee1e58367092e0b2a3c3c5e50c190dde1bb905b2676202c3dd81d9206a07ac40b8fdf00ca41342d3837720b60e9c0758787105620149ac481786ee4ce2257c34d23710dde0ec904d102e07643dd81ef26aa12cc82685a71a7634dc2579351256e3e6409d837720851eee0ec904d0f76205e1ce90428f7740a440b8f990f76416c0a193571fbd1eee81a934d20ca1eec8335305852204623ddd04d06c23e649aa81d904024adc402882b0f764b347ef85a7070a120c405806701d604cc15e82b1103a010436a90630cae1a84982879f09b6498c8d38118a60b076482685a706c23e649aa8201256e201441587bb070a120c40580671fbe03ac09981bf0e22413440580d51e9a108c3199060902f40a409d81491fbe416c40b82c1093604c240bd03520ca076410090670292416c0ec904d0daa418c14b934b0cae201c4168817257e410a3c8c7a10f214b960f792e48f0f05ec1b087870f7606ec9828384a6b7120c0995357a0b6413407593570f821fb4404903503b2169c1009359a4ce410a9abc80b00ce07641d385a706c20e14975848320ca0b0409944afa6aa202c0ec85a703de1744402882b0f0e4b947ef806501d612ba9aac1d90b0a410a9a9c0d51015118e297924286f300ec93391df25a50dde01d8361100e2014416882b0f621eec1bb8379070a118c3eec52507ca139c3ee8494a6a307bc9509289a5121742907c17f0582483a5cdc2b709222e6a9a7c3e1242d1f5e41987d6a5a70d7c2c292d29d2b0d8474a445b8cba1414079845a9017202c81a534586be0de2996c17b03754b960bd85a926594b6e0b381129d2b12241c2480b9d2a052c405482982f64b6a405c80b20b63a54972880b06ce3a5409f8fdf00e60e540ec85c10c8241823eec7dd10521f9296fc35f0b0a4b7a98ec5a925e14b9624c92e4a59f01bc901480b9d2a051482d8e95209a04fc7ef805503b20eac1018f99263a4bb4967807d0ebe1e84405934b20c61b54833531d80aa07641d58203263a410c9a292b6a5ef4bdc3eb534d8d9e419a9a5c583256d4d262f2871d0c594d1e2f38504a68b00c40ec8203268720243aec7ed0eba01f29a0c07523fd4cfe8ef92b6a67b1794990c7010c194ac6958875e8943128499053338f22157c3d08802a58f01cc96352fd8b764bd61b39332a0bb0d9c03984a50725076697a905d0b7607641cb836725fa01a41c85333872e0e4297ed2fd1d291d0e0f680530b661d0a924c52324914c4e0a18fdea5eb413497a81d920b60e6c82152f98416022a97ad2f920b94afe2c7846b0ce11da641587688f7f0074066479f8082022a257c0610f7d0bbe41f879f05dd076682e81d9095e01bc7a680691d2a01cc7ef80752052013400d9313206a0f242dd81e925ea1d743f6878f25e216cc95f9064a5e717642be44af83b212bc82e52f182f607a497844af895e01947ef933900ce01941ea807f20523f7c1599332895f3a5482684af25ca01c481481ed25e54cd62ca930ca62b11ac55352e985664bea0ecd2fd1d2a41740ec91ef86ce16ec1e68390904b05fc8f74743a542195c35288250f21120635d82c883b34bf474a905d209a4cd497485db0ba60f5482d904303b240a406d87431e0911f623e84eb09011d0e06a90350e863d320ecc17f03b20b0483280db1e0a00dc06a8f4d00b64bac98a87bca5d3413497c905b267e40a499e92f920b60774974932b80c24caa99fd05b04164cf60458041267705247cc53359fbe4cd41ea93398286416a99bc32904814cd68268fdf00be050c09d905b1f321b44020906501160774105932320514c7e35d84ac8e87079c3a147bfa5f64a84158931f20c91dae3b587be8f87158c31844f589f613d425347438b6a01840bd8361049a02340dc87890f2220b43d087430f860e1424192b3025e3e64072803300114cce81480d5206a3d340f3824d15622a5495a834d06060992998c0d51e994cbe17a8264a65b0acc0dd531d88e64c74821532ba5d64b8c950c17b2541417e1bb83ff20bd4b1e2dd836707924b1a994c49925654c9e2298504a64b15bc2b88026a6470d8415d92cd25f64b8e97187c0a643)) (q (ReplayFast.packedGroup 6 0x4d1274ac64b22d534d62de85991a671edc0eb81ad095e06aa697c06923dd069e02181a6956f01a4912482185920acc55b481f807a4d140c8845d2609104e2d481f10371103e20784ed08251c1601d93628d47161499f91ba8837098c82e441580be3a52118c6770af905a60b482311e7a10540a18f4e882b05a441083d5083508c60b48f471042024420a8f4f029208c479c445f8cae4b6435287e90f69106e8fe8090882b0f548fe4169812210640b4423180ce4aca0b4cf471ea2082c03380db0b7a1edc15881d710420f342e6839701223d2c6978d3320823c0c04683fb006e105420d902704be40cc8fc90530bca18b438886b520ae05a47ee92fb027a1a8c40f91f10ec60dd405180a108be08c49a6816282d31654105806701b63c0c69a8d310b7a075c3db834d057a0c3c38281690082185c25783330c1d1c1601b83fb1f2e11a41ba87b320b21d9438280a30456183a99dc34706b54cc629c87d30fe13d4699d8f50a393192c31f903ca0d30a0c152504d85163c127a8c0911ea2413282ac2270af9409e8ff90549ea715ac3064f519e8e019c8ff4f4b9e9641441ea904e9e970f2c1e690689e8f409c04888211e923d1c7a783d523913d1e8138f47012220849988f4b1e920e5c3258f511eaa1b347a981e726554cc67a483cd2391409e0488419204d41be3458476a04f2084048906f204a409c1e6864b205547e62c5808d006e08cc05191f924f141be0488821010241bc826904107aa413c02c817b072e036c99881431fb94dae3b480c6a6633c0c1fd8037011a0d7c9598f9708d20dd43d79331001141be1e6806926d6192c837536b80d240e431f935320794da62998176a6cf11dc08c536587f249aa9b1c46906e94d861a7830ea6bf142c383535580ca4aca9a9c5c124054b9602e92e4a69b1f843b7533181ca04ba991c50708f14916284840aa0df107490185c120dd419e2c281ba90430244833882100ce491479e9323011601049a65323841647f2922c82100ce40d48338091248a082c045804126aa10647cb813d2426413a7cdc13b1f354916048882100ce40d492252578b0617428ddc03723752086998906710424c8c7a492571e8e3cf40f3935302860b243688f4ea4af4a9c7a58f470b6a3cf402e81dd10021e3c3e083850912495a991c09108324c8a9aec58f26894c8e8338821254e3f7482c86d926454d660928a3c9043024441091fca6af4cb49718384a47f04941c2482181224b3406d841920a2409c8198f03247e16a40468820a6ab10647ee5353959204945585351849a06e29a6c13b1e71411e8238090a67710640485331886a0242991c143209d4c762ab9278a5cf00dc2d391bb25ce0e1298cc479262713ec20652fb8912122c82b52f184161772974c27b2345415620e841920a94b360349218a54f01a441f528987d6024a932cd311a6a14127f2c2b3056a3f9292fc7470f1d495e7a786d91ea949561fd9278a0cf419c007925380ca04ba928c5950bb9493607c8744a48b10648265241959610ec562523fa0a2409c0f59032a08f411c82883af2081488e02c824d0b5206e2907c64b0c8641ba833c0650122486490790670db2484c20c8f54a35346a41ad52138db24162833c091241e019490c808b03ba082c909906708323d3c7a3932b1ea61b347aa5067a432419a909c09120ce0e8420c8f4ea0cf4acc833520f80ca4864826841923fb3d248e4c64b1ea146ee1fd926aa373498c91c8616a0cf413c0a48f96a08f0e8c1cc9046a0cb176436886d70cc615f2831c0a5004d41862db9212a0bf417c81c81e72055417e0f78201204941762e181d6a0b7416c82783992089416e1d683a120814136819864b20a1410e1588130a06b17241c9483f8b760e4a22dd1c108b520ce031921690430164410466b876a19aa339c1790ce520b63739256905716a49a846a980be1aa2411c04f26391d0e15a8742902b014c978480d80c24c8a401c3612599200603092e88ff305e491f47f78dce497a3f6c6ef24c91c363869254831b05e40c6419382f2064a0c5c179031506460bc819082cb05440b2415f82a2057a0b0c15102c10dce1af837286eb0d7c1ba437b86be0dea0dec17b037906d60bd81b4870b0d841c241b982f606e20dbc17b036d1c5637487148e371ba438d47178dd21c5a389c6e90e251fae37391ba8dff1b9c37f47198dd21c623d6c3b323711de63d687788fab1fe43ea47cb8ff21fda3d0c7f90f951d2e3d0874a8ebf1e843af473f8fda1cfa3a3c7ed0e8d1f063f687c08ecf1fb43b347c9902a1f223e2c8150f891f4e41987d28f8f20cc3e347e1907e1f823f4c80d10451d8e4168762801320ac004455f9006157a3f3c8010abd139e3f584e68fcb1f9427347e38fce139a3f0c7e109cd1f563f484e68fa71f8c273444d8faa113239fc7d30899002639f80088e8f1d1c004474b8e960022814c5730c1d3f7e2e0838c9f33018497d42cb86ce0b2a7a6c3a926310abe1b382ae9e0b1bcc953418f8b1a063a69ec369249934e63779250903b1bc4929438f80e60e3a3d8c07324451c9e2de924081eb056407a46638de6198a114c18104511c8637887208e4b1bc4392470f8de21c9a0ebc17f03ad07560bf81d487df0da41f7416f82ae05ba0d7c17d035d06b60be81ac835305f40d441ab82fa06aa0e9c17f03a5) (q (ReplayFast.packedGroup 6 0x1f54423415f813a057a18dc69d0e2d057e1b6815f231a10120afc31b013a040c0af52a7a3aa3e5a8cac5bd03a946363e48774a30f171499c47a18f4220e28a5c241224b088c30650eb8ae61832855c1bf04c941c62cc81a89fa701cc90c4f838b264dba79ac1f308353bd62cc8e95808606aa40fc1f326dd1efe1e692a6883700f49cb91e925b109569d790eb08361d6c91491f1271e3f4c07587bf232a09549bf937526e23a5477a901f1e6a011440f47bfa5a6095220dd19526fe4ac212ad071231a09547c187e32296461c20d8209215616d49bf937526e23a5477a9125073e4eb43df8758a6ff3a549d38ef4a6fb03bc013537b8b6a06e27c1cf8321d54ac69ba93ac9f073a5477a937126ea0e5c89280311f0641c42c9901f25623cd29bcd2870709407e946936e9f0744947c1914b1d2a3bd4018918708360e5c9ba937104aa08249d690ab0eb216d43dfc63524ee4d340dc932d070a407c12582b109061efa9bad1871d2a3bd40288055203e4dfc8a551879d2a3bd48c3805526e9461e8c393759f06452a8c3ce951dea4e9c74a8ef5230e0eac2d393ad0eb218d493b937507091efe03587bf026d4dd62418e951dea4dd49bd901f028a4acc7e95375a6e20954036806b2156407c9b9c1251f314d5e017928d27713e0e12a806f1f06463220dd0eb232a3a5477a918d04aa0984855805326e2106c838802f00fa1d6c91492b11e6a4dbc969c587230e16449d052b181a20952933c52d0e49465612a918d072e1f8c9ba914a8fc701bc40b441ba31a3a5477a841b0fc60e5c40b914b0756461c2db85990bb91f8e20d918d0fc6452c7c1c5c124064efc9da47e39d2a3bd43f1938c9c8b11ac9ae47e3a31a106c12a826121564ebc07585b51d2a3bd40299371025e482c24182b126ad1e4e3ae878e87cf014c0bd80310e8a0f9c21387530fc5106e12a806b275d0986036841a84ab465412a8e951dea3e0c0279125006201f43ad91f11c8a098485593af0f26155c2da85a9268a49e48a5918708ba01cc9768f3507f64de23c9c2551d2a3bd47c1804f224a00c403e87590c6a09843c990aaa2d716a49334793a6a243aa12ac2550eb21da474a8ef5224a0ec48b5826121563e0c02780df21d63cd41268281811a031a12ad1251d2a3bd41db918700623e0c027937284a7161c01785a9009e1d6c3ac92290c6a1fe40c8882308264cb4140831b04a6095417787930475465613090ab1d2a07b477a5191a70245fe95885d09c8b3a549c68ef4805b00b41da8f389c870a4c0c5471f8932480a130ce951dea4e7c74a8ef521d607fc38f9071005e09848c38f83009e4dcc3ad9229272e46440a5814522fe3f4c239912525da164c9b78f34903f44943c2c593103d1c7e74a8ef504c2461c7228e4304124ebc9db937c8e0708240d646a7808a1a9a2a0c0490b3e0a8c0d642619d2a3bd487582031f0646342e1804f1c8a390c9de914b00ea4bd4892803100fa1d6c8f892292782480c90b83c322fe4b4c96c8fd3232246543c280eb01de03b4255871f0a8218cc130825f061e1c0c1ac873c8f0b161474a8ef500624d1422e82030f0a41c49dc881f008a3cd29e0ce95231a170c9de914b00ea1734901921707c24efe24c93aea77b449474a8ef5075643ac1018f83009e00c49ddc58500fa4b2c40492b6a773161c9b753b780924e329d7d37b203d4e06015804f00f946369c09187275e46329dad17f1d2a052c77a53b3a3be49e29d8c3f124f14ebe32090eaa75b4dc474a807d1de93d1e022816725da185c22e82911e8e4d129d1c58527554e068c6938122964e8c20b80d922d54eae9a292790896100c3e487e2a7033a5477a938100a24dfc80f5381a7024e8c9c1916b1d2a3bd49d693a727554eb674a8ef5076244929d5d0eb231a4e8c9c1916b00de4dc474a8ef500fa1d6c3ac91f10c6a20a485593ad27563cd29d6d3ad009241c492a9124a75b3914721912524aa41c469ac2091a6920a62d78828a75703449d1d3a31f054ea62419202a7473a5477a93a3274f00c489253a39d2a3bd4875918d009e4dc49b9875b0eb248a431a93a52156108c8a593a30e4e465483886d3272e46429d2c5af10294e5e14a9396a7474dc474a8ef5009e4dcc3ad91f1072e0f24892917f25b24e868c886d323294dce74a8ef500fa052c09f917f203e4b1c9b9914aa73f04fc80f539d80e648929cdc3f12733164c93c53838b764e0a9c4c5af00564e229cbc591032149562c992548bdf0fa42f7539585060b1a9c9d34527231ee43af807ca71f3a540a28ef4a71b05147e9538b80de48929c0d3811fa54e2612b938780fa4e1694781b8a7070f1415753819d2a3bd409c8147203e4b1c8bf537f9d2a3bd4963814b22fd4df60388d34a6f73a5409f8ef4a6f3489c8b553778b92075a9bace951dea4dce1cf9124a6e33a5477a81ff21d54dbe01a822d24e14db601d829303214d8e1ea8043041a4b229a6c05d05664cb279ec49925991f963ec87e49d2b43ac79e918701c23a52982c59f035948b601e839d032248b495b52fb85060d3416351fd89d212aa8f7c561242d4176021808aa0af0cbc8e64f3d9a5e3cf2813c0b7081d3f76033808a9f2f16dc2ee4f518d163c127a7c59903553cf679e914b083203547c14f4b807a164c79c82931e8f1ee43a681909e7b03848b54f3988d2) (ReplayFast.packedGroup 6 0x3712a2ac30905fe50cc135809b0052516ca2a858d0c8e18f43248e2d18fa394470293831bd2015480f83a90db2386aa2dc30905fe50cc13382f7048e140c27884110c7a31f46e2823307fe2a1410486471c5951660a28cd0a8af052c66c54558c7a352aa29c0290a0613e427884ff28a201f402a80510296499467a92c71a7d51460a5813f1a7e33d49638d2b073e34c2a23c0d9180d50ce17b8309048e50cc31e9446a89f0ffc0418a84a88f509ca23544d819a48baa23cc7d0a0613c42088dc507fe2822a19c09b05ee0c24123850302ae13c40218049082218f46e28c7d187a33941ff8233136e50cc0cd943d81fa2bcaa19ca8503d2080c6ba8e2d11bf16f40eb4861828a33321fac497058d026e17b8309048e05640ad83f5013605f4a169433004e237c43082330c7a31f2430c4f10a061044184815705fe31e471e943d04ce35c4127890b013a2182a1ec209286b1904714543181b209aa04dc3f505ee0c24123815905fe056ca23944f284e23aca26826b04ce05fc013943d284e055c42e8c791a8e370404d83fb286a380471480d7286207d461c544da84e50a40ad80cd02b2056ca25817f1106009aa13d44d284e31e2a27c50309e21042a26c22d0466351aa25d44b04a209346ba544b8a0613e427884ff192a093c917544982b60332a23c2f70612091c28184f11b32511c63043f585ee0c24123850309e20fd46cc8c612866511e2088d27046a23ac1ff8d84a86731846cc82f70612091c281815909e2056c0be942d004e10446c281dd06ce0ffc2c580371b12510c4aa927901121ee460d875f2865510e1ce839f1b2a083460d543f9aba093464e542d82b2056ca1f43f587ea0bdc1848247285a05640ad88df045e08cc62c817d004e159c0d581dd288651163248c6ca88708cc1b38c6918ca3174a2180610b6a035c6018031073e4e1aa21c5750ade510618482ff24dd4e1e0ad80cd04964e1aa1fc1ab02fa159c01348df85ee0c2412388dea87b036497748eb82b2056c47588ed004d4bbe97783fd07f23192977cc6d07fe36ca46fc15902b6220c44080268f9f1f3c0ef81f5182d1f3e69181e91825109e21381f703d6348a213cd4303be35b21fac2f70612091ca16815902b60fd40138dc105ee0c241238d7102fa351c0ef8c79045a22e42b8850309e23e0c208877b11d618d41fd8e01084e379490b92270112084a213c15b0b6a018421343f585ee0c24123942d1ae231e430c815b06ce37046f280370b6a01841fa8d47045a164c0ef92710f9e1dea1facd7106ce379403085b51b8200dc2b3815b035607741fa8e29041a30e41cf807d0eb21f3e31a8427a6a206e49778cae87eb07746b883671bca01842da8dc1006e2fe4184814f02ae0bfc1ce8585286e50f491587c1268a49e48dd838507ea112c29287d30f9e109c061824d04ca218404e88dea87b1e3c911864b195e035c70054378b9a085aa16c50302b213c40ad817f004e0d9c2b38411285a31e46e08de5006e50dc6a381ab03ba081c1048c391c520edca1dc055277550e68bf807ca86f370401b85670b8608b447683fb1c0250d4714943103ba07d42ee83d3187150c66e08593045a00dc1b38de51176082c61c839f286150d61b38de51b820e740fb87f911d222ec3c18089259630e4a19c05500f950b62788503082250b411788ed286a50ac2788503082208bc476943505ee17dca198c86a86b08bc17b84f107fe191c6de85f71ba650ce47b86d3094550c602a901ea85b159ca16823311da0ffc69581ab041250be3238dbca85b31640d582092857191c63a542982b2056c46f88dd004d509e1178c588fdb144419987eca84b02740b25423885e02740b2918d080550862cd8476a83f1bd42f58504a83b06040bf826482230444a0dc68b08f9506629186e902a21f4aa04c2a32811505e112826a8d1f0da420542e78cfe1a3c2be423d87c20f642dd9202817702ec0b74239847a0b9c11c54158a46295aa09d1031db20e7c89653d18dce4f42a08c5e707dd503e19c870aa81b112c25c8470a81709cc30f90e6a7d714649f55405862a09c4a0254098b3e06baa03c35104db1acc297872484d309b417e8268a73f4e7c3fb5405843608eaa01c1bf05914f469e886fea8030d340df93ff8492099a8edc5f904f6476a9fec599035d4fee296873106a21c3a3bbc7770e2d4fe61a48266a7ef115c07a53e3865a47ca41ad3e310694fd62ce81aaa75b03dc9d653f38b3a06a29f8c6b50e494fbe2cf859d09454fb610d827304754fae19c91f2a7d346b49df440387ca100a9f3c73727cb1a1438551db867e187429491daa7c71f6423853e1867e1c5a9dfc529277d4f7e18f86690df94f6605793d8a7bb087c1a8826aa7b7065415253d9814e009a9ebc195041d4f5614182a8a7a71a0c9e553d18faa20e29e7c7fd0dfd4f3630e91daa7970cdc39b93c98a161c2a9e3c5f707ca1bfc200c7a108014f161f28400901f203c32641d58b8607529e1d1ad0e314f060e580cb04c94efe30e8718a77b09049dbc59d03594ed619285f10dfd4ebe0ca82a6a75b199415453a787ca109a9d0c06d004d43ae2b290eaa73f20e43e58534a71f01cc90551dba3b61c6295cc5f90fd64ae411b538d8b8a0e323e8c7d108494dfe3138718a6eb03f40b153718606090a969c44f08ed4ac617e8242880b)))) (q (q (ReplayFast.packedGroup 6 0x11042ee546d9932108c6ce546b86120bfc2db85bd0b7636741338d892892516e2118c9892c336145ea8c1b106636441da80290022004c002859518c2363493a83fb28b625842f2866b8afa183432a86f70cee36842c7866a92c336446c2835f0b2a13c418284ff1b3a36a436986cd1b4211dc3318da50b1e119c96c86570afa16ac4b087af0bbe1d02a2dcbd501c60c2417f815b0b6e16f4a1ec26701992f569b681dd000a2f54a19c8331b212f566c280411992318427884ff096611a423c94331b1a49d41fd83ad010a2f52a19c4b30b2a13e427f83d30bba16ec2dc8d891b4a129c1cd848717ad4db66c28029000a165418482f710663644a1985e5287a306c02180410482349c66486110b2611a41f8837b0f721d349b6543d906650f2a23c46915a151160a58c1aa86720cca198c1b287b052c6c85435828e3322a19c8331b223614002859509e213fc0208cc908f211a4a1983d3286a4bc62de92f0a86b367418482ff1ab2099c06b8c9904ae020c54c54339b0a20cc6c88041199211a427f84f108f231846c6927507f6020c5684e3d8bca41942ee4b1d8db21c2a04dc2b5153d0016002809b1b0920ce36c8da8813700146308d99013620cc11a8b1d1a4d20ce002809b10662c760218049183626de0a28cc8906713c42818411000a31846cc83ff0b16026c01482f70612091c4198c1b1a4e0ffc2c581f9031e2a143c18219245649e41cb839f244a3622419cd2702ae26dc0148041199203f40ab81930f0648aca1e837a800b026c17b8309048e140c278800518f210446e08b1d1872010ca138833010a379471e8caf01ae38041fd8399162938f60708de508323802419c00501362c7461c8833010a205a419c0051c7a50d4002809b163a30e40218d471b8231e4419802925fa50ca419c30905fe07740ef81f71ae238a42de81d7079a20cc13554339f061e0c915925525df03847004b1d800a026c6e0802918f22c746a380490b192c861e18816963b07d47c1878325962c847148b1d1bca01541cf807c964307d47c1878325960edc9c0807d0c8232bc0298e3d2892098c6b84b1d83ea3e0c3c1922b25964bf49c09255195e4e0c700458d828a3382016c1471c2d001604d82f70612091ca1980051642163404284ff09e2010423c8503082200b411992ef07fe2c74a238cd9288a205c668544782ae50f607f89b6a5df13fc278804108f208cc6dc80e125de2c542628b1c8b1b0bdc184824701360014016858d07fe30822c6c0052866026c17b8309048e00b4590942b287a205c6128c2f046600a4a22945b0b1a1dfc3b2944728bb023405154458a0613c41cd8411162950f61cb809b000a0bdc1848247005a50ac06c8c0723f23082a15c64918512c8600282f70612091c04d802d0466140c2788b2107fe10445044b2185ee0c24123809b286600145908c208b1b163440f4b21805a140c2788411164203840208ccd04664bbc6434b2189e2140c2088041008608cc1ff8c871642192466a4b2187fe13c4281841105ee0c141e88817162a33441ce8cdd0dae0ab45904c8782ae26dc020804305ee0c14152943c805b300c0218041284e191c63a802d0da6321a016cc5118b2319417b84f1060a13fc64082ad08fe5172002c005285600140168c69244e5112016c0050136191c63a81ff005a0ea463886d9190d00b6014864718ea015403e875b23e248a40168c590b1a51aa016c02900923194628858b005a391463886d7190151aea13927118b1518e02a815b019a098c62e942f83d221862da9386800b50cc04d8029000a2184a17805528c6191c655944904c635b40f485b5270e51961cf8dbca8c7191c6de839f23f150bea1786471bc150be2e09217072e50bc06c8647195550be8fc942e9aab0e5c1de87e31bc1218600286490c8e37f2002d433013600a4430858d03ea35540028055203e0e7ca28c3a51b65001603c8029000a0e5c07187e328c900160fa858d26de1dfc3b28233203e001497780a29aab21840fa858d26de1e0c9659433013600a40ad92271aaa407c9c0805500a63284a288d609aab0bdc6aa82330612091ca32839f28c551a60a28cd8a8c7372427882f7094606142818305054e0a54a31841115e55196a2794618db237d2a27cddd076a36ba6aac6d30dae052c71248618466026c17b8309048e140c278944f1aaa5184024819b08222c84a3283ff10c151960ab89b715e603f466685db0dae2c541da8cd8964313c4281841105ee055c27f84a308fe519457989b716422c74a33c669020633a2a32c3ff1b92333414b94638bee2beaa30c079041d514e9c892789aab513c119807905ee0c2412394530f9e51843698d54a8c3140c17b84f109462a342fb84111509514e04d82f70612091c28184f1009241c4208823305ee0c140ff9460a89f08cca19809b05ee0c24123850309e20c140ff944f28a60124838841128c30aa454286d307fe374aa29c26119260234a29544fa8660824a27945582b6514613180cca89f08cc04d802919260234a27804f03fe00a4a28807ca8a707fc119802928a6513e3ad876301460ffc69551f987fe47e2a19d44f03fe0c2417f943304d618f4a2a545f81aa09aaa2ec46b05322bd2a2ac0d51879513e184809b05ee091ca2a863d289d516e61080431a55513e28184f118fa30f41198411289e) (q (ReplayFast.packedGroup 6 0x34fc9d194832642021c9bc802b000a080c35e9469164245fc2d085c31ac2014c9c3807d19421d6431a8822a2ff16142f28631269237c42d2917f00564e0403e8ca100a6098c6b054699caa4c8469f93a302b605640be8ddd06ce009c02494688d7b17942ce817d09f20bfca448ddd06ce17042be92030c5a1af43925489964237d2a41cdb9164236ba9d1d321010e395470493790056080c02a807d259620249d18db9256e160c6e486d51ba54e8e99080871caa38249bc8203005650ea9bcc087040600142f88c7118ca00c4a418c7d16424e8c63485a700aa4de29d1c03108562c849d18c689a7f382421580872642080c72a80050be2190469f8c7118b231f40178b2118d2169c02a807d0eb249dc72e8c65274701545f58203029e01f4292875b28c647c4626841f274534fe04386411c124c841018e55005634fca4785a700aa4d5c03e92cb101234aca43c5850ba134fe04382030a0613e427884ff1a7e2c846a59357009e03649174d3fa91a34fa704c0871c12192c6364e09810e4c84101802b1c12192c6ec943b1b65382628184f129221034002859d264200ac04382031caa0d9ca4a85e50c1a525ca43875b23e252243258db31c1e39143808e08a933092ca2454978c9637e2a4ac0870c9619047025491810e4c841018e552922523ca4a93b90c8252343c192cb0c96521c7025495810e192c04854938fc6038aa48c02b0406056c2d3805526ae024420b84191a96324c9c380cd04c6348aa47c2030b9a140c27c84f109fe49949ab864100a6013c6f48d6119420864130548d84064d5c3208053009e386c6b494551951522e6668137027233faa44c15902b605f4013804919aa46ec666548780564e0403e805300a204dc67b9455191d4c869909485987a520e3208086a90303646145321810e08040028c49184239546178c03010e51142f2815b164230942d3947b188a4c84a4180cd180e016ca405483a902018402d8c1704c6301aa40c15910060e14607947f890604ba990c0370b0a1ef43e091f12452202493c947726960fc46098c410b3a4c82a3dc5bf269151e6392862ca8ef07dc9dc54458c9630a272ace550296308272ac0871caa001299ed33d0b8616fc6be533d9c9a171c6ba4e5d80aa0e1272cc15902ae012408a4e558b0a05640ab82011caa17441bc880723e248a40a58c03181600dc7c1934525b2304c22e8c4100920a8c08d4e558b42168c2d28e550296394272ac14b1879394662293491891196e32d8e491caa4d2472c465b8b36196c726933d1cb9196e2cd865b0d8e39446c088c58bca4a4a335cdf11bea1b1c6f64087810e51143358d95010e318418482f7118a51e40be817f0482349c6ac8211006a161c0fd85a928ee174445c8807013a47c493c8d84a8f319ac6ca8087118a51e4259815902b6009c1b3947b28fb03841eb547b9b0a19ac6ca8087118a318428184f101c2363420683fb12a951e602180411b0a349c66481fb1e9551de0ab817d10ae07946934da186ce0f72462c3b31b091d7e2d285d0810f19ac6ca875f010e081460d80431189021e3358d95010e368460d9475876e3612a21c56b0c2136866c283af01c2363209bc159093204ba043c66b1b2a1d7c9b6802918c2140c0ab84f1026e010c02080e11b0a349c6648d8d081a46ec1fd87b90e9a064407e89ab010e275209bc66b1b2a1d7c0148d9118c2306c09b8da100f94db62c28d84a3c306841204da1a59620243ad91f11b0a16148dd8d8d0ba2168c2d38d9d1642362209bc15900aa014c0288d891ab233ec2e487b1093204dc1608d851b1a36941fd85a523c123160fd8d268ebf056c0ac8d91118a009c1b38d891b4219ac6ca8d85073a038460d80550b0a318401b936d08ba4d143dc875f2867081403e536d9b224db46d048cb82b2055c08a48c59b4236143358d9518c20c2417b817d048223141db80e1183523166ca817d1a4e05fc6ac81e502ae038410988c51172215c04e844111954db60ac815701c2306c0a2811519913686002815b02b2368401385690aee0bdc184817d264b09049924da19b1a19ac6ca8c61000a140c18482f709e20d9c2b385751b0a10346c491bb075e169c3da91f11032201c308860d1b52090437b87011b424db40ee9256a6db36142c28567035a0a4433686cf0cae3692335cc61000a140c0ac84f102b619ac9b680271b0a510c6c6840d07f650cc6c285750b2a13c427f84b31b5218343808da108ee119c4b1544382b60564335936d004e20cc00294431b220384a22544386ce36246c285750b2a0c2417b82ff09e20c141e785dd0dae1b64368870b1b4a183c120872728863564162946b856a24ba9b6c0050b2a0c2417b84f102fa15dc120936d1b22183c58ec6d7163950d62068610a6db19ac002817f1ab205f469382f7061209042bb859502b2055c17f84f1060a183c9b6870b0d921a0c34282c51b4a046c15a8cc90526243a9b6cd85096605f469382f709e20c1427f86d31b4211dc1538467052a246a992d2750c212f5615a890e92c30e5c2ee483382b2056c992466b800a165418482f7002600449b681dd17aa306c4198d9112c251ac335856b0c22090402494348cd7306c6c28d9128d616542ee83c50cd636242f2947381b251b2a38c3b50eb61d648f8927726023d346d086c91b4951ae2ca946b28df) (ReplayFast.packedGroup 6 0x46c18482ff286219cca24811b0bbe021c913819b03fe512c0af419b82b20bdc27c82ff060a13fc2de920d06b61b3436c946a82bf177c0af84410886489c0cd8915253e083c54a419b82b2055c27f815b02fa245494f8907137a2d5454a80270336012459c920501fa2d4c2618cd8922b0bdc17f86d906b519ce0af8157088605da0afc5df010e07fc002861309e20bdc339870b02b605642ca86110aea15dc01380290bbe046c21580870be20c240ab82ff060a13fc7268e31009224540cd826708fe3544366873901b20b14a258ae915c62b9c5a58b37169a057c4dd4ae384f62b941678ae295d32ba413d8b489aa30e5c1e783c5289235443ad91f1196e4e8ca04c14b1b7132de6f68e49084632da9d1ce4526023362726c2f7060a19cc153800502b605642ca86110aea15dc013804b0c2613c40ab84ff252211dc08b4d5180fa01540a58ddc8ce70bfc33980050c261c0417b8157088a0d6c0bb4cbb990a37345908d508ce70014309870102b605642ca86110aea15dc01380290ad6055c2ee86d703ba1b2434286830ce638c408b804a8ce7177c08d808701b219cc7268d75196616cc33346739b0216bc65d8667809e20543c792cb244e4a7c03e45df810e046c0028595180619cc309860f0bbe15ac0ad81590aee15d401386670da6312259dd2690145199e6108c3d06120bfc59d8667180e09ac12893a28ccf0fc49c18c250b5a199c10489148ccf31042c7803706be0bdc1828c13054e05e41168295103e2bec3bd87830e8248ac333837aa747310417b830503ae082460982a7045a0a545714b3b984231042c78c3d06120bdc17f84f1060a13fc60b8267049e5124603805927460124605847f05522cea9d1cc1718261f3c9b787ab105119ce6108c3d06120bfc3398e3104ce38c460b824f18921c040be8c2105ee13c427f8c410e1624549d180490336302c23f8b3b88d60a5c59d53a382b2056c013942904f61ce4481491585ee0c148388915285938c617b8305041241c4a168685122b01241544673987a304c0f98595182624541f886110bbe164c11681790dee00dc1af82f7060a3e0c3bd8c490e0238c462082a70e820a542d68673184a0db41e28af09c631c0462086570d9a311248ac593103e164c11680370efe1e0c3b2922b28ba49e46039383184a4a441cd8c2e823700142f2811b1c62245294fd44f07520e7c6dc529185ee13c458e5287805e00ac62c517f8c5a1cac9f84e318b2a183c2db82f709f20bfc278862d0e561c2c3648724964307d47c14915800a046c35e808718ea30d46de802b03fe24546a18f830b261e0c9658b21203e4e040298cab28aa35b2590c397073e205c6f04915986a07fc8bf89150b4217042e192911ada01f43ac938713bd24562ce930d03fe2c8448a804f28aa32aa48ac59d261a0fc42f2860f03fe36f427c82ff00fa1d6c8f892790b1e38c43808e3919ba1c14709862d122a1c9271cc04928112c866b6844100a6205c03e8de10eb203642da89df8c6a2054655411b800a1af4043830905ee09044ef811b18ea07fc8bf8b2100564a1c2df93491c714a1e709859d02fa179427c82ff060a13fc71a8e211bc20d9c2e088170afa18b433187250e0211043064e2180aa4a1c7a64b219b7a16745908de10056388471a81ff0b6201540ac807d0eb249dc4018e5d28fe343a710cb211bc2015401585e5122b0bdc27886cf0d9638c4385858f0c1a07fc1f894528237277c35e82f7061209048bf811b1c421b4448a4e21a44e00142f2808709f20bfc5c587250db216dc6388ddd1c4200ac02a85b103fe01f43ac86350ed24a7c0dc8d69041209841408ca8971716dc316411b8b6e1af400285e522fe13e417f84b3122a51e427f84b30b6e0bdc1848241000a16740be85e509e20c1436984770cc615f431680130da616dc00282f7061209042ce85e50e56046c30649158b6e1af400285e505ee0c24120859d22fe056c0ac817d09e213fc36686c908ee1c2c3068b8b004e046e08d91c528dd046e0ac8157035a046c2ed895712ba2454a33886e971716dc0be80132635277e04386bd000a0bdc184824122fe056c0ac817d09e213fc6108c35244e4e8c6179461004e01240d08c0b08f211a4a428c2f184a055c27c84ff188a129c2438b8b01fa277aa30d3a3244e16dca308c1704121edca3d94858d9a3122a3dc15909f20bfc18284ff28d7129ca34c12f058d51869d18c2f184a13e427f946128d23114253848703ce2342a34cc2f184213c427f86c908ee31040f38467119d51869d18c2f03ba4cac622947b18914e8e2db859d02fa179417f830509fe0f3c36885dd0e4e3114162906528d6305a8bfc397102e45fc6128c21186a0e6c61793218db231228bfd17f073e0ed46f094611bb945fe6d78dbd075236e436c8dd28d7b1af48bf9321072e205c9bc83bf076e0eaca415379984a0e746105321a2fe1af41cb932118520e8ca498c24a6431af48bf8397077a0eaca498dd8a42348441db83bd1b65484661483af184145fe35e8087290a0edc72ac6411b89382618482ff02b6033490882ae8d7b021c72a9321040638249bc802b0d7a45fc69f85a700aa01f496588090c82521c6e2517f8d7a021c72a8e0922fe021c18482ff02b60f0c90b85c904ce0334a258a1aa2ff190470d4d3f8c8237a235ece551c12))) (q (ReplayFast.packedGroup 6 0x22fa4a9c15b02b205f40ab81ff150a26ac46680270092068466880fd154923fe02a8503023613c420680970056021c35e815f08be00140ff807d082e1d6c3b1945d11fe22fe104817d02b2056c45f9335032e009c2ed895491ff140c08d84f1081a057c56283d9086e137456a48bf8a060c2427c82ff09e213fc0ad82672899025e45f87590c6a1d6c043822d045600ac08d80050d7a057c22f81ff12a623fc20b80971533352c4ead2752669025e20b836123e208ac015850302ae13e427884ff081a4cd46e292790aae156c2c78e49083238e49178ce5270e35d4104809691ff47c4116822b0a06055c2788d31081a36bc99a835f24f237a42ad858f105237b46b08e390412334404bc9ab012e23fa4a9c08702361af40af895308bd22fe043822d0456046c35e815f08be22fc4a9c05500a635846988209285a0124a2c48bf810e00ac54c445f8a0605640ab84f102b631d461a8dfd1bc200ac1d2836100aa117c45f822d1a8605f420683db1b7a27544a98955012e009c0248cdd11fe1d6c54cc1ff00f923fe8f8874501f60dd245fcc75186a37f46f0845f074a140c0ac815709e2056c45f8d4302fa10341ed89d5162a255401380490342337407e8b7a917f117c02a83a50056056c0fa841700fa407c716875b0aae1d8ca2e8cab270e03341318d6c88bf0fec6de415f810e1af408d845f186a057c6de815b02b20d9c0bf8027005231d46fe86671a860124382c14519b9199e1d888bf1641117e0af811b000a0c2417b859508be179433382092649199e2ca83670bca4a4c28184f1060a13fc41286af081a198c33b860c88bf4bf422f45ab82ae05da22fc45f244a0f2408d85ab029637e22d5c45f244a0f24043814b0c86386a22fd22502be30f46108c49079230bc0ad815906ce05fc01380290bb61b34369882523fe311462082b1090616ac22f415f91fe046c3338c291806057c2dd80050b2a0d9c281815909e213fc0ad8a990bca2a740be8027081a308402487050c220fec60583c9032e30bc23c9446953b00140af8a990bca046c2ca850306120bdc278824128692a66333811b1852021c4dec643187923fe3338c1703ce021a333c08703fe021c08d815f0b7600142ca83670a060c2417b84f10cce317402988ff081a066c632807d0eb61d648f88635105231f42f287050c2218341e4824118e205f496c857d0cee3202481c07d251e20a247fc667023631b41d88c648ccf057c97e866691f738141d88dc48e0b00142ca830902b20bdc0ad85e50c221774120819702fa009a333c0870236057c2dd80050b2a0d9c281830905ee13c418284ff081a199c2f286110c1a09040be857d0cee198c366870a8ccf00ac1b3815902b6199c0be8027009223ec029807d0eb61d648f88635105238146e28ce507f61c1497f8e1a91f7199c0ad815906ce05f40138049198a04e40a38cf7258e35a2333c02b0cce35946ae8d231f0622fe8f492548ccf00ac029807d0eb61d6491486351052352c7c18dc48cbf35946ae8d2307f608b458a415f82361af40438c75186a37f46b68dbd00a607a401583fb076201f43ad875923e218d493c8557102a06e4a4c8caa82371af4043811b02be31d47168c35005622fc32f86671ada07a402988290f121e3c91492cb00fa0e5c7048cab11f620cc0248dbd1642350a333c36702b2056c0bf85c9004e01246de8d4303ea3e0c3c192cb0cce23ee97a93808cbf021c35e815f186a22fc184811b05fe23ec704826b11fe31d46558e2d19ba36f4481865f1ad9240e1af808d009e00ac0bd938910520ed43c48e130e8a0e3c0738d0e91ff07740f493771ad923ee66e83c3028e384a45fc6bd02be378435e815f023638b4211866781b232aa0afc11b010e001418482f705fe16540af82410cce300c61e88bf1206309447d820904ce108ca248c0691f730f42d68c21006e0c2417f85dd079e108c6178c072892099c3db82b111f6521462248fb8bba0e5c243845f188215040a48c0a917f30f418482ff0b7a16ec2dc8833182e099c024824f2642302c6228c25184213e427884ff185e129c23c8469090e2d62333c2f70612057c12080050b2a046c04382ff01b209ac47f8667079e23ec39385dd289616ec5738a948ccf021c06c830902360bfc135819b0a0613e427884ff117e16842de85bb0b72512c57289bd0e5207a43338a9d0c3a48ba45fc8ff010e0364184811b05fe09ac0ad815905ee057c120819b02fa00142ca815709e213fc48189bd03ae512c45f80270342012423c8ae503d2014c4d28a8f00fa2a643ac81030c6a33949d28c8a917f512c45f8ae783d22b966ba8d6115c7108c64a49bd8236036447f808706120bfc135815b02b20bdc0af824102fa065c1048027289626ee2ed8906920705f40ac815b06ce0f1448148ff82b6056417b830902be09040be80050b2a0e5c47f929f06ce16ec481c027032e177247fc11b010e036417b830902be090400283970e4e512c17f826b0b2a0c1447d85dd0b7220cc36c82c503420d6c0ff8a93151e0b3c54848fb85ee0c240af82410236021c06c872728960bfc135817d02b20c140ad8197032a009c47d86d90da20d6c1628903059e23fa48ac267289119ce2ca82f709e217742b586d70db21c2c30645df98ca31a4638930125d632043648c84833700ac0188c6482bf) (q (ReplayFast.packedGroup 6 0x49dc3d9931d070921864308423187921862e18c03183622fc43048eb9836079c061809703620bfc1848265183609342da804d26a21e3c21187c1187a22fc9758c450c661c7462448bf89660df46018c1b06120bdc27c84ff074e0dfc61a85b70c664c241238c3904662bac43fc6b3094d21866108833a61247e461c46bd807a164c4858f8282bf154c3854097810e038404b4087812e001428184f102be103441985c3117e021c6fe820b11d61eda043c09702be05fc043815902b623fc35e8043004e080443f46bd917e021c41988ff012e36cc00285e50a0613c4206830905ee13fc1208861012207dc35e8a8500820214541836d0c222a1c2cd847e91ff025c0af817f000a20cc2f2850309e21034184815905ee056c10382410106009c2b38610917f025c0af817f010e05640ad88bf11fe0774105820716420d9c4a94b218c9636f46a18de107f600dc116859324e20e64485d1e924f124261d183af1b5d23fe043864b000a057c28184f1012e05fc20688330b861edc4758261010e22fc184815905ee056c6de83fb11fe0d9c0138043008209046a18cdd045a321a47fccab08323782475c5c30bca13e417f88fe917f057c41985c3000a179428184f1081a13e417f88bf0f6e23ac63a88ff8b2a45fc30648eb810e057c41988bf04c2313404b817f02b2056c475804311fd23ae0bf8c65075e31340ac815b11d623fe0138367083231a2475cc5903ee01046288c5905ee0c141528293010a2a8a45fc09702be021c10589089177190463e48338a06025c0af84f102fe103441982f70612081c120800501062c82419c8eb010e20cc70286411bf920ce04b815f06120bfc45f8043106622ea45fc087012e057c475890b0a0613c40bf840d000a0c2417b8241164222fc2e48085242d22fe28184f1081a23fc45f83fb010a2c541cc83af1bc122fe45f8dae964305640ad8027153b159c2ba8610921708ac54e890b10c12a76021942c92172424116920e9213192c63a48eb812e057c18482ff041616f445dd45f03ad2186636822d0121217e54e8c6482bf21840af44278a0613e427884ff18d208b4932415f8612242c0af8087000a0bfc1328b21084e512c22f865f10be51dc3c1922b237650fa42fccab049a35b232fcd23049a324a22fc5e5260d109e59082ff0612099417b890b0482055c21388dd10be027493a8908884f057c0438b2105fe0c2413288bb05ee242c12080970a060564278815b081a197c22f8397004e23ac2138b39045a34ac1d78d429673020c53f48eb8a0613e427884ff11d648945a4465f82be021c59082ff0612099445d82f71216090404b850302b213e427884ff02b6103422f80271672109c32f83cd16932d246b0465f884e140c27c84f109fe489432f8b4983be499259cc08501062a52590c2ff0612099445d890b02be025c0438c6918ba313462c81df049a2c8259bc72b0e152c861b3815902b623ac4198027242e022445e48eb8a0613c4206808501062a542168a969177057c43088eb1175254e041802691d70c24430850305ee242c120815f012e021c2788b21081a254c1fd88eb166e08b40428b1491d723ac1168b378832324a590c39912a52ba61cc8dbc922b0c2417f8914953b08b4695490b82be025c04380050a060c240ac82ff09e2056c0be8043081a20cc013845f10c2099445d890b2612512a485c90b07f6254e20c8c9c91771064626486181aa025a22fc367012e021c6348daf07f603541b38d6106120bfc1328ca1049a242a0afc09702b2056c0af8dd906ce117c0be8043004d117e6b28c6d012e021c18482f705fe0904048822d03be03541328ca5049a29fc041942882bf359404b808702be079c6368097010e117c00246bd82b2056c45c88bb004d117e2da806102b6033465293510f12108c9148e050bca18c42db88331bfa010c9dc809082bf0c2417f811b81aa099204bc30905fe056c08d886112a6046c04b8c2902be376402a819b010e31b40ff845f01222a7435e4ae7852a2a0235ed01f0b2636ca22fc08702361af40af845f012e30a46ec819b03fe16f44308e050b5a01541048db30f6e0e7c03e875924ee39742418ae708ea341c20a86d11bf12b9e0ac82ff060a51a2430c11b012e30a404381ff15ce00142f280870d7a046c0af845f0b6e18c404b8c291bb201540cd830905fe2ba413288611ac92ba600285e5010e1af408d815f08be16dc318826301c52b9e08d815f012e37646148a9d873e36ca4eacdaf00aa105c20c8dc5193a17942db863104c650bc6ae40978862025a47fc8ff18d1025e00280870d7a046c0af845f0a0613c404b89d5182610344de85b702fa16542f2862d0c1a0c1427f843718921c049a4872d0cc625a42be49d585ee0c240c28241012e021c00286bd0236057c22f89d5184a2a6620b8c3c92a750f407146678b2a199a04bc15f012e0e941d88dae8ccf1794948860e812f057c04b866718d123fe20b8c7c8ccf021c0cd864318fa1064a318c4c812f021c35e811b02be117c002850306120bdc278802b012e06143338241081a36bc99a88bf882e371204bc08702361af40af845f000a140c18482f709f213c427f80970482499420b8a98812f025c01580870236001435e815f08be140c278840d11fe254c0ee82091ac2014c03e875b0eb21d8c31a945d1052) (ReplayFast.packedGroup 6 0x10860028e0118f210840698cae884337045758397000a2fe40a7841f80aa00c403e875b0eb2108420f91f124ee4eac72e4b4d828e33825a4c14b1c2d2bae5758dc09673080c6cc4aeb95d6366459c8067187207fc5758b3900ce30e40188d9900ea37945a4804d00160c2417b815702b601f43ad91f124522d342ab85a724f238a41f887271a8e090c93880c1284d2d365758b3900ea37945a48067187200c4026807d0eb249dc0388d13000a380428184f1082a385c2a784471697037c2084b399b322d24575804d1ae22ce461c803103d22d346f285b516960014700811f01b201da5a6cd991ae22ce461c81e900622d24575804d000a38040378caf049a01f43ac80df26d6023463c4b4b9a2601ac657879310292d2659c8c39073e379404fcaeb00e6027a59cc00525dd2bae0028e0112a7037c04b458d82b2056c0bf8075004d00165758d471b8210ac27885030816254c657800518f2055c0ad8b4918720ec40278b39164208ac06080450b192d2618482f702ae056c01f824301812ce657581f91a8d2c862c9803d251a49c2575c00518f205640ad817d008e2ce46b88b4b1642009c6e083671bca01842da8d9915d6033c61c803103d24e1a575c00518f2056c0238159164205f4013836715d63792590cb2100e601a45a44b4b969a2d2c61c4b4d96aa01a45a64b55800a31e4023817d02b2056c0138367169b37041cc8de496970ec46e04b399672019c0388b499a2604fc61c4b39800a31e4023817d02b2056c0138367164337944a98aeb883232ba4a9c00501a231e2002c95318722bac6578095000a01ac04f495395d632bc04a895295d702545758c3908323794034800495d7030c215809500f2038a4dfc1411a2526f6065809692a7018c002490b874a355247fc049285923ae2e283929197363470288291ac922fe19286fe90c3363420b8d88906736541d58d888f4f0edc1df8db88edb039c20e8745883237a2354c07526ed19563cb87a681cf140c27c84f109fe32949178417194102862a78176813f04fc68940039836000c603809f01b250ac61c409f8142025c0018c0700de01b460b806b18360c2417f80e7187a099c1279485013d039e05080970006039c603455ba6920472073c5b701cd07562ca801900360c1427f85b71c79039e2f280cb0c6102860018c07183630d43259480813f303c60b8c2509f20bfc18284ff188a0b34258849105762d0a001cc1b012e000c612807500e60bfc061830904ca305c126809f181e305c17f83050586079c1598a90813f306c04b8003184a01d417f80c30612099403984f909fe027c2dd80e71872038c1e2863d187a3124319838d0e3a0282073c003184a027c2dd8c1b012e01d417f80c30612099407383c5261205364de8c2881cf027c0018c25012e01cc2dd84f909fe0e3462486cd01431b64255409f812e000c6128075042d000e050809f1836000c1288c3d0b86092c4308c2f1806039c1048c3506fa30849bc883281cf300c60d850306120bdc27883050482304c116821918421b5c3338c41054e30e4208829507fe2bca050cc1b18060c2417b80a10482304c11681f313cd028604f8c1b0006094461e824b03aa028461a82b10b86025c0388c0f06fa300c00d8c2126f247e461c85e50b3a18bc94987110caa1afc3548c448143025c038800b00360c2417b8f4f117e091a001cc03184200dc04b8c1b18062184617809f00e2303c0a681c10612030c17f826b0e8a01340e780190016006c050844100050286610854f088e0e5c1e791f9186a30e42c285e501ce1dec3d794770142304c22e859d119618340d68c0b05ce391462040e7a4ee200c72840039842025c60d8c0306fa2184617809f00e2303c0a681c10e8a01340018361011a002c28184f107e2104407388eb28ba1d84004855b02f249e43b68c1291d708ac48540e78f5e1ecc004876502f2028c609822b27e9000e2a7808d009a002c00180e71816232c239845d184231042c780a126d61eba3b6c72726f230d23a2c0c301c5053606180e310c230bc04b809f00e2303c6018c1b084630f42e1814d0276302a0a6c54f0016232c239845d1842310401b858f01421ecc3b29309187208cc07cc3ff28b90286610934506f60e5c1f88446813f2184617837d06c2300c04680c31836025c026800b0612055c17f8c1704ca01dc0bd85b5049a047c071842b0a9e10842118c3d0c6623ac09882b1037a1e248f8814d06fe027c60588cb08e611746108c41006e4d7204fc76300661d1407c809f014208ac119822d07e230e4609859d261905364df8b5d0a6e1fcc3b6814d00664932475c1570a9e05dc27c82ff09361ccc3924861812e23ac60b8071181e122425984f909fe0df42548c0318360c2417b88610496094461e88ff0b864c2245fc5e505fe0c142ca92930d5e0b1a430c09711d6305c0388c0f096613e427f837d0952218445f84891806306c18482f711ff091c61c8233141922fe18480c305fe09ac04b81c100e2300c60d804d001623fc45f890b845a4fd460948bf98420e6c6078489096613e427f837d09522c6445f933507b923fe18480c305fe09ac2f28097039e07040388c0f0912300c02680190016006c17b84f1060a13fc11582410b3a4a4c0d688bf0c1a0b9c33193490e1522fe1f88c21006e0e6ca2e87610eca))))) (q (q (q (ReplayFast.packedGroup 6 0x25c026802d11761e3c965819b00f922ee0168b55083e242c4de80050bca025c035806d013e22ec6b08d0325a237c245dc097083e01ac036804d005a22ec015807d0eb249dc4d2864b1aca341c4068e0c934b33ec4018da49217242c6fe83ab1bb122ee63a8c5518ba32141d5880c8cb700ac53f4427a47e3e6220fcb55083e109c32d8de08ec713e417f830509fe198c38087248cb732846c4802d18d200144d293810eb218d49118d610eb61d8c015808d0b3a025c00c800b00360c1427f8d3f0bca170c94986310c5a07040d681ab0456028c1f8860d17d637d2213c005083e16745aa8097009a00b421383ab117601c453f802b00fa1d6c3ac92cb23e21d8c93b8809189a326432d86411965196e0388c8f0c32196a626c09700e200142ce80190016006c18284ff011a108c32d8d170bca170c94986310c5a07040d681ab0456028c1f8860d1a3e2fae173871d0cc5196e02688030cb606c499e80051b8a37349a48dd28cb706c42d3801b0b0a49e41f8933d005a001492b865a94ff04fc62a48bb833601e404b80770b4e0eac026802d00fa1d6431a9277070a120c45d8a7f192922ee1d585a7012e0134016807d0eb249dc1c284832596202431a875b23e20bfc184826500f201dc45d8d5914ff410c7cc48bb805a0eac00284f905fe488c57285e50c66027c392934b1af21c043068d5d07e220ce2c29278884f025c026802d1b2a31d4655802b14fe01f43ac8635084e343c0388d6d0b6a2052213ccab18ea025c20f8b5500f2047c03b8005001629fc2118e2d0b861794026859d0032006c213822b035607043184427800a1794046802b005a0bdc278807d0eb61d643b192770146200c1f88e350ab6183220fcb55012e0134016830905fe4a549438c4900fa1d6c91484271066092c13281c1083e36546a18c75045a279a20fc097009a00b4943807d0eb21da420f8c930502316220fc097009a00b403e87590ed2107c64c828118c1107e2c3802d0b4e053c9ab864b17d6313420f8c64884f37846c484270ff234c2419c097106601e410981c9009a00b45aa8c4918a231b4549885f26ae22ea636d3090009314604b804d005a4a1c5aa8c4900fa1d6c9148d951a8631d47c18dbc989329fc6f089a5876e36ba419d29516aa00b4419885f134a29fc21389e694ff0eaca3249a5805a2d54419850309f201e4071929502ae13c427f89a518922a4c93249a5934a29fc54a844508820c846284c49812e0134943807d0eb648a442f862104e61fe47164a939926108c6a5485fa8da3622419cb55250e4a5404b804d005a00142f2885f106636546c2807d0b0a1d6c8f892790c620fc42b0930c90bf01e45aa80e3252a00b40ab8c49134a29fc190842710be09ec1cf8a93152a05d42208c519536508c54b4c49a52a09cc4f34c41a8ea365261cc5af105206e4601c25719312d5604b807500f2085c5aa4bf99ada19046ba4b5d80de038a5aacb5d1b2a318404b806f193201d46ac804d005a51d49c48b551b392d7604b82ff00de0c2403a8265005a2d54a2589e896b3480437f4b5585fe025c037830900ea09940028b4d8bca2d262e08630805b00b40024b39840a07fc6ca402d83ba2ce44df802d00062d240ff813f19f52d2601681dd167226fc001809700e207b40ff8d58937f011c4df4b39805a2ce460d81f318252ce60fc81ff1a4d1f3e3e78d591a4e078c60d4aeb80e204ba574c749257d123e2478dfc937f167411f81aa805b00b4032808688430204043402d937e07742108ae901c20f54045806300ce01a40ea80db005a079c5724ae981b6025c0338ae9028633dc0f38cfa95d336440f38d68937f2ba44df8d9503ce35b2574c9bf040207bc6ac49bf80ce021a247cae91bc11086005803f012d0f9e17b84f10c2618442cd870a83fb05640ad85750aee009a043c0e101b6021a04fc5bf0c6100b604b806300d2363464c84191b1100160028e0115d600b46a3809f18720f4c71481fd03ee36620fecaeb000a380404f8c39078e37941e98e291b8200b46a38593072e4cfc57580051c02027c61c83d11c2e37040168d470b2600f41cb815902ae4d1479c845d19c2049e0208114813f37040168d470b262bac1cb80051c02027c6f28127259620245a483cf1c5207f495b4127813e379402a8dc1005a351c01e8aeb072e01f40fa8d98805b2bac0028e01024e010c0248c3919c20f9c6f283c300590f9e093804318722bac1cb80051c020f9c70b83cf1c52169c247875924ee39742418127009233840218c3900160564210448f95d6001470083e71c2e0f3c7148127008630e402a8029072e50ca210c139025e344a1f3c127008630e40248b4c824f2bac0028e01024e38a41e983cf169230e2093caeb000a380427884ff024e30e41e883e708ee39640028e0115d6049c61c83d11c2e0f9c6e083c71bca169c2c2817d072e056417b830502b6338401d8f3906f21ebc0ee9277082a344c03280270ace0aa40d643e795d60014700812718720f4470b83e7029233821f3c15902ae0a8c089412782fa2bac0028e0102b2056c0938de506ce0f0c0138e1700e626fa093cb390b4e37042c28aeb072e10848c8809515d601542d38dc100620d7c1cb800517f2053c657807d012e36643ad875900d601b431a92771a2635c472e86412582123c292812707cd) (ReplayFast.packedGroup 6 0x1d76018874580aa51c403e46738a9e111a32dc39f1b0904de32d81371b220ed46c241378cb60e5c09b807319f600a404f85bb02b2055c09c8cc9022a133c1c6465b826e01bc1b380290b1a3564029809f005a001432d8d91079207546ce8c390f1e26943ae465b826e01cc3a2413786ce00a42c6809f005a00140ac815b012e009c0fe89a51b0a04dc32d8d910ce61d160a08cfa8ddb0fc45aa46739b2236140be8d270b26025c7a58f471991196e6ac82ff060a487496383c91b4a0b3467d82bb125904de2ca83b1076a36346c8840925221832014c00b012e01144db800b012e011409b80290cb651640a2800b012e011467284231915196e005825381a2025a014c09f005216f40058097002600142ca85e504a64a4a014c029026e002c04b80110026001404f85950dda002c6b08d75122a2b8a014c1370016027c01680050362014c32d929f0ce62454a2580290eb218d441481b90b6a37a2014c02900f91c1627c82ff0e5a1c3a339c00b012e004400985950dd9196e0d881370016025c0088013000a027c2ca8079005a196c20f86730ddb17942db857d04a7094c2f2801100261bae17b84f10c5a156e2ad87628ce706c4014800b122a039c02981b100fa1d6431a88290e8a232a20fc00b012e011c20483cf083d196e0058097008e01e41cb82990812107e107867285330a641cf83b11bb10a66a288dae84a7183405e860e826f051404f800b012e011409b9456829f002c912413780164bfa04fc079000a027c09b8c41029e0eac1de83b724221e9c4de8daf04a6002c022948a84a70d9c016800502ae056c2c680c11aba034c115823f0b5232746958815005e1eac3fc414f826e027c6de83b101be37f209bc02d026e36546de803104a635b414c8de1029e16d4029807d0cb6277c3ac414f826e094c6b68053013e01e4002814f083e350a14cc13704a635b4029809f1b2a36f4018802d000a055c0ad8299001601bc0a78cab00fa350c3ad8759047e47c431a80c126a2197e1f8931c85330d9c09b809f02b2056c14c8d43082705f402380268533027c12981371ada00b40298dbd006201f43ad922923e2164c0a79345032201140808cdc84a704dc04f829906ce094c2c64299800a055c0ad8de10532350c11f8047018210246fe80d107cf1064655429980aa053c129c0450e09053e6de8593006200b40ab815b00fa2c843ad822b23e24ec40604137813e01e4002829906ce04dc0148031005e163437541378dda0a6404f8005026e053c129877d029e0d9c1be858d008a36cc66681472905094e09b8e551b09053e00289bd012a00b40a7815702b6002c026807500de030411f8d2b00fa2fd46ae8253193904de3768299013e00b4002830902ae0bfc0ad813707ce002c026806f04ca208c2048b4d018208ac11f807d1642349c32f8412904736344118d6487cf04dc3768299013e00141f3877d90be3594029877c90bf0c2417f8b4d01a609923bec5a90ef9208e652879310451df6016800506120bfc5a6938704c90f9e09b86ed05320d9c04f8079005a0c2417f826707ce35646c68d9d00a61df402280471992084c0a38d91078638246018a948efb0014204802d02b2055c0ad8027018205f41158b211a4d0f9e3be944b07ce013c03e84138eb218d42098bf88efb030c1f3c6410ef904de04f829906ce163402380450b9201d42c286ed005a001409b81451992330466a8641081233942f294551916013c3af8b2119da08ac9a483e68efb140c27c84f109fe48bc0698e048ddb192c376413780162024965807d00a2051465f813728ad1bb604f877d10be011c022802d1a4e36149b68cc901a23264027807d0eb647c491486ed2689217e04f877d10be0a641b3858d005a2fac002875b23e2192c45d485f85320d9c2c6877d013e00b40ab815b018208ac42f87f90f064b2c5f5c07d00a6013c0688c9490bf00140ad8157018208fc3258d268efb192c4d246eb883e34aa14cc09f10be2fac14c8029006200bc325800502ae056c4de80c1047e34aa14cc64b053200b4002877d00aa01f43ad91f10dd60fc441989bc8dd700b402a807d0eb648a48f88005012a055c0ad80c1045608fc3fc86eb1a551df6016800502ae056c6ec840901a60304650822b047e013c698807d0efa1fe253fc04f01a2328214cc0050bca02bc0588047008a025401682990eb601f402a9458853300b4002922914fe333469585870322184414c859b1b9129fe91491f1005a16149a286eb19a234c4376c10103211bae2c2835f005a053c02a85a700fa1d6493b838514fe1bac3768bf102f21d025f5c02d1b1201544d2807d259620249b692b691770fc42048d8d24d6361242fc09f10be22ec69f8095005a053c02a85a700fa1d6c3ac91f124ee0e143208bfb14fe37125aac22b018129fe29285850c9649e41f293aa937b10246d948bb8062395242fc09f1b3a22ec42f49a580623612485c23f018122ee06988608cb7014c0058029270d107e10b89be813f025c20f806d013e196c5fc8d588cb700b404b841f00da027c5aa8c49117601ac32d8097009a00b403e87590c6a104c310809700d6240e09f8d169177025c0268d9518ea35b4716802b1205027e20f80d9000a179404b841f00d601b45aa802d121626f445d8de11ada343c406809f1c6922ee5aa841f1216)) (q (ReplayFast.packedGroup 6 0xc60381d50cce0f120ead2c7181e015c0028c21007a164c1b3802d045602bc938858d0ef6305c31a9351105216cc61e8c4503aa48720a7c0290006053c06f9210829f00a4001809f000a07f461a80d1029e301c00180df1852306c1b3830902b20bfc0ad858d182e09941268905004e07541e2c41d187907f6014800301be0f1204fc02903fa000c06f81fd0052027c1e2d445183507f60fe8086853324246ec839d1b6507f6070809f03fa00b414c83c50c9637621e2c02d03fa027c0708281073a0e8c6d942999b1236341d1828180fe27c204fc09f005230d4070809f1bc200a461a8dfd0502021a0fec42103f90a0603183e683fb027c1ed819b805204de06f800281a70344001409f8052027c1ea9320813f00142ca8029013e16f42ee820b2641027e0028595013e16dc32d86670bba025c11f80a181b6083a04fc029005a0c2417f826701a60284005804d013e018ca25807f13d1027e014802d000a055c0ad8003187a305c4148c21013e1e242049229018208ac11f8c1301cf00f42c99270814300a40028097014200fc20f809e8143001404b8595005207f4948860d08120282069cc1b1b123674069891528b5034e6c48d9d00c6516a050c09701b6027e6128a99185100a60698029253e034c01482990142027a014c0790052025c03780e3013e034c014809700e6028407383b52811039e09f8d0a81430bdc17f86d906b6055c050402981a200141b380290b1a027c18482ff04ca1c740698397013e4e7406980df11f615ec1d8841d1939034e09b8029000a027c016830902b20bfc0ad819b084e034c1b3858d078a4e0c1328b4d28962414013804d01be512c03e87590c6a1da40738c3918ba0a0464a40e78a0613e427884ff18fa0a0491740d3800a027c014819b084e039c09b8595005a36bc069809700360064026807d0eb61d648f886350bbe01b46b088291bd217942db862d0afa18c42ad824b0c1a197c0dc45df81ce001404f8029033636bc0698c69026e109c0168097009a01f43ac87691942177c0468de904a2031a069c02d000a055c0ad840901a60304650823f009e1bb4698419b8e06039c002809f033619ac3758d31005200b46d78a7f0dd919ae0738703033600a4002802d02ae056c6b080530e8a08fc6d780c100620fc403e875b0eb247c431a92792542163c33547458e06039c6b08053026e066c002809f005a34c4017807d0eb218d44148de90bca16dc06894408ddb00bc03e875b23e2055c0ad8b210dda4e62381c19b01a20d9c014858d0e06014c0278c948e070bfc1b380290b1a0c24132813702b605643a2802702fa07f40cd809f0b7600b431887028e8b066c04f800506ce00a42c68137005a0c240ab82ff02b60134039806f04ca1c74a258703047e03041f8875d006201f43ad875923e218d493c87450aae1b4c0dc8d808ebb04fc67f4745806249e42ab858f037235e238ec5bb26111c0e38186431b66232c01887928e07055c0ad8d4b1b8a00bc590807d04561d6c06091f12735066e073809703363764039857b827e341a0cdc09700f22d7404b80e7026e027c002865b0c8637a2073c0e70336039c01780311a56001401480e70062055c0ad823f018226f420c80d11939109e017803102ae056c0cd8d2b0812242a073c055005200b4002815702b6109c2bd80e70812034c060822b047e2a4c5908c9d08463712073c57b084e0df406880e70eda108c70246eb841226fa2bdc427000a027c2ca85e50af6183405b860e8af7027c2db80050bca109c02a81370052165403c802d0612055c17f815b0af619cc03e875b23e218c406882650e06030471883f108121bac9cc871c8dd700142ca85e50b6e19cc1be86ea8e070014213822b047e037c09b809f00f21c0c38ecc930832202a381c055005a0df40028b210dd727546d9467380364a722bdc5b70bca15e42bd86ea8ab7179417b84f10ab5109e04b8005013e00a421385df00d601b42db85e500aa00b403e875924ee18d4318862d04964dec67b88031afa1c746c045df8b6e179418482ff24de025c00c85950b6e006c2f2857d060a13fc2ef86630cf619dc38192950c1d177e00c85950b6e006c2f2931a884f109c02a802d00fa1d6431a8097026e027c2ef867300e21d142d689028e8b015403e875924ee140c27c84f109fe0e143a2922f1a2e10642448e05079e386a3a2c4170846329464783cf091232a22efc05500fa1d6493b8635012e01b403585df070a1d1420b88291aca33dc1e784891ad11d1602a807d0eb249dc04b806d0bbe0e1403586351aea4dcc68b45df8b5a16d46ba442780aa00b403e87590c6a025c04f8079000a196c2ef80e300da01ac465841724ee18d402a8d751a2e16d421345df800a027c04b865b00aa00b403e87590c6a04dc06c867300aa01f43ac92770e4e2a4c3ad922923e20df49cb8cb70dae1b242ef8cbb1f0638846dc467386fa2b94a25937a8cb7006400d85950bca16dc2be862d09f20bfc18284ff0d561c943698662826f001404f86731b3a16dc2f281371b12196c01684f905fe36143ae8d910c5a1b4436c87248ce719cc09b88608ce704dc6c4865b013e00b46c28673079e364401887451b1119ce002809f1b0a04dc6c4865b005a19cc20480970eba36440ea94728ce704dc6c4865b013e361401686731b22) (q (ReplayFast.packedGroup 6 0x38f619f93be846f0c5411b4b558c522d5271cc5c30c5938d62c381909c63002c08a4d95866636542514e2d855201241534e29854e06743084e2186661a4428884a29c37143c20884fb08fd385e30e89849bdb37b402182a49c270e5c40a4cab99562e5c16c8ac29c1b07bc7554e09824a29ca700c4cd089e48126fec59b0c1d069608581a5055537c60c0817f04cd37b61528d9d035537a68ea81aa9bcb1674307471b8d3a1c6a6f0c2830d1219ec5494ddd8dea4c0a6ecc44f099a373628784769b9315ac3074dc58a1e36125fdc6f317f5370613582650b861eda59bc3330d0a2cda40dc50f103536f6342872b0ef9319628b833118c936e618a83549b5f199407b940c92cf259c4b480269b331a2c2898d989b4b0d3c9f84d9d854a167c1544d99821e36126cac2a70b3a305a11dcc5d04750ae61a287990571363619f83549b1301ac0964d85899e46ca643c0f7190d360635a82c68ffb1ff41aa4d7d8a1e102a6bcc1fb210134ae3bc8d2a9aeb0d1453d4d719d1a07ec7534d6d89fa13bc23c42398eea1e5c11c4d69862e359607f81629ac3018c03382649abb4ac41ad4d598ade15d43164cd5865e068466a4d558026009408a4d518b7a086261ac4550d5a19ec6144c1b967230d41008c1a9a970d0c9f44d47873a3b2a6a1c283058533b604a8cec9a7f3aec7d681391ff932061928c809a6304f473d4c6198c2208a695c83b0df5349e8d6831a9a3f345c1008c369a2f30741028d969a2707ec4854d0f80ca04b2685cd5b03da3072683c30304812b8e2898ae29a0738ec1028c4a99ff0a6c1874cfb90721d543814cf79d5607e48174ced8eaa208a672d019027e3bb2670c2830d6a0b1266ec0650265335601f824099a3019c3db4ccda1ba436431c90da99930864108806703b532ee01e8f46969b0d445a64cb78a4e123a659c4b9237d2d762898b5c995f0ff437f4c99850631d425786f3193132ae17082d7157132a694c8670994b0a1407582a499430c6437e4c9d8d861ca264cc283095e0d3437a8a92992b06541224b4d8c5618a45a641358e561ad409a870a8f4b1a240ce82aa8f2b501418a87950f49324e294937e991f06fc1624c8b89d613ec2084c87830a0aaa642c1831815320637f91d3104531f617d82a498f31bd4111830e98eb0cbc0d18c738d120a9a15cc2b904b11b0605f86c0989b31340b147a58f4a0d52638d1af0dfd31b60ac8285236d31a61928c6102c5319608580ba98c3474c24f4c5d8f2e1dd262cc07103ad3156082810b004d3146274816e989b471c1aa4c49867a288a622c5e5048531061978303053609023e1c5610f8530f618182f50612301a61cc30305ea0a9a614c2870cc52ba657487f8982f0a9c15480490355304e47888f30af92c7e2fc8b1e981f0a1c33d924a88c71acc2314c0b850a009a5a6c32f236e473c143857c95cb143c57284768d83145c0b744958d822d32224c4490929301e8e79055061d300e03687b697f70a1c1874bf9861e473c111857c97eb068c1224bf187c20f5c034920297d706841224b5d821e05ba5aac62b0af92d3635f857c88a3114423b45ef844617ba590c49f01ee199423e4ae589f6102a571c32f021e02fc0b74a998bee1bfa549c57d13be07341624a7f8506232a4efc6af0d7215f24eac195043126f60fa901e936f0c9495c49a58dd2492220fc39d083d24561e992f083fb16d40fe490b8b2648b2351c3a30d4524261d192e6878b0ecc1e2471d8d161c72247c34526fd0a6614c848e920b10bc2014903863a4dd247dc1ef22d5232e19793ae807300e472148bb80763ce2430c05926a11cfe1b2873e889b0d94226485f8642509218dc34306351636199858c90470c940b24815807a4e62405c06126f5200e1da93008ff300ec72247a783d6488a3c2c05f10051df628c940e8edb083477a476980ea40d23b1c43b0a751d76291843727991d16086816e8e3b0a0c9564715864a1dc48d78163275a127a381c0ff0ddb0c940b146a7837e4ad218dc527063519ae296834f0e49197e28f853889cb10dc32f42ef98e631c428242b9a35a1c6438a84e505720bba333c2fd05e2090a32fc4bd0a79196e29c92470e2d177e1a690aa8b1b1a14384457b86060bcc0ca8242811f099c135808f2741156e1979371054d140e197819526e24eba213c60b1a7110862cd88c4883f169c2c292b70062201c40291f124ee4d14209c4b91cb905b6022816d26221a9a1f3d1f124521e121e2c1ef20cd0a06032923083fb1054971934c833705640ad8412826f1794069c5c10c59027e26a86e0805b0acc0dd40298d061c2a002c06b0199000e002830905fe00a409b80d3180e066c61481fd050230942dd800304ca10749848c3c8007027c0148137185e066c61481fd000600141408c2518420eb41b3802d0b1a1bac0228c131e96302a140c1370052066c61480d30832301a0fec1370052066c0eacc291836192c61a419b826e066a069c02901a604de09b808700d2038404f814f829e37746ec83ad1b5d053e0a78db9074236ca0a7c39b073237e209bc02d010e0204140409f826e027c0348086829b02dc30641378052027c09b83c9186a306c1e19444826f00a460d8003000a055c0ad814f186a04dc6098047047e03043338409029904de014800301a200a4002809f029e30d409b8c291836) (ReplayFast.packedGroup 6 0x1b3436886c90bae16642ca85d9136251242bf944f289a17e4a2b84c3289a17e4a2b945515062a1c25d850f25a62a22a2bca8b28ab02dc122544f87e244648c2944f08ba4464334846b20da0fc401e81910f0648ac40a8fcd28a23bb4020808b002e05c408a5451873e04fc8a183952031513e8369185007a4e5c8f4d1e906f551260ba94490bee46042fb944da32641cc893841b073645341ca8143204151265628ad5098e460483691850bf20a54542855b1549511e8c08467224d2b76260911893631b242ca86cd0bb216642eb86d1136205d4a208acd15be131ca208ad7159a111c56e4a8d8bf62a3256ec439012245548ac91010bf60a541b680e715574a6433749b18bb2175c36485950d9a510456685990da2512456f843d288e2aac56d850f08fa11dc07b84fb089e104456e80950a3e059c4d8816182c247b429b4aaba8822b3456f9447087a05c44d885210a6e1fc43b8831d1556512e19393af06b551262ca86cd0da24b86221850925c21552a23c4bb09822b7456d94458a1e4b4a82cd0590736412aa20c32d0e114bde28f92f72819508639b877ca03f1fc43b891af104622fc04a901ea68f508430686f5268d50fe13d8db8a87b0c6413d85f9279e36e29f1c73927c54ee634293b8a86b10dc30e919f2867194440987f4a58f1ce4963472386a21c8aa18c5bb071950be2e983d68d1b181434684a2906b4f7c3348834a85b0d1432d53cda79a0edc1d590b2a5eb0cdc97a4c93868a324a38ec3310e391166146845885ef0c2400185f105ee091a6f8c02f0121023e6f8808ea7a30c649e84821823e2082832c5d520c949260ac9248a763148c9d88538a6fb12649f841118d16390c088906f26fa11f29abd38726ae50ae76083af1dc550a619081649d3308040ff81f31d31509e17882c6a84b28ec18d8a569d6312ec260897283c73ac40f1907ca847148c28f8a76a81f42d4758839f218150263b88702a80b474c3fb53f580e24aca9f9c77110460254197824706061c528d5c71510460c0c8d553f180e60e4a9f6c5c90af94fa610281ff279b42e41cf90c4a7134e1c76093891dc53abe75a8ead073a3aba9e1c32102c54ee619984a2a7634f0c3f753af85f60bc415353ad8d1611fa077c0ef02294eae0ef81f51d454e6e0be939aa74b14642514d1f867e269268bcd1f1a2d2d761988b5c9ea30a1c7a853a3876e440268fc1ff1a3d420638a87f09d4f3a9c84053a1862e05929c3d387221e0e7c89c539b8302090a9ccd3871d824e261ce8ecca70f0eac1db90f2a7031fdc512537f9d6607e481b4d8d8632363299ac33118aa321499a537b8be2000a9bccb0706da2c2a9bbc22f045a3cb29bac5970b320a9a9b9c4c3097a2f12173c33305ce128a32dc5230cb53a9e10081ff03ce3a9a9b8c331190a0aa4153817d18a94d860be9360816302c40134e958b3a3a529b6c479054611da5fcc32f17f14dae1788728a6c305fc107535d8ee2217a9abd12b22a60eac76b46bf869e1afc926502b8de20a0c9b04d71a05608140f78d70a05740ac0f081f91ae140ae81581ed1d3142069ab9081040a3a7a9abc1ed03de3ad29a8c06b00da350a650c33102ae302e8e78c0b061d1ff618c87fd19414d267898235206d4cfe0f5880aa67b0cf491a8db914214cd60b7802709d603d2992ceb3028a3e92990cff51d6604e47d246878cf21a1a8e3c85f238e36e28ddc511237508e604e85fb0472217a62ec09d0bf6317298ec59b0c214af69f992bd081d4c6e1928771235e208c37f809524d54c4672487eaa60f4acc1645303830e2dda704ce0914894c062ca91dca5ff06fc12485dea5fb144c23c52f58c0e1a0438452f1852a0a4c7d552ef830e2b0a975c51108ed1d16149903e8d830cd436040b98a260cd405c8744a5cf05bc2a082408e370d0c38d52e38d7604ba965c32d068e4832963c32d00514b0612b9088a57f012412052b982f64ccc0db52b586321bfa330c5c50cc14ac6080940ca55b082c3704c718bf20c8c638529d8d76133c36e5295a3aa1e1a948cb1f17be17ec5974b1f8bee2c7a213c337084d02f60cb80bca51f0cdc33b870aa51b0cdc18752878482179493ac59d0c1949be3f486a0a4d717c412240bd817a090292ac34b0e660d6a926c28b0589492e0df834d23ad116622c8662a4931bcc146830ea48f15c42bb862ca47f176c26d83e08e37149c38d51a982c6127c07b91a8a4630c7c54c522d863a474c9ef52239caa210290ec17d02fe0842014c5110051484630e862116c9483639c835aa40318d44054d398a2a34e28ffc61904dd34e630286810e0d32761a78c9c8463145469c870b0bfe181411851bf8b7615f28ddc6830e0d31769f68c5d284946ce2ed8216a2ff45fc2ef51a98cca36128c8c3470e661ad48d4517f86061a9a72ac3251ca909762ce825ca2d7072c13250dd857a0992855c289061d419e10f91cd20ab090c02390438b3206b2782c6791e09097602181ac84b70974175825aa06b1664122501f8be2103a7c1d20509f649827a3c5970d29300e2de8c02863b0c740818162907b0c943b891af104620f437f4f398d62177277ac343277d39563b891af02c60a5c24f4e5186920d6a726c49f1c9320e43aa89028d0f1a1c2be4d2b864a34ac4114e4593be1b3c721c36b08ed19d60238045054919be33a85590cdd)))) (q (q (ReplayFast.packedGroup 6 0x1b3482c8749073600f48a893970e0e119c3c185f716511d2687f83a101c24432337c143200d156e2dc81930bae4ce207cc1930cde03e436686d1228503e636686d10b3216540b681932232156c3bf8765230241b41cc90e3007a08bc8ae80dd01ae3ccc07c8f808ab71b3436886c90b3216540c491190ab641ac8be803d272d156e836803d01ce08bc9cb90de83271b44366819322321b3436881931dda1b3436885d702da51440c9c18902da16542cc857f0d921b340c9814b0ab63bec74e8707807a119c14a8aab272d156e366814b1d9108e694c81908327064c77b83b5224d064e0a585f90bee3a7477d8ec908ce039c01e91e8831305b42ec85990bae16e436886cd03122c7ca2483b50736511c74e86bb03c233dc76a80750f6d062636686d1151216643668189209607cc85f4189831208e42fc85f702da17642cc85d70afe1b242dc86d10d9a0eb41cd94610ab61aec6688b1b032640bc1ca806901ba4e0c40b87771e163d547f3805d20ea00dc15982570b5e0dec8e581bc8ab70e6c2bf87bf17d220c48a8423982da17642ca85990b721b3489390ad0736019c3db914d0d761efa0c4c2e1047205b44d885d90b2a16642eb86c90da2062413c827503fe07cc5888b510ab609148338b79016e0b445e18b9908721aec0488b1501ba3a4474b418985c208e44d885950b321b240c48b110ab60b7c5bc41898b3205b436686d1136208e417090e30f6a06243a48b79030e0b448188b9907361aec3df9032831316643648e8f0e0e06223dac1f9076a40c23a4c6c90b324ebc61c82ab05c208e40b689b10bb2175c020808b00c601a4032806704ca350c5a88b99036641ec1cd90788cdf175c55b418982da17642ca85990afe1b2436886cd0312436c85d8b190736078475b90c72106513c3df41898312061c2fd82350e921ed433790bf075a438a337d0d50cde42d23a4c1f91d5a3ae4337c37b0e9219ba3dac7b501ba3c323dac37b0f6a206433780dd1e2926a603492268eef412c83b846720d91c1e75684671d7108e60b689b10b2a16642eb86c90da21b349f5858d23764bd469c87070a1608e413e877713522b7416d8b8906da17ec85d4add84fa130487149a984fa0b6c5c385fb21d91dde3bb82db15e91dde3bb82db15e51dde1b682db15ba2be211cc23915de2c2c5878b0909820db488a8295208908e613c877716e62ef44e7818704711dde3bb85fb16e22f040c3843d088e02423bbc77706da2dc45e08187098241aa3bbd11120921304981416d936217642ca85990bae1b24366877713522ee455f93eb0b1a46ec97a87091a72272c5b78bb5160e2ecc0818187013a17ec7ce816d1e1126a63bb85d90b2a175c36486d10d9a2da456691bb25ea34e45638a8313522b125b4c6cd0da21b242eb85950eee176416d8b690b1a0b845664b69970646ec97a8d3916fa2bc45bd89a98bf63aa23bbc9b10bb216542cc85d70d921b443668bb717221ddc4d48aa305aa2da24d4c7770d9a1b4436485d70b3216542ec89b1176e2e444d482cf156126a636686d10d92175c2cc85950bb226c45db82db17211dde36686d10d92175c2cc85950bb226c45db8b910d2e1aec35a877713520b6c56749a98d2e1b3436485d70b3216542ec86d113622edc5c886bb0d6a1ddc4d482db159126a636686d10d92175c2cc85950bb226c45db8b910d2e1aec35a89a90eef2e145518b7f04fa1dda4d4c777135209dc13d827d152a2a0c19a90669353149c3bb93e104fa488c4d44b9196de2e4435a8bbb23aa187483a8295232d2e4655f8b6f05a22e425dbd457176e2e4416c8abe976f2afc35d8283176e31d41538b07162a17e48c0914d215a122423a9020a8af515c16b82e10d2e2ac435d86b515921ddc56744b5896a197aa2bc27b04fa156c5414777867e149c3bb8d8c95131664544544da8a23bb29bfc50f08212fa62cc906d209641641da87bf1d392c5617882f3072a1da416149b18b2a16642eb86c90da21b344d88b1517d148ae28384769d27426c1cd909297d351045f4944b05be2e0a5f4cd5d28822fa4749944b26fe09e416f8afa9d2703840ba8d5d288248aca258e93087a4572749cb2f171e2f7c0c3843901212fa6a208175098e12fc5f486bb05b22eba748ce9107363a4a58fcb1f1d91511ea2381e11d39511e67b8ec90ed20e6c76a44ed89f613b423b54458a0e11dc8c9c4f30aa93aa6a2391929d37511474d81e11d5151160fc81ed20592c660ff81f920752c564d885950b321b3458a8b1928ae3bdc915c0e12163036c2074193807a07840c990b10f06119c594d22b06f52c6636686d1162a1b242eb85990b2a2c64a2641938326078414a90b0963741640f0909a963317e4a2a92e116522c6c25e84c31632511458b4b29898e131425f8b25288a2ca2418c03d08ce0a544184b1f83f2412a58ad44d0b2a16642eb86cd28b205d42fc85f7163e35742638b14963f357458f5461812244348b99461007a119c418c83106f55186048829522e551664d885950b321b34a2c545b80ce075a856d07303c242b2a2cd0ed03e641caa2bc1f920e5513e35d8824a89b26c42cc86d10d9a2a22a24d06d03f23bb2544d06d03e6438a4d8c5d90b2a16642eb86c90da21b344d8944925c22a22718c0171c6135761948d5ca5a7052c764839b02863b541ca8e8a9513) (q (ReplayFast.packedGroup 6 0x21161b386f50a020c3427b84ef02fa1eec1ca86611ad60f1c2ce859f1abe359c6b983731af50e1e1c3884501120e52422c1dd040e06e40038635176e03544224bb7840e358c02d8b9f81aa325a1c3c1dd040e06e40038635070e03544228d6300b6325a422c7a700c2328a1c3c0d5070d189e04487e2870f0e1c0ee82070372001c31a86270f4e0ad465c46278c9603846b34387860e0c0410382c5000207740dc80070c6a1bd418586f1070e099431388450f4e093c2148cb4908b1bd43788c9704a210a46bb438786ce0c1c1808207058a07740dc800711f6201c8f886350dea0c2c379817d070e06dc31382670b821f8c2be83c71abe16746b393651ae5189e0448b408853170431b4387860e0c0410382c50de20e1c04487e3173e189c6bb43878112077410381b9000e093c1838301058a030c1be86f1173e14a464988450ea6192c21440078c6a356c2d492e519fa0e1c40391f1176e369c15a92a11f32362c0038bb987963cf2003cd931b0e00040218379000e4b64665845d1b460a8c9574bb78c6a0e1c40391f125ca33f493b86f50a020c3427b84ef02fa2ee46c98bb71b160d9c1ca8661078e16742cf8d871b1e366c1b98da2976f1bc44058f990326092c1588483176d2ee631a86f10f76126c6c5880b1f32092c1588bb7a5ba367c21184171936035c6c741b9840e08340ee88050372365c1c38d5a901b367c31f8d8e870f16a42e885851b0d06e640287af040e08340ee8301060e23ec6b783871bc601840dc8697101a4a841628d110f1e1f040c9848302612e460708dfe8373083410381dd100a23ec6b787af070e378c2da806102fa38dc5c881b90f1e1f040c98483177a16fc6df8bb717712ef67178423082e32b406b8dfe97731bd437984ef0de21b142be8b991c2a38ec3638e451c66119c0448956976f08340ee8207100a23ec6df8d6f0f5e0e1c6f185b500c22e440dc878f0f82064c2418e3700861bcc18084ef0de20c1c27e85610b3e06743628e3305861fe466f80eb023211dc5ccc6cf1c752e461068e37040e35bc37a86f10496093c71785bf0c6d0dce2c4846707f20dca1c3c20d040e35bc37a830b0a020c3427b830109de13f40be83671b7e0e1c71b86610f7615fc2ce859f1c2a11dc7158e3308ce4b641b9803707f231dc6ff80cf078e0994656824d16a50e1e10682071b7e0d7c1b38d6f03ba1bd437983010de20c1c0be86970b660ad416283870afa15fc2ce859f1c5638cc32b8b911c5e2e645dac24b0c6d2e666b782b50b6601a40ee81b70f1a1fa49d486a49723093c2f092b8870f35bc15a830b060217041338e2f049e2d041c383cb1686385424581491a220a0466f48fb91f62de61b386f50de605f45bc857d0b421704a438b858c82371a5c1c6411c7d2de62ce859f16a216a43238d7296a3191c92b8e4091f72d445bf8b7924ae2e0c6d88def11f6377c36a8df69707495c5798dcb0dea1bc43168dd70b7e1b546e7932b1b752dfe2d385a91ac52de66b18af31abd2d465a88b718c8237aa5a8c5a70c8235dc92b8e4b16a2371a5b4c64b1c0d2d4647d8e1d0daa394a5a6c6350f4e35dc2118d629653378c6df839f186d2c7e2c285831b952c6e2da81df10c21eac0734b19802a0fba58ac22f1e0d2c4621d85f716b12bce2c2839d256d2bbe233858f0ce12ba624385b10d492b7614b8ae89513143c989847e93630c0c86e49a98c3e26924b0c3230bf22d623dac6f1169905b60b685b90bb91e0e199850b27cd12d607f86ed23da12d20fec1e103f91dfe19791b718f218c23bbc0650f3d157636886cd072e1ddc2ae877f0416429c749839502863fc23bfc3970da21b34969944d223119be3da89b11da9157636686d10d921ddc33787830aba19bc886839701c24b4a2aec6cd0da21b243bb866f0f0607741cb83b5073625841ca81891daa4544106858f08ce1dfc544803d052a4e5c3bd87810c6a2064338855d10c2035c7b949618d9a1b4436487770cde1e0c1cb89a912c2083496949a98d9a1b4436487770cde1e0c1cd83b522a245cc4d48efa92c31b3436886c90eee19bc3c1839b12c2050c80649618d9a1b4436487770cde1e0c233858f076a07744b0803d052a4e5c0a1877b0f02405431a8819270619c47a28ffd0aba21824b0c6cd072e16e499c8e9c8f070e5c88c918522ba51340ee820d20da438c01e93970ef618d43c18395228616d443080d71f011e0e9cb877b0c6a406440082b300ba450c0da9383049a2b72337c1dd072e10ac4b08189041a082c1ca87830cde44648c2906d21c6406401e82b300ba4e5c3bd8635105206d48c1824d0fc63e02337c3ad0cdd1e0e84983ad214d1d9e0a48fca8aaf00d4116945d0f161d9c2ab8783103d2b767c081431e891e2e430945d0eca1e2a55bcab71dda052473d4ab7829605147e64189831244dc87f83ad22852aae14982951fad2a2687190cb073642fa4d8d0ff076a450a4b0c9611d923bb41d68ee092c325841dd83b52219258688c83b122b920c60a18e8a8f6b1ed4776839f22311ed61cd83a91d9106260c49119073245720c4c37d074206223bfd05920d91dde07c85b912c11d260f090888e0f050c80a455b80a607a403e41938b6a4a6a0c4d10d073644da07cc0f902da1654366855b0312449c1cd914c8313156c07c8193031205b42cc857f0d92) (ReplayFast.packedGroup 6 0x169c0ee86e519ee00c420f87e517fa051423847e583ba34e415187e497db117449747e5883e00c41d585a70dca05145f6847195e6201c40291f124ee24bc4198e5d089611c41f285250fc934e62cf86f30dde1a5422e8d0195e633f68ef892e99ef2ef46e5814b028a04fc6dd8ccf1a0211cc90f4bf38de61bc42e382c10d892ef61d585a70e8e07745de9257100a49dc72e8483028a04fc66793f51a012ef60ee83ab00aa00c49a1934a93770eac2d391f1100e495a4acc39d0ff124be2c283b72615241e37a830b06021bc42e087e304ca18da3e0c0d919591d1e0038747042d1e4e0a58e148e8f17543a3478f8aa637ea3a3c17d0b3205543a380070dea1bcc2be878f1b6200c43c981b50db237da3c9c1dd0f261b346fb47939ac6014c6f98793261d1e3e27b83010de20c1c27e878f073e1f0416289070bb6257c49782b50d3a360c4ac86d9094d241e6bf8da706160c042ed8bc304ce393c12789068f831e3c1cf84ef09fa1b3436486d10bb611dc4ab8e2708ce396a3c7c78f1b9e1b346eb478f9abe0774987878f0f823d346dd86d91bad1d1e5de800702fa30dc2cc85d502aa1bd437987470af9200e62386cd18951d1e60e8c190dea1bc43a389bb10051d1e0da86d91895055637a86f306ce46fa0a9c15302aa2fcc0bd8746998f052c70f4c9f8296051466d4be98b76085a5abc61d16ad2f0e3788d5893770c2c1808619049e099c4dd4bbd800e50da5dcc3ff24f12e46029882a900718b461f449780a60d9c37a86f30de205f42be857f0b3e2e445db8bb90d8a125c4014bb9805a3472401c5a900a600b42e88d011a3634344018806976f04fc6884803a3e2200a5c8c6f30de22e4471b8dbf0d8a0ed424b8e1497231bcc37883bf076e373c6dd8b7f892e1b125b8c3ab0f4f0edc6d844a99bee10a66eb839f18950dce34e8d7f056634720dac1b51866377c1cf8dba836b06d461183a91b6106d61cd83b5184d001e1038007072e06d43d38429230e0dca1c3cb911b760ebc6fd437386e60c1c18082c30de613dc37884fd09521b142df838716e2362a1c3c3a711f50dce3dd8387073a0dca214c7a7036a001c1cb82070dea13dc37784fd08522dfc25884a50c4e2edc5dc8d8b1ac634146d892e50b0a1e248f886471bee379c2a6859d0c1a10241f88c6b006e0dec22e84de97730e5c1ce8d011abe4b9415984910a9e1e3409d84df0fd2333c35284730cae372a5dbcdf3073a373a5c8c3b3077236d2214c7a7036a001c10380e100d20d9c02186f50616140418086f102fa036c06a82650126009c0728bb708522e425dbc35f075e34246b38c6f194e0174972817b006e023492f4b919b6a327c20e8dc68f4f001c1cb87a717222e7e24c8fd29723001c1cb87a7072a0d9c0da820d0dea1bcc0be86df0b3e15f42e08b85969a0ecc47d4b4d970a361a47dcd930c823872422cd8f0c82381a3d3c1b5000e1e1607086278c4e0e8c1d78db08c4f376c1ce8db4894b12941ce83a71b7512966ef83b31b610e1e3678df686e71b3c6eb41b5800e08340da8de31b7e0e645c841b98dea1bc421441b5841a081c37a830b06021bc406a826501c210a46ff8cad083a38ba003c20d000e06e40da8de28373001c10681dd037218d41038d6f1b2e49dc37880610b6a202c7cc81931052218412582b11772120c96e8e2e836b001c10681dd037218d41038d6f1b2e0dcc68886f30de20e1c656824d00b221840da92a10b420ac42528e36870f083410380071b2e0d9c0ee81b90c6a35bc37a8501061a13dc277817d0c4e38bc2d7824f036e0e1c15a86611c6d0e1e7178d970b3a18f471543738dea1bc402e934d056620a42d081b5176a38ba003c1b924ee18d410381dd06020c1c00388fb100e47c41c382c30f0a16a43d38845269a1bcc27b86f109fa32446868063169a34741b98d050952018436288290b7e34621b9c6f50a020c3427b84ef02fa0d9c2e286610b3a167c6808d151a360dcc68483c7055d2d3668684f709fa1a5c15a932b095606dc682824f26a63462422c7a70b5221146488b4d1a3a0ad47cc81b71a0a093c1e587e31a312d3637887bb1a0a018440581931052092c24192dd1a3121162d4934c8f0b081c1838301070e0b0c0ee81b9000e49dc37986f119f221145bf8d6300be1e141c28d7f09061b142df8b4d1aee325c20b80d71acd21161c3820719f20c1c18082c303ba06e4003931706162edc2e285c11afe099c6bb82b7108a0f2c5a08251173d2ede5de806906ce1bd4379817d0afa167c6bd8bb71afe0adc32b86a50906122c1c983cb1ad52ef62d28d7f176f1eec422c1431ad50e1e0ee82070372001c47d880723e20e1c2d085a9176e2dfa1c3c1dd040e06e400386350de61bc41c388450f4e4cb41588bb9177a1714252c4a50d892ef693b81dd0c6a20a499682b10f4e140437984f709de1bc427e8bbd0d8a16fc06a922e977b120c1c280d519452ee60ee81b90c6a4a8406a8cb8908b0e1c0ee82070372001c93b8301060e21146b1838509062ee408d82c50261046e37a830b06021bc42df811b0c6d2ee65a68b9e908b081c0ee81b9000e23ec40391f106020c1c42282c5177a331c6af8379177235aa5dec06524152ede1838301040e2114162836700861bd437984ef09fa05f42be8d5f0b3e06746bd87f9198e0a04075849926cd))) (q (ReplayFast.packedGroup 6 0x1b5408886f511b62b7471c8dc695bb1bd43788e3902f6392c61f865715ba339c024813f1a3205c493148db85de20ac36a8b1f09aa0f440bd88da96e3172c6af48db860e0c0434b82c50b96306409f813119f120ae088802b1c2a36ec70e87bd8b0a05ec37a86f10b9638e46b545cb80c220aa1e7c04307a24b22177c111005638ec7298dd705de391c3238daa85df16140bd80070dea1bbc37889bf0b3a18346f28c891b560fc4115803724f21ebc3d986350eca517465e82610c66360c125933e82231ef408886411b5504463de83cf1b76161408885610b6205ec00386f50a0213dc27786ef09fa172c4df860d05de364c1f8803704024ecca4345cb879e1ef431c8e18879f1ef434b861900560df408885cb0ac21b5458f88db0c720f3a46dc02b02f6001c37a86ef0c1a236c4bdc04307a23f7246dc3f11a2e4adc40391f10c821f0660e92df1b0d1ef601584230f81044608887bd000e05f437986f50afa004c339802b12f61bc468b861d11b525ee1e8808a8f7b00ac2ce83cf0c7216a631e8d96879f00ac71586411b3504460158e150c82364a015c0070dea1bcc277817d0b3216a401583cf088212a42e9857d0ce60084009904302221ef437886f50c5a38740be86f312f615f23dec17d0de61bd42cc857d004219cc27780070026410c08886f10c5a1ef45b88b7f12f718744bd4b7f8dde371c71f846712c617dc4bb4b7196e21b343648e5a96e3395c3698e5e8f7b0df427b86f109fa1a5c24384a70f7a18744c048bb83da4c3a3dec17b000e371c70e8e3f1c9e00c42c58f4d0f7a47c496c88bb168f392c2a08ce692f7001c37786f112de261c4bd85f71b863864234846719c615047204803959e187c54a402b81b2037c00385991f2e00ac63f8423189d00ae00385991f2e0c04185826b0b5205ec28082f909ee13bc27e802b048e3d3c00588df1006367c9178dc723f238fa015c02b000e16647cb8301061609ac0bd86f50a0213dc27786ef09fa12a42ee8de50e4e0fc42d0822b1006367c6bb922f03d21e2a401c8030846326a401c423192e07a43d3c24f152916a607085a88abf0c2c17c855e8b5316a44018c43184616641be817b0dea1bcc27b84ef09fa05f434b8c4b0db211dc61984a708ce121c5eb89730e3f174c2be45a9800e150436b8c0d029230ca254c6f50dde183215dc0070a0213bc20689bf081505ee15d817b036a16a436c84a88b5316a415d817b1651188e5b88623184d1a669428c2b0756376a2d4c2bb0b520eac311c39d184516a60bd82bb0f4e309a2afc0dd048d0aee15d806302f6038400d86f50de605f4313855f1bb6328c6f185990afa16dc20e8dea8abf0aec070806700c60c0418582650de218cc2af8c9b0846367a2afc6f10c66157c65386431969157e37886330846106470344719bc636fc1cc8dfe85770e5c2d4426f84de0aec6ef83991bf50aee1d6839b1bb509be6d88db5074236ea0bdc17b0e8e36fc0bd839704de357c03a8817169909be0d88907169906f66dd8b1f0daa375a0bdc3670dea0c2c28086f3061a13dc18084ef0de20c1c0be835f08e216141db855f1d2219842be85a10b821c7c026807300de01a41c58c11059a09bc6048c19188e30fc15d825702f62d0c5a381bd0c461a64999471f88e20edc0be855f1d220e5c1d983af0b52306437986f506ce15f42e084f709de14041868661188e30ac619800706020c1c1c78c11059a0aec2f0cc3f18320c2c1808267183a07ac38f45a9800e41722afc47107660edc1cb859f0b3a15842c2835f06020c1c15791ef009a01cc03a8069182230646198c3b188630242d48907187e178412b855f188e0b0c0cf455f82f6195c15d855f0f2206f2497c007011511c6003874708e230dc1cb806920b91d1e0be859902a911c61da83b11bfe11c470a471f849e2a42238c38f176d067e37986f10b8a2dfa028c82507ea1da2003c74700a20e5c96b805108e21d1c1048007184e1e9c6f1405188e201443a38d8b0412378c37a86f10c8238e46f5405182fa1d1c748859d0b9208240288d971b361bd437886390c5a367a028c17d0e8e3a442ce85c90dea1bc44978747041233dc028817d1d2216742cf85c9033e06745db871f1bfe191c70147f9a3be1fe238fc4ef09fa1ec423b871e925f191c320862d1c7d1c7e9578c9e80a31d1c104847102fa01442cf8e911d26378a028ccf70e8e082400381dd02fa24bc69c8e910afe1c7c3228dbf1a2200c41fc805128a51c7e03a85c90e3e10ac2e48075269d34e649785f11a7233dc2388747041207746f18d8b16a2201c8f88db100624d92497ce451a7233dc0ee8e9d0b3a067c0ce8dc31b3639045a8880723e224bc3fc813f08ba338c9578d149d3b3914238874702fa3a44749c64b1b153a4637a86f306ce4fb2722c4710e8e082437a86f302fa378c71583670b9216742be4d398e8e082469c84710dea140418684f709de05f4722864b0b4a362c6d38d9b06ce16743304e4588e21d1c10486f31b2e378c715864306ce16744628e2e9a7319243228d9699ef11c43a38209000e1bd4379817d186e307461383670b9215f42ce8647187511c600384710e8e082461b8c1d0dea1bc43208e39187d2ef624d8bf288e31d1c10484710fca38bc2118cad082e03646ff4b99973238da3f2c6f50de238e2238cbbd0756) (q (ReplayFast.packedGroup 6 0xdc60bd8007137e30141b88c768e3f001c72089bf19051c5e2c2858f1c65029622e80070a820df438b871f014a0de44df858f1c811c7e0bd800709ee0c04378830709fa0f549b18acf0da212c41638ac915624d6434e8d1c86f305ec00380a5137e0de461d471782f6001c372c3f90b07136c56242ef800e04442a0805f08ba00ac15d817b1c16163c6c782ef18560de602a803127250dc667e934a80bf044401582bb02f6017c1b88c2b00aa00c41bc8c6f0b064eec6ff4583800e1504705817b0dea1bcc0be85990b06380c1ff83cf0825160e2cc84a8879f233438f4379800e15040158e0b06fa05ec4df8e031b1e0de420983cf07b1104e56384671bf60f3e36c8e1086f3191c6ff437180be04440158d8f00560aec177c1bd000e1504024817b06160be41778dff1e9e036c12342ef9c06382c2c785a716a2201c8f882ef01b631ba177c037177106f637a86ef24e9017e088802b057606f41fc83fb05de017a1b7c59902f6001c37a86f302fa39041b7857d0b6e105c71f436f918e233c1ea84671c310bbe02480071e9e166437a86f302fa02944df84171c7e16dc2be802501660452052c5990dea1bbc3068c7a80bf0fec1fc800702f6017c563836f06e200b40528c7728763012052c007137e30ec09f92ed1a2900b6003817b0eee036c63b802d18ad017e1fc83fb000e1504024802b06fa05ec1ed82ef014a498c06d8c8318ee315c2c7802d80be00b431f837918be098463f43798832313a052c0070a8201240528173085e2352177c049000e06b42ce80db18f506f601582bb000e2b4408882ef00560aec00388cd0dde2b5c0bd8ac50a8201241be86f50de605f41bc8669154a135426e8ad315aa12d44d583cf037a0f6a1e7c8cd014b0c2c280808126e2029406a809286f30444003802b05761bbc2a086f506f238cc32292751c810de600388cd0dea1bcc180830702fa16642be85bd0b720b146bd8e57056a2aca177c00700560aec466817b158a0df437a86f302fa0f5c0dec5990e3d0446088802b19ae0aec27784fd08fe35b42cf86d719be1bd437786450c1a338a0ddcce30c8e332a088c02b0576335c0dd811119b606f436a8cf2837b00ac66b837d02f6001c37a86f305f21bbc183817d19d60aa42e581ad0026010c2be83db082e16dc67341bb800e0be427786ef060e13f42ce859f1b3a338c675847f07f22b4456b866915490446015837d02f6001c17c86ef060e05f42598d6d0222167c2cc8d9d19d60f5c2e5411189660df437a86f309ee13f408884a719de121c4688ac9032750bc2be411199ae1bd4378841723b2339a015c17b000e1bcc17c86ef060e04442598193037a169c015859f0a8235b434a81bb083e0de46068ded05de33bc3638cf285df12cc1be84f709fa1a5c24384a705de2b220ddc02b0222001c2a08ccf01c206ea177c6f50dde1104306855e8377051c611402b837a169c0c9811100560df40bd8b1f05de17444029277037603842098c22837712cc27e84ef08ee06ea177c1bd0326044420f82ef08ce038462142ef822212cc27e84ef08ee064c015837d037705ec00381ba837b064c08884b300560df40bd800709de13f46df81bd08ee38cc23381ba837b00ac6df8193022212cc1be817b000e15046b68cdf08d206ee56380e107b9064e01580e11a2d054e61d82031b3504460bd8111037a0f3c0a98dbb05de388c5fb85830b4e1b9492b8807100a47c431a927712b21f7466d8c33032635ac2e386f50de218b447d419380c24b940dd81931a1a0ac4241828082a70f3c0de811102f61c5c1e887bd0f82312c2c185a724ae201c402880923e249dc0a98e5e8f831ef438b83d10056340a0a9cdd700aa0d84372813f0fba00c45f78bbd02a51ef638b83d1037a0f3c2c1811102f61b943678bff1b9e1f046238af3100e20148f892770fb91c5e1e78111085605ec00386ef0de21ef42a687170d9e1f0610281ef188e1f946bf4717959a2b3c56585230a6a1fbc3f891ad235e1c5c38982e50c721bfa3dec3cf00561ef40f78d030fca360a3dec3cf037a30046eb85830b4e04440bd86e50ba2201c40291f124ee1f740708c4a879f04440158b991c2906f6088802b037a385471986cb1c6d06f61e7858503790f3e088817b000e1b943e08807100a47c431a9277105626ec5fe8dcb0f7a1f7462183cf1a3620044bd8d7a8fbb169c018930b027e397493c844b0fb926ee08886d50d96397a3e0c1110f8220ae7118e1f0d8e389a3e0c5a702f61f042e88111040a07bc1008d5b0fca1b2c62347e5800e25ea3e0c17b0ba21ef61008da28b972b34563866915450bbe1008d92822305ec37a86f102220bbc3f285cb1b76371c36a8b1f1c722dc22e5c7e510560bbc088802b085605ec00380e10b961ef42a686f10dde345c5798acf159a2b2c403852323e226941728b591622191c3e045cb8b0a05ec37786f11c3a30fc2a686d5040a172c39e8e4b1aee2b744dd8bec8fcb20ac088869700560df40bd800709ee0c0418384fd1c2a38bc3f283cf1a2212c41638b9a8fcb1a5c1808307186e1f946b788db858a07b4939482b85de044434b802b000e0c0437786f1060e20ac2a686d507a21cf426d835311b638bc7198c370fca35bc16281ed11760ad43c68abb156a1e7433482e291b720ac17784db0de21bbc2a6873d07a2) (ReplayFast.packedGroup 6 0xfec35e41f1a3e64fac285817683df00f49a241bd8fe2467a0bdcac105ae2aca02fc20100bd01461628c47056a1782016c15d02ed00ae20c84171969001e015817b000e209403a85c90e8e014403c802d08560c0418392d724060f8424c83f482f706f4015874700a200b40bd86451b7e365c6b780310b160fe40f7927881a7034c71541bd86de00ac3a38e2b005a034e3258d9a8057014403c802d08560aec015817b000e36c40698de307b606f46f389bf18d6362c1fd8203158906f60158db101a6378c016842b00a201e41ed82bb02f6001c1fc8ac50406362a069c051005636c403c802d08560aec0bd86f50de605f42cc836f1bce0fe431d8deb0b6e15f44aa8df70db20f62028c02b00a21d1c6c5802d08560aec32481bd1bcd014602880d282a7107465140d3805600b46f1836f0c8a379a028c05102a607c41b786f501a638fa1b7c02d08560aec0de41f18c7e00b20a9c05106ce00b421582bb000e1bd418586f3060205f47158dbf137e167463b8e910afa365c1fd8d6f0b8238bc133824f03ce2a5a028c17b00a2054c6df80d5195a036c6cb91f918ed06e606d8c6682a719140164051805a191461b403b849606e2016c02b005a00ec2f8805102a60dbc6f181f1186d0dbe3a38c270abe1db20a9c051005a00ac0a98de300560dbc2e9802b00761bd43788d8b0c7a18b46f5436f8b3205ec00386f50de605f41b7857d1b1607fc463436f86020c1c2dc85bd1be6236c6b141538e8e01440a98e2f005a16a401d41538dea034e37880d280a3054c01680510dea1bc41b781f101a630fa1b7c02b01c2309a028c02d00a200ec01586471b1501460a9802d007616041b783c3014a0f0c2e6817b000e0c04183820506e21ec402882c31a3235dc55882b7092d0dc62e485c51aee2e44727436f82a61bd4378814b01a638720a9c153005907c60218069078e24ba0a9c6390075035e0a58e26807700ac01d8db11bce001c0f88c271d2a08ac4df8c6b006e054c6f1817b037a0fc441987b30eca517406b8ca283e3001c4df8c6b006e054c6f18d8b02f61bd437886411bd606f471c83f11ac620cc0f7d28b0ab5054e6c5859d02f612a40a98c2703de358c220872683df1bd437881e900a6156c3ac863510522e2c6f541539b1605ec003830b06021bc41e989151f2e358c6f5826703ce200a01dc17b000e1bd4379817d06ce1d1c01d8dbf1c5626fc2ce8c771d2215f46cb80371ade16842e08e2f049e04440708c36822307a402993850ab500ee37a86f101a600ea052d2d7120d00ee0be803b014a3a442ce92d7078e054a052c0a51ab607c40708c1c814b07ac10180e1183100ee5a6817b02fa00ec0528b830b3a3a445bc40a58b0a05ec6cf85a30ba100ee0bd8007100e47c401d8d9b137e318c01b883307e206f201dc8050c6a201c8f8836702f6001c37a8501061a13dc277817d0c8238fc4df859d18fe3a4433080371aee393c9688d19071e38743d692d9168d00b637a86ef057602940158ddb0e8e04446ff402b807600ac01681ef1bfe08046c741ef80560aec2cc84a90b3200ec016802b0dea1bcc0be81ef0afa16f46b381e71b1d07be00380131e9e00ec01581ef005a0c2c17c82471b1e001c00d830b060207fc0f38c2b1ace033c13588de83df1bd42db86f10c5900ee37a86f100762e2c01582bb037a07bc71586491b2d07be01582bb037a00ec016800706160be437882ef03de0254123836f008637a21b7c64502a50bbe37a830b06021bc431686330b8609920f7c02d000e09840f782ef1ab6080c0678c1885df00b40f881eb019e30720f7cc6303d6317a0c9c5c30c6d017e0f78d5a807700ec01582bb037a38fc3248d9e807700ac15d803b0c7606f4715802b057606f401682011b3500ee2cc86f50dde183431d86431b3500b6015802d05761bd4377803b24ea370a01dc02b005a36d401d86451b7d00ee2cc802b005a36d437a86f302fa18ec6e385b7178615f2016c02b057605ec00386f50de605f402f803b0b3200b41fc83cf158900b601d859900be00b401582bb02f6001c0be81930dae05246fd419381ee1bd437984ef0dde13f423f8e0b082611ac1e785f715b500ee02f802d01ee00ac15d800709de1bbc27e803b0b3e11fc0c986451c1611ac56d85f715a1064e6ff8e3307f211ac568403b80be162c016803b00560aec1b0817b000e1bd437986ef0de205f40c98dff07f22b5c46688c915b249e42f9857d0f5e18ec2d086351c5e1d0494985bf1ade38dc34d8f988327017c322805f005604463238d8e80bf00ac15d86f50dde017c052d2751c05017e01680f700560aec1be817b000e1bd4379817d00be35b4052859f022211a456388cf0325044637a86ef0c1a3862052c02d01ee017c6b6802b05760df40bd800705de1c7c2358ac707b20f5c0de836e80bf00b401582bb00be029408882ef0e3e163c23581bd1c560dbc1bc42ef81ee001c17c84ef012a0fec0b78ad101fe26aa088c02d014a05ec3518af30ff21c7a052c6d50dae38ec3518e47000e26fc644405f80560aec0bd80070b06001c0bd842f09b61364565402d80560aec0bd800709de13f4088854100be11dc177802d07f6160a016c2ef000e04442a084fd09de017c23b802b057605ec37280070a821c7c052871708ba0dc426d802c86e30dc461d8d011c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2b385dd0c1a17dc2e78eee88d312140ae80e108d225d407486f70a1e16e440888d508560e5c2ba856f0ace0d9c1b480df01b210442ee85f10c1e173c1b8864d04ea09f430c890d255225323b3c32f032a471418182a48d7b1af4376476585060cbc9ed415d88d212144ba85750ade159c2bc87650dda1de441d849f117e19942f8815d1242140c3f58c1282bb1bb43bc883b093e1994192815d004a006c009836b00420a44089847f0a1e2a644b3476588d212144ba87650d1603f4490476581ee15d42b78567004a006c009857906d6008423f850f12ce03f449082ab032a304c3a0d40510bd1a6e1949254890b03a41cb8447090a1fc48d788bf0be211a406f877106de0da4208850f11de240c48e8525a35e22fc2f893f2890b10ac07484c70a7911a621580e9115a1304226853c87ef09dc91a40e9913a1eb407483f7090a13344ba869b08d220441f9852512ea05740128013022a03fc7e145258dee15d42b38367004a006c00980210882038406c89670c1a36842fb913b0b9a3dfc211864c87e70fdc266848512ea227419280250036004c01083f30882259c67d8a9887e712141fb84cd12ea03fc1fb84cd090a25d407487ad113a05740a886e706ce009400986ed0ede1de426a883b12fa045445f844b0a4a3f2c2f887e10db20fcc1ed90b112d113363d684cd0e7f153c2a8853f0a8e383c70891c0899b1eb444e84450e7e1d042f08637099a45723a0c485113a0d9c22283d9011203a423488cf02ea0b844a2473f890a05740128013113a111408a87ad0e7e152c3b3473f8a92152c8ae46379bf2154c71245e18f1e389a2cfccfb117d13362a291c0890b227424284d70bc112161fb8485130a03a43d6889d004a006c0098021099a143c4b3851b1022167c31b8013004a008400d8967130a1bdc2ba856701c2356430685f70c3a459a31bcda10b9a17dc30e864c8b3f136c44e44cd913a136c2664485913a136c24244e385061c52242c3f7099a13a4242865912f913361b58636890b0fdc44e8325004a006c0098021090a11044b38a9910721d5437680f708fa1a2c4818920890b0fdc266845d0f5a0c940a886f70dce15d42b383670b52167c1f2860d153217dc417912f22aa12143f044cd87ee147426685e10a522614271865986ce0dac43f44cd87ee227426684d709c714944be43f78f5a467427183f7113a1fc43b891af104622fc04a85f10beb110420744e381d2138c3f8851b8ee246bc41183ff117d138e3d6919c88030d9c1b588a910fe22da1fbc7ad080214ec28e83f6880303a444e87f10d36138c4b143f786ce0dac29e853b0966147c291896510fe25ba074c0e90f5a168444e83f709c61fc48ce87bc87ef146c1fb87ad0b4210044ba45898a1e390a28dc0e9088222721fbc7ad07ee1196290853b089b50243f844018802258a1fbc0e90f5a16843de889c81d31eb42d0889d064a0d9c1b5910d21e203a43ec910107ae1b34885848712fa129c29789851ab2187488340e98f5a0fdc0748521203e14ea1fbc7ad113a138c1c1c7f1233903a61b387ad21e236cc6da910d0b4205740a886f70dce0d7428d91c10a3a14ec3f787f10ee246bc3768823093e22fc01985890eca02642fa83f70fc203a432c874108ca1cfc226884b0fce0e0c3a54741891a121488586cf2201138e26d874088030c945888a990bee138c20045a18fca154c2a485a08fcb44346da8db30f5d1ef619280250036004c0108441278e259a3d8c55122191eb644e83250f5a1ec43de87d98966135426e84db12fa25d42258d6501fe1dce3b987d908dd1ef63d684b30f7a1d1c3e047bd8f5a12cc3de87c18fe21f723dec42b0ee2208c04a91af117e17c420787ad0e061f923d8c89d0f5a1b9421587b10f7a16a43e087f1235e22fc3b88823012a17c420787e589b6258a3e0c4b30fb91ef63d6842b09ae1f044b145a992ea25a428785a88f631b9444e87ad096610ac19285750ade159c2bc869b0fe21ef43ee89690f6235923eec5210a711ef626e87ad8f5a10ac3d987bd0f8314242d447bd82ba009400985e1022a0c943de8779107622fc54c864912c603fc7d184691f491ef6381843112c51ece21583250dee15d42b380250036004c01087b30c1a259c3728a990bee20e4888875502921bb23d9c5750ade159c2bc859f12ea1c0c3d8c779107622fc3f585f1204e304a3d7c5450a9647023d6c42b233e1fc43b891af0e821d1c41188bf012a17c420787658e06258a3a3c3250ee246bc65788228e831dc48d78b210dd91c7e26185388e2f130c4ab46378c6e11da372c3fb07f2320235ed1d3117d1a6e3b891af0dda11ac24f45e186d6141c2f0863788f217ce33280f718d117861b5922a8ba31bc429691c08b730dac3b891af0dda127c07b866508fd16a61b4868f081a17c42d1c095190111a6233846918d116866e98dd70a8647022cfc36906d6143c23b8d7d081a19942f880951a55162e1b383bb075243c21bdc46b06f5160e87084911fe9160607080db1e52024411690cc8abf0ef42c2803124f24a2c1e744a98bca17a413544998ac2510a24bc2b5049e06da11cc591007a08e45774413820203f44d643f5954e03fc4d343cf809e0ef403e438f828a3eca1bcd1b5069a237a1b8d3cd1d5d0dbe19185f90dfd0aee116803507fa063c934945c8407) (ReplayFast.packedGroup 6 0x12ec26084b707021624306835d21ed13062ba856f06ce168470b862d21f112ee32b81dd076a0ea41b384bb09821d0c8458209208200bc2c89397052a32a22dcd38707520efc1da90f48b3f0d9c337457987360e9c76143818d060e020b5c4770a26044a03cc36702d601e49cc85e11dc501e60b5807906ce0e6c1d985e11d9d0d764b485f7130505ae03c854b0aea159c1b3816b09060d741cd84bb096e16241c089690c1a260c2fb8ed087030dac975435d86ce05ac1bf8ecc82d701e42a5836702d63b34774858f0b72186c4be897308c2167c29083810e22152c4be884d0af210ac1b393991dc630b4618835d0cde157492d87330e563bac3f787f1129225fc32b87ff0fc246bc18c85e30dfd167e4c085750ade18b42cf461b8ade05ac1b38ee91d9a01e42ba836b0c6e3bac253852f0c5a3b9c32b85b10b1e0d7430e884f0c361ffa31bc16b06ce4e642ae8ee28b73159c0b5836727323b8c2ba836b0b1211dc27485110c1a3b9431b85b882d701e42a585750ace0d9c1b5839b02d612dc2c484770a2218342dc8ed082d70d9c03c839b07663b3c769836b02d611dc27486378aba129a0b5c07908ce152c0b5407980f23ab225bceb112fa12dc4ba40799d820d9c75e83a71d8601e42f0c6d30cdd01e676084c500f116e64b285f712fd01e6760854b00f205ae263897480f316e41cb85670ade3b041b38ebd074e3b0c2ee80790a9615d4012801306d64b1c2c4847d08ee18340b58ec501be044c73082910466131c3de45b9872e3b041b38ebd074e3b0c3378ead0a9601e42ae86d31d8e121c263836706d625344be827b094e23cc297873d06ee111a2d0c52f0cb1152e1b381b50a9601e42d0839b0752308424245a987663b3a2d0c54b00f20d9c0da85a1184a12122d0c54b00f20d9c0da929f0909152e1b381b50a9615e4242c36906d612122cfc61d1dcd15e61b385791d823b341cc8ed68af30d9c2bc83a5076243ca2bcc36722020e7c895454b86ce4a7c61740e98a121a3a01bc0e9006e053e0ae836706d20dac0a7873f0aa214fc2a383991bea37dc282414f82ba0d9c2bc854b029e10ac2a98637073637d22bcc15d06ce09bc21585530bc20e6c6fb454b86ce0da41b587af031212162a485430a0905761b3836906d61684215815d0312152c2a2826f029e14120aec5510a7e151c6eb8dd3238101ee3d59396806f03a40ae807b006e12cc2428239087a1eca2abd3af246d08e603c836703ba43c41d9912d041a02441b390f1076644b425981890da615748999135052a195c11c448581d201e41b384b3031207741d0839b074e440c105908d00c21b4c2ae91092216195c0c7d2a1056a1e343f48ae880f312141b38746806f01ec07486f706ce01e40c783b10dca0e641d785790b720ebc1cc81dd0aea159c1b380db01aa1d9c2ab820d040e3dc47919149213200dc2cf822b0466183c8a2459f86ce1e2c2d986cf228d155e1cc83af0ece035406d81dd06ce16a401e85930aae082c2cf455787320ebc2d487670aae1d323b3c36721961b64862474d86ce426c36c90988b530d9c90990508aaf0e642ab459f9ee23c8c046822d16764dba2abc0d501b607741b382110db23dcc2ab8f268af301e4074818f075e0e6437283b100f607741b38ecd22720834105905b212e430c1bdc0db01aa3c842ab8f6e831f01e403d815d01d20d9c0c7837b22560e7c1ce8ed722a608341058091213a433406a858116363dd21bdc15d01d20d9c1bd80db0a36504c2bc839f0db23b822bcc15d06ce1b6489b451b876e351a1bdc15d01d2009400d801300420dec1b68967081e0f062f8859e86f7057403d80e90aea15bc2b383670af216a41bd8779107622fc3fb85f107fe304c78f839f073a0914731820d1e550dee0ae85a900f615d42b785670af21bb442f80f71826240c3b38920831f077407483670a7a1fc43b891af0a361bb4411849f117e00cc04a858f0be2103c1bd87b90e9a063c04889031232065447682332182503c1ce820d219d01e60ae878f221a0d9c878910101d201e406d83c080f305743c7910d06ce43c488080e900f20f0675f83ab0db2440a03cc78f02ba42d403c80e90f5a44143e283c10ee91f160ae878f0f5a44140748079216a3c64119807b12061ef429e87f507831f141e047bd8aea15bc2b385791826325449043c18c8e0f023d6c3250dee15d42b385f10c1a22fc1f888390eaa1f2c29e8d650b511e3e1b3878f0f5a43d432590b28f5b1e3c1b390f30db243fa3c7c0e9074a1e3c76480d508323daa3c7c0e907460e943c78ec301aa10647b4478f81d2057403d86d907460e940ee836703123b04887820d0416416c84790b708d30184369855d222a445c2c892a10f1248a49b780db1e3501ee07483970036004c045815d01d20d9c03d84690e8f162c75e83a11d7d162e1d6839b1d9511a61b3858b1dae3afc7708ecb073a11a22c5c3670b160e641d78ecd0b733b5436c8ece8b170d9c7648ec11d7a0e8c36c8ec280f7057407483670b7201ec3f884850a7a0ec41d283bd21fe43cc36c90f4890b0ed42c5407b81d21dc48d78485104622fc04a85f1081e01ec46645b981d201ec46a448581d20d9c3a3851b0b16443487883ab220211a636c941282bb03a424280e102ba2354234807b00260094010801b12ce23541cb86f70aea)) (q (ReplayFast.packedGroup 6 0x4cea39fc22f1e15167e1a189a4831f167c48140e990661cfc2158d59031e1424074937b0ba1063e42584dd0e7e10d40c7873e919f05d4426482b8aea159c41586108313062447b85fb12d923361b4937e871f0e3c42648c9816605ba39fcd590e7e2132463c50b0ba11cfe39f884a916750cc29e48a9800e090a449d10d226e0e748b2486f90de4ec243fc33327c921c63118b2890df0cfc44d486b864231723cec72f065a1e7242cc987006e21ea427c523116d213611488ac909708e4419c8ad04523562415c5150c1d200e0a28f8c8f5f0c6454c422984521ebc26045a19166223401b831f10aa2c444508369016a145c208840d0be210ac5ac42298f5e14cc114833102ed08a63d7882b10061bc42ba856f0ace009400d801300420d3c35a866d246e0a0c09785a1099e1b5415482a71cb234cc114902a90571ebc415834f100520ae012801b04da04bc33687af100520266de81769007224c16b889a8f5f0d2c399878b06961ccc0b8852106b60ca419687af086e21744b08878900311041ec47af8e660d2c1ad832d004a006c136812f0ff200dc3d747ff8e660d2c3c547f986961ad416382f30fcf1ccc99d4747866a1d1a3e2c3670f8a504c1ce87e587563afa3ecc72b084d1f161b390f10a3644b23dec35302ed0dfe1bf84248f674d743f8436b821e0daa3a9c7530fea14da3d7c93b05a6249a3d6c53723da240a3d5c1570a2e47023cec34b06b51e3e01b88b28f170c9c1ad476798fa0d6a3a6c6850e721df23a3c0b32399100e21884028e8702d45ae472d843609cc4db436b86d6144c9d647118a2e02d40b746e586d64bf2350c33902dd1a7e1a891d68d1f0c9c9ea46718a2a2cda336c283069e360232cc3690c1602dc8f346378dde055c28c91c08c3744341ff8f2e8bc70d1c16145e1832a0aaa2cfd1ed0a79163e20c8f3a8b130cfca1e45838ee21f021f9c14f09ae25741f9886e8a9725dc01b88748a1b0cfc32d44018a3a148c28f8400845306540df8228899b0d3c670416181fe05820d6c20d035908e611c878302ea130644682dd11351216898915722de4cac851446988d2108c20b8f5688d3428c20c8f5886f7142c296872d0aa908e61bd86f1003611a41bd852d00f21cc42aa823906f614b439885550a12141c1b3802507b236942d08cdd11660dec1c78d550aea159c3068079090a17dc21891551f8e04f48094485899a21c21c7c1570a1a17421bdc079113a130403c837b071e15d42b7862d0a9625b44c384310c3a381c70284848a9713340ba85750ace18342b7862d0bb605cc43d887110d6216430e85f704fa439a260c079071e03a42b385750c1e14241b480b7081912163d79170871f15d42b3838f088618321c7c01b071e11a64a98484871f001c18582f9085605d42228243127e25744af91db11d10dee1b382e328fa0f72171c079113908e6285850d12ba00dc437418f886225520c4c5f70bf223b20aec583218504ce8639033046a3c3a03dc349250501e603d8079072e15bc2b38189047205741d084c10266177436981dd04161b34884908d2216195c030818e82bb130411c818900f601e41cb856f0ace0d9c09990f102ba1774369820d04161b3487d82e3211643f414a82b5087a24842ab8934847301ec03c83970036004c1cd83ad098208e40454189898206221aed0c5076642ca0c4c367031104ce1b3813321ea0ee48784133874e0e84881407b80f20e3c1bd84c10266082c03d908f041a0b8c1ae81dd08d2446203dc37b09820e3c03c8133041a0b8c10581dd06ce0e6401e909d00c206242ae86d322b601ec8ac44b781aa3dd203dc07b25410dee1b3807921e60e3c1bd9097041612da25dc0db1e410dee1b390f30976413c1c781dd00f2130489590c301b60dec1fd8f208983038403c44bb86ce43cc1c78079041a12de89c83af01c244aa1c7c079072e006c009808a87030e7485b435da19a0e6485b42e386ce416c048416b845a3cc2099c13322020e748a9413387460e648874079872e15bc2b3836700f216e42ee836700f216e42cf86d30d9a0b8c388816b041207742d08133071d05ae1ae807906ce0e048a0913f212e195c45d82b50b6605aa1c0c39f222e445484785b10cae22ec15a816ba4de1e32099c16b0e220d7403c8025003630e41c0839f222e445482285b10cae00bc9cb877b262e1a7c3508491056204cc801438182d60a441ae836700f24a7c012801b002643cc8a0913f209e00c42c78657272e1e0440c867108ba0454198902b026604fc1c042e386ce01e42dc859f0d9a1b4c0ee835d0a96009400d84bb00620e7c8a0913f0b1e195c26090970412413c9cb8295096e1e0437b879d0e7a0d4c171813f056204b41c044c186ce44fc32b88bb056a05143c4878d1f7a4a943ce816b052219b417186f706a61cf20b5c02500260dac0b544bb86ce01e42dc86cd0da60d7494f81b5004a006c00990f3222e445425d90451a6a423c3a18483092204bc801416b82d6046225dc35d06ce01e42dc86cd222e1b4c88a86570a96009400d802f272e0a5425b87810dee1e7439e835305c604fc158812d200512de01793970b220a543c088190cd90e3e03c814506ba0d9c1c7839f1f790e061ae807906ce402c1cf900286bb0d9c03c85b90a960e5c2ba856f0ace0ea41da85dd0cde157436990fd21f6) (q (ReplayFast.packedGroup 6 0x4ab4564405d9c4e050c690403b9c4e001c6ab803b1a4201746fb840b03f901760098d2100ba0acc180830703620b0c37a86f302361714140855d01f224b42be42819c4e06de71d83c51bad046e69081b11c4e001c6ab8dab03e613dc27e8e5f0956122c41f8211104100ee6d5803b0f121e3491487e902360e5472f85b3056a1b840038d57107e120c3528559103e036c644411b9bee0a0408d8e53084606da205c39b1bad0ffe0038a911682157466442818362389c27b8301060e13f416284a705020524679411b8362046a01dc0071aae07cc01d8df70b6a21840dbc0d5197900ee0038d5703e60e5472f85b3056a125c0db803b1ca50ff618083070d2e0b1493943f9889e132c23b43f580260d3410f8283095e31b40ad82f70cea009c9a8916a87e70c0c17a82a48163004c05480b0815b004c0569062871f104c1fa401ba6e6006a1b5c0130b3a2312171c0130336025a11cc00f2585053e76d81451f8d0096012814f1e520fe478d414f87fa0ffc8804025a2aa3cc41fd911080372f1c25c8bca8027053c1c7814f0026006c0bb8239004a0fca0a7c14f0026133c00d823902ee004c372810f0981053e45b852905c6004c1b588ad09ae053c44e436b8026006c44d853302ee0dac16e888c85c7004c00d8239115a05dc29886e50c6e043c2d040e9868a102a009c0e900260b8c11c85510a8e14fc2e882ff0e1d0b8e4268012804b03a438288c68027009400982e3047205cc2a885470a7e04542a5885501fe22922a5ccf319e24702171c01b115a152c4a2895109860b8c437454b916e22b442783670fde14de8d68e3c88d3130c219c61d2761102e30f93b0880314b4390438381b610321b4c4370c3a347a1b3c4370a750b8e00d861d12a108a630e9182803705c442a878f11f605d445688cf109e14ec3f791f7235a006c0748659116e228424788872552030c30e93a683c70d1c9ca41ab8a46123a0c4c345135105867b092c121dd01f61a491d680f302cc120405981ee058a01bc72f1039006e02c8175115a006c2158079258e15d42b3860f006e23dc03e8771070501f642f942912da0254466407982e205d44568079045221ea03cc175115a05c402c885d003610ac2918961258e21e202cc175115a08a40ba88ad02e2006c21580590882148403c807d0a9621d428a87390f5a21fc48e407d82ea22b40b8801b08560164290844100f214dc3f887710fde46b403e885d10f6258477a88792596219a03ecd6505ca0c849df88f880f312cc03c871680b305d4456801b085601f43b887f100b101f60b8890680b314ec29e84b30801013e81c81f91d6900ae82f81f303c235e2010c32d2419006e44188fb00420b8c04a8189005605d44568367009e1eac00d80db0a1e14541ec85210966258443c816112ed013e274801b8aea159c01083690816183c1718189072e0fc4074836701b603441ed801b009e44c488390d31ef63b74139805b006201f43ad875923e218d440a880b01221bac851401b8ade159c00d801303ba06ac0f192cb0f6d013e02c86eb0122013c2d6809100aa37c403e84230eb63d948f88814809f0d9c8788ecb1eda205401e804f272101661b3843321e23b2c84a90c11eda00c42d780590ab6093c9c2443381d211a421985ad8846399a219c031086511a62118f648867015403e862108d248043ac4189913a00840ba88ad01d201e42198171031208a436c85ad0a2a493c42c45ad804210cc0c480790aea159c1b4840b0c1e0cb458e418983121f12219c02101b60b8e1b4840d1056103a0c4c175087a22b2088c3211ac900860ba88ad004210cc010856f0ace0b8c2ee8189153a44140888091007a164c1b3912f05c616b41058edb21a20e7c02a89bd11e63cb22d6c189153a441408880910b260774074916706ce44bc85080610b5a434441487892452207c79680cf08463de22d6c20f022303a40c48a9d22ce0d9c89785ad220a0b8c104876d21a2428476d824f073e00c408842e38aea159c308818901d2459c8af864121a106260c488db0be203a432392aa831317c401081890e72510436b82e291b703a48b0863d219d00862b38367002623ec47483db0042024404481aa804315d42b3861111f6236c010873911b70d9c47483d70aea159c30888fb03122454897910522be1b5446d916891d315d42b3861111f60e5c1b3890d07b21db404888e90312245488291550da645a479a90d091d323ec486836707b21db404885750ace184439c80208c3708d411690d08043004c01093eb22da030430d88e91e5d24562ba85670c222452486c171121924560c4916c921b12cc47d8175115a14f43f88771120f228442a885f110523ee0ba8437115923ce06880130042038c0b880c091df08bc6c948ed81a209aa0a9c0071a8234b42338d4e8057054c06c802a91b70a5468941538dde15d42b3836702a618540c48de701d238fc2118cb082a70da401584ef16961bbc2ba85670c1d00ae07483670056381c6ed81530846329a0a9c15311b500ae46d802b02a70da427780d1081900ae074802b02a51d3e3a786fe91d308d447648db82ea22b42ba86ef0ace185421b81891c0522a618588a891ab0e8c1de8ebc82a703a41b38deb02a6376a0f1c0912756078a219c42f08662552468cefd07f63e22425c5190d0604640b74833864e) (ReplayFast.packedGroup 6 0x16f41058c5901aa0bbc135418b8076014c180830703161b3416241fd94be2654516922d14b5062e37a86f3258a004c032808b0baa17642be80230259014e01d86d900a50396033820b0f3d014e01d86cd06020c1c163805300af16f41058cd080a7035427e84f70956001c02980e102d207cc0f08d5a80a713dc27e84ab000e036c07081690f7e015c2ca805280af1efc18582f9000e090437a86ef0c1e014e13784f70a020c2c180826509de1bc427e82ef01ae367c242922f18fe0aec71f40398baa4bca017c03b000e0be4183802f00a608440fe8057054a036c66f80071a8a365c0f9830b0a020be427b84ef0dde1bc427e8c770482486c116803915f62bf44d98781029204ec07f88191c2a34442a88bbd15f238dc29185390fe246bc24f85911a75015e0fe802f000e014c1088067243a35146cb81f3002601040038d4502f20c2c28080d501b632b40498c77011a009c01a822d01ca03ac0c58d110ef6015c004835f1b7d07f6017800700a6084490e8d451b2e07cc14a8e331b7e07f406a80db01c232b463b8dff05020aec748859b1c5507f60038d4501b6038463b82031bfd014e01780071a8a365c0f98dbf00a60ac45518295052638cc66f80410eee3444045806703fa35ba158c053005e001c17c8307054e0a94020808b00ce0f12029c053005e03841404053805e001c6a280690562014c149879f19bd0ac6034800705f20c1c3cf82a480a700bc0038d451b2e07cc96b80530f761b1c70a8dbf09de13f4719847708ce2a9a029cd6f06020c1c71b82c5013500be0038d451b2e07cc17c8307186e086401782cf054e38cc14a939715461dec31a805325ae21c2029cc37000e35140f986f50de235bc02992a1105238dc71782b10b7e378c5da880a878b001c6a28d9703e635bc1fe86c71c6d0b3e61b86d50f250ac61ca8bb683fb01040038d45002e01a408c8de308e638541cd81fc83ef001c0fb81eb1a490a06313847083eb07dc0ef8d6e836f001c60a822f1875067e00381b7033e35220dbc22f045a31ea0d8c0db0481067e1198c5a81bb046c0cf822f01ba1e9c6b9419f89fa13bc23b80071a4a054c1278b52823713f4277847715062c5c0a980dd83be07d460c40d78c422d5a02ecd8f082e367a026c0071a9a08bc71f403b8076312c06b8e3b009a03746fb839500b903760038d570b0e07e401783ab256e052c4038e2724520372026c0071aae035c71d85870236013401d8c4b03f2397c2d2819f25ae37dc1d592b7027e05144028d2119e649dc075935b1cb9067e06b8e5f1c76001c6ab803b189607e46c1821507fa0edc6eb40d78076312c06b819f0da2397a0cfc013023601340038d570076312c0fc802f0dea0c1c27e86d71cb64e5c3bd86351176360c0bf85bd20ca1eda08dc19f0236004c0cf817f0076001c6ab86f506161bcc17c8307036238ec2de857d0b2e16549ba8e5b0852391c6d58243052a08bc57841b18076312c0d8805c81bb03740c841b18b4e001c6ab85870076312c1d5804d03f24adc0a2880519e649dc075947f1cb9067e15880071aae00ec62581f9005e0c041838d83058a0b0c1ca81b6809b001c6ab803b189607e40178301060e0134158819f0362360c1618073036f37dc7cc878924524e5c0a58e5b1c4e1b2406e8e351c7506c602680071aae00ec62581f90dea1bcc0e2807503a237dc33981b11c760eac4f841b1800e355c01d8c4b03f20be4183859726ea396c21482951545067e1808307058a01c4163404d8076312c026807100b90136009804d00321bd4280830d09ee13bc6c181b11cbe0a046fb8073033e19846908e2701f20acc0db42819b0616d40d88e5f000e355c01d8c4b03f200bc37986f10296389c3658e5b272e1dec31a880b269a3484035849b197a1b1412b85bf1ca506c66c180071aae00ec62581f90dea1bc40d8806b00e632f46fb842908460ff47298b8b042906c601d8c4b00bb04fc690403b800e355c18584f706020c1c27e8dab03e600ec031806700d2019465e82651b0637dc69082c3049a0acc1ff8e5f096212445a1403b800e355c6d581f305f20c04277830709fa00ec02e828103621b4436b82c5058e0a9c10592c90f3e00fc679847f02de0e3a140c0071aae0a5436b8e5a8363017401d80071aae36ac0f982f909de0c1c27e86d71cb60a9c0d8879f19e6375c23f93148363004c3688e5f0dea0c1c27e820b20ca2f546c140dd800e355c14a86cb1cb5017671d803b01ba1eec6fb8dab00ba192c70840dd9c7600ec0038d571b5607cc17c830106b60c1c72f86db1bae03740d882c70502242c6fb85c926f90a060038d5705220a4c679804108e64aba0d8cdd7000e355c6d581f306161bcc17c86ef050233cc020847303620a4434a81190b3603ac72382431a4208bc15b82dd15fd06c600381b11aad0a060038d571b5607cc14981b19216046e96b8df681bb397c0038d571b5607cc17c8301060e360c10882c5056a1e7c67982a505262a7a02ec0071aae07cc02e9229100e2bcc6eb405d800e355ca3b80dd191100ee01d8d8325ae004c0bf8e27000e355c6d581f305f20c041ad86f506161bcc27b84fd1bee102c02e811b094e171c23a82c10afa082c371859b1c76391c1218dd7045e242c58082cf160d046e7138df7081601740038d571b5607cc5f98e5f090e)))) (q (q (ReplayFast.packedGroup 6 0xf160379218870f17942e0806283b314ac0ec401380264dc21b9c01317f10b9e00982e68603004c64242ef80264cd2167c01318150ac60098ca0852f004c62a428180261a1a118c013046107be0098de08387004c5aa41bb80261ed20dcc013180d06de0098c3c836b004c64c41ad80261252047c013011d066e009819a8327004c4624191802610820aac0131525054e00989de823b004c904411b80264f62081c01320c903ae00992a281bb004c94940d780261c3204dc0130239018e009857c804f004c013405f864e1d9a028c52f0d661c82026c043035900ee15a804c8073001c6a982951cad00be01c802f0d9e00ea017c05f00c600bc04d80d701ba035434c87e300a20ef44224051800e173410883070602014206ecd67077a035460c40d781b2017e031802f0136017c01c84b30b9a00ec003830b06020c1c36786d5058a084413280d701ba001c18382f9054e03ac54f82dd155d0376185830104ca001c18382f9054e12cc3788d251ab635ec64b82950aa22a845568a8f15520cfc12893b081af0c2c1808265000e1734108830705f20a9c162805f0e7603740818d251af60a54554843d01ad040e003830705f20a9c075c007056a369c6a98e5719720a541268a8e81bb001c18382f9054e1bbc3788a9f15762af455c8203063e191c0734063813600bc2e68007042200bc04d805f007200ec07586f1005e026c02f8acf0dde2b3401c84b30076001c17c8301060e148c29c87ef0fe246b48d780630d2e0b14558831b15921b5426782a701b9018e378802f0136017c5678523007212cc29c87ef235a018c1858301285a1c4c8ff8a9480c71bc4017809b00be17340038063042a2b3c3778acd007212cc01d830b05f203441208a8303160c8c2f880e701d7154456540e78a461d3a031c02f0136017c01c85cd0076001c17c830700c608443cf82a515461b540cf409b805e1734003809b0432345c07389f0813700bc04d80e1101a19045b4409b813603aa073c0e7005e4b5c3c240eb8dea1bc40c940e7805e4b5c31140d78de22a3c55681891551026e04d80d704c20bba06bc09b005e4b5c2e6830b060209ac06a8d1701b21a644f8409b805e1734003830b06020864a2f80130de61bd40bf81c30afa1bc48ea405381d64b6a01cc09b007200bc06b8dbb25ae001c6a081fb0b0e1bcc3778ddf12164adc1488053100e47c491481ef01ce117434a859b11de386206bc09b005e00ec081811b0b0e035c6d881fb256e201c914814b1846361ca3b81b881af161c0fd841b02a6055420f8def036a00f42c386f30dde47c491481ef01ce064422e82910d2a166c06b8de682ab161c37984f70dde13f46138c4312164adc148880723e248a40f7881501ce117434a859b0d8e30ec2538c470bfa121c5ed415383f6106c2c381531bde05540dac8070ebe1b1c6f941559e96334c0aa81431a09054e0fd8f4b0836161c37986ef0b4e242c95b8291100e20148f8927703de105422e8153036a33ac34a859b037506d60aa80e11a11054e2c392b7100e1a8c20c815318ae314c0aac0eb00820f9a0a9c0cf192232ec646411b800e140427b84ef09fa34b4932811b0122192c694411b800e34a40038201083e038460a4103a5ae00e206ecaa327be2b1a04dc039013600ba06bc22f1b15026e96b84a4807300bc01c809b01ae30cc1d98c2281af0efc1db8dba813700bc2e680070072085402f82f9060e026c1538aa301ae0a5414b40d7998e310a04dc02f0b9a001c01c82150de2017c5678307060200ec36382c515620d0c332809b05ae2afa04dc6f1159e1bbc566802f00760be439d8acb01360dbc37c8a830be222a204dc523105e20e48d687cb0e3218fc29d4039807600bc01c80070b9a084402f809b0d8e035c25280a51709035e3788acf06020c1c1618ab109ee13f425583731591026e1808307005e00e416180070b9a084402f82f909de1bbc27e82a708ee026c55885cb1af60acc68d409b805e03841c34039800e1734108805f05f213bc18384fd0eee0a9423c809b033e2a8c55384a5072a00e204dc77709fa13bc23c8007060e0be4152830b0a021bcc27b86ef0d2a166c12192c9007e062c208921b15022a1c5428a8313460db40818cce80a70a5470f404d856e33e201cc30706020b1400382f9054e054c026805308ce35ec01c8e5680a70c1c18082c51ad600e4711404d860e0c041628d5f1b9e00e60f0809a805f00bc01d80530db21bcc01d82810da6001c37a830b05f213bc27e8039009a165423b824301ae364c6d18203183a361c23383b516f9035e27e84ef08ee001c377805d01ae03746a08d4f1a5a0ed42e540dd81ba08bc70c8dc31c820ed479a40dd95062a0414a8dcb076a387a06bc05d000e30540db8ae718850176003805c809b1bcc37a8039009a15c42ee405d83e607fc60a404d80261bcc37a803902aa15f42de830b06023e5c13386ef05021b4c00386f505f21bc40da804d0c1a183c120840900ba035c6a68e1d1c963cd46e3404d86160c04133800705f2090c15882030236037402642b195462bc413c8d0a8073004c9b08038852f30540a58d408503001c17c830704df1b4c1534203800e34a414a8da280bb01746c5419f800e067c6a782971985067e14a92808317001c0cf8d2918c608d46cd4053805e0c2c18080530316) (q (ReplayFast.packedGroup 6 0x6040c1817d0dae1b2406981f505361a1415082f10c1e0994162840f00a607dc21e8fa7207642ec86890db075a3d2a0fbc8e505ae238a0fac03906e205da069c0d501c2036c01c817f03020064011818302e6034c178833104ca0b14029812d00ba079648782dd1255034e06981f503ca22020fac0110046212a0f2c0390aee15a4307840f087a126c28040d3807215dc2b486850c1e103c4408897087a09ec876405380a6237413d890080a709cc13b88e4807300e4178805302e20aca02ec4150825014e01c82f100a6060c0be834711c60a9c1a488fd069624f42bb85710ad21a1402e408782fe05f43a4903e80bb18bc13f860f2815014e01c8889068e0b4c447403b8c320584128824f1eb500e60fa8371010e0be437786f10aee15a41ad860f0072079490e848511ae236446985230bf2034c4b040398aee15a4377860f005e05fc00881830da61b342ed82c503ee062c101805d1182230c0cf803900a600ea101c6ef04060a646cd405d81b601720fbc8e111720b4447141f5810e0be40c1817d03ea09bc1ad41f5a43a021c0f282f90dde060c0be88d702e20a9c15285f310ad07960bf817d03ea365c69481e51ab507d60bf817d03ee07d46a240878302060c043832d061e13c400185f127c5021e1358087046a0caa27ec7190c7614ea195c8f50656216c19388e106e223c472a81bc890b05fc0be8484846b09ac11a8086887b17e42fd896a810f060400c8183010e0c3a11ac35904d610f406d823484ff17e449b423582fa08d439f8f17046b05f411a8233207d09ae13f832726c209ac43e427f86b606040c1835904fe0c3a21ec003239e0c9c21e826b85be09ac16c890e887b13f443e832b064e0c442bb856906b2487427f866506e2176c30785010a9621dc21e886c8a9722bc72486fa8a63392445f44ffa43a21442bb856906e2176c30784ff0a03247c489843d81c210f48b644ff8022008c0be811301fa3f4414a8f9c89fb05fc0be820f10f913de07e887289df187449444c18032008c09744a59222468c494426b82fe00640118183068e09ac0bf81830bc5126e16e8896892f03fc0808862892b125424b8fbb07623eba24bc39f074a3ec224ace711cde0e64739437191120b740ba889686d709f48d143058d063612161c2d305ae2442159c2d30536222213fc0110046055c14d811305862224011801904fe04b40bf817d060a0a4c67a82b31a450c1666282b3197d0b0e011801904fe04b400881570536044c17f817d10ca243c07e8cc1197e0b7414a8143125633a466c86d506b509fe17f817f0032008c0c1827e85370044011818302fa0a9c152868b02290a662fc892284ff0b0c135d2e30589094e49182dd129d08fe17882c2843310c49d341d58b764b3a0cdc1bf246d06360ac815b004e094ca0e406d86920c9c1ad821f031a01b418282f7054a0aa40ca819b0da6358460d8175016e034406f826500e207ec0ea843115a9075621789f280db075421b821f043201b41a48327239e31b40c680db01a2037c08d826500e207ee0fd8e83028a3e2a0fdc13b027e39ca0c9c26b032609920eac349064e0d6c39c806d069208648db8327239e31b410f835b03f646942bd81a3008e023c11f8f970db2036c06f811b03aa0f6211fc21f00da08641a48c6d064e473c11f80db01be046c0ea83da847f01b40688349043e086425791b700da07ec2bd817504ca3704033807501be29744fc93e906e20804a098ecf07323b0a0fdc06d016e0634036823f0556166c1a4860d01a212a2036c219095e0d248db821f064e471412081a100da0c040648dc080fb10dc5ac406d864e087c1a48bfb00da032c1b5406da55201b403e418d843e08641938349031a310417b830e83ab01bc03a8264831b0d2410f818d234a0c9c10c829b061e066c6b08195054613c427f939b07ea0114636816701a2037c132811508ee20941a4832706b6136c36c829913e22ce40ea418d81be08642f88003095e08fc1a4821f092a15842ca80d104ca06340fd8cd1104a0f7402789f10b724d5c2c5824b8af23af20fdc4950b2a07ea0c6c21f06920c9c24a860901a209942ca85610afe08642f88003095e0114636808f06b608fc30c822b0522092c0c681fb81b627520c6c55109660d4c668882507b6013c0fd827f0f3648a40c69047248202420fdc371158a2b2c21d88b2809f3a6402781fb040a3a3a24ac349043217c4001821f064e2fec0228c6d011e179406e80d100f508661938307000e0a9c3458218890b084401588b884330d24193835b02ea05c42428307000e0a9c37a830b0dde1b5436986c7043222a40a6824084330c1c00382a501ee0a9c37a830b0dde37f424a818b0cea4bb406d80d1022a4e5410c80171b81125633286ef131612546348b2f09862c9a24acd931c2a191c70c4485860e001c639447f8d764bfa23cc5c1088a485a1fec3fd0e4911d618c93cf06a902ee19c8519021a02ea1b5c21f06d511ce10f920706d709948e6836b048111c63b891af235110a628c93eb0efa0ffc98e44218ee246bc37691bd0df9107e9cb86570ef64c5c3524415856e0acc84344139ff60ad47f441558ad60a0c2b6856102a9102e74a840e881317e43f5883710721e5c3aa8237190e1bb21ffc337251e4bd48f9860100c50ff62df91f30bca026a1f3c6b50cd5) (ReplayFast.packedGroup 6 0x13f6373836506c6139c3ea93d10eae211c6c6863d0e31138629687310aa911ce1939296826b0ccc34281348853059c95f811887ff026c9ca43fd8b7a007a0f6cef303da42a21fac32516b10e1e2878c69093e03dc41c8ced26310dc62ff801e865b130c9ef8835107213843e5871e85df4ddc27f42e783c24a8201bc34b065a145401b429b9d7607b48444299829239b214bc04920850a063d487cb0f4646b419f852309fa11d2135c7310801094e2188e3d0c3a203a118c5f708e9081e103857483df166c2f3801e8023004414041c3802211ca0dac0110add00de0088036835b00441fe418380220e1a0c0c01107fd05fe008842882ab00440aa417d80220fd2056c011015902c600880b082a70044173414d80220bba097c011052d04760088230823700440f741038022070a06bc0110369034e00881ac813700440a9408780220472031c011023500e60088102804f004406b40238022026a00fc01100c50066013801184a6021c0bf818300220b1406980390e720532008c17f003e05f401580870da6094c00c802305e24ebc1b8826b01a60d3c164812f02ee06040be807906e205fc00f802b010e1b4c0ee85770ae215a400880230bba1cf42bc86110e22376408c426b86ae021a129c17f003e05f401586cd010f007c0bf817d010e079c0f9902e846b079c0f98e8c81a7007c17082d91255028609e81471cfd021e043801f8b4209ac43e801f0022060401180a10b1a4714089829b01a605f43a28fac81a721f40c0801f0b1a47142d080a102fa090419b829b0022008c089826b04a608d423e80d305323eac4a78669128516362c8887c814321f40bf817d014216322d0c87d003e06040be80788b2305fc0be80a084d721f400f822b04d516360c0817d266e00e22c5c5f9086e46c22c3c6831bb113e617f84f90e1d0b4604682d08a270ceca1e42818502144c08e8d8489471454251430183420c0215fc2170086084215ec2bf057a0c3a2bfc28927ed15f6357828b058d15ee3328c608abb1b742ae86e28af30ce49d2457580863f722b7c15902360bda2b6c521097a159e21b87ac8ab717dc6404559869a1bcc37892070dea087c13291d501b911ce1a6821f04ca072c377833708e6046c0ac90aa88e70cdc377834d043e0bdc91d84728a970c5c39a451b8a5e1acc39583510e4914060598b5c89ff186c78844f7817e1b0430583770a820912185c271061513be1d4857889830ebc28d44a585f626c20fac50703e90c16288830483b3132c0ec449b868e48da1fcc50707f103961ea80e4892f145434641b785fa06da1f3c73107cd01362cc804c890b180c2f7443d878e34da15cc6e90571106e19a92e683df0d340f7430b867a1e520dbc30b036d1056267847687fb0cb41a5803686570a2c33140378e5e0ff401b42b38e5600a2150c34b0e6609b2135c32b0aee15c40bf8181030605f413582a106524e6c12085f1000610540a684090c5e0d1c1ab82b301a200ee01d8f85049a42ba159c329030205f447e8079056510560c081830de20d2c187414d86520532150c32b030205f415091a5053205f4122809527360cd44348337129e208c3bc883b0302469414d849f0cca48b44a1931b0fe20dc44a580110046044c2728947099e11f2150c26b065606040be889705420bc412080db04ee09f49b088bc854317c4001818103060a84204c6ef25190a860a6832f05ba0a6a135c26b065605fc0c0817d05420ca4204807a854305f40c0807910d20a844a7841508361de44a0883b016e49ac45f42a1854205da20dc325082a1de441d8a98882b06040be8823120602548e1891084d70cac0be818100f209ac14c441386a20c3a204c0d1048101e619a80788657007c45c803905c223920a6c5770ad206040be8241029a4e6a168c035167649c2161c31718990a863c183708537244414cc2dd111109fe398826c84df0a9c2f982a484d70cbc14d42538db2487211ac6d32439080e3b8890283ef3bb480c81391f9907d629584cb0aa9079612b825120f9034e24b84f71235014e28c86a0803f4d8401c817f0302007c02980d504ca09a41a89246803f487406986d30d9a4d8400c802301aa007c096921d01a61b342ed86d326c2038406a85770ae205fc0c0818302fa177c16293af069e0dc431781e5086a10dc4ad41e582fa024486990d5052a13ba00fc03902fe00440c08019030605f400f82c900ba24ac47181e500260a9c9d788650666099449b88fd04361022069d21d0bb64d840ee803902fe06040be80d501a607d402982650bbe4ebc0f241f583ba48749b085db01a6035407080390aee15a40bf80110046060c0be81f50c1e18443be85150e1621fc178831103ca044c16286b50d7605a497884a483eb077490e93610bb6034c07080db007205fc0088019004605f400f81f50da207dc10181e500260aac2c68115099e103c26087bf087a01747fb813304aa124449941e585860792101d21d0da205fc0088023030605f416282c905e24ebc1a784c10e120dc4129929d02ee0c8c08c8711094a10f4978903a83ef05fc0c1817d11ca07dc16e82c5275e23820fac1dd243a4d842ed80d301c2036c01c86dd03ea157447341f583ba05f420781f5087a16341b8877d02ed07d6874903b2176434486d83ad0835034e06a80e101b600e42bb856902fe))) (q (ReplayFast.packedGroup 6 0x3fc5b9479b8bee2cca0d7cc350d12007a023c1af0092011c02945d1a35e17423cbc04300820fcc66a474b864a2c4214dc29b03fe1d2a2e8d3b50ba1058605e8630807700ec0b047958a424e9a3c9c0eb048118be2f285b70c5d06662cd82ac817b088c62240ab843e02f410f81990382040c92480aa8f1f165481a43df9d4e1aa41ef478d87da024a372d3090dc91e262978c9c8f0b04fc80746e58dca18c23c0c2470b3a18322bfc1290afd1dee82a824688d711ac86f4777843e0ca49de91e48ecf30d43514299a64a052c14c47618ac23d4a3afceb3028639fa3acc15924411d4e8a582448723065461c91c483b70e440ed84ac8e9f3e9409d8ff482733f0c76b8139201d1d2e0f38eaa8e8b27f40c489e88e7f13ac35b938f094d1676123859d0481197632e8f468e4b16c43504481839604ac2404723877e0ecc75f47219b9a0a8c902471d889e133c837444d889a1c7a38cc2830d760d349ca82a91c5a498a38bd2c524c5042608492048e27113c253807325a91c3619f833b14911c263508bf48e0b14540a946fba3d6467a375cdd90be638022e3c52f0e563692004c0090ec111ae7d2846b216d02ae2e380ab00311b96111824688271bc410f84128dc74b5c84e46cb825604a400c46c798720902362c61d04311ade27591fc859b0a0c16646a18c12180c00f45c78d4200620f6c5c703d90dde34283768d631b1c15446ad800e33fa355d41309821f9487846a38ba6175c00f432d82020cb2350c0eb25111a6612082450b2a449234ac195238a09143808c388233005c00581188d1f16dc134468d82ae087c21480ed08111a1e21f84d707b119ce19b80288cd70c5426187348cd30a2400c46618e564bd40c0928f02061ac4391465f8e56060232cc6ab020518963038601003d186e3428a7e8abb1594814416d8dba15740b686e28573187c10d82b9105d162e19f858a8bdf14ec8f587f68ba31dc48d545c7840a38322dac43f09ae2b922d8c6f3247500de01b874a801300dc00445af8cd249b22d6c509087e137427045a58a9e3bb22c6c5530a9e44622c5c33d16c115be31287130b62109228ec3230b15139e18f8b1089270cec521448f8b1a1bf2237cc3907e619940b3926b0df111b62618a6a88ab078c9fa849a84df0cbc0ca828304dd101619f82772342123a1b2c277067a49721b1c4b3070d0d861419080860b10dc4b042e58d0a1ce4a254281850236320d6c7b30ec500de2e880370b8e0b9445a852f0d660b9445a85d10b5a18643109243110900de23685d102a20d941b18037114e0c1445886e7035900de2368037113217441b283610a3e197c3f787f10fb61dc42da8492860b174420287dd08da00dc44c87f10ee20c148cd4405806e22642d2846c86bf115400f403789ce00dc2e882a10b8d00de2e8846d06ca0d8c01b88b10dce05440d6c521266100de23685d102a20d941b1840509ce00dc1af81ad0a3a4cc201bc4e7080a00dc273872f080a17bc2e840378ba200dc29e87f10fae228c237846c806f147401b85af113d139e17288b4880b4b1c172861b0ba10d7e1af872f1ba90b962e8846d06ca0d8c37481510a464cc426184e70ef2240c20288a308da1744273877905ca059404a816301ee15bc291836506c650643f8853b08561ba40a8933109661f5441c92c71f06196431d8925195e245a32cc46d0ba2139c3bc82e502ca0d0c291836506c650643f8853b02a21ba43ea8839127232bc498463f8d1637622b7c56f0ba118ee345868e88df03fc23744e788da17440a8836506c61ba429184e68c6f1adc356801e860b03dc182440588da0544202445588aa30a227ec5f704ee11d2236c4fd08da22aa31ac335119116b621b85ac88db11b442946278c4e1cac028826d0bca0d445a446278e564faa2b7c56f1131188e22084ed89da103230dc4c3097a25e415089708b8f12f445345ada33e1f34311446d88da12f4453846d098605c444c88a31b3216b2237c35f06ca11ba236c46d0ba2148c30e861a88db11b445a85c7114e0a8444c45c789fa22ac4538627069e171a313c5210d6614bc39486190c3710dc30d462386c20d8c2908424882b113c34184148c370d841b18753084911b623688528adf10dc2b745ef86be0d941b18dd51ba24cc2236c46d0bde05c409288a31132224416e871d111517be2e8851f06c20d9424987510fe614e20d6c5110359178e19c82b288db1744236852708ba120c27e835f06c2178c6db8dad09be0f2c60f853906be0d941b087ef0fe21f6c3eb8493027211ba2f1c5270dd20d941b193308b5f13f421788aa88db214c23688b1116a13f41b283611156147c2d7865f11161fbc3ed8493023e0494336889088db174445a851f06be0d94395877d0cca11b43eb927c8ba313f445545cb805e1412213c737084d15be294836106c615ba2dac13b233516be1af836527be19a493f44058dd20d941b185290809164613b8319086216d227ec59109fa16bc45844fd8b22172c45a833f02e6214c0a8852909f9172e2c883e70b8f0b5c44845b58c4220b22d7c7830b5b0b7444545a591460d7c1b285a181fe1dcc6b44387870e199457284ed0be2168c930459182ea22622c6c6650dfe17c45724577888a0dea2bac5f10af115c639b85548adf38f430e87d08ad3022491f4405880a4efa27fc5f7117d) (q (ReplayFast.packedGroup 6 0x10ec0c484ff0406285a0e1c523097a14e43f891af0fde47dc118843b0312263436281c3131617bc965899e838701b40e1830d133d08c629184bd0a721fc48d784ff0406148c25e85390fe246bc27f843b03124b2c51241ad9336148c1898763035a1fc4506877100da08c2189c43b03122882176c6e907ca18748e893bf084a123417687d2861b1f6c54c429d933608c64818a32834b28ac9588a4e82fb4d5416440818102038a095c31b1321035e06b830d02f90436425883f021a04ac14e81a50a360c4c42682d7160650f45d341a5825620fc425810d0626211c086884b053a069418a8a08834b148c086883f109604ac14e8313034a118c11884c310521cd2231cd99053d0c4e0aa8408853f0b7418941a5867e29a20aac6bb069a055c1988155050630d497d84811bba007c094811b1b3a069400c82a7044a0a7a204c2dd145d0a76095883f053a146c231862910690a76095821f107e02cc425880b021a0a74204884e853b087c05985330e7a213c10f80b3066a091c41a85e50ad611fc0038157069a1aec257924b061e207c14e86db0dba1354928484f85ba0b8416b8b6b238a2aca426c33b147d212e405810d1499211e16b8ba8908b0b5c4e3483f90164da2415c73910fd202e08682a114d205c40868437233e18743f8859f0ee228fc40c92cb101520664cb8903145d202e3f8880b14cd08ee2fd827b04750bae77a8afe837b240c3b881bc84770c548e382eb04750b361a69296821b0b340868819025620ac231851b087618a441a8521085d20d619a80b3239a1d2c306482da87e2802415c2d706d22922414c2d70f8f09ec501474b866a087c059859c88ff087c03c442f85ae280c2f78a46859b1ecc086874b147604ac3f791ad087610bc28d82cc885f3bd452b410d8f66206409587ef0fe21fd43fd91f7235e204c3ab810d08761ebc17086bb085e10242e3847f287e17ec13d833f0ca227f430cc619280111fe4f3819b0f8d10be35d89fb08fe5004061842e8fef066c6ca47c785ba2802086c7f1235e1f1c40c81570e9604ac0868a550812171c5028a570fee293c2fd843b278a50d41b6827914961a344f747f78a321052086c7f71532281418f80d71455041e08681071043032406580188d1b06fc04491b28813102419c86ef069a055c05984af0d1a014a204c34d02ae087c0e18409017219a606480cb0cd1207e19a821f016602e403c91cd0b3a4edc30685e5249520761a68157066a087c05987470b6216740c948198e964da23f9c319062e267a3e2ca55273e28123a5c17105421d2c09583490fe629f44d08739258e10ec3c58a7109861f123f9c3491032080e291834904061ce4965878b0ec61fbc3f891ad0ee2240c77a8a2884071fcc3b1806d0fe2080c51b48198042267a362c0c30d891fce0d68a10885f1864217474b82560a843a589a10a4610ec58889610fb601b44c5474b85421bdc3a0874b1426148c21d87d507e91d2e15086f700da1d2c29187f31c9228e228ec62104e6147211dc85f013a08ea40ac083042508a68f6811082572054114812b054229a240ac229143a203e30f8345101b10dc4d2480b864e05c41418715132d08a621d822888c329f43fb8a12845304ac0b8880b045228944c6832508c1202e095817102560a84114919d0fe246bc0c487e4900f131c50d4805898e29823f9ca7d246228e23f4c17113411f6e19287da8fcb268427f8a7c8f2b01c409641e58f2a07947ae824f1ead1f762e18c588fb70c7c4c7418f946e063c4cf47d58bee17ec50846ada70227fa114c43b02561ce411486ad0a66111c31991710fa318743108a268f9b26843e2c18f14711eee509885f134108a621d86ad0256135439c92c70f76062450f84c30c6608a23ddc739258e289c319862114e2130c8c1474584ea1d123d9c5210ec51e5686990a3049a3dea356c2a10255188e2878622885f10bc3ca429f853e1ab23d5c521060911ce1a384728eff0c549744667843e177a0cdc34d033505561a6815488e30c942384575897a4bda0c6c2ff031905f6197817c89cf0cf419f8a2686270b5c5b5423185ae2e82095c437062608c40958369144d0c4e50c823183120c4c118812b09cd13f617089fc89cf0cf453e84fd14d10c4e118812b031229a413b85210ec618841b287f506260c5c4098a39134219443428574846304aca0a853b0fde46b46498a56825704ac1188a1d09ce299c18c87aa89cf171c136c2d7147d08c6095823104da289418c84618a422c42136c5c705ae285a118c12b04da08c2188c2d7148d08c6188833d04ee08c48cf8a110ff61d5c3d3431184ee0cf42978231233e1fec3ab82e105ba0b5c1aa89fb146e291c1888283099a06544658c9d038e02f40d7426d825609b42e385210ec61fec3ab87a705d30b5c501426d8256171c290853b0e560144136861905ba0b843fa881304ee0b5c32889ed145217c40ca8666825704ac166c521149a295437383e50a761fc48d787c70bee2a6427f84e7120a4f1437c82e9132628ac04a87d316ba118452740518e560142095c5c70f65042e0ab834f0d8614bc64e86f1050640ac08581050efe03ac2e1812b05991ed64c98903145505860ca9237038e05823d9ca3b26d2146459b82d314550b0e07f82c28f5b0b5c59a47a7867a1e9a3d5c52106c91e9e1388db88f47) (ReplayFast.packedGroup 6 0x13c4511853d0e721d3443f899d0a2a21ac532453d8a7a29ec511861f04e613c451a92c714da04043198171022e3ea22b5c6bb037e4bfc06a820e8a7b1e74278c4f114a514d62ea801e830f061c4fc44f189e21ef228dc6850506026c3fb44f1941e13c46de850d85ba28d211bc6050e09086e10d87a70caa08da278c77f14f5011e19c851927de011a26ac2fb03270c0c1438192837717dc13e847482a7187c13b90ee811f0cdc10f8243239a0d443788c6d0346023c3158629037613c40a944af869e48dc9ca87dd0e51124e13e8277153512060988ffc88f70d340df809b24991186283847a88430c9421043f3832a47141c885f307e50f161e2838c88774d04134409d8bf6027442f918d080510be8819153076a3b621e2c3c5085d092e9c485b9049510be2e092d704d110261f085bb07b10ab62cc82ac83331d4c1818198853f055c19a841284db1cc4a0342038d6609aa014c203005207c41368a4c83e307c43ff817e83e307c4101802902e20a7c52642b3824a28fa101c2b3040605fc6de84090566080c0ab817f0de200a40868a63149a299c27287f10ff646bc3ab836f07ee28242578a1c856700a4159840982e2080a18dc30d138604044ed430d81fa03fc5c34203840614cc0f8817702fe1cbc4194203a6d204340148a6303e2265c141832709ca1fc4014871514cd07c6086802914c613943f88771103105fe0148a69040607c4014810d02fe0bb41b48b9285db12f41a1869d0cb505fe0bf8bbe83e3080c0f884bd0052293419f82ed0a1a4ec434b861f143a0b840cd89f285db00a420441a5834a2732159c4091499080e014810d0566298c01484e5040628fa159d2cb00520acc0f884bd09ca299c3f891af02e2293419f8281256a0b9631e93b0856700a40f8899709ca299c3f787f1235a1dc48d7831b10321fac51f82e5141107c6014810d14c5074642187511965069616e89c282ff0b5c5d1416f85a62e5209ad23d099a1f74336412b86524cea087c12f02dd034e0928a3a805304d4086812b0052043c06981a50a3e13943f887f50fae46bc40981d10a320ce46de872b056647cc3be84990cca05fc2f2923d03e20cec51492b1148107c616e882c83a31ebc21d842f03a228443ea82e10d6a09ec4fd86190ca106963d987f1235e1ebc53a81a50e561df433b8681020648f4249943f1419074650887a70d59069616e81a51b7a2bdc3d38b3c834b2cac3d38b5e81a7043c19a802906a604ac08681350166034c02985191b7a1cac33980f703e2198438585f10cca069428f84bd0a721fc43fa87d71026503421d8a1f04ee188432841a585ba28ca09ac1350f51034e06981a4835b0b7451b40d38a3e12f429c87f1235e1f5c17082dd01a60bb418840d38f5e034a0d2c0b3066a14843b187f1235e06940d691cd0be24ad453a41ad8f5e2d7a0d2c277246a29d2069c9fb01a628da0c7c27b13fd034e19a80d2826b1f2c3d9410f80520d4c9b440d3832a0a0c27e82a5021e29ba014c12b01a600a46de813526d1034e09a80d3021a06b4528413580521ffc0954029825604d40b8818f0a3e12f429c87f10fae074419c872b00521df433281a483a3063c069813502e206b628f84bd086e1f120c7c13502e2043452841358a6604d40bb40d381a6063c0d681d1021a02cc5ae93730256294428f85390fe246bc6de8a55147617dc37c8665053b0b641c889ee83a3063c9b481ad82560d2c197835b0e6604aa0c7c0d3031e28ac1698a3a831f05c409ac12b0f3a043409a84bd0a3e14e43f891af08760c340c7413582e21ecc3f887710539034e09586f10a6606b4069806d0b5612ba069c1ad026a118c095834f0de20cbc1418157061e0884069866d099a0a9462c81d1025d034e23180b3069e1bc4197828302ae0c3c1108c790346034c9ca923718b207442e1812f18a21ca209ac461035a04ac0868481025604d425e851f0a721fc48d78a5509fe264a240c9d1090204d45e64481887613fc2328839178a1d543e586ed0a7a03dc259941a85cb0cbc27141ad825604340d6817109021ad419a80b305ca1cac28c82b30cbe014c91e81190b864c1a172c2e5145512060b88a50835b06b4230851f097a14e43f887710f691186138812a835b04ac08681ac85cb147c25e85390fe246bc9188a54835b1ecc3f88771035a09c619487e6835b27444818b7482570b940d6812b05ae2922095c12b05ca06b408684d5090209c453b851f097a14e43f891af0506055c1a683311bba118428c811b277238a46ca427189aa09c428f84bd0a721fec3ab851a84e32cb45b0858b28460c54138843b24b912060d682e50901146e50987a7144d135626a848089fb0a0c0ca82a51b5e232a26ac46309f9120616e8a3888c702cc0ca91c507e60884097807f038a4f5a189c4bd01d10bb618c8b1085cb0da40d6c12b035a08c60b88a568407349c3f741ad835a0434291843b14a212f429a87ef0fe246b48fb82ec8387072c03f820e835b05c4095c533025605dc08689a1284629dc25e85390fe21dc40d681c3040601b43dd42038fe21dc44818a38838704c4a118a77097a14e43f891af0ee2289c21d87cd0f761f94524812505ca1ce40ca87451ff906b653b9423097a14e43f891af25961f92095c10d0a6605dc29181ad097a14e43f787f1235a46bc18d81c30256))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec3b8805881f708a41418327044a0a4400481b30d76148c0cd82ed01f6305c4c58a110d16113450542ed8d760a0c193868926ea1c642679238845308941999423045208dc5068a0305da284a11bc36f12c220e421587cb0e3e139429c8a6b06c6266a114c22914e9044611b8111064617e407384bd08d90cce11281b30a460ccc4c58a11089a282c345850f1bb2113c26784210caa281a199c52301f508de3b887790fe220ec38f836f14dd03ee11280fb0bde03dc21b853b12c21fc44cf8771278506ce11281b314f903ee07d87ab133d08960148515046e0a4400483330d0a128c2ff851b0d2a19c4112874307060b5c3868a03149229043e3860a870728ec52b8365949e0d0c23442258d2a4da2084c71f09ca29aa064c453021101de06580768103110404040a9844a03241f580a90125064e065819280ef0f1403b42378ac2158c11b42cd85060b3400382a6868317dc201407780fe070403b424ba712092c2dc84ef0b5106ae39981aa8627036c20542e59bba046a161c6d7055506de13482650b6e06da158c6770cc10a769ba8c16850303841c1425b98ca0ac212ccccd04b218f4320917484b345ec323917683570c9c72840e9843e0cbc8f040bf9f02450c20c915c8067200c7424009817e03ac00480e903560a0c0148695097a0c9c24184e500661fbc3f88715235a096412d8cb71341096e1418c75068e0c9c0ab86c118f2026c22a425989ca1fc48d7831306de284a0d5c3270fcd03a601480bf01d6002434a87ff045213943f891af097a0c9c0d580e906de284c57185d1134108a652382ed14f906ae25e803301d229c425a87e88223267c5378111142106261b78a0a82cb0cc438840bf801203ac0c481ab017e059425e851f09ca1fec3ab833d04ee0fdc2a5899e82cb140427287f10ff61f5c3ab82e1065e0fdc16b8a6f13f613f452340bf805202fc2728a5513261fc425a83250ee246bc527816302ca1bfc37e80f7012a086e2f8867e817f12f401484830a0202fc36080f709ca293c11487f10fae5034332821b0cda4fd4266421b853a28ea0d5c1890a6605dc27b802883130024075818903e213943f887fb235e1d5c99e8a0506de29520c4c53302ee14640c48685277217c4199800901d607c425e81ab05060a9c0c28229043603a4509422981d2295a0d5c0eb0a3e08a416b81aa845328ec1768a568357280c2f98a48831314cc404400981d600240c4802902e21a5453a8229141a0c9c4cd85d1108206ac3ff8a7684531a5428e8a74831300240c480ea843b03dc2f741898542043434a818902e2203c0d9c10d134206cc40284c30c7e29c20d9c1b314e2143c23887c083671c0c2328779085620ec1b788bf142617c48134189821a00cc26184c714de18fc52f410b87e627d207dc7ab233e08a4537403381d229f2004c029001203ac0198a750ca22942019ca5106ee19c450694230be629da004c0eb001200cc08640c593160dbc4cf4033818a00cc290843703120d9418c8a7c8067031413b833d006603ec23782c309cd03ee07d832f0e22042c21b8277067a148492e8319062103ee30d87a707ee2842062c3330d0a0ddc33884a30be21894062861f0e862682062ca711426130c32f4009801203aa051c6a30dbd00ce29786b30c7e113c2678713094e489491c4009821a0b9452a828113260fc444a8521086e258429d8621140a1fbc3f8832f016e0fcc3cc877109c627bc3768823147609d40d980f700660d0412c825b0bde08740628a4f014603ec00442e5821a19c44078a5685030cc46cc810d149e1c4405a84c301d2295c6de8a5505ca148408585390fe246bc1408a3b05b227ba273c651133d11be30f899885cb281428e8a5483e309dc1398a0481d7285407587ff144e148c0f88695144a0c9c0b8898d089a287c287919f0a46113450f87f109c611c451082ed142d0a060ca846f238903ae9b4802901d61d0c3358a19144a289c50f831909ce0a0426182e501cd19ae3a183771432289c50f89ff09ce063c305c5230cd503ae01483310e2204143388c6502ae286451282d7142e19b481584cd00e203ac3d589fe80b30c8402c44f7816e182c64a84f68d2b1454415467f8cca386a33bc145027e3e420d3c02b034e3a9a330ce8b027639ea32fc4370c4209cc459465b81c2103a257c6b5095d19563f884c70a71194630d83f68c57110426d8f82870f11041c34625867a09dc3ae461f867a09dc18b83550c371ea43e5919e8c331c2400f45f3862a10122f7c68b1b890afe0df834d0d6a1afc97f940328020b1408180c9019603c42ec82bf0031099e0db82668bc3136c93083e9081e37f4311450d8a1a01ae0358723085d01ae1d683b907763b0a002c06b24660012286d42b1dad061e50781871469028699080a11f0e050473644f1815e2faa0e4c4f1039217bc28685f30bc2291416c89f88bc30cdc0ca835b2896357417e867f238a178431245f38e7207222f0c0db1aa24f5a0e4c5ef1956143427886850bc2232c1c88285016602bc08a87ed1c421a4434a88cb00c60a1c03f862503924f5a2f7d2cb0be5124e24985ee8be71434278861b14a60b844fc45ef969e09d4561450d8a1a28d496582d31489162e00581128a1b1434529453d8192505a11fc2f3047d10b64ee842d13ad13c650784f10a7a00861a480208a7b) (q (ReplayFast.packedGroup 6 0x6e00d898f002306f4010807d098e130c043831f005212cc00d8009008e004429180b9086e1eac1b48b59136a02ac4e540b9863e02e401440118052006c00889d90173110437d848e808f021c18f8029003600240238523086e1eac1b48b591372273c055c5f10175021e00d899e8043002401080ab010e148c48187710fe20d9a055c07d003602e416e80ab13a102e625e807c8157043426184c70172273a043c07d005212f426184c705ba00445e48bbb0b0e2f3a03ec07d0a46159c03e8087003626441a18432810f01f4291856700fa02ac04385230052006c004899f063e039c29c85f10fe246bc06280bb816e4792055d2cb010f006c9b4407d80fa160c481407d803600444d04047803600444f0832d13c9006e00d805900a60da40234053802228e2023c05902e228ac00dc2dd02e2006c18f80eb0dee148c008817f010e131c05a8053008e06cc3d58b06808f00440bf80b50012011c2f8807c80a7006c18f80eb0a46014c03e408781d6006c18f86f70a4600440bf80090a72039c3f787f10be246b48d786fd0cca014c05a8437010e02ac0238961022102ae29980110e7a145c10d929d02aa2c32043c01b01d6148c008817f0a2e0024a12830504362812029c5f100360cb4008817f001217e405a8b0b008f0cd48e6401b808e006c0558a55002205fc28b841502dd011e00d80eb06ca28ea00dc0ab002205fc004801b14aa02d405483390176125c029868324b2021c2ff809b209a007c52884cf0d960e2c98f401b80120d34055801102fe145c02c801b14aa2944023856b020102ae1698a3b015600440bf851700b2002405480b5043629540238053010e070c080c2df13dd02ae527848300b200440bf80090156199452a8579067218142ff871105be026c08c89ef2566500a075c0110461006e23f80070035028e26d80a28173161c4e540ab82020d82004c011005200240758a270a4602ac4c689030ee21fc416e871f0a72286450f84b3100e4b1c1c38a2481570024075817105ba2862004c009068a00443e8880c801300240148011147214840838a71017229f405589a10ada240c53b87710dd61fc4402853881730044290810714e24b1c05c40ab8022002451c81710155041e004801114721c7c3f8877112060b7411889a0817300240088a3901570b7452b401180b202ac00880b905c20b5c4f582bf145102e60088163145501461a886f10a2e014400d40ab802203ac05580090172194451b40b9802203ac055800904ee00a419e87d9140210dc18a852124b902ae0088163001228aa008c1bd05ba00440b1899280230b74008405186a2145c05a83350c6a02e423f821f239a041c9db826501564f7200dc3350c6a087c3ac829e802300a400d80510d6614bc0ab86f1089e206c26784a707d20fac3898011010e17049b5871080a3058c028832d149d01460b18a5500361acc29780290522058c39583390b8e0144313811d0fb2170c2db8214836711042f0401b8036058c0d9836f0f562c321b7c16309ca1fc48d7836f140906ce00d8163036629440b18029016a0c7c19a851709ca1fbc3f891f7235e1bfc2f891cd143217c40148163086e1884813841108820f8c1bf8a4a8037006c2f1816314a9006e0b1853300360ddc0d985390fe246bc52a93df149d0dde01481630e560ddc528421b8c6a041c40e41638d361e7402c81710542106c214821b09ca058c3f88c711365086e02c87ab15ed058e014852108360164214844d064a13943f88771235e208c0b1836f0dfe1bf404a80f704362bd2214c41b00b228da20dc1bd233e05c43f891af0189104e10f832923ca0bdc392428181aa05a210ac515008e1c4408c920b096213ec14082151ae227ba04ec09d14090f7e1799426878b1e8c1c1c0fd0202273a1bbc5e306721c4407b877d0cca293c1b0c4370ae90d562208568811f1bc41a880e918da023c41085f10c0e135400191b681f7166407d41a783ba069a199c34d27fd0c4601f865a80d712cc03542ed8aca11ea074c0af01d10bae0758b3e80130a44004416183360582055c26301550a7e2148116846f07741ef422989d21cfa112c5290add073e177809082d705ac9a48233162905ae835816b21b506ce28f8a50832717e45f0418f86a21ad4647418983e2063a0b6cd4b105d05561b78bcc82230bac58941098f362c8a082c70d06a903ee10481b681031bc41a88c6d065e02dc08282f70825016602c80810de20a44004835118da00a407d829f020b0cbc10f80b7015203a4123859d03260062040c5330522002402c806d005205dc571805900520a44004832f043e02dc12386030b3a4714054853300da0ddc39e80fb0a2e1b0420d8081025e05b426f80cb186a18dc30c86db039e1a3a07dc29100120164299806d02ed02060548165016a04bc065808080b300a402c80fb02ca03dc3a1833102ae0a4400481050222148408487f10fae46bc1b78189141a281416b940d05c2280c33289e7069a0a0c0cd8ddd054e067404d4111852200240aa87ab05d22812082c05901f6059408282250e8629545088a6f04f60c5426181110a421cd419f833b14fa291c3368aeb09990446148800902aa0c4207dc17100b314cc0bb8291001206ac1938225045203ec02c8a0d131628441b084e480b3508c11b8a75133e29f427281110fe2) (ReplayFast.packedGroup 6 0x28c0318776814705d40e4819b0376036c045819f01260fb405141bb8c2612d4267419f8392067a051c31f131648b40518304833f0b7c0fe81b30e820b7c0d2418d82ea072436993050322090c0c680db01260fb40cb419b865a0d841a181ba832f1ccc316418d809e133c0fe82530bfa06920c5c18d02ea07241a6817101ba0b1416381bf04c6097c30b830f0b62001c2ac8367033e1994369818b01b6013c0d980fd0789062e332819103160c7c4c58e4d06c103761a6806d064e0a0c0b8883302ea072417180f7032e126c0f1819b03960b0412f82cd0cca150436983c5009e036c020809724c637742d8869301b90b060cb849b03960b8c22a81e305060c9c1a6853d0d9619d4024809709bd065e0ba883300da065c160838306290b360df81cb05060a9c47f82cc832f0b8c0ba8833069a350c35d92b326aa01cc36786cd032d0b8e193883305061ac41938283055241a41a6849b03960b8c17243c583fa31a40d9419787ba065a1c1c3830506078c0ba8171064e0ddc2fc86bd01ee1ac21c1c17509f90e063a7814902863e1a1a2c3c50706270219fd0d90702430a000c5b300010cf619e8143029639f219ecfe1027e3a5a0c7c33905a610ba0b1c163031e0d140bf4163867e0cf40b14371a45a0b4c22942b98bf20ae437f41a18c0a0dc208ec73d098618cc08e4199865e13c40d081990481113616e82d708990d0e3a083428a3b0b7c19c451b86ca0b840fe45198a56134c0804515865e0a1c33d82a68a1f182495d450d899a1cf2280c18f05ae119227ec1c9030d09ae0738f3904d513de1e592cc89df08e496444c189de1aac26088d4856739bc73983af1ced05ee1598a62821b04340bd44ef8d5613bc1d883991d9d13be76183a521e9139e11080a701260fb43c044798a0e14b410186b309c21c4c23c81d889cb03dc35e44e384ee123e16e82ea86030c0413e827906191126031878e884310841868277091d04768778421091e04740a9830c884309cc13d818e84eb3bd421741b7841606da0e8c27504e6094a0b6c16d0fd5047e08f81d105d3072418f41d18f06284208fc11f131605cc18a411f85d20c645068527080a27fc08f836b13cd047e18a852705061a34353819b140e047c34b84bf27c20744420884314161d4426c8507089210820e8c52703a24f8226fc349064e0a0c17282a689b7166c15344d58ac23722267c4cf1f1e051474444cf827e04ec73c41938a9e00ce019814b029239aa084c1090bf6064a264c307000e0a92219c433098a104205dc1c902e202ec0c383770be201b42988366898f1b7c82685d90a690d7e05b83f28603085413d8252833b06741af41978496085c7538196859f0cbc18782cf060202bc173441f8bee1af20c0c76124a104660c3837709fe0dba03ec18100fa0462173c2f31a0d0ad61c6876917d10146040805080030ad432b841f0d4a0004413879105cd00260048c48885b002421644c380124842249c0090925072600481c8897b002470444b580124a42258c0091955128e0048d74892f00245d6448f80122bb223fc009144511ee0048b6288e300245ef446f8012278a236c009099111a60048be288cb00245a2445380122722226c00916d910de0048ba4886700245ce442f80122e5a214c009175d106e0048bb0882b0024536441180122eaa1fac009178d0f8e0048b5a87170024539437f801229721bbc00913390dbe0048a6486d300245224367801228d21b2c00917a10d8e0048bc086c3002457c434380122e2219dc00917190ce60048b76865b00245c7432b80122c1218fc009165d0c560048a0e861b0024587430580122c9214fc00915510a460048a9a84a700245454231801227e210dc009157108560048ac283fb002456f41c38012274a0dec00913b906ee00489c4836700244d741a580122b520cbc0091595063e0048b4e830f002453c418180122f720bfc00917a505be0048a7a82c700245b2411d80122cc208cc0091701004634681192496044419a832905e6087c8e28667037e0d343f1816302de04742e68107048a063c35382c500221b44364820d0c2e11f40c3817f030212520c3c21f238a00940c38197097e07f20cbcbe7178a2f942fb8252830f13140fe411d823a06fc10b4181861a06920bfcbb305ba2dea0b7d24b0232065c12281bf0f0e165440a416381b2199a0aacfb11f8a0e747dd411d81aa199a08cc0d10ccd044610f92872399041e2ca87868203142c2b840eb8de61bd400f40e782e6039c1f385db0bae02e42d6817501d627a450b8a25143a286419d81ba81d716b41f380e7088a1374270850702ea173407581070202043651f82d51499041e52a82d5148d040613a85f7086218842c8864f149e264ca04881081d716b42ed80e702ea27ec4f7859113e5039e26e857681731cc405c80c48043142c01040c586a2499a05cc65927f502ae2cc820d0bb9021e00493bf14f501f600489d7245a2f62035c50d00d601f421783b1221d01f61de93a280b3002458792ef16ed014e0048186808f002452940298d5e0caa010c7370301006e2fc85f71611004635d8c8e8013016400d80290022002401080470a46014c51b8325089a28c403e83f501ce10ac1b1407d8be217e405d8a0080a700440238021086e18742cf92cb1451011e00880528043004402983691455))) (q (ReplayFast.packedGroup 6 0xbc410181f10dc2039c2db85dd0d120ab20f8c6b30e62134c13f82fb05e21b8415280e7041a06460138033273a19ba0c4c1f103122862050c0270322170490b933900e602820e6c4c5004d064e1249237058a0bcc3bd415f8e6e07220aec15d0912121c7fd410d9fe6057424590c88043043407080208033020c03f8018804307249e98020811720841344021839204342a180970392043419b815f039204342a980970392043419b8443011600840b986ef23e617c43008003039a064c3c18116839b116c1f780152465064e125819280430724086854f039204342228027012e0cdc2a991f30c02181c01086370dc216ec337408b8392153c086400f801e005c045406380c61e4a0d3c67d08a106763af814b027e3fd20aac1cd02961e1209cc13902aa04f40a38e82819b007400b80cc8067092c01941559f863e2c0a08e7280d701ac1f08026821b07243c187370ce605cc08b8427012e0cdc8f9851927960084145817502aa16ec36486d70ba616f401381a704ba036c1408241049204c4086838103e606720d3c49504ce0a620aac173022e05549a085c50dc2137401392cd0486069a0aac11702aa009c26e83d6851707243c187370baa0a2c37085c5022e0f5c0aa8026851714643c1873709ba045c0138155259a0ad2133c34504fa0e3a131c439004d097e0a1901082ab055418d84391125092e09d8143027e39d2121cea7071d08561fc870103e9073676b81431d05072e0188585076e50e20b0d341259e099209ac32f069e48f435a8161026904ce09981cb1e0608bc79241cb845a08cc829411b82360aaa0e1c67b053906f60de8214831f11340c741bd85ae086a0ddc3db0982009a0dcc24b004d06d61b68026821f0cc408741b386ae0d64187419b899611e2013c19b004e292a0cdc17506fd065e2279346804f065c0138a60832f065c1bf4027836629640cd837f1c7a21048d784ff004e297a0d9c77f03360c5c294836b080a281c4f88a1b016e0b7410f91c51459066e0cd837e835f1b7432e86e0804f0d4c16e80270f062df45b7819b1ad214dc3b740278f064f4c0138a61035e2bc43bf8b6e835f0b7452541a989d6464a0d3c2b3034e3ec41de8fb4834f0edc1d88fc4833b0e3c0ce89ed024a27da0d1c2df05b22d9a0cec8d11f1505560ce8154833f067c170851c833f085416e829e833b06747df83991f6906761d183af1f5d066e0b98994832306441ae833e804f065c1f38a3d004e1e0c1698b6e832f0b5c1f38a3c83230df419f839b074e42e20c5c47f01d3324c0b740b9864e41a2047c1950a29020618e91d30b5d013e37880e906a202040478c6d1042481c31488350172267c040808f06a203a43788c6d1042481c3148835043e0cbc273818b009e06440ba80b9032e21144e641978102023c1a880e90de231b441092070c5220d4197819102ea02e4088809513260d043d087ae8173064407486f106a231b4410821f011e02041979207022202540cb80b91901065e0c8817501d21bc41a88c6d1042087c132808f01020cbc273818b009e070452a819715ae0b545d34197811e06440ba8a5506a203a43788c6d104202041979207022202549d087750f92023c0c88351043e03a43788c6d1042020419792070222025420180b98be2090c0d180b8832303a4378835118da208410f8265011e020419784e70316013c0e09207022202540c8806d032e0d9421482d503f9065e2ad81a506c60b5421b419181d21bc41a88c6d1042023c040832f240e044404a8629106a06f423785f708061f2441b87af00da070a0c5c1b5059d053e18c83230619040e1a8810304cd012e198815705060d3c81586c30f12092416385c3009617b403881d7035e0674153402f82ea00ba06ed1c92071028e07581b880fb01f41b0402f81ba00bc1b382df046100be0b884fd039203740df802f06ee062c1b3402f805e0d24194821f00f6475c06885bf23ca16742098786812f142c0e4402f81ba05d41b38175039200bc1999401012e053ca0080a30317240c3bc883b0fd60c520a7c175039207340e580dd069a4aa410f8329036a036406a80d108261ddc8e682410be2001c02480fd057a07ec35e843108e1025e0ba802f280205c404b40a385be07f204bc2df036500be1a6802f06b605d417982c5037e08c406e817505be0d9a03ec5f9065900be025804f06b200ba029c053151a2b5a029c5f90bee2a12027c34d278100be0ba81c9009605c406e80a3001e062c017819b00a606fc16f804e80a705d40e4861301ba0d340b8819b0096099406c80d500a6085c10786d30b6e012425a814f23661b64157842d08fa03f424a807c80a7184c0278ea720e212d474d404f83fa094c0d987410349012e12f8248805f028c00780b1012e062c06e834d009609942ef81cd005e06a42b18196805f177c1a682650b6205d40e4817101ba013c0708041062202149808191005e063454482bd00fa173c0cf80532071067e0f98f9b1fc5013e0ba81c901c611040c6804f0e664a9a0c6c1fd04a606cc988829e8097028c00780b1031605d40e4817101ba036406a8263031a103c10785f12602069c02581fd09ca06ca0c6d2bd042e4c04207418b82ea072410f8063239a167405d878681470d340b880dd03160c0c14582890226006441080a904ca12942ef81cd031a) (q (ReplayFast.packedGroup 6 0x12413a88490eae05fc082804682ff0c640234113897a1202024c17f05ae106a022c7590226012402282e684eb38f413a4217841e085c02493fc8547112c25c85a084c3124c112c633071d086687190bf004e3aea0e5c73d06020c720a8c15103961634186917883970a8c013912082a3072c77640c785da0af41258ebc81330d84130405b864a2a6441b88130f9220bc8fb91ad0bee1b9c0a883e508621874294855b23a208946498219278a1f84326842501320acc246805b018e1dac18743a18e8e05da16fc29105be0baa1cfd0cb056642fa04dc223013609221cec36907370b4c1b3424f849e14021cccc7503b50b960e682e508d106be15c854d0689057671e861d0ca504360ae810c834706bc0d14397950a06d4543433f872e0cfc12582bd21ed0e5e8aa9111054a44ea0f3c1e703e640b21a2c345072e4514152915e872f0be4159912e868b446c87b82c122090ae61cb82b9068a0b3487b4397a22245d4159913a84c3098488642cf8c7a460c8a782ad22510ad685f90cb055a438a102c2b5040a0b3c01390fe856b16942c682b52285095e12b8e5087270e4c8808ebf059e43c21c9c393004e0ad489543939d960ab476b438f898643ba1c2c52b093a15242e540c5880203143e14383a17e154485b437fa5ae3a921bec4b5202d0dd608f8b2c86e728343bf8a76827b0af41258ebd1cde4e7409e8e8086e31a4423b436da0220bec80243658e6e46ea1b0c361054a0b1c76443619daa0bec87f435d86ba3b9476283051ddd0d761ae91110546446a1aec30d004e45d21a2c2b92235006e00d8a54867720cc0bb431f896a184c21090ec863b184c25a90ec85730c141569144810f46b4043421d84e60ae20c5c3770392061c19284bd043a0a1c13780ff1aca1af43b785f10bee17e48d6804b06de0c5405b9057031508761b483770392061c25e831d02de3bd44208771235e240c3768119043a0d9a18ec04b09790c462d183f2852732943ca428786ce0724143837105a610a2143c41105a60cea130cee1056a44da12bc2f1265d09461498fc883870a1c0e141a383462abc1698aa0840b3b241568ed483973bcc1828ec8826f3ddc1828f6481bb085c3b481ba819f1cc4062406f80421d82018c0551d1e00c40a5903680c30184188405581c2024402a826d01aa3d2420c9033079a40e406e86452076012c09b40618fbe0c7202ac343006240dc12590308063094481c834500620f447479031078640cc02a80610b4e072a030c34500620f440674031868a018481983cb1d1e00c40378145027e3e4c9948fda80633d241a28251207240c42c2806120660f2c7478031040a02441e7875b23e20c7c22e82570abd08161a2806120660f2c067ce8f04a2081481c406184a20df40dd826d04a20df40dd8345011209441be81bb090640c4048903900c23d2402d890901b63c02030c48304a240e40678f01121201848128261082e40f21a2c34504a240e4747830d20610d16128903901c2024417c903086870384048425787f63c040a2813f1f264bb47ed416782ce38c2128c6d9207d093e25e824d84ae093c128824d1fdd093e79f824f1e85095e7f48ff904ae3d0216ad245137e47d2154cf5105aa0aa21a0c39303750b560778c2884df10541a1834105a9042e20a8343040629bc20a810b141609bc53883e70a262902085c20314de10540b9810b13310b56538826f882a09bc16a434382ea293a1a0c41502ea293c20a83e706850b560b9899884df09bc3bf8a0a84df00841a08a6f021709bc520810b1076127c45f86650be20b5428189f482171de441182d5012a042a1a1c2d714810d0616e8a3084df29bc13782e113e90cfe89782ad22090cde170823086671cb418a432d865a0ccc88482ad22b10cce15e82a522290cb689f90fb049644ca191c1cf02d60af4099431f872e4d1218ec39706e90c461cb846c861f0e5c1c24027876a009a186c3b7004d0c161d9802685ff10d401342fb8762009a17cc3af004d0bb61dd802685cb12fc01342e38756009a167c3a9004d0b361d38026858f0e9401342c18746009a15ec3a1004d0ad61cf802685670e7401342ad8736009a152c399004d0a8e1df802685430ef4013428b8772009a140c32f0d8d058690a816081bb483c06e400183c2000213fc1c90a1909b60708280834f14440d342678ae60bb212ec2f90991080e3c181c883b703ac1b941af85c20b7416b8a9e8313008430840e7933605cc1c540a1802e162a04fc2390c2d012e0ed817303b6134c398852f009609742aa404b813e076c025827f05fa0bc413682030542110c06f87c30f0e091c0c4409f83b609fc178820309a61cc4285837b23e64f24340802108864c32025c1db04fe0bfc178826d0406134c398804b0a5e1acc073825d013e16dc22f863123e617ac0d7409f83b6134c07382030096045c04f80a084bb076c10184d30a5e1acc27586b7094e01cc04f8816833719bc01340e78336076a04fc1db0e621acc073809e84970eb401341db83b6012c121c2dd06cd076e15080468097076c150817703b60a840258229808e07c616b836883b714bc359873107ce134c0f881db045215520edc6b30e62134c0f886e101ce080c2db827f05e20bec9ba85dd0dba0a8c345826d07ce05cc07087171c62076c10741f18d661cc4269827f05f6) (ReplayFast.packedGroup 6 0x1b6436681b309fa0a142928d0f1082130c256821e808b001406d8001008a0ca499d83470d9a092491b804d048101160228001000a036c3c780d5006205dc19a881d02a6026c1234045808a0012018c00500620114025813100021a6c2ea80d501b605dc02883350dca093a018c005041a17640008031009205c41bb80db09fa0fcc1ce4031813601e40bb832903610006002876d0002020c0188059008a01740b8933b005e0d1c41982f3047e0b1430b8367098618cc3648aab20e90176002800100b2011404181c900ba06f408e405d800a000402c80450106017409486bb01f6208497f405d80b200c400281c926aa0174178834d063e1c440bb405d800a000402c80450bb2098407d80d5036d011635a834f009601141644059806200042ea85d900b20124025811308420d440818c0f031d016601880050eda038406a817104ae016402587bf097a04c48068f450832405202cc1ff00b21994a25405986ee13f40ff8c6901ee017a018c03102e2001400086cd0062016436986d900fe17542ed85d903921cf402587bf097a04c402e842102061164056835100c2019202ec05d021a125a032c6cd0da61b640e4855d1e0a198c1728c8b06f9018600280010d9a00c402c81c90e7a012c09884bd02ae1b6403f85d50bb61764179830300c202b40328bfb031d0196081828f08422d7402e84331fe9018618182f301d61d6492483810206108202cc1c9059205c439e834f00960116162828924a500c636680010baa00142ec8031049205dc1a382c504c20a2400f801901aa036c3c64031800a1b6436683770eda1b4c016803106d207240c58045030e00f418a40459fca3f62018c1c900ba10a419585f909ca0e02016c06524160aac23e8286800300b41bb8001000a00c402286d900b207cc1184059800a1db402c8649068501660e880050eda072402c85952602183c2f493f908fd01661bb81c903ce41ac0fe81490d7901163b681c901c2011404886490c8641cc9809074808b07240f981fd04a600f6116822f190100c6002876d039200c402c85950c26135498083f10bba0f4c1e6803d21de435c20b90ca807b00141ea83cd0da61b34022907b20f241fc8429087090e00f4233806080b300143b680310002072402c81a503c2356c84486d30d9a421414a807d064e09d49d78c3905561d64687805d06d10166002876d0062420c022c1e1046100b60b88001896205dc0168005016a036400086b901f217d42ee4001800a00b406c8d2f0eda0c0401881c900020694022804b0e7a1d22022c02d000a1db4022833102fa41a2022c00501b21db41808031008a016206cc517016a07242ca84d50c1e17742f383d308190116002876d006207243df800100fa0b6c0d24001a1da420c12a90c70db21b4c86d90e9090e0002016c1c9039613340cf4005839201140168177000a03640c990711e9e133463281ca8327001418c40d9800a01140bb802d01661e3c06c849303d213340c9820f0db2026c14c829700f1083e22f923c832707a4016834f0d6a00140c941e9800a011406c810482a7058c24981c90a3617c423a804681b301140bb802d069a01441d0906123ad00160228177005a176406c83350166026c123800500a208d2002c0d9008a05dc0598335005a176404d824727ae17542ed80050c5e011c0e4873d091e054c0b7411183921cf411284e3008d001602586b50d7e0b243508005088e038a06cc02d041e011406c80fb00961ad426682c904724ff207dc1c902390366016820f0baa176c02281c9069a099c15f80fb0e7a03641578098805b0114024804b005a0344249842127ae063a068c13102261b640ce402d808a0124016837700a201dc2ca830e80ef01240258131097a072406684b5015202d428b8049009604c4258818f0bb601dc08740cda0423a2436c814b202d01460e483a100a21a7c3a58786805b00b4022c0cd008a00bc06881e902dd0346017817106ee07241b48217062a0ca48eb807b017603440884217839205b40c3404582e20ddc10d829b0d9a13f418e849b06ce092406682c506b21b4c36c80fd0d7a17c4022819320e1011618382910532011410b4291860e0ddc148804501fa0a7c35e85f10c92091c06f8e72853f03f435e85f10c92052c12380df1f850a460ee8377042e0ba423e829107c648b4175429ba3220724419812b0536063410b84c30c663f540a28ef88437033418881e980961ccc08984bd02621e2c7f88e8b03d20c9414f82d304350c96399869b042e0ac2188c17106ee13f4188831d030a0ccc23f431d841e0c660fc823086230ddc1ce80e988fe13f4292884101d107fe112839b03fd03360b8834906960d1c1ab829b09fa033423f829186ee0ccc0c2820f0461033614d80cd052211949eb82d305d503362618633007603346c4818b20450ba60e482e904e611ea187c1c909aa15740814235a0c2492a0d2c1c903fa17dc2fc81a528aa094a0ffc32b04e611920fcc1ff03f200c20ffc1ff046907e60f081f91d3d09d636686d30aad0986357924c843f05bc1b4871b071502061bb81c914aa0fd40408338837b1a9c334917e82ff140c2f88310815f1e5c05780e2820b072439e82608093011c27e810504fa09dc13d8049037a140413a8841062a087c0bf8079032a063a0bfc377107a0cbc0c7410589fa)))) (q (q (ReplayFast.packedGroup 6 0x110c0004083887e0002040c731000101fe39d800080fb1554000407b8aa6000203cc54d000101de2a4800080e3151c000406f8a8a0002036c54300010196284800080c7017c92840618002154c0a8405f80de126202ec43d217618e485e40598a7e0002028d2cf0875013e0ba8000809301240278edf05f23bc2027c30d05f6458a024d11f1d8e0a848854045808a183a023c173000101162ca859b0dbd00f6672814b106100c60fb80311a623a2a018c14702823e42009c551000100362a7800080130f740dc40078002153c36884dd068100163438001800e05c41bb8005000e000400481c906ce02ec7248118800b11fc00284a300020d9c003817106ee001448180870edd0016004800504e2001e0008243008d0016004869b0451000601e800109620014003866d00e21332002c03d000a0004082400780120114059803d000a00042498007001a0724097803103320a6400986d51f5a051475d403180120114059800d021e13a401e80050002124c0e4851b000e1e5c0a6801301c2199401884af02c61cf43fe8f1721ae42fc1fd8362806300f4024804b026100060048001032a275406d8030808b05dc01ec7ff02e200f41bb4031800e002419781c9048a0b9c26d8752800f0024003803102e20ddc1af84fc8063001c00481c90062012439e8463067500c600480b7000e0034000803113aa012c3cb807f026205340bb40318012118c0bb4007800e05dc0028007092600c4022800d02ca04bc027866d00e209fa027c007096101160258005001204d40894031800a0414003c00702e20ddc0188131009600f600280e9001100c60028009065e1f9c074400782e20024003830305fa088c3c58c750e660ffc018400782e2002405b82f7065e0904003847324aa00c60028633098600040c582311ff2080480d400d800a00241978001001a005400e815b0442029c03191c5000e00c4239817103a604b401e86330986062c1188ff91fde07ac80d403d80620024197925480630024110832f014e47140ad8005020a40ac258402d81aa3a9a002c00900da0014004c009008e00c4028804f008a00b400081c9005e0d2402e873324aa012c0d582f5097a04c401e81612042407480686130c960d5480a82b305c603847644031805a00c4017805900bb0c5402783770392061c1b4816d02dd0166399804b0225014618a82790461013e0b88030808b07240228186807b00b40048081005e0a1a018c009008d00b6004804708fe0c54139817106ee00b41a5873300961e2c08987f9013e3eb407e8366805b0c540b88377064207240c3816f0bf21cb410e86bd030a0da407b80fd01720d9a004c02d00120c54a1e84fc805b00b40f882bf066d00b6016827b062900b61a984fd029e468c0b74001806205c41bb803d000200b410481c9030e0d9c48180fd0ef21af441d85f10bf20464a2a8314806300c40c7803d806200042de802d0bb203ac10581c9007a012402781770096034421081c106a201dc309860f0152089c12d404f800216f401e802d041217642d58177016601e417382fd011e076a01ec02d02e200f41bb84fd07e605fc04a857a807b00f407b817106ee13f435e80458bf20c5201ec001005a082401883270526082c01d805e806300b40008031007a08241418327054e1b4c419403d806200b400081bf008a0cec01e8463084101160188283000200b410486d3234e05da01ec031050600040168209041605dc19885db054e1b5c10c4031805a00040df8031007a1084105804f1d76071409f81451ffa3eb402292b2809f00b400081bf006200f421081c50416072436c873d00960a64026d2b3033900f6018802d000207140df85bd0412072401e8335016601e434c824505fa1c443508045256615f2022c04b022100f60bb80318392061c016817106ee0d9c07e80310d9a1b4c36c8001041248b435e835904de17e42fb84c7062a0dbc05e8484806300c40168001038a06fc105803d1d7608940a2804b25663eb201ec02d02e204ac1bb8001037e08241748045041e0c542fc803d20e501161748377000200b4104863309860c5401e9074806300b499d8001037e1fe41ef863309861b448118143230500b600085bd005a00c4017945b03ae31640b8804501420ac42de8c5928b600ea022c8330d9a078a018c02d000216f402b9195180620943db8349001601c40188f4f02e20134022878b0db21b3425684bd01a20cf4066822f062901360e485950952183a022c0010b7a1edc018807100ae0724050818d007634fc13c831480771b640194031800216f43db800b1806465401681c9065201b4954877720ce02dc083402d833e00042de802d232a31643368104805b00040e48005060200b4369873d009600c402b80d080630a0c0bb8331053900b60028301000216f40bb8da9066212c40e18283069a4dd4051400581ae013c02440018062011425881710002001406a807b0652011406d80310076091412082fd06b61ccc36c86d30c5e0a0401682df0316093201dc1710002001406a807b0652011406d878f05ee00c4026804300760c0c17e82230f161b4c36682a90462076c351818b0b6e4b2412682d908c900ee002800101aa01ec19480db048e01441ad834b0c5e00ec23f40518002001406d8d2f009a001c0b8837701aa01ec02282f70e66) (q (ReplayFast.packedGroup 6 0x246978fba805f005c0138009029201da00bc027001201040178153002e0e5402391b8802f002401380170012009c017830504bd00be0048d2f028600bc80082ad201100be0208009008e498c9aa80f70d9a03a2013c24b057a009c020802f1a5e050c7ff804724c64d5430b80a30e3900be145824b0012054c034841d102e4472013c28b049601e415e824b028605247c4939d1f5d00960618009004a00bc013803104960a2c15e909121161efc00a8047007e05247cf403f8082498c0a18fea80630024013908d060a0ab484f90950f7e005402381491f42010493181431fd9009e018908d004e3a8a018c24b05da3a82017c009005e4b5c063402f80a60a2c125800900ce081c0e6806300f216f4105805700621774928800f11be00bc01f85630b2e1124207811b08fa011c0408fa31f2a3bfc116806c80f305247da406380120104018807880a7002402981cd00c601e696b815280ef3ec41828fc480db2c2c1708a8680c7081c03380090b7a082c01885dd24a2003c01f80410b2e11240e7847d1415014e004806b018e038c3b4801502aa05240a592ed1ce5009600480250dc6009402982f900c64b5c8524063804a014c17d8d2f06fd01862c9822d02c9014e01292d7211d00960048153018e055c0318061211e1c9c2de820b006241142ee9251009e00fc3c7840f067e00941918053161209f415d406180c60024063815702a60a9484b87270b7a082c01885dd24a2013c01f80410b2e1e3c207802502660182031c009018e055c0a99101213a1c9c2de820b006205442ee9251009e00fc02082ef0b2e1e3c207802500c311f41cb827d161101767b38f6f054a3dd2029cf291e360a94790403180ce4be2011c1491f61005e0a19000802b03dc36980d88013023c004800d00da005400b9227286203643648712802f038403d800d011e066a00ac175008e0384036800d0012028c06f8087011e4b5c00b8fdf014a205c2278015025a34f4050850526da0dc400182f70f9e084c029401780da01ec00680090146021c04780230016000c02f9217071a00540b1844f28221bbc282400b80f2008c04b4009808e023c004800b1c62205c0a0400b811e0174006807b01c20642004c05d011e021c00480df001601fc02f8063002e007c2f4800d01c2011c0188117032100c610191c50c25005e0438172801701ec047800b001a0ad4167914d224e0ab48c0400b80ba023c6979227273a005c005800d008e0454018405d801a05d403b805d00c201ec03c4061811e10f403040798046462203bc08700be05f202ec08f010e002402e807f00be01e40bb839f0c8201da03cc0870f0e0084986405d811e017403c80e1001a0d7203cc08f0c8e01ec1cf85c102ed0176047805d004618e43238079217a0c1412c405d811e025c03c814506ba09640b7805c812f463c32090ec801300242b0817c80ef44a4159914e8047008c31c864721dd008e8c5863d21c9002603d800901be17342ca85970f1e17640a38077009e008a03bc04f0b2a01ec04785d901be1e3c2cc808720e6449c79b90ed045a0e5c13e93791611008e043842b0036014c084827d02b900262b185610136002403d80c50e1e0bc403b8097004501de004807b018a13e406f809b0e1e0bf4178859d0196023c07c80870c26003403b40cb8ac61584043808f271a485c58c814e80ef056c15a400980f601dc04787c3019e032c04380151a7a03141a886f100124b5c7ef826506121282067c08f102e002600687c3019e03e4070800882fb05dc0bac08f001a05d20bbc08f26720034030417581c206e20a0c00d00f603840a041738ae606248754171a00e0a9480a4161a16a42e416090b281df3a0c74082f91d0d024e86082b321690206131831a80ff004c03d806f01de05842ca86cd00fe129c27a8457018e057c0c0860d0bd2036c06a8093003101fe00980ef00f6031c07781610d9a01ec009808102be01fc36992950302184c196820d0416055c06d80d504da1a641c882e704d20a5417882c5145609dc3d6416587f60b42077c0ef00f6004c035805f267103be03780130da61b34697943101b248949ce800b006612ac02380ee82c301ec009815382ca054a0abc16102ad031e1c980c7072605c476082a51d9905c61c982c705f643ca0b7c3050c82448a0b6c29504a105960b6828b02c905b60b682bd049643d20b6d103055a44b20b2c153059a0c148784163816a028c0cb416182c20af412590b282c3430415690b482b70ae4323914922f20ab4890405d860a01720abd0c3219a0a9485b415382a6440487982c1221d054e0a9912b0566454a0a9c2a505f244e20a8c091054a413a000c5b50001053e1c28000829b0e0c00040c5818a00020a3d35f000105160d7800082830814000413586ca0002097c2d5000104b69918000819f033c000412b842a0002094d1f500010476230800082334f24000411383520002088c5190001043e1358000821b143c000410182020002083c7b1000104162d680008207138400040fba4ce000207bc1f5000103ae1f3800081d3076400040d987f20002068c37b00010336a228000817b4b8400040bba842000205cd1fb000102d629580008167136400040ad89ae0002054c4d30001029e26880008147141c000409f89ba000204dc52d0001023e2228000810f) (ReplayFast.packedGroup 6 0x5613d819c801f001c00a800f0012001c015915d0e0e0024015800722ba011c00a8085007100ae0048007002a0214023802d005e00cc0a4802a806700cc7d6400f879a003a019c64b1f9d003e00a800901aa021402380bf001e00bc0194039829200bc7e5403382923f2c2c78fc0805f4d5407b9262801f050c007402d805a0f5c011402d8046003c1e383cd028600ae8ae91790c96438a007c00f00124052007c00f200d007605681132409003e0078ffd003a005401683cd005500b600780d51e8a1064806401d801e10ac016801d1a5e01a2016cffd07aa00ae325901c804f001c00a80890bb600240354025814602c42039326803f008c0128007003e2002012c0090046007c01280268053041401140258046002406d80250251009e00383d6803f008c00f8029004e00b42e4802a805b008c00f85f50052009c0d086a101720fa42fa808303ba001c5f8802b104a1aec0224029817200961f486a2803f008c00f80db004a008c00f80db010601aa00fc023079216ec6978027010601940ee85d7003e46642f485e5005201d4354837911d900a669781f8804f07740118027010601942dd8599003e0fa48cc89bf0251009e011808303ba013c014802f0042011c01682370086009c81393b709f617c439082e114aa264c35e80ff021500be189806a805b008c04180b7081e043435081830b9200b4134402980460f2c012c0a726820092013c083025d009600981ec8047001c00a401b87b2031a00cc98913f627cc3a089e6801f001c01e400d897211aa005c101000f0034054809f001650c436c800f000e13bc04c400780161b6400780a9013e50c404c8007001602a492980db01e603c409483e90071003e04f800b003602a436c86d10dae001c02780b3008e008c094840f09f60fa42ca80d5004e015c00c82031852007c30785d50b6e02bc007810f0116049ca18806902761f447ea4019804a00640d14027859200a41fe402381b6006e054809f001650c436c80988017027c054800b0166018402e81bb0ed204ec09f806d008e38c44758026801702a427b809f007d001e006802f0016011c003400b805e00cc04f80a900161da40118026800f00cc00d800b013e02a405982cb0b8a001c718813f027601b2013c0271d4e0122017c09f015200ba019c00b013e2e7a017d4310015008e00580a909ed007680a82f92039006e04f80a9001601dc27b800d00b9002e04f800b001a008c36c806900461b6436886d7001a002c04f80a9016600bc02380530066026402c8117003638c43cf8041024e08342ea801d02b203b422c93af073203ec30980c106ea449c78e8233217d016609d8fb880671b64368809f01660494019826f0546264416480e50131014e054802f00461b44006800b013e02cc029817b036a09ba029c2c90db2027c059826f036a0b8404c820b13e500ce019849100a500ce09d8fb6805f011c01186d90da21b5c005804f013e02cc259803301a609bc4c983df01fe04640178a548067013c0548a50805f09bc4c98a4d08961c0c0da87728047027c006803e803702cc10180bb022d002e04f800d00260264054813101d601c402c8013001a013c04f80d509de494c9aa815901e603c4017820304ba1e943b28505001608340118033068a042400d827b023d002e12e85050f4a0b0c15582110cf6071c00f81ef283e002a017c02f013e0bfa017c07100b2003404f802f041a01e2017c013001a00ba03cc0a902d21b5c368820b007205b497f941f03ca285203bc0a9013e50c2036c1fb1cde0be473b404980ba0b2402482b713d901a60b8900c80cf02b40664063816a029c03e403f802600fc0174061973e018401fc013007e0a9417c914880c32e7c009802f820e00bc8b2405d81de0db418682a1200100fe08390ff05824482011c009007e008a029c13b1f5d00fe0b082a505f24312019c5e70c2900be1599136804f002406e4025808e045a00cc0090bb204a427d83eb07d2006407a828d0a69008e0048093219d005e0398032802b008c00b80150012009406a8d2f00b900960118015001200947b38f7505f639a2012c01700124e2c0634023802e009401385bb005e0abc011402f802e34bc013c025002a002406380d51eda0ab47b24025802e0054004824b05da0094063938b1cc9009615e824b002e005406a8d2f1ec5005e00a800900d6005c012824b051603547b44025802e0024035801501aa04da00bc00900d6005425b800900d6005406a8f7d05f23d9a00ac015001200940a98069004e005c20e881722ee0be48894025802a34bc0138017004a106487940258012055c00a802f0156009c00b8025054a05440ef8061097500be0138017001216ec2db81570c8644f41529112804f005c004802f004e16ec2db912b0846455a018c7011bf9009e0178009002e43348808015004a02ac0488031004e44aa018c02f1a5e0052017c009002e00540a99339001243348a985c10c82455a013c581163500560618027001201ac06380e3005e00540b39224805f00240359431018d009e019800900d64e7406340178186002400b806b01c6008c12582ed027a002403580c7004e050c7404023801201ac06380e300460554013c5bb27e200549764023801201ac063939d0271005e0138017005e0024011402f855a009c00b802f0292))) (q (ReplayFast.packedGroup 5 0x80c005815f0d06017c279800f023a0284901801a80270014000804700260b8401380188027004c0028317002a29f4013836b13f500560098005062e000400a8a69004e0dac4f94015804613fc20f883b01fa1d5c17082d707ee005400b8a290d1a27aa00bc02701ae27b200ac02713d1004e01180ad014600240814005804602b405180090206001402780471326000452a8a4d00b6295a002c04f0002293402389930007008404e4001809e000c0008013149d0006001804f002a001452a83c10001004e001804f000a295400a8023015a0e1a002c007000a011c00940158006013c02389928007011c17080271312009c01482e1002a000c00085f101fe35a435e876f0a6e2b8200ac00308ba011c00380138406057c08b800f156d000e001826f000b00040118009015a069c0d08409001e036c38086228007000c13780130906008c056800100ca002400a84ed01b601ac2ca8004802b008c000859b000a02244fd8679003d001601180ad000217c40048005081201ac0ea80e3012a02dc50891dd061601445124013804602b424180010be2011c1c380130cca49ec41d875707ee0b5c170898d13221a344c44013804602b400085f100ca011c00484ed012a036c05b8005081201ac4c59301061601444c64003804a005c001801d00262f9461a801f004e2b6a009c01301921a2c032800909da036406d80b70162006c5958073002900960af801d8006005c10180650012008c0318be50d16019a001c017000217c40018065008e008c004826f015a0074015806f014200b453a86ef0e020094276402d8002002409581ac8057007401180ad001218ac23e80db0da601aa00ec023015a01940238009001e018c00e80a10479005e00b8047004609bc056838705ba263a00bc065008e008c13780ad070e1c744cd4001800e01940049199004617d406d801700d61d9c00480230bea036c0358001003602f411e816700e600ea00bc0010012008c2fa80db0036011c08b802b005a00bc00b823c805f008c1c4857f016100b602781a28057002401185f501b6478a000c009004617d406d806b017a1b4c000400d8972002413d90cd008e00340158fa501fe10c44cb402b801a011c22e827b0906008c71892b305c2067404489f304762622006c04704f61174241800d01b600ac718804c805709ec00680db05310036023845d04f6120c015823924c60a6422e84830472011c9318065097236446c9822b00460024007808924a601bc20580f302d614141f48031001900ae25c827b1fea04840918f1307e208ac0118009002a022406a840b1ebe01540468179006a00dc0a687b91c25) (q (ReplayFast.packedGroup 3 0x13c0038a4d083e000c52a4007800e0014137800b01fe011c004800f001a004401080d102be080c1b9811709723f32006c00504de002c6b4877910760b84006401185c2009c4fd400f800a09bc0058d690ef220ec011800902220b8400689fb0112478a006c00b000213fc01389f280170014137804f008e00244c9800b1316001c00680e7009604444d08589133d002e0238021133e013c4c987f3000200444cb40058002011c002800b132e003c01087f3133e004654c883b0eae0b8416b83f713122644008898c801f008c0568047001600144c580a30012040c3bf89a08017008c0568001008e002400981350222) (ReplayFast.packedGroup 0 0xa09bc000800b01fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39556 : (runProg 6 (evenMask 217) (s39556,get4 s39556 0) p39556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R Z7354 u98 98),(R u1 Z3 1)⟩,⟨(R u28 Z1007 28),(R (R Z5209 u15 15) u79 79),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1945 u46 46),(R Z5950 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2769,Z6610,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4194 u15 15) u79 79),(R Z7572 u88 88),(R u72 Z174 72)⟩,⟨(R u29 Z1255 29),Z5314,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u98 98),Z6090,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u124 Z2983 124),(R Z6769 u98 98),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4378,(R Z7741 u98 98),(R u12 Z475 12)⟩,⟨(R u93 Z1492 93),Z5444,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R Z6256 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z6947 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R Z7826 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1771 39),Z5612,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2523 49),(R Z6446 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R Z7157 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7391 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1995 39),(R Z5990 u98 98),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6646,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4220 u15 15) u79 79),Z7607,(R Z269 u8 8)⟩,⟨Z1352,Z5341,Z1352,Z1352⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨(R Z3021 u60 60),(R Z6808 u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z516 12),Z4452,(R (R Z7758 u64 64) u98 98),(R u12 Z516 12)⟩,⟨(R u29 Z1508 29),Z5479,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6292 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3258,Z7002,Z3258,Z3258⟩⟩,⟨⟨Z926,(R (R Z5072 u15 15) u79 79),Z926,Z926⟩,⟨Z1823,Z5673,Z1823,Z1823⟩,⟨Z2575,(R Z6482 u88 88),Z2575,Z2575⟩,⟨Z3613,Z7219,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7522 u98 98),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),(R (R Z5251 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2069 72),Z6018,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2847 56),Z6680,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z298,Z4262,(R Z7652 u88 88),Z298⟩,⟨Z1406,Z5364,Z1406,Z1406⟩,⟨Z2253,Z6178,Z2253,Z2253⟩,⟨Z3043,(R Z6841 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z574 12),Z4518,Z7780,(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),Z5522,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z6376,Z2469,Z2469⟩,⟨Z3318,(R Z7056 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z968,Z5116,Z968,Z968⟩,⟨Z1844,Z5720,Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R Z6550 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,(R Z7264 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,Z7542,(R u1 Z104 1)⟩,⟨Z1192,(R (R Z5276 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2144,(R Z6054 u88 88),Z2144,Z2144⟩,⟨(R u113 Z2933 113),(R Z6721 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4318,(R Z7671 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5417,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2302 45),Z6214,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6862 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4593,Z7804,(R (R Z693 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5576,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R (R Z7117 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u28 Z991 28),Z5177,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1870 u98 98),Z5816,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2682 49),Z6578,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,Z7313,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7362,(R u1 Z18 1)⟩,⟨Z1019,(R (R Z5213 u15 15) u79 79),Z1019,Z1019⟩,⟨Z1966,Z5960,Z1966,Z1966⟩,⟨Z2779,Z6618,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4202 u15 15) u79 79),(R (R Z7577 u64 64) u88 88),(R u72 Z186 72)⟩,⟨(R u93 Z1292 93),Z5321,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z6100 u64 64),Z2198,Z2198⟩,⟨(R u124 Z2987 124),Z6774,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z495,Z4386,(R Z7745 u98 98),Z495⟩,⟨(R u93 Z1496 93),Z5455,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6264,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,Z6954,Z3206,Z3206⟩⟩,⟨⟨Z895,(R (R Z5057 u15 15) u79 79),(R Z7836 u64 64),Z895⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u49 Z2527 49),(R Z6458 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,(R Z7178 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7493,Z35⟩,⟨Z1091,(R (R Z5235 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u39 Z2002 39),Z5998,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4232 u15 15) u79 79),(R Z7622 u64 64),(R u72 Z277 72)⟩,⟨(R Z1356 u92 92),Z5347,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨Z3025,Z6813,Z3025,Z3025⟩⟩,⟨⟨Z554,Z4466,(R (R Z7765 u64 64) u98 98),Z554⟩,⟨(R u93 Z1528 93),Z5494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6356 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3263,Z7009,Z3263,Z3263⟩⟩,⟨⟨Z931,Z5078,Z931,Z931⟩,⟨Z1827,Z5679,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,(R Z7234 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7526 u98 98),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R (R Z5257 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u56 Z2856 56),Z6690,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4277,(R Z7658 u88 88),(R u72 Z329 72)⟩,⟨(R Z1410 u92 92),Z5376,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2263 u60 60),(R Z6186 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3080 124),(R (R Z6847 u64 64) u98 98),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4532,(R Z7786 u64 64),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1581 93),Z5532,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z6384,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3326,(R Z7083 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z972,Z5133,Z972,Z972⟩,⟨Z1852,Z5737,Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z6558 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,Z7269,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,Z7546,(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R (R Z5284 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z6066,Z2151,Z2151⟩,⟨Z2965,Z6741,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4332,(R Z7679 u88 88),(R u1 Z415 1)⟩,⟨(R u29 Z1471 29),Z5421,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6222,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6866,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z709 80),Z4604,Z7809,(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R Z7131 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z995,(R (R Z5194 u15 15) u79 79),Z995,Z995⟩,⟨(R u109 Z1905 109),Z5855,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3739,(R Z7320 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7371,(R u65 Z22 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5220 u15 15) u79 79),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1975 u98 98),Z5968,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2783 u120 120),(R Z6628 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4207 u15 15) u79 79),(R Z7591 u98 98),(R u65 Z227 65)⟩,⟨Z1307,Z5328,Z1307,Z1307⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨Z2991,(R Z6796 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z505,Z4426,(R Z7749 u98 98),Z505⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z6272,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R Z6974 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z907,(R (R Z5061 u15 15) u79 79),Z7846,Z907⟩,⟨(R Z1814 u103 103),Z5653,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6466 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R Z7187 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R (R Z7502 u88 88) u98 98),(R u1 Z39 1)⟩,⟨Z1109,(R (R Z5240 u15 15) u79 79),Z1109,Z1109⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6003,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6662,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4247 u15 15) u79 79),(R Z7631 u64 64),(R u72 Z286 72)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨(R u124 Z3030 124),(R Z6821 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4479,Z7772,(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),Z5502,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6366,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u124 Z3296 124),Z7017,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z936,Z5086,Z936,Z936⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z6536 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3633,(R Z7249 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4122 u15 15) u79 79),Z7533,(R u1 Z90 1)⟩,⟨Z1158,(R (R Z5262 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z6034,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6698 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4292,(R Z7662 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 Z1415 28),Z5383,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2273,Z6198,Z2273,Z2273⟩,⟨(R u124 Z3086 124),Z6851,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4552,(R Z7795 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5540,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2480 80),Z6394,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩,⟨⟨Z982,Z5142,Z982,Z982⟩,⟨Z1862,Z5745,Z1862,Z1862⟩,⟨(R Z2652 u60 60),(R (R Z6565 u64 64) u98 98),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3684,Z7284,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,Z7559,(R u65 Z128 65)⟩,⟨Z1203,(R (R Z5297 u15 15) u79 79),Z1203,Z1203⟩,⟨(R Z2159 u46 46),Z6074,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2970 u60 60),Z6755,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R Z7733 u98 98),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z6230 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6872,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4651,(R Z7814 u64 64),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1730,Z5599,Z1730,Z1730⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,Z7139,Z3452,Z3452⟩⟩,⟨⟨Z999,(R (R Z5198 u15 15) u79 79),Z999,Z999⟩,⟨Z1924,Z5899,Z1924,Z1924⟩,⟨Z2734,Z6594,Z2734,Z2734⟩,⟨Z3759,(R Z7331 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R Z7382 u64 64),(R u65 Z26 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5224 u15 15) u79 79),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u39 Z1984 39),Z5980,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,Z6636,Z2787,Z2787⟩⟩,⟨⟨Z256,(R (R Z4211 u15 15) u79 79),Z7599,Z256⟩,⟨Z1327,Z5333,Z1327,Z1327⟩,⟨Z2224,(R Z6122 u88 88),Z2224,Z2224⟩,⟨Z3011,Z6800,Z3011,Z3011⟩⟩,⟨⟨(R Z509 u76 76),Z4436,(R (R Z7753 u64 64) u98 98),(R Z509 u76 76)⟩,⟨(R u29 Z1504 29),Z5467,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6280,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3235 u64 64),(R Z6993 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z922,(R (R Z5066 u15 15) u79 79),Z922,Z922⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R Z6474 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3536,Z7207,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R Z7506 u88 88),(R u1 Z43 1)⟩,⟨Z1118,(R (R Z5246 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u56 Z2042 56),Z6010,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2841 56),(R Z6670 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z290,Z4254,(R (R Z7646 u88 88) u98 98),Z290⟩,⟨Z1375,Z5358,Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z6164,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3034 124),(R Z6826 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4507,Z7776,(R u12 Z567 12)⟩,⟨(R u93 Z1536 93),Z5511,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6370,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u124 Z3303 124),Z7039,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z959,Z5095,Z959,Z959⟩,⟨Z1835,Z5715,Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R Z6542 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,(R (R Z7256 u64 64) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4128,(R Z7538 u64 64),(R u1 Z100 1)⟩,⟨Z1170,(R (R Z5268 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2901 49),(R Z6706 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4310,(R Z7667 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5389,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u124 Z2280 124),Z6206,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3095 124),Z6857,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4568,Z7800,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1648 80),Z5566,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2492 49),(R Z6402 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z7103,Z3351,Z3351⟩⟩,⟨⟨Z986,Z5156,Z986,Z986⟩,⟨(R Z1866 u98 98),Z5769,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u124 Z2669 124),Z6570,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3710,Z7307,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4184,(R (R Z7568 u88 88) u98 98),Z141⟩,⟨(R u56 Z1214 56),(R (R Z5305 u15 15) u79 79),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2184 u98 98),Z6082,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u124 Z2975 124),Z6759,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4368,(R Z7737 u98 98),(R u12 Z460 12)⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6880 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4671,(R Z7822 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,Z7147,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z1003 28),(R (R Z5203 u15 15) u79 79),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1936,Z5935,Z1936,Z1936⟩,⟨(R u56 Z2749 56),Z6602,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3763,(R Z7339 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R Z7355 u98 98),(R u1 Z5 1)⟩,⟨Z1008,(R (R Z5210 u15 15) u79 79),Z1008,Z1008⟩,⟨(R Z1948 u46 46),Z5954,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2770,Z6612,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4196 u15 15) u79 79),(R Z7573 u88 88),(R u72 Z179 72)⟩,⟨(R u93 Z1281 93),Z5317,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨(R u124 Z2984 124),Z6771,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z478,Z4380,(R Z7742 u98 98),Z478⟩,⟨(R u93 Z1493 93),Z5445,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6258,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3197,Z6950,Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4704,(R Z7829 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1784 39),Z5615,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7165,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,(R Z7394 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1996 39),(R Z5992 u98 98),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2801 39),Z6648,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4227 u15 15) u79 79),Z7608,(R Z270 u8 8)⟩,⟨Z1353,Z5342,Z1353,Z1353⟩,⟨Z2233,Z6136,Z2233,Z2233⟩,⟨(R Z3022 u60 60),Z6810,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u12 Z521 12),Z4462,(R Z7759 u98 98),(R u12 Z521 12)⟩,⟨(R u29 Z1509 29),Z5480,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6350,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,Z7003,Z3259,Z3259⟩⟩,⟨⟨Z927,Z5073,Z927,Z927⟩,⟨Z1824,Z5674,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6484 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,(R (R Z7228 u88 88) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7523 u98 98),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),(R (R Z5252 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2071 72),Z6020,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2850 56),Z6682,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z300,Z4266,(R Z7653 u88 88),Z300⟩,⟨(R Z1407 u92 92),Z5368,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u12 Z2255 12),Z6180,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,(R Z6842 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4526,(R Z7781 u64 64),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),Z6378,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,Z7064,Z3319,Z3319⟩⟩,⟨⟨Z969,Z5118,Z969,Z969⟩,⟨Z1849,Z5723,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z6552 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,Z7265,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,Z7543,(R u65 Z115 65)⟩,⟨Z1193,(R (R Z5279 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2145,(R Z6056 u88 88),Z2145,Z2145⟩,⟨Z2942,Z6723,Z2942,Z2942⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4322,(R (R Z7672 u64 64) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5418,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u45 Z2303 45),Z6216,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6863,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4596,Z7806,(R (R Z694 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z7128 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z992,Z5185,Z992,Z992⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R u49 Z2687 49),Z6580,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3735,Z7314,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7363,(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5215 u15 15) u79 79),Z1025,Z1025⟩,⟨(R Z1971 u98 98),Z5962,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2780,Z6620,Z2780,Z2780⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4203 u15 15) u79 79),(R Z7588 u98 98),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),Z5322,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6102,Z2199,Z2199⟩,⟨(R u124 Z2988 124),(R Z6778 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z502,Z4388,(R Z7746 u98 98),Z502⟩,⟨(R u93 Z1497 93),Z5457,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6266,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,(R Z6958 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z904,(R (R Z5058 u15 15) u79 79),(R Z7839 u64 64),Z904⟩,⟨Z1811,Z5632,Z1811,Z1811⟩,⟨(R u49 Z2528 49),(R Z6460 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,Z7180,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7495,(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5236 u15 15) u79 79),Z1095,Z1095⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨Z2831,Z6656,Z2831,Z2831⟩⟩,⟨⟨Z283,(R (R Z4235 u15 15) u79 79),Z7625,Z283⟩,⟨(R Z1357 u92 92),Z5350,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨(R u124 Z3026 124),(R Z6817 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z558,Z4470,Z7769,Z558⟩,⟨(R u93 Z1529 93),Z5497,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R Z6362 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3291 124),Z7010,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z932,Z5079,Z932,Z932⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3619,(R Z7235 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3946,(R (R Z7530 u64 64) u98 98),(R Z87 u98 98)⟩,⟨Z1148,(R (R Z5258 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z6028 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2859 56),Z6692,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4278,(R (R Z7659 u64 64) u88 88),(R u72 Z332 72)⟩,⟨(R Z1411 u92 92),Z5377,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2269,(R Z6188 u88 88),Z2269,Z2269⟩,⟨(R u124 Z3081 124),Z6848,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4534,Z7789,(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1583 93),Z5533,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2477 80),Z6386,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3327,Z7086,Z3327,Z3327⟩⟩,⟨⟨Z979,Z5138,Z979,Z979⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨Z2626,(R Z6560 u98 98),Z2626,Z2626⟩,⟨Z3677,(R Z7271 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,Z7547,(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),(R (R Z5292 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨(R Z2967 u60 60),Z6748,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R Z7680 u88 88),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6867,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z710 80),Z4614,Z7810,(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5589,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6424,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R (R Z7136 u64 64) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z996,(R (R Z5195 u15 15) u79 79),Z996,Z996⟩,⟨(R u109 Z1906 109),Z5879,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3741,(R Z7322 u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7372,(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),(R (R Z5221 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1976 u98 98),Z5974,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2784 u120 120),Z6630,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z244,(R (R Z4208 u15 15) u79 79),(R (R Z7596 u64 64) u98 98),Z244⟩,⟨(R u28 Z1321 28),Z5329,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2211,Z6114,Z2211,Z2211⟩,⟨Z2992,Z6797,Z2992,Z2992⟩⟩,⟨⟨(R Z506 u76 76),Z4430,(R Z7750 u98 98),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),Z5463,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6274,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3232 u64 64),(R Z6975 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z908,(R (R Z5062 u15 15) u79 79),(R Z7847 u64 64),Z908⟩,⟨Z1815,Z5654,Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R Z6468 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3527,(R Z7203 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7503 u88 88),(R u1 Z40 1)⟩,⟨Z1111,(R (R Z5241 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u39 Z2035 39),Z6004,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6664,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4248 u15 15) u79 79),(R (R Z7643 u88 88) u98 98),(R u72 Z287 72)⟩,⟨(R u28 Z1368 28),Z5354,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨(R u124 Z3031 124),(R Z6822 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4490,Z7773,(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),Z5508,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6367,Z2435,Z2435⟩,⟨(R u124 Z3297 124),(R Z7021 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z941,Z5089,Z941,Z941⟩,⟨Z1832,Z5708,Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z6538 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3635,(R Z7250 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4123 u15 15) u79 79),Z7534,(R u1 Z91 1)⟩,⟨Z1160,(R (R Z5263 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u109 Z2116 109),Z6036,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6700 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4294,(R Z7663 u88 88),(R u72 Z383 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5384,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u124 Z2274 124),Z6200,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3089 124),Z6853,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4553,Z7797,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1606,Z5544,Z1606,Z1606⟩,⟨(R u80 Z2481 80),Z6396,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩,⟨⟨Z983,Z5143,Z983,Z983⟩,⟨Z1863,Z5746,Z1863,Z1863⟩,⟨(R u124 Z2662 124),(R (R Z6566 u64 64) u98 98),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3704,Z7285,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R Z7560 u64 64),(R u65 Z129 65)⟩,⟨(R u56 Z1205 56),(R (R Z5298 u15 15) u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2178,Z6076,Z2178,Z2178⟩,⟨Z2971,Z6756,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R Z7734 u98 98),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z6232 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4652,(R Z7816 u64 64),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1733,Z5601,Z1733,Z1733⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,(R Z7144 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u28 Z1000 28),(R (R Z5199 u15 15) u79 79),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1930,Z5902,Z1930,Z1930⟩,⟨(R u56 Z2736 56),Z6596,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3760,(R Z7334 u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,Z7384,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1986 39),(R Z5982 u88 88),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6638,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z265,(R (R Z4212 u15 15) u79 79),(R Z7604 u64 64),Z265⟩,⟨Z1341,Z5335,Z1341,Z1341⟩,⟨Z2225,(R Z6124 u88 88),Z2225,Z2225⟩,⟨Z3012,Z6801,Z3012,Z3012⟩⟩,⟨⟨Z510,Z4442,(R Z7754 u98 98),Z510⟩,⟨(R u29 Z1505 29),Z5468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2381,Z6284,Z2381,Z2381⟩,⟨Z3237,(R Z6994 u98 98),Z3237,Z3237⟩⟩,⟨⟨Z923,(R (R Z5067 u15 15) u79 79),Z923,Z923⟩,⟨Z1820,Z5666,Z1820,Z1820⟩,⟨(R u113 Z2553 113),(R Z6476 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3546,Z7209,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7507 u88 88),(R u1 Z44 1)⟩,⟨Z1119,(R (R Z5247 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u56 Z2044 56),Z6012,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2843 56),(R Z6672 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z291,Z4256,(R (R Z7647 u88 88) u98 98),Z291⟩,⟨Z1380,Z5361,Z1380,Z1380⟩,⟨Z2247,(R Z6166 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3035 124),(R (R Z6828 u64 64) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4508,Z7777,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1554 29),Z5514,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6371,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u124 Z3309 124),(R Z7052 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z960,Z5104,Z960,Z960⟩,⟨Z1836,Z5716,Z1836,Z1836⟩,⟨(R u113 Z2604 113),(R Z6544 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3642,Z7257,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,Z7539,(R u1 Z101 1)⟩,⟨Z1171,(R (R Z5270 u15 15) u79 79),Z1171,Z1171⟩,⟨Z2133,Z6048,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z6708 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4312,(R Z7668 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1424 28),Z5401,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u124 Z2282 124),Z6208,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6858,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4570,Z7801,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5567,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2494 49),(R Z6404 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3352,(R Z7106 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z988,Z5158,Z988,Z988⟩,⟨(R Z1867 u98 98),Z5777,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u124 Z2674 124),Z6572,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3716,(R Z7308 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4188,(R Z7569 u88 88),(R u12 Z161 12)⟩,⟨(R u56 Z1216 56),(R (R Z5306 u15 15) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2185,Z6084,Z2185,Z2185⟩,⟨(R u124 Z2976 124),(R Z6763 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z466,Z4372,(R Z7738 u98 98),Z466⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z6246 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),(R Z6882 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4672,Z7823,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z5608,Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z7148,Z3488,Z3488⟩⟩,⟨⟨(R u28 Z1004 28),(R (R Z5206 u15 15) u79 79),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1937,Z5939,Z1937,Z1937⟩,⟨(R u56 Z2750 56),Z6604,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3764,(R Z7341 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7356 u98 98),(R u1 Z8 1)⟩,⟨(R u28 Z1009 28),(R (R Z5211 u15 15) u79 79),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1950 u46 46),Z5956,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2777,Z6614,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4199 u15 15) u79 79),(R Z7575 u88 88),(R u72 Z180 72)⟩,⟨(R u93 Z1286 93),Z5318,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,Z6094,Z2191,Z2191⟩,⟨(R u124 Z2985 124),Z6772,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z491,Z4382,(R Z7743 u98 98),Z491⟩,⟨(R u93 Z1494 93),Z5449,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,Z6951,Z3199,Z3199⟩⟩,⟨⟨Z883,Z4708,(R Z7831 u64 64),Z883⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z6454 u88 88) u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R Z7169 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R Z7489 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1998 39),Z5994,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2804 39),(R Z6650 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4228 u15 15) u79 79),Z7612,(R u72 Z275 72)⟩,⟨(R Z1354 u92 92),Z5343,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨(R Z3023 u60 60),Z6811,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4463,(R Z7761 u98 98),(R u12 Z522 12)⟩,⟨(R u29 Z1510 29),Z5489,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6352,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3260,Z7004,Z3260,Z3260⟩⟩,⟨⟨Z929,Z5074,Z929,Z929⟩,⟨Z1825,Z5675,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6486 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3615,(R Z7231 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R Z7524 u98 98),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R Z5253 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2074 72),Z6022,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 Z2852 56),Z6684,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u39 Z319 39),Z4274,(R Z7654 u88 88),(R u39 Z319 39)⟩,⟨(R Z1408 u92 92),Z5373,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2257 12),Z6182,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3051,(R Z6843 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4528,Z7782,(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),Z6380,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3320,(R Z7067 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z970,Z5122,Z970,Z970⟩,⟨Z1850,Z5732,Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R Z6554 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3656,Z7266,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,Z7544,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R (R Z5280 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2146,(R Z6062 u98 98),Z2146,Z2146⟩,⟨Z2946,(R Z6738 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z406,Z4326,(R (R Z7677 u64 64) u88 88),Z406⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2305 45),Z6218,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3105,Z6864,Z3105,Z3105⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4600,(R Z7807 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6418,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z7129 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z993,Z5192,Z993,Z993⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5841,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z6582,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3737,Z7318,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7369 u64 64),(R u65 Z20 65)⟩,⟨Z1031,(R (R Z5216 u15 15) u79 79),Z1031,Z1031⟩,⟨(R Z1972 u98 98),Z5964,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2781 u120 120),Z6622,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4204 u15 15) u79 79),(R Z7589 u98 98),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z5325,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,Z6104,Z2203,Z2203⟩,⟨Z2989,Z6793,Z2989,Z2989⟩⟩,⟨⟨Z503,Z4404,(R (R Z7747 u64 64) u98 98),Z503⟩,⟨(R u93 Z1498 93),Z5458,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6268,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,(R (R Z6972 u88 88) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z905,(R (R Z5059 u15 15) u79 79),Z7844,Z905⟩,⟨(R Z1812 u103 103),Z5633,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6462 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3503,Z7181,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7496,(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5237 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u39 Z2031 39),Z6001,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6658,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4236 u15 15) u79 79),(R Z7626 u64 64),(R u72 Z284 72)⟩,⟨Z1358,Z5351,Z1358,Z1358⟩,⟨Z2239,Z6148,Z2239,Z2239⟩,⟨(R u124 Z3028 124),(R (R Z6819 u88 88) u98 98),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4474,Z7770,(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1530 93),Z5498,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),(R Z6364 u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3293,Z7011,Z3293,Z3293⟩⟩,⟨⟨Z933,Z5081,Z933,Z933⟩,⟨Z1829,Z5693,Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R Z6533 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3620,(R (R Z7237 u64 64) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3950,Z7531,Z88⟩,⟨Z1154,(R (R Z5259 u15 15) u79 79),Z1154,Z1154⟩,⟨Z2107,Z6030,Z2107,Z2107⟩,⟨(R (R u56 Z2861 56) u64 64),Z6694,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4280,(R Z7660 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1412,Z5380,Z1412,Z1412⟩,⟨Z2270,(R Z6194 u98 98),Z2270,Z2270⟩,⟨(R u124 Z3083 124),Z6849,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4536,(R Z7790 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1590 93),Z5535,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2478,Z6388,Z2478,Z2478⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩,⟨⟨Z980,Z5139,Z980,Z980⟩,⟨Z1854,Z5741,Z1854,Z1854⟩,⟨Z2628,(R Z6562 u98 98),Z2628,Z2628⟩,⟨Z3680,(R Z7277 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R Z7551 u64 64),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R (R Z5293 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2157 u46 46),Z6070,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2968 u60 60),(R Z6752 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4336,(R (R Z7681 u64 64) u88 88),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),Z5426,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z6226,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6868 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z714,Z4616,(R Z7811 u64 64),Z714⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7137,Z3434,Z3434⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z5196 u15 15) u79 79),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 Z1917 109),Z5886,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6590,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3756,Z7324,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7376 u64 64),(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),(R (R Z5222 u15 15) u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u39 Z1981 39),Z5976,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2785,Z6632,Z2785,Z2785⟩⟩,⟨⟨Z247,(R (R Z4209 u15 15) u79 79),Z7597,Z247⟩,⟨(R u28 Z1322 28),Z5330,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨Z2997,Z6798,Z2997,Z2997⟩⟩,⟨⟨(R Z507 u76 76),Z4432,(R Z7751 u98 98),(R Z507 u76 76)⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6276,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3233 u64 64),(R Z6979 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z920,(R (R Z5063 u15 15) u79 79),(R Z7848 u64 64),Z920⟩,⟨(R Z1817 u103 103),Z5657,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R Z6470 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,(R Z7205 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7504 u88 88),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5242 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6006,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6666,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4251 u15 15) u79 79),(R (R Z7644 u88 88) u98 98),(R u72 Z288 72)⟩,⟨(R u28 Z1369 28),Z5356,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2243,Z6156,Z2243,Z2243⟩,⟨(R u124 Z3032 124),(R Z6823 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4496,Z7774,(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1534 93),Z5509,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6368,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3300,Z7029,Z3300,Z3300⟩⟩,⟨⟨Z957,Z5092,Z957,Z957⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z6540 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3637,(R Z7251 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4124 u15 15) u79 79),Z7535,(R u1 Z92 1)⟩,⟨Z1165,(R (R Z5266 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u109 Z2121 109),Z6038,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6702,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4296,(R Z7664 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 Z1418 28),Z5385,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u124 Z2276 124),Z6202,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3090 124),(R Z6855 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4556,Z7798,(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5546,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2482,(R Z6398 u64 64),Z2482,Z2482⟩,⟨Z3337,(R Z7094 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z984,Z5148,Z984,Z984⟩,⟨Z1864,Z5754,Z1864,Z1864⟩,⟨(R u124 Z2663 124),(R (R Z6567 u64 64) u98 98),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3706,(R Z7289 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R Z7563 u64 64),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),(R (R Z5301 u15 15) u79 79),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2181,Z6078,Z2181,Z2181⟩,⟨(R Z2972 u60 60),Z6757,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z455,Z4362,(R Z7735 u98 98),Z455⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6238,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6876,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4656,Z7818,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1734,Z5602,Z1734,Z1734⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z7145,Z3455,Z3455⟩⟩,⟨⟨Z1001,(R (R Z5201 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1931,(R Z5915 u98 98),Z1931,Z1931⟩,⟨Z2742,(R Z6598 u64 64),Z2742,Z2742⟩,⟨Z3761,(R Z7336 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R (R Z5226 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1987 39),(R Z5984 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6640,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z267,(R (R Z4216 u15 15) u79 79),Z7605,Z267⟩,⟨Z1342,Z5339,Z1342,Z1342⟩,⟨Z2229,(R Z6130 u98 98),Z2229,Z2229⟩,⟨Z3018,(R Z6805 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z511 u76 76),Z4444,(R Z7755 u98 98),(R Z511 u76 76)⟩,⟨(R u29 Z1506 29),Z5474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6288,Z2382,Z2382⟩,⟨Z3242,(R (R Z7000 u64 64) u98 98),Z3242,Z3242⟩⟩,⟨⟨Z924,(R (R Z5068 u15 15) u79 79),Z924,Z924⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z6478 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,Z7210,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7508 u88 88),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5248 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u56 Z2047 56),Z6014,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2844 56),Z6674,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z292,Z4258,(R (R Z7648 u88 88) u98 98),Z292⟩,⟨Z1400,Z5362,Z1400,Z1400⟩,⟨(R u12 Z2249 12),(R Z6168 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3037,(R Z6839 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z569 12),Z4510,Z7778,(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),Z5515,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6372,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R Z3314 u120 120),Z7054,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z962,Z5105,Z962,Z962⟩,⟨Z1837,Z5718,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6546 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,Z7258,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,Z7540,(R u1 Z102 1)⟩,⟨Z1173,(R (R Z5272 u15 15) u79 79),Z1173,Z1173⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z6710 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4314,(R Z7669 u88 88),(R u72 Z392 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5406,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u124 Z2285 124),Z6210,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6859,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z671,Z4584,(R Z7802 u64 64),Z671⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨(R u49 Z2496 49),(R Z6410 u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,(R Z7110 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z989,Z5160,Z989,Z989⟩,⟨(R Z1868 u98 98),Z5781,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2677 u120 120),Z6574,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3719,Z7311,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4190 u15 15) u79 79),(R Z7570 u88 88),(R Z164 u8 8)⟩,⟨(R u56 Z1219 56),(R (R Z5312 u15 15) u79 79),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2186 u98 98),Z6086,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2978,Z6765,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z471 12),Z4374,(R Z7739 u98 98),(R u12 Z471 12)⟩,⟨(R u93 Z1490 93),Z5442,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z6248 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6901,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4676,Z7824,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z7152,Z3489,Z3489⟩⟩,⟨⟨Z1005,(R (R Z5207 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1940,Z5942,Z1940,Z1940⟩,⟨Z2754,Z6606,Z2754,Z2754⟩,⟨Z3765,(R (R Z7342 u64 64) u88 88),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R (R Z7361 u64 64) u98 98),(R u1 Z11 1)⟩,⟨Z1018,(R (R Z5212 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1960,Z5958,Z1960,Z1960⟩,⟨Z2778,Z6616,Z2778,Z2778⟩⟩,⟨⟨Z183,(R (R Z4200 u15 15) u79 79),(R Z7576 u88 88),Z183⟩,⟨(R u93 Z1287 93),Z5320,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R Z6098 u64 64),Z2197,Z2197⟩,⟨(R u124 Z2986 124),Z6773,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z492,Z4384,(R Z7744 u98 98),Z492⟩,⟨(R u93 Z1495 93),Z5454,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6262,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,Z6952,Z3205,Z3205⟩⟩,⟨⟨Z894,Z4732,Z7835,Z894⟩,⟨Z1799,Z5618,Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R (R Z6456 u88 88) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R Z7176 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,Z7492,(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2001 39),Z5996,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2807 39),(R Z6652 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4231 u15 15) u79 79),(R Z7617 u64 64),(R u72 Z276 72)⟩,⟨(R Z1355 u92 92),Z5345,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2236,Z6140,Z2236,Z2236⟩,⟨(R Z3024 u60 60),Z6812,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z528,Z4464,(R (R Z7762 u64 64) u98 98),Z528⟩,⟨(R u93 Z1527 93),Z5492,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z6354 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,(R Z7008 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z930,Z5075,Z930,Z930⟩,⟨Z1826,Z5678,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6488 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3617,(R Z7233 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z7525 u98 98),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R Z5256 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6024,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2853 56),(R Z6688 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4276,(R Z7655 u88 88),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1409 u92 92),Z5375,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u12 Z2260 12),Z6184,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3079 124),(R Z6846 u98 98),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4530,Z7785,(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z5531,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),Z6382,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩,⟨⟨Z971,Z5129,Z971,Z971⟩,⟨Z1851,Z5733,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z6556 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7267,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R Z7545 u64 64),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R (R Z5283 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,(R Z6064 u98 98),Z2150,Z2150⟩,⟨Z2952,Z6740,Z2952,Z2952⟩⟩,⟨⟨(R u1 Z408 1),Z4330,(R Z7678 u88 88),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z5420,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6220,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6865,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),Z4602,Z7808,(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6420,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R Z7130 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u28 Z994 28),(R (R Z5193 u15 15) u79 79),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5842,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3738,(R Z7319 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7370,(R u65 Z21 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5217 u15 15) u79 79),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1973 u98 98),Z5966,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2782 u120 120),(R Z6626 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4206 u15 15) u79 79),(R Z7590 u98 98),(R u65 Z221 65)⟩,⟨Z1304,Z5327,Z1304,Z1304⟩,⟨Z2204,Z6106,Z2204,Z2204⟩,⟨Z2990,(R Z6794 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z504,Z4422,(R Z7748 u98 98),Z504⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6270,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,(R Z6973 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z906,(R (R Z5060 u15 15) u79 79),(R Z7845 u64 64),Z906⟩,⟨(R Z1813 u103 103),Z5645,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6464 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,Z7183,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7500 u64 64),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5238 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u39 Z2032 39),Z6002,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2835 u120 120),Z6660,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4246 u15 15) u79 79),(R Z7629 u64 64),(R u72 Z285 72)⟩,⟨(R Z1359 u92 92),Z5352,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,⟨(R u124 Z3029 124),(R Z6820 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4476,Z7771,(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),Z5501,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6365,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3294,(R Z7015 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z934,Z5083,Z934,Z934⟩,⟨Z1830,Z5700,Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R Z6534 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3632,(R Z7248 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3970,Z7532,(R u1 Z89 1)⟩,⟨Z1155,(R (R Z5261 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u109 Z2110 109),Z6032,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2863 56),Z6696,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4288,(R Z7661 u88 88),(R u72 Z380 72)⟩,⟨(R u28 Z1414 28),Z5381,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u124 Z2271 124),(R Z6196 u98 98),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3084 124),Z6850,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z618,Z4546,(R Z7793 u64 64),Z618⟩,⟨(R u93 Z1592 93),Z5537,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),Z6392,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3331,Z7088,Z3331,Z3331⟩⟩,⟨⟨Z981,Z5141,Z981,Z981⟩,⟨Z1861,Z5742,Z1861,Z1861⟩,⟨(R u56 Z2647 56),(R Z6564 u98 98),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3682,(R Z7282 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,Z7553,(R u65 Z127 65)⟩,⟨Z1200,(R (R Z5296 u15 15) u79 79),Z1200,Z1200⟩,⟨(R Z2158 u46 46),Z6072,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2969 u60 60),(R Z6754 u98 98),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4344,(R (R Z7684 u64 64) u88 88),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),Z5432,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6869,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z722,Z4620,Z7813,Z722⟩,⟨Z1729,Z5598,Z1729,Z1729⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z7138,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z5197 u15 15) u79 79),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1920 u103 103),Z5890,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6592,Z2731,Z2731⟩,⟨Z3758,Z7328,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,Z7378,(R u65 Z25 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5223 u15 15) u79 79),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u39 Z1983 39),Z5978,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2786 u120 120),Z6634,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z255,(R (R Z4210 u15 15) u79 79),Z7598,Z255⟩,⟨(R u28 Z1323 28),Z5331,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2223,Z6120,Z2223,Z2223⟩,⟨Z2999,Z6799,Z2999,Z2999⟩⟩,⟨⟨(R Z508 u76 76),Z4435,(R Z7752 u98 98),(R Z508 u76 76)⟩,⟨(R u29 Z1503 29),Z5466,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6278,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3234 u64 64),(R (R Z6981 u64 64) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z921,(R (R Z5064 u15 15) u79 79),(R Z7850 u64 64),Z921⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6472 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,Z7206,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7505 u88 88),(R u1 Z42 1)⟩,⟨Z1117,(R (R Z5245 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6008,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2839 u103 103),Z6668,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4252 u15 15) u79 79),(R (R Z7645 u88 88) u98 98),(R u72 Z289 72)⟩,⟨(R u28 Z1370 28),Z5357,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2244,Z6158,Z2244,Z2244⟩,⟨(R u124 Z3033 124),(R Z6824 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4506,(R Z7775 u64 64),(R Z564 u79 79)⟩,⟨(R u93 Z1535 93),Z5510,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6369,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u124 Z3302 124),(R Z7030 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z958,Z5093,Z958,Z958⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z6541 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,(R Z7255 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4126,Z7537,(R u1 Z99 1)⟩,⟨Z1167,(R (R Z5267 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z6040,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4306,(R (R Z7666 u64 64) u88 88),(R u72 Z386 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5388,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2279,Z6204,Z2279,Z2279⟩,⟨(R u124 Z3092 124),Z6856,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4564,Z7799,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1642 80),Z5550,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2490 49),(R Z6400 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨Z985,Z5152,Z985,Z985⟩,⟨(R Z1865 u98 98),Z5768,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u124 Z2668 124),(R (R Z6568 u64 64) u98 98),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3708,(R Z7291 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z139,Z4170,(R Z7565 u64 64),Z139⟩,⟨(R u56 Z1210 56),(R (R Z5302 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2183 u98 98),Z6080,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u124 Z2973 124),Z6758,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z459,Z4364,(R Z7736 u98 98),Z459⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6242,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z6877 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4668,Z7819,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩,⟨⟨Z1002,(R (R Z5202 u15 15) u79 79),Z1002,Z1002⟩,⟨Z1934,Z5926,Z1934,Z1934⟩,⟨(R u56 Z2748 56),(R Z6600 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3762,(R Z7338 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3852,Z7390,(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R (R Z5228 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1990 39),(R Z5989 u98 98),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2796 56),Z6644,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4219 u15 15) u79 79),Z7606,(R Z268 u8 8)⟩,⟨Z1350,Z5340,Z1350,Z1350⟩,⟨Z2230,(R Z6132 u98 98),Z2230,Z2230⟩,⟨(R Z3020 u60 60),(R Z6806 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z512,Z4450,(R Z7757 u98 98),Z512⟩,⟨(R u29 Z1507 29),Z5476,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z6290 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,Z7001,Z3245,Z3245⟩⟩,⟨⟨Z925,(R (R Z5071 u15 15) u79 79),Z925,Z925⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z6480 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,(R Z7217 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7511 u64 64) u88 88),(R u65 Z62 65)⟩,⟨Z1140,(R (R Z5249 u15 15) u79 79),Z1140,Z1140⟩,⟨Z2067,Z6016,Z2067,Z2067⟩,⟨(R u56 Z2846 56),Z6676,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z293,Z4260,(R (R (R Z7651 u64 64) u88 88) u98 98),Z293⟩,⟨Z1403,Z5363,Z1403,Z1403⟩,⟨(R u12 Z2251 12),Z6170,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3038,(R Z6840 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4516,Z7779,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1557 29),Z5516,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2468 80),Z6374,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩,⟨⟨Z967,Z5109,Z967,Z967⟩,⟨Z1838,Z5719,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z6548 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3645,Z7259,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,Z7541,(R u1 Z103 1)⟩,⟨Z1187,(R (R Z5275 u15 15) u79 79),Z1187,Z1187⟩,⟨Z2138,Z6052,Z2138,Z2138⟩,⟨(R u113 Z2928 113),(R Z6712 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4316,(R Z7670 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5410,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R Z2290 u76 76),Z6212,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6861,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4588,Z7803,(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5575,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6412 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R Z7111 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z990,Z5172,Z990,Z990⟩,⟨Z1869,Z5809,Z1869,Z1869⟩,⟨Z2681,Z6576,Z2681,Z2681⟩,⟨Z3726,Z7312,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4192 u15 15) u79 79),(R Z7571 u88 88),(R u72 Z173 72)⟩,⟨(R Z1222 u8 8),Z5313,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2187 u98 98),Z6088,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2979,(R Z6767 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z472 12),Z4376,(R (R Z7740 u64 64) u98 98),(R u12 Z472 12)⟩,⟨(R u93 Z1491 93),Z5443,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z6254 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6907 u98 98),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4688,Z7825,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),Z5611,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3491,Z7153,Z3491,Z3491⟩⟩,⟨⟨(R u28 Z1006 28),(R (R Z5208 u15 15) u79 79),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1943,Z5946,Z1943,Z1943⟩,⟨Z2768,Z6608,Z2768,Z2768⟩,⟨Z3767,(R Z7353 u98 98),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39556 ok39556)
