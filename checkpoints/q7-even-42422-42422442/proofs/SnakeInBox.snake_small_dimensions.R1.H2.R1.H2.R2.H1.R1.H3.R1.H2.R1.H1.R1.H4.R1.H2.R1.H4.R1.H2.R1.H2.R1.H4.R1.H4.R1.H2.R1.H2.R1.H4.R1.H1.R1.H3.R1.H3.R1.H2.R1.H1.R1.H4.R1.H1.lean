import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s35717 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424585) (lf 135249997512726) (lf 548869)) (node (lf 127554691563656) (lf 139651063988308) (lf 127554691563656) (lf 127554691563656)) (node (lf 1663051) (lf 864786791604420654) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 118757323137046) (lf 8389501005) (lf 8389501005))) (node (node (lf 4899282953) (lf 3408255) (lf 1044943972181000240) (lf 4899282953)) (node (lf 3288703017) (lf 7379508364282998194206) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 15838961772) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 172051) (lf 900814494413422636) (lf 172051) (lf 172051)) (node (lf 1548459) (lf 8264925063722461151272) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1135017065582329928) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 1130538761970434152) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 810742496564248620) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 698136016963354636) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 129751768203276) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3539287) (lf 108862657576996) (lf 1335443)) (node (lf 59926672416805) (lf 1135030264486920288) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 963865983540953134) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 1071946881670430756) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3020005381) (lf 900806791725080606) (lf 127556637229126) (lf 3020005381)) (node (lf 64324987412517) (lf 9371765731446508404766) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 9371864823832450269238) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 1130531062973005892) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3691241495) (lf 1144021519279570988) (lf 3691241495) (lf 3691241495)) (node (lf 532541) (lf 8264961092519480180776) (lf 532541) (lf 532541)) (node (lf 17114603743) (lf 9371909871923351961676) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 8560027915313891016712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 8265006130714777223212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 118757658820620) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1044953870336065550) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 9003056033251550101540) (lf 10000375941)) (node (lf 1062952877763674252) (lf 7527028273677414498334) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 7527091336166825705524) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449944145) (lf 1130533259983028262) (lf 7449944145) (lf 7449944145))) (node (node (lf 1215997190170861578) (lf 1134996726899245086) (lf 972886384317087812) (lf 1215997190170861578)) (node (lf 65424633258007) (lf 7896125284738862252062) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 9150485886046581620800) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 1130531063107223622) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 1135014320159031342) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 9371846801737359360040) (lf 4362592303) (lf 4362592303)) (node (lf 15101305049) (lf 9150593984532266614870) (lf 15101305049) (lf 15101305049)) (node (lf 16980385985) (lf 14496628744) (lf 16980385985) (lf 16980385985))) (node (node (lf 100617059377319) (lf 1008916280780783688) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 1008900880974118956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 16845488142) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 127553281785876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 13153894448) (lf 4764917767)) (node (lf 91277957943849737030778894) (lf 9150359766565317345310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256791060552) (lf 7896125296833490157620) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662515) (lf 138004547862576) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722761) (lf 918826693899681832) (lf 127557845188688) (lf 9597722761)) (node (lf 1107989974220161190) (lf 9371954882630858309662) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 9298122889031309770816) (lf 2056415) (lf 2056415)) (node (lf 206716307161204) (lf 138004547862608) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1288081172555022350) (lf 1116991674574110772) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 10402988040) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1071975467697684488) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663433) (lf 1135019269370642508) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125765) (lf 810743596075876398) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150634525732254580904) (lf 882790749048438804) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 8560027923010472411158) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 1071975468637208598) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 1117010368419266646) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 9298023799943902789678) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 90170355744804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342520453) (lf 3539327) (lf 130849266335792) (lf 11342520453)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 8265006136212335362102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205941) (lf 16846323828) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704687637) (lf 918828887084392492) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 6715425583125804515368) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 9298167929425630068808) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1099009161364930670) (lf 2072701) (lf 2072701))) (node (node (lf 24741763391493) (lf 1144014369366499382) (lf 24741763391493) (lf 24741763391493)) (node (lf 1728707) (lf 9371756731943835041836) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1130493675819008012) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 1044953870201847820) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3473755) (lf 129753378816036) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 1135043456478969976) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 1144009971320127534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 11141341222) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988683) (lf 918821190502998046) (lf 15838576720) (lf 11610988683)) (node (lf 11363716799950764670996) (lf 7896071241543333707806) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076770979996205891734) (lf 1144014369366638646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 1098986071620747332) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47832447049751) (lf 900815587818102830) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 7527136365566029725736) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 9298276018015710412876) (lf 2089183) (lf 2089183)) (node (lf 17114783983) (lf 747672310303211528) (lf 17114783983) (lf 17114783983))) (node (node (lf 8412490009117514285188) (lf 1116998271643877440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 7527172396562072010796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1130533258238197772) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 738671705970737172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 118758396264486) (lf 13221666949)) (node (lf 26941189316623) (lf 9150341752166807830558) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 7379562419573154644020) (lf 16040845511) (lf 16040845511)) (node (lf 7315726385) (lf 1269808) (lf 7315726385) (lf 7315726385))) (node (node (lf 1171595) (lf 1144003926154002462) (lf 1044942872669454404) (lf 1171595)) (node (lf 11437512784544503578662) (lf 9371864810638310735902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778323) (lf 7896125303430559924288) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 1071965571220619334) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 18790662164) (lf 864790095440904244) (lf 18790662164) (lf 18790662164)) (node (lf 4228309023) (lf 9150503887250951602216) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 9372062999808240975958) (lf 827459) (lf 827459)) (node (lf 1144052860462039232) (lf 135249057988616) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 127005875314855) (lf 112155823800387) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 1130512367651176462) (lf 7047028777) (lf 7047028777)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 15570108464) (lf 11208302727)) (node (lf 1071961176664260774) (lf 6715398556030482104350) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 963869282075836468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 138005084799024) (lf 2007157) (lf 2007157))) (node (node (lf 9530605704) (lf 1008898686447255592) (lf 1071984262045827152) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 6420241649148895789096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9371954901322555981888) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 127557845606504) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140077751713934) (lf 1144013269854871604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 6715398563727063498796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 891797947497889800) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 6051207673089068548108) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 117658683621460) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 9297969756748374245422) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960491) (lf 118757188919316) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 8707610882799672016918) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 972868789983297572) (lf 1335429)) (node (lf 11611234443) (lf 1144031964036055126) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9298059828740921819182) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 882795697320525860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 135254426697776) (lf 1006739467)) (node (lf 12282405043) (lf 7084369466302363254814) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 7527172402059630149686) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135043461982863540) (lf 1130512371275055172) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12080816274) (lf 1008900880973791267) (lf 12080816274) (lf 12080816274)) (node (lf 1466523) (lf 810740297540993064) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 963882476215369804) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 7231790284410349322248) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 900827140743299136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 7896026213243641315372) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 137998104920076) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 6124994650483552600078) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 95119232770189) (lf 1144050657881211000) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 9371909855430677545006) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 891803996086911014) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758734477) (lf 107212987596830) (lf 15839461484) (lf 13758734477)) (node (lf 846776247694688404) (lf 9371810767442782191646) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 136904298930391) (lf 9150593966940080570422) (lf 136904298930391) (lf 136904298930391)) (node (lf 65427854778423) (lf 108862053679174) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100615985488007) (lf 918841538044854318) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 9150449844055423057960) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1117010363385823316) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833145) (lf 882780298319101960) (lf 17114833145) (lf 17114833145))) (node (node (lf 30239724216359) (lf 1144019866924613667) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430052551) (lf 9371846803936382615596) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 1107970729880502284) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 118757188304916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 14496874534) (lf 1006706695)) (node (lf 61026049810471) (lf 6641602572536254922782) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059348295822) (lf 8265006135112823734324) (lf 122059348295822) (lf 122059348295822)) (node (lf 1657385143260479536) (lf 108862053597232) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1302671) (lf 878296496611885096) (lf 8707908145663846449220) (lf 1302671)) (node (lf 100617327796375) (lf 1134993975838146590) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844770111562) (lf 9371864829330008408128) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968363702) (lf 1107994370387132486) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269907) (lf 918841538447507508) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 1008898681950863400) (lf 8523341855) (lf 8523341855)) (node (lf 548899) (lf 9372081019704308629600) (lf 548899) (lf 548899)) (node (lf 3162371) (lf 8560172030501967134728) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707362447522) (lf 1008918477656555596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 9150593961442522431532) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 1044920335231418382) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424567) (lf 118757188567060) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 16509747248) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 783713202218582046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 1144013269855010868) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 13288824902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10109185075051545919507) (lf 783720904101576748) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1007677) (lf 9297933724652820332584) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 918844280784126024) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 130856380227694) (lf 16712114409) (lf 16712114409))) (node (node (lf 15033958558) (lf 900827140072210486) (lf 15033958558) (lf 15033958558)) (node (lf 175926223028272) (lf 783720898799976492) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 118757658787848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 972867688861040652) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 123151745450051) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 819750795330633774) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1130537656821645332) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 1044917583901753366) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 891802890870849572) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1117015860944044099) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 8265060175009817395246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 1044925283906158628) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 819744752982736926) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 7896026205547059920926) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 7896125297933001785398) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 118760410144836) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 9371756729744811786280) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1144026463994544204) (lf 6376054815) (lf 6376054815)) (node (lf 16980484285) (lf 8559955857719852957704) (lf 16980484285) (lf 16980484285))) (node (node (lf 125905692598437) (lf 918841539252813888) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 7379562415175108132908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1130511268005314572) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 118756785651726) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 1062968270321975332) (lf 9463472261)) (node (lf 130303739076749) (lf 6346436652957855711262) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 9298276001523035996206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144045712696983726) (lf 118758397141030) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603750411) (lf 1116982328389730334) (lf 134155988795496) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 9150485867354883948574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354476007638) (lf 9372080996614564446262) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204444672215) (lf 118760544362566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 819742003734659206) (lf 1008901980485607470) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091061) (lf 900812290088566824) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818512) (lf 1135030259721961556) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114800321) (lf 1044909887320358920) (lf 17114800321) (lf 17114800321))) (node (node (lf 88858040197222780681601030) (lf 109956800512067) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 9150503889449974857772) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1130494775464869902) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1098959680723877908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3178869) (lf 118758396526630) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 7527046288075924013086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 8265042163909842763828) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 14496784432) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 864783498371137576) (lf 1044953874094161990) (lf 96217938911367)) (node (lf 135802505322663) (lf 9298122870339612098590) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 1135012667535818816) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 16846094416) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 156136825651220) (lf 963869287243235380) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114341567) (lf 8265105207707556298792) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 747682759421771784) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 118756383260680) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 1117004865827602499) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077023300) (lf 9372080991117006307372) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835670185) (lf 747682760227078164) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 6125057705276382412822) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1044942872669356080) (lf 1122313)) (node (lf 35737416622121) (lf 9297942726354516951070) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 9371909858729212428340) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 112434676557187077582389300) (lf 1769627) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 7084333443002902364200) (lf 417835) (lf 417835)) (node (lf 794717) (lf 9298077857433082495048) (lf 794717) (lf 794717)) (node (lf 1121531563521933528) (lf 1130533264412213352) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 352291) (lf 963870386754863158) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1130533257969762312) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 118756651433996) (lf 3178765) (lf 3178765))) (node (node (lf 127554691580068) (lf 138549404860500) (lf 127554691580068) (lf 127554691580068)) (node (lf 1044945627757707400) (lf 9297978763947629002798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 16845553686) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 14496743446) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 8560172038198548529174) (lf 90119)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 7896071250339426730030) (lf 7181279307) (lf 7181279307)) (node (lf 8389500973) (lf 138003206029334) (lf 8389500973) (lf 8389500973))) (node (node (lf 9740205152082650513412) (lf 3441023) (lf 14496170032) (lf 9740205152082650513412)) (node (lf 4362477613) (lf 7527082316872943042590) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 7379562420672666271798) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 16846258284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 172037) (lf 900814488306475052) (lf 172037) (lf 172037)) (node (lf 1548443) (lf 9150368779262130241576) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 1144024264971288648) (lf 761933) (lf 761933)) (node (lf 2089211) (lf 1071986464089030764) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 1135007169977540662) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 698139315498287116) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 882782498147827724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3359067) (lf 11006509092) (lf 1597587)) (node (lf 59926672416781) (lf 1144037459110920227) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1008901980485746734) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1107975678689460260) (lf 1957999) (lf 1957999))) (node (node (lf 5167489029) (lf 900827138461597726) (lf 129755660517446) (lf 5167489029)) (node (lf 64324987297813) (lf 7379562407478526738462) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 963870381587464246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440279095) (lf 1062957274601717828) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 5838725143) (lf 864786796906020910) (lf 5838725143) (lf 5838725143)) (node (lf 8389140541) (lf 9297978760649094119464) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 9150593979034708475980) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 747672308155727880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692565637) (lf 1008911876090232867) (lf 125905692565637) (lf 125905692565637)) (node (lf 918844288368394372) (lf 9150449846254446313516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986864231) (lf 1044920335097200652) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 1062968268845580302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11140464678) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 756691604454309918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 8264961099116549947444) (lf 16040681671) (lf 16040681671)) (node (lf 7449944113) (lf 1071947981182058534) (lf 7449944113) (lf 7449944113))) (node (node (lf 1215997190170861574) (lf 1134993975838007326) (lf 8560181070686570725444) (lf 1215997190170861574)) (node (lf 65425170161703) (lf 8265060166213724373022) (lf 65425170161703) (lf 65425170161703)) (node (lf 761939) (lf 9298059838636526469184) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 1062958374113345606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1543675913) (lf 1144009971319816227) (lf 1543675913) (lf 1543675913)) (node (lf 4362592287) (lf 918826688598081576) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 9298167937122211463254) (lf 1843421) (lf 1843421)) (node (lf 16711950529) (lf 127552476479496) (lf 16711950529) (lf 16711950529))) (node (node (lf 96218610196615) (lf 1117002671837872200) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 1116987273641623596) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 882790748645785614) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 129752305074196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 13288128560) (lf 4765048839)) (node (lf 131403384971431) (lf 9297933719155262193694) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 8265060178308352278580) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 130852286480432) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171597) (lf 918841537642201128) (lf 129756868477008) (lf 1171597)) (node (lf 1107989974220161174) (lf 9298275992726942973982) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826971) (lf 9371909865326282195008) (lf 1826971) (lf 1826971)) (node (lf 206716307161192) (lf 130852286480464) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1288081174635470870) (lf 1135006073083625524) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325167) (lf 9371954888128416448552) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 16845438984) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 666609713886167052) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128487) (lf 1144026466477916236) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 7896017207143898185774) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129196200) (lf 891797948303196180) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473729) (lf 8707601875600417259542) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 747687701318516772) (lf 1106053)) (node (lf 7181033515) (lf 1135024764781297750) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 9371810776238875213870) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 137999715532836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490004101) (lf 109964249595939) (lf 127557845188656) (lf 13490004101)) (node (lf 3691421747) (lf 9150395795362336374814) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248573974) (lf 9150449851752004452406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461493) (lf 16846340214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 918841537910636588) (lf 5704687637) (lf 5704687637)) (node (lf 1564827) (lf 7084360464600666636328) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 9371954905720602493000) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1130538762373087342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528357437477) (lf 1144021519950659638) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 747682759690207244) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 1062968268711362572) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 135250937036836) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 1135043453861691459) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 8265105211006091182126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718443) (lf 16845684774) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758472331) (lf 918841536971112478) (lf 15972810832) (lf 13758472331)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 1098986069473263684) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985488019) (lf 900827139535339566) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 864783493069537320) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 9372062994310682837068) (lf 1826975) (lf 1826975)) (node (lf 17114783967) (lf 972868788104249352) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526037914533249156) (lf 1116998268757762112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 900814489111822380) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1071941932861472780) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 90169885884436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1044926379994775590) (lf 13221798021)) (node (lf 61026184060967) (lf 9297915704756752678942) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 7527136372163099492404) (lf 14966907023) (lf 14966907023)) (node (lf 7315529777) (lf 2056240) (lf 7315529777) (lf 7315529777))) (node (node (lf 11745222791) (lf 1144001175226966046) (lf 1062957271447371844) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 963857187447930910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778315) (lf 8265060184905422045248) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 1130534361642156102) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 18790662152) (lf 864790088998453300) (lf 18790662152) (lf 18790662152)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 9372081014206750490710) (lf 843843) (lf 843843)) (node (lf 139654889996480) (lf 7305793433487435923464) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 100617059360903) (lf 112163272949836) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 9150548925446248644652) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 85221681266702) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 882786896194338836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 15838576688) (lf 13355786375)) (node (lf 1071952929991475342) (lf 7084333437505344225310) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1008905279020630068) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 135250333057072) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1071984269159415912) (lf 1204243)) (node (lf 516157) (lf 7379472340983537303592) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9298276011418640646208) (lf 2056395) (lf 2056395)) (node (lf 16712130793) (lf 127557845344360) (lf 16712130793) (lf 16712130793))) (node (node (lf 1581215) (lf 1144021519816441908) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702576) (lf 7084333445201925619756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 1130512367248523272) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 738667307924226060) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 117653516222531) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9371756733043346669614) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261412394) (lf 138003206012948) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178821) (lf 8781397859094644441110) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 8560036937906308562980) (lf 1597573)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 9371846805035894243374) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590573) (lf 891802896575283236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885804043) (lf 878296495940796446) (lf 1062977062656868400) (lf 2885804043)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 900819986669961270) (lf 122610110881943) (lf 122610110881943)) (node (lf 1117027414004498612) (lf 107762542051396) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 1008900885470511148) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056371) (lf 8264952085320225423400) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1008918473160163404) (lf 8523620447) (lf 8523620447)) (node (lf 16980549869) (lf 7305577260705321746440) (lf 16980549869) (lf 16980549869))) (node (node (lf 88255274414894044026257412) (lf 918839882200645667) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 8264961094718503436332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 10403020812) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 675618012652552206) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 972886382169604132) (lf 4630618117)) (node (lf 130303739125925) (lf 1144052854756982908) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 9150593962542034059310) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 1130512369261789222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 15973679214) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 7527172388865490616350) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136903762043081) (lf 9298167919530025418806) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672243) (lf 108859906195526) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171532423) (lf 95663149309998) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 9298023796645367906344) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 1135024762163740756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833121) (lf 891787497708060680) (lf 17114833121) (lf 17114833121))) (node (node (lf 56627600613383) (lf 1144019869408149568) (lf 56627600613383) (lf 56627600613383)) (node (lf 15503794375) (lf 918828887621337132) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 698140415144149006) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1044916484390125588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 127554489745446) (lf 1543577607)) (node (lf 61026049810447) (lf 6715389548831227346974) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855441318030) (lf 9298023803242437673012) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657385143260282928) (lf 138001997414448) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1433743) (lf 783718705078321192) (lf 118760544010310) (lf 1433743)) (node (lf 135801968418983) (lf 1144001175227105310) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 963875879145603136) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968232630) (lf 1107994368239648838) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269899) (lf 98961684070435) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 1116985074618368040) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 698134917183275016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 891787498379329544) (lf 3187075) (lf 3187075))) (node (node (lf 8486285992611741450374) (lf 1008918473160097859) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 9298167914032467279916) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 1130531059349127182) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 1044916484390387732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 891820483057057840) (lf 11208417415)) (node (lf 26941189365801) (lf 7895990176750040891422) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158293) (lf 8265105214304626065460) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 16845946950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 9371720700947792756776) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 7896125307828606435400) (lf 6510321749) (lf 6510321749)) (node (lf 16712114393) (lf 134154915111028) (lf 16712114393) (lf 16712114393))) (node (node (lf 1335331) (lf 918834384642424867) (lf 1335331) (lf 1335331)) (node (lf 175926223011888) (lf 7895990184446622285868) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876069) (lf 1044920334828765192) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 8560027917512914272268) (lf 3260681) (lf 3260681))) (node (node (lf 128104447402121) (lf 123158389325908) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 747682760361295894) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 1062931982679670806) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 118758262046756) (lf 1597575)) (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9150503890549486485550) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 1130531060825522212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 864780749256523806) (lf 129755526299716) (lf 1155085)) (node (lf 16308920467) (lf 8264961087021922041886) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 8265060179407863906358) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511283) (lf 138003206406212) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 2080563219) (lf 1135001672419401772) (lf 2080563219) (lf 2080563219)) (node (lf 1548349) (lf 7084369471799921393704) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 8265105227498765598796) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 82472499068936) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517145063557) (lf 105564055699520) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 7527136367765052981292) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 891797947766325260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 882783597659455502) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1098997067341004836) (lf 10000343173)) (node (lf 846771849111306380) (lf 6420223629252828135454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 9372062977818008420398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976937) (lf 1044926383417786406) (lf 7449976937) (lf 7449976937))) (node (node (lf 25840603750407) (lf 1116979577060089886) (lf 130857722298476) (lf 25840603750407)) (node (lf 1098981675319459988) (lf 9298059819944828796958) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 136354006221000) (lf 7527172407557188288576) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204444672183) (lf 138003206422598) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963857191810515078) (lf 1008913530592428078) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 8265042157312772997160) (lf 16980091053) (lf 16980091053)) (node (lf 193520556802128) (lf 1144037459110920276) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114603713) (lf 1071931485487235080) (lf 17114603713) (lf 17114603713))) (node (node (lf 88859811084653856798556166) (lf 109964249694280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 9298077842039919706156) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 85221681004558) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 107762072190996) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3228021) (lf 1044926379995037734) (lf 2617368583)) (node (lf 91277957880799342247591950) (lf 774706002963824670) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436448841) (lf 9298059832039456702516) (lf 5436448841) (lf 5436448841)) (node (lf 7852679251) (lf 127553751547952) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671480967) (lf 864783491928686632) (lf 1062968272603676742) (lf 10671480967)) (node (lf 135802505322647) (lf 9371909846634584522782) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810587) (lf 1144019866924777536) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 127553751547984) (lf 2039929) (lf 2039929))) (node (node (lf 156136825651212) (lf 1008905279020367907) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292335) (lf 9298122875837170237480) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1130494775062216712) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 1044909887320621064) (lf 3260675) (lf 3260675))) (node (node (lf 26940786663461) (lf 1117004870861127756) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101424440460528091144) (lf 6715425586424339398702) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1117020816129425608) (lf 85222083657748) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 738672805482364950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537159) (lf 3539325) (lf 1071964470836232240) (lf 2751537159)) (node (lf 3288719401) (lf 9371729702649489375262) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879316) (lf 9150593965840568942644) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434528969722038816768052) (lf 2056408) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751533025017898) (lf 7379481348182792060968) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 9371864833728054919240) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 1071984265065775208) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 1008906378532012067) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9371729710346070769708) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1071941932593037320) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 107761535320076) (lf 3195149) (lf 3195149))) (node (node (lf 1044928033423917192) (lf 138546787287107) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262138234951729288) (lf 9371765740242601426990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501035) (lf 882790749182656534) (lf 8389501035) (lf 8389501035)) (node (lf 3293511) (lf 127553416003606) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3457357) (lf 118757322784790) (lf 548871)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 8265006131814288850990) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 1071941933532561430) (lf 7315497005) (lf 7315497005))) (node (node (lf 11342520455) (lf 3473791) (lf 127550328799280) (lf 11342520455)) (node (lf 4362477609) (lf 810734799982854174) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248672326) (lf 7527136373262611120182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028069) (lf 15973179502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 434197) (lf 900827139401121836) (lf 434197) (lf 434197)) (node (lf 2056381) (lf 9297942731852075089960) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 8265105225299742343240) (lf 1024093) (lf 1024093)) (node (lf 2056435) (lf 1130534364192292972) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 1135014320695902262) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 698140415009931276) (lf 6778560549) (lf 6778560549)) (node (lf 3391763) (lf 972885281047347212) (lf 3391763) (lf 3391763)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 14496858148) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1144037459110920259) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1116988373153251374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 91269867372582) (lf 7449960495) (lf 7449960495))) (node (node (lf 5167751181) (lf 918821190502735902) (lf 1769552) (lf 5167751181)) (node (lf 11363464594523139899412) (lf 7527136360068471586846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8191327264458147414166) (lf 1008906378532257846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440148023) (lf 1130533261996294212) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691175943) (lf 878307492130979886) (lf 3691175943) (lf 3691175943)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 9298167931624653324364) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 91268592222216) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6641602578041397330052) (lf 1008911876090257472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 9298023798844391161900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1130531059214909452) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 82473304375316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 882796790993518630) (lf 13221601413)) (node (lf 1062952877763625100) (lf 7895963155152276619294) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 9297978767246163886132) (lf 13624729743) (lf 13624729743)) (node (lf 7449747505) (lf 1130534359494672422) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671480971) (lf 1135014319085289502) (lf 8707755023276515573828) (lf 10671480971)) (node (lf 65424633159703) (lf 9150503881753393463326) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 9371846814931498893376) (lf 761931) (lf 761931)) (node (lf 135805995245751) (lf 1130533262130511942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 153933104447496) (lf 1144021519413788718) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523358271) (lf 7896125290236420390952) (lf 8523358271) (lf 8523358271)) (node (lf 1843417) (lf 9371954913417183887446) (lf 1843417) (lf 1843417)) (node (lf 139654890193120) (lf 129751499767816) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 127005338443943) (lf 1144024264971190339) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 1135001672419541036) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032777) (lf 1130511268139532302) (lf 8121032777) (lf 8121032777)) (node (lf 3457327) (lf 130851816718356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 655408) (lf 9597689991)) (node (lf 131403384938639) (lf 9371720695450234617886) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9298077846437966217268) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 138004682096688) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171593) (lf 92369916166184) (lf 130856380121168) (lf 1171593)) (node (lf 1107986125593821334) (lf 9372062969021915398174) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715)) (node (lf 206716307144808) (lf 134150821412944) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1288081174635470862) (lf 1135006070465912884) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325151) (lf 9298275998224501112872) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 882790748243132424) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 81373255860236) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 1144026463994478659) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 8264952088618760306734) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020815994978472) (lf 85222083919892) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506497) (lf 747680004737122326) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 91270471270436) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1135024762163740739) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 7527172397661583638574) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 11007123492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490266249) (lf 136350381572163) (lf 129756868476976) (lf 13490266249)) (node (lf 3691405331) (lf 9297969747952281223198) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 9298023804341949300790) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863588) (lf 891820488761327684) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966046916740) (lf 107213927120940) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 7379508369780556333096) (lf 2056383) (lf 2056383)) (node (lf 138553499295948) (lf 9372062992111659581512) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675216444) (lf 972854494452875272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88253503491431971867082756) (lf 900825483422728227) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 7527091331768779194412) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130494775330652172) (lf 15638241445) (lf 15638241445)) (node (lf 3473689) (lf 81373390077966) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 1144050655733727352) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 9150548926545760272430) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 882796796832153638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988677) (lf 89620801552414) (lf 16375513168) (lf 11610988677)) (node (lf 134702322573477) (lf 9150449838557864919070) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 9298122883533751631926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1107993270875504708) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532435) (lf 918829992434565166) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 7896071247040891846696) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 9372081008709192351820) (lf 17114587295) (lf 17114587295)) (node (lf 17114718431) (lf 8560036922513145774088) (lf 17114718431) (lf 17114718431))) (node (node (lf 8412526040113556504708) (lf 1135012670153392192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 8265042159511796252716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 972867689397911572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 1062940778772693030) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 9371702681051725103134) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 864790090139303988) (lf 16040648847) (lf 16040648847)) (node (lf 7047094321) (lf 107762541953072) (lf 7047094321) (lf 7047094321))) (node (node (lf 1171591) (lf 1144021518340046878) (lf 1044953873959944260) (lf 1171591)) (node (lf 11437512780695877238806) (lf 1008893184392724510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007711) (lf 9150503900445091135552) (lf 1007711) (lf 1007711)) (node (lf 135805189939383) (lf 1098987171132375110) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 18790645768) (lf 900827139937992756) (lf 18790645768) (lf 18790645768)) (node (lf 4228243487) (lf 9371864816135868874792) (lf 4228243487) (lf 4228243487)) (node (lf 876611) (lf 9298276029010826690656) (lf 876611) (lf 876611)) (node (lf 139654621561024) (lf 882780299124572168) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 127005875364007) (lf 963882481382768716) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 9298122878036193493036) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 137998239399950) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 8560172037099036901396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 15972810800) (lf 10134610055)) (node (lf 1071961176664260750) (lf 7379481342685233922078) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1116991671688134708) (lf 14430134419) (lf 14430134419)) (node (lf 66528306159701) (lf 13154607172) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 8781713156148537688168) (lf 1543675923)) (node (lf 499763) (lf 7527046293573482151976) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 9372062987713613070400) (lf 1663131) (lf 1663131)) (node (lf 16712130777) (lf 138004548747372) (lf 16712130777) (lf 16712130777))) (node (node (lf 1843359) (lf 864791194952532022) (lf 1843359) (lf 1843359)) (node (lf 175926223028284) (lf 7379481350381815316524) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 85221278613512) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 90169349013516) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128457) (lf 117660831105108) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 7084369475098456277038) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1044920335634071572) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 10066722838) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 11006246948) (lf 1138823)) (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 918829987132964910) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307497500845) (lf 1130512369127571492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 878297595452440606) (lf 13153992772) (lf 9597722763)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 8265042165009354391606) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 138001863278660) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 1008900880973979692) (lf 98966046916740) (lf 98966046916740)) (node (lf 1400987) (lf 9150395800859894513704) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1117004865827668044) (lf 6510338079) (lf 6510338079)) (node (lf 16980549853) (lf 666607517010395144) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413531813) (lf 918839888039215168) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 9297978762848117375020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 16845471756) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 8781325797102559870990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8560181053094384680996) (lf 4630683653)) (node (lf 130303739125901) (lf 1144052852273938499) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 91269867634726) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 1008893184392585246) (lf 129757942218856) (lf 918828891447050372)) (node (lf 1098981675319574676) (lf 900806792530427934) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136904298930377) (lf 9371954895824997842998) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775538391) (lf 138001997496390) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782210711) (lf 963877534318641198) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 9371810772940340330536) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818524) (lf 1144031961552699476) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114833089) (lf 74772159791112) (lf 17114833089) (lf 17114833089))) (node (node (lf 30239724199943) (lf 1144019866924638272) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512007) (lf 7896125292435443646508) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 738675560569667598) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 1062930883168043028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 129753513033766) (lf 2617319431)) (node (lf 61026049777679) (lf 7084324430306089467934) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 9371810779537410097204) (lf 130856783528078) (lf 130856783528078)) (node (lf 1657385142991847472) (lf 10402529328) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 1044943972181082182) (lf 96217938911371)) (node (lf 135801968418967) (lf 8265105202209998159902) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 1008911876090396736) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 14496784464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 156134677839884) (lf 98966985932852) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575599) (lf 1134999473396285480) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 698136016694919176) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 972886380290555912) (lf 3195139) (lf 3195139))) (node (node (lf 8486322021408760414342) (lf 1008918479804039244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 1071941932995690510) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 1044953870738718740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 107757508788272) (lf 13355901063)) (node (lf 35737416622125) (lf 8264925058224903012382) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 9150548929844295155764) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 1269840) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 810742494416699427) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 6641611585233067819048) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 8265060189303468556360) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238745) (lf 135254426738806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 303139) (lf 100066497560630) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 8264925065921484406828) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1130531058946473992) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 747674507178983436) (lf 3293449) (lf 3293449))) (node (node (lf 128104447385737) (lf 136350381572180) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258756) (lf 8264961095818015064110) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 85222217875478) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 1071939182068629526) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1044925280483147812) (lf 1204363)) (node (lf 24741897609229) (lf 1135030262339436640) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 9298077843139431333934) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1062939682415673380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3020005387) (lf 864777994370547742) (lf 134153572876356) (lf 3020005387)) (node (lf 8929043885775664726162) (lf 9150404802561591132190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 9150503894947532996662) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440377399) (lf 1044942876092203076) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 3691175955) (lf 1135014320024813612) (lf 3691175955) (lf 3691175955)) (node (lf 4362575925) (lf 7379517376979811090472) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 9150548943038434689100) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 738665108900970504) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 105558753960000) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 864785692092792876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1130512367516958732) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 972885281181564942) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 1062952877763674276) (lf 7084306415907579953182) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 9372080992216517935150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976913) (lf 1130531060959739942) (lf 7449976913) (lf 7449976913))) (node (node (lf 1215988393071165446) (lf 1116999920575774750) (lf 134156257230956) (lf 1215988393071165446)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 900825484228100160) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775440055) (lf 1044943975603830854) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870386419851410) (lf 1135002774548742190) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 9150485872852442087464) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1144050653250650196) (lf 1843423) (lf 1843423)) (node (lf 16980582625) (lf 108860778528776) (lf 16980582625) (lf 16980582625))) (node (node (lf 88859811120682653817520134) (lf 963880284506996808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036103) (lf 9371864818334892130348) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 137998239137806) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 9932767252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 1044953871946678310) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 7895981169550786134046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 9371846808334429126708) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 138004279394352) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 900827139132686376) (lf 1071975471858434118) (lf 11745222791)) (node (lf 135801968320663) (lf 9150593953745941037086) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 8265105220901695832128) (lf 1827027) (lf 1827027)) (node (lf 66528440393833) (lf 138004279394384) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9371909852132142661672) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 85221278351368) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1044953869933412360) (lf 3293443) (lf 3293443))) (node (node (lf 22542605918217) (lf 1135019267223158860) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077023240) (lf 7084360467899201519662) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117020816129425576) (lf 10403086356) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 90170020102166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899020807) (lf 3359103) (lf 108857020432432) (lf 4899020807)) (node (lf 4362477615) (lf 6715425577628246376478) (lf 4362477615) (lf 4362477615)) (node (lf 12544308434414017740820) (lf 9298167918430513791028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 112434676543674628493180980) (lf 15570526312) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7748434236364146507923) (lf 864785690951942188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 783718699776720936) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1008916274136907848) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 1130534363923857512) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130534357481406472) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 9395896332) (lf 3244301) (lf 3244301))) (node (node (lf 1044928033423917192) (lf 139648916504660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258696) (lf 7379562416274619760686) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315742797) (lf 891797948437413910) (lf 7315742797) (lf 7315742797)) (node (lf 3342663) (lf 129752439291926) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548875) (lf 3490125) (lf 1062968269382451222) (lf 548875)) (node (lf 3020251147) (lf 1117010366271782998) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 9150449847353957941294) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 747687708499165220) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13490004103) (lf 3506559) (lf 129749620490288) (lf 13490004103)) (node (lf 11215908654132681343016) (lf 7896017198347805163550) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12617996332616565440534) (lf 7896071254737473241142) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028021) (lf 16846274670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 696341) (lf 918828892922937388) (lf 696341) (lf 696341)) (node (lf 1564851) (lf 9371729708147047514152) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 9150593976835685220424) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 1130537662727225452) (lf 2056427) (lf 2056427))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 738675560435449868) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 118756651696140) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3440987) (lf 127554355527716) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1144037463741677664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 1135002771931168814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 137999849750566) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797121270128132100) (lf 918823944785068062) (lf 15570108496) (lf 9887797121270128132100)) (node (lf 11363716799950764785684) (lf 864777995511398430) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571222) (lf 1135007169977679926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 1071964473856475204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 900815593925050414) (lf 5838921751) (lf 5838921751)) (node (lf 499765) (lf 7379562412976084877352) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 9371954907919625748556) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 7231871349203642138632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855906) (lf 1008913531800387648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026930679425286276) (lf 9371810775139363586092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1062934733606715404) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 972859992816402452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 91264834207782) (lf 11074183301)) (node (lf 1433647) (lf 8264898036627138740254) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 9371765743541136310324) (lf 16040681615) (lf 16040681615)) (node (lf 7315726417) (lf 1098969578946330662) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745222795) (lf 1144001175226703902) (lf 118760409792580) (lf 11745222795)) (node (lf 11437260579116744491030) (lf 9298077834343338311710) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007709) (lf 918839882737614912) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 1071965573368102982) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 153933104447496) (lf 819754099167117364) (lf 153933104447496) (lf 153933104447496)) (node (lf 4228309039) (lf 8265060171711282511912) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 9298276023513268551766) (lf 843877) (lf 843877)) (node (lf 139654890193088) (lf 130851011411976) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 1144008871808499756) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 891797947900542990) (lf 8121032745) (lf 8121032745)) (node (lf 3506479) (lf 134150351650836) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 1769520) (lf 10134560903)) (node (lf 855780147877691534) (lf 6641611579735509680158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718232147) (lf 9371864822732938641460) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 134150821412912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155209) (lf 1008898681950502947) (lf 1062977062656868432) (lf 1155209)) (node (lf 1107989974220062870) (lf 9372080983420424912926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 9298167925027583557696) (lf 2056403) (lf 2056403)) (node (lf 16712130805) (lf 138005084799056) (lf 16712130805) (lf 16712130805))) (node (node (lf 10671546511) (lf 1144013272338382900) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1130511267736879112) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 972858892767887372) (lf 3482023) (lf 3482023))) (node (node (lf 26940786647049) (lf 1144026468625399884) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 9150395804158429397038) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 118757658886164) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 91269531746326) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 7305658340891777351716) (lf 1204357)) (node (lf 11745468587) (lf 1135024766928781398) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 8265042160611307880494) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 16845668388) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 756694358199435294) (lf 134154915053616) (lf 900812293645844612)) (node (lf 7717969971) (lf 9371756724247253647390) (lf 7717969971) (lf 7717969971)) (node (lf 119311441748119) (lf 9371810780636921724982) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513076) (lf 891820486613844036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10000416900) (lf 963864889196724268) (lf 10000416900) (lf 10000416900)) (node (lf 1466539) (lf 7527082322370501181480) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9372081006510169096264) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 78074452492296) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 900825483422752832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 819749695819005996) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 85221546786828) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 666610815545278478) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 972885282657959972) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 1144050653250650179) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 9298122879135705120814) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 1130511269750145062) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472325) (lf 86867056287774) (lf 15571026024) (lf 13758472325)) (node (lf 134702322458773) (lf 9298023791147809767454) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 9371909859828724056118) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 1107993268728021060) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 918829986596020270) (lf 118209782145171) (lf 118209782145171)) (node (lf 1024061) (lf 8265006128515753967656) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 1008923970718318676) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 9127198728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1135012667535679552) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298059827641410191404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1130537656284774412) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 9932505108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3506539) (lf 11140726822) (lf 1105927)) (node (lf 25841409253391) (lf 6420241643651337650206) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528134) (lf 7896071253637961613364) (lf 130856783528134) (lf 130856783528134)) (node (lf 1657385143260479568) (lf 138001863180336) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11745353871) (lf 774711505823563816) (lf 1062968272469459012) (lf 11745353871)) (node (lf 11437512784544503480342) (lf 1116979577060229150) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 9372063017957968363734) (lf 1098987168984891462) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1302683) (lf 918833285130780707) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 963862685006069800) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 9372063005305799114848) (lf 942147) (lf 942147)) (node (lf 138555109933248) (lf 972885280778911752) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 6715398561535624495238) (lf 963882476215304259) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 9371909854331165917228) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 118757658837006) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 891794095449096212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 16375513136) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7527055295275178770462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1135006070466052148) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867109) (lf 16845930564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 1144006675268616232) (lf 5570207763) (lf 5570207763)) (node (lf 499755) (lf 8264916056523206393896) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 9372081002112122585152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456473) (lf 130856380489838) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1843393) (lf 900819991971561526) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702576) (lf 7527055302971760164908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 137997836746760) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761))) (node (node (lf 92919941079177) (lf 123156241842260) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 7527091332868290822190) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 1071941933398343700) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 118757322522646) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 882795691481890852) (lf 1204359)) (node (lf 15772016811) (lf 1117015863829921888) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 7896125293534955274286) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 118758262923300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 810737553727979550) (lf 14497120324) (lf 11476770955)) (node (lf 12282388627) (lf 819741999237611550) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 918834385179476022) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982748852) (lf 118760410406980) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12080816260) (lf 1008913530458210348) (lf 12080816260) (lf 12080816260)) (node (lf 2056363) (lf 9297969753449839362088) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1135019264605585484) (lf 8523604055) (lf 8523604055)) (node (lf 16980484317) (lf 972858892499451912) (lf 16980484317) (lf 16980484317))) (node (node (lf 95119098552453) (lf 918839882200670272) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 9371765739143089799212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 882790748511567884) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 1044953871812460580) (lf 4630814725)) (node (lf 130304812884133) (lf 1144052856904466556) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464516) (lf 9371954891426951331886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718383) (lf 137999850012710) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 130857453863016) (lf 1171471)) (node (lf 1098977826827436180) (lf 8265042151815214858270) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687688) (lf 9298276005921082507318) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775538359) (lf 118760544624710) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782145159) (lf 1008901984982138926) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 7527172394363048755240) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1117015860944044116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114800353) (lf 118756382998536) (lf 17114800353) (lf 17114800353))) (node (node (lf 56628540203047) (lf 918844288233209928) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 8265060173910305767468) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 747682759824424974) (lf 16577847527) (lf 16577847527)) (node (lf 3309863) (lf 1071938082557001748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 972885282792177702) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 7379472335485979164702) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783495310) (lf 900818887158333492) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657384043480219696) (lf 16844980272) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11745222795) (lf 819747502097350696) (lf 1062958370958999622) (lf 11745222795)) (node (lf 105015642742935) (lf 9150548917749667250206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1116998268757901376) (lf 1810635) (lf 1810635)) (node (lf 9372063017957162926262) (lf 14496522320) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 156136825323532) (lf 98961684193332) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575583) (lf 1144006672785244200) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8560181037701221892104) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 1117004865827602467) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9372062976718496792620) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 1130534357884059662) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506491) (lf 1098997066267262996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 118760409694256) (lf 13356032135)) (node (lf 3288719405) (lf 9150368773764572102686) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509879364) (lf 9298122882434240004148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329169461) (lf 2056272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 819749693805658147) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 6715398561528040243240) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 9150503904843137646664) (lf 8389402717) (lf 8389402717)) (node (lf 16712016089) (lf 1062977065811017832) (lf 16712016089) (lf 16712016089))) (node (node (lf 319523) (lf 100061195821110) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 9150368781461153497132) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 1062934733338279944) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 9395634188) (lf 3326217) (lf 3326217))) (node (node (lf 92919873962120) (lf 136347495596099) (lf 92919873962120) (lf 92919873962120)) (node (lf 972888033719779464) (lf 9150404811357684154414) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224444023324234301610) (lf 10403102742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 10066984982) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1071946878650023972) (lf 1597579)) (node (lf 26941055082509) (lf 1135030259721961539) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 1130533259848810532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5167489035) (lf 878307491057238046) (lf 14497136710) (lf 5167489035)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9298077847537477845046) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511255) (lf 1044942873944719428) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080563207) (lf 1144008874291871788) (lf 2080563207) (lf 2080563207)) (node (lf 4362575917) (lf 7527091329569755938856) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 9298122895628379537484) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 90169080578056) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517413499013) (lf 107215269298240) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 7896071249239915102252) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 85221547048972) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 118756785913870) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 8781695104366632828964) (lf 13221568645)) (node (lf 1062944631225090188) (lf 7379454321087469649950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 7084369478396991160372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 1062940781927301158) (lf 7449976881) (lf 7449976881))) (node (node (lf 1215997189164187654) (lf 1134993975837745182) (lf 891820483728162884) (lf 1215997189164187654)) (node (lf 65424633258023) (lf 918821191039942686) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007624) (lf 8265042170506912530496) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775308983) (lf 1044943973456347206) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 1135002771931029550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 9298059825442386935848) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 1144052852273938516) (lf 15101305049) (lf 15101305049)) (node (lf 16980582593) (lf 9127460872) (lf 16980582593) (lf 16980582593))) (node (node (lf 88859811120685952352403462) (lf 1008916274136809507) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 963864884029325356) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 10403037198) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 14496727060) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 1098997067475222566) (lf 2617434119)) (node (lf 91277957943850287122137102) (lf 8264916051025648255006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 918833285667848244) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 129752774836272) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 918826688060915747) (lf 8707908146763358076998) (lf 11745353871)) (node (lf 855784546461073558) (lf 9298167906335885885470) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827019) (lf 9150548936441364922432) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583272) (lf 129752774836304) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1288063580368977934) (lf 1008913530995081268) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325175) (lf 9150593959243499175976) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 137997836484616) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1062968268442927112) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 1135019264605519939) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077006856) (lf 7527082325669036064814) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1049465172316979368) (lf 16845537300) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408193) (lf 7305649325995941199894) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899020805) (lf 3383707) (lf 118760543928368) (lf 4899020805)) (node (lf 35737416605737) (lf 7084360459103108497438) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509764628) (lf 9371954894725486215220) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028083) (lf 16846225512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 7895990182247599030312) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 1117002666804412488) (lf 761941) (lf 761941)) (node (lf 1007723) (lf 1130537662458789992) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 1116992774085738550) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1098963530357309448) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 127552744914956) (lf 3162383) (lf 3162383))) (node (node (lf 127554691580040) (lf 139646433132611) (lf 127554691580040) (lf 127554691580040)) (node (lf 1044953874296242312) (lf 7527136368864564609070) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478797) (lf 118757658902550) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408201) (lf 130851950936086) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p35717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ba923c38500ea12841e043a780920e9a8c5c5132315115e20284ee88a7114c26f8456a48b1de405f877f90d61dfa921c03b011d059e0b3813aa48314a488e47d390fe1f4c17d521b8b66486a905c17703c2482a91fc65d0d9d48f62c385ed0c3948ee2a383aca2a305fc8a852398d7e0b9291bc333047548d635f84a8a4670e0c1d3523189ca137c251522587060114912522f880a11528f5c5b3070a0f9c8f5522d8ac61594012522b86fa0b148f99211240348043fd52298a8a0fda913c3850b0e01141f19225886a0e92911c433085e13ba90dc58b243546061c285b107ce4602910c5b50bb90b66389874685a70b4c16c8318a43f151c8d8484187c6177a3f8c86d1082154a0eac17f03a91d7e3af87f0a41b162c906521d803a02d290dc3e30bb548661bd802d072d48361c1920ca42f16b48d851ada35a186290ac65d0e261a32909c7930f3d46ce10b83188fdb46cc3f641bd82ee16ac16281bca41b0124906521182ee16b40de520f8b5246c2906c3ed074d482e12481baa41301048cb52078a8a12fa902d1530fed480e0058017021d480641787b6a3ff137c21b51fd8b6e1ca48fdc6d10927159c31c448f8926123c27751f9849606ea8fbc61b235b159c34644ab870a0f948d644a98952137425551f5897e0ec425c51038706440a02fc2c500bd47ce2d48483075d1dd6417877485cf019c04742e585ca0c1c17351f18d1a0a54310405f82ee017a8f7c03d00d6023a8f6c7b50f0721843c151eb892e0f028f4c00f001604e215dc00b0275017e2d0805f03790ade15d82ff056d479e87c8162a3cb148c1d884a2a2a301dc8a841418282314c1968b7c82830c8c18e831f170d04f60a080170279478e0be804303491a5e1a18515231d1a4620284508c431a5c2ac86908c3f18842ab861ea3c321dc3e0c8570f81172e2cf85caa3bf081412e51dd8b3206b28edc65d0b2a1a3a8ecc35b05bd475e2b78024a3ab03cc09d51d38aaa47462ab8638a39f429c855863b2151440612e86fd220142262c8913e8feb21ac3fa83ac831f05d40188225031d1b5e07981128da71b4c2b086d6a10f421c844863b2109469e17d91a710dd075e2df81d6a39b0d548b147d991120bec3f487d8a3970b2c44187d190ce1f42368c5b70e521b428e4c3830b320ea28e3c181042200928e2c7290c7146c602b91b0a38700642b851c18b5a0eb61be83ac90bb214442e51bf85220c628dec049021d46ee0bf85bb0ae146e63d8876ea36f147c22851b581061ea63d491b390da1dc2404d1a3101146c61be83ad01061fd4435876e90fb21f443f8810a35f083c133481590ce20528d6c03f074d46ae1f685daa35316bc2ee51a790fe1f4a0c9c1752292064a438c34106d51d8e4388763234b20cc29a486586420db23b2c76510c90e561bd8394a34721ac3fa51a189b613b421c519f82ea063a385c6fb0e1546663829198a33b0dec2bb83d10729466e3be87aaa333197c277519781e6043a8c7d18f0a6946561a4812102c5375e1a08dd6a3271bf434f871e8c130cb4304870ea32314dc8c7c36f231b20e441d87e4822f122440e87a08223044400781168eaf01241d1475580121d5c3aa518b8a6e1c948c4d0f710611e2e433878aa30f0d8c39751858b160e828c1c579031d460624a83c0a2ff16242ee517d85320c628bdc29105c1375e191836e8e5f1c0c397485f870605f402580248ebf1d7c42f4dd59bae375427751798b32012c1d25177905e1fc28a5c86d0f511ebe07a83188ec31d843d7409982a602623ced14b0f3945d62839173880a10e28b3d1670f3945c6311826c8edb1e743b688310a6d45be38181d70b7616fc397516d82fe075a07cc0f9027145ae0798138a2d3037c136516790fe20c28b2c1970475458e107826ca2c3453429b515f82fe17040eb515d8e6e1ce43988ce6a2b71fbc3bec8610ef934a639a87391a51456632e868ca2af141c21c51558e6a185c5d0515390da1fb28a8c5c103a9206643f8818a29f1e4c41947bf90e61efa8a6d0ff1065452e43f886e903f20ec40f481d8eca20728a4c7f1105e1eb28a3c50b087d4516199912ea2871f34433879490931fb44368848a28319cc194870ca27f17b430d465390a6194a89ec7cd10ce21d289dc20f04d144e62d885da8333083c30a8199047917962aa86d08bc7178c2aa85e4a26f0dcc43c4855813617e4897485390fa21fc42947678ece215288ac32b222944d687b886ea2530c9c894513385d20c3c13851318302060c18c512f841e0902896c7010676185c38d512b8b8e1952882c6fb220944a637d85050ce61c32893d10b06d944963ef879390e61e4a891d10b06d544860ca911f866e08ea3e5c8730f9544761c3838909dd446e2328488a23302cc0cf8242a22f180c11551158a0a180c38751138522444610783370631443e2828158a21b03fc0a4510ba1fe1f7a884c76d10321222883c28b05954416282870ca20716541d3483f8f4e1ec643587b08fcf1da41b8476b8ed61f9a3a9c753107e154a880c725110a1f1642b87c48f8721fc3e150ff90e621c287ec7dd21f721fc3ce50f9910e1e8e41d87a2a1ef21fc43e50f581360902879c33704791e661b7876990fa21fc3ee43738ed21e621b8c37305d60dc2878c4f90642056229dc5150686058a29cc53b098214e2877c40b089d) (ReplayFast.packedGroup 6 0x3ac03480c10ff20fbc93a901d2062017481f85bb0a8a023407381d31ee6091c0488033083e02fc12283950b024974820480d8b22202e21a83a88ff340dc060922b00ba03ac03483c30b3e0eb43fc8783101616ec04680e703a6091c05f80911ed9202e1d584528eff0a4415847198b7e074a060d02101d64a548a880690b82074c1ad922b07ca0e140bf83c32046022c07380c11c363864818901d1ee600cc20f8f6f207a40fc22182630c5e18dc04c8025052e0c641bb87190e9614bc8ba84610c32202c2b9915307290306075922b0786408c326835b048e405c7058e091ed6024490a841f0fd61fbc3bf880d018202fc230815d00b214bc3208fdb02e2407c168837704c60c62439c2170ae1030e26e84e508a90306061800301811fde27184ed08a11ee62af86188ef714ac0b440978bea025c10c41bf837e40d41f99032837f0fa41f5903681d73e5c915902301d6402c80883f31fc103ae3bd805d24560f0c8e087fd0f7216b40758249037e1fe43c180c302421dec02e922b078647043fe87b90b5a03ac12487f90f0602fc04888731ed103ae3bd922b078603ac7ed8fdf07e2405c07391c10fee05dc02e837d24f23dac048803302361d527efd22b07861dec8e087fd0f721fe43c185ad00ba0eac80a8249018606fc43981211fbd03ae8e087f702ee01741be806701ce49e47b5815d0122475409d8fa901d647ca439c87301851dee91590230ef6402c80783eb1fc319348094f6f8afa02440198223014e456c1ca477ba04648ac7f0911507e240b480c83c31ede092402d877a9fc3016c1f483eb01ce3dc481b901b012216840f18fe08ef70244019841f017e1e048a9877b072a029c2a382811fc14a96297817090e7057443981bea54716bc950c5870bb94a7e37891f68dd316242d886e90bb94a762028436a5370d7c18c52998f2643c294bc59107514a56046922aa52719743739250a4ef141c21b522ba45649da91dd23b017d48560199214a52316041cb4f6981ce3da27b7c0e71edd4a3e81b81e320214a363c080bea51714ac1ae8168a51309240dd47598eb202fa915d22b204945be0488fe1849245ba7efcfd900b63f7c7f08fdb03c6464a943c17f00494a16813900d03c640523acc7830eb14a0e2c89262a50314b40b4527f8812026270ace131c2a13ba899c35b226540ae7ee82c5205549f620f8394a4771e043c191530ff248ec1ca527b8b0e177a93cc05d23821fe43c180bd018602441248f6aa4ef408c81392758c9a405292ac5b9078140fe3268645207d48069009210a457151437b84bca42b107c8ce5155a2aa4702905c591074947ce0178754a3db175437786f50cce15c28e4c4dd09ca11428d5c58b2465464e8e085ad049245528c1d0ff105545be05f91ed037545563fe87b9037545062dd81d290cf134c43351178db612f288ad0190c9a40d243fc51f0d2121ce15e813c90db17041e0486b8b660f02433c4d708a1218627c853490af447492a48518e664552427c04b239121360bf916e908f0cb488b484580a2482a421c063245520ee1be91f2907305d48c146098df61822417c517232520b62c591aa8e231bec388418d82ea06320c8c17503210e4e1bd839287330dec1cc41bf82ee06fa0dcc17703710ebe1be83ae837705dc0dd47218dfa1c82393c6fd0e4d1c8e37e87228e3f1bf438f482b8df64452414c6fb22811c3637d870c8e1f1bec38747258dfa1c923f4c6e724291e963f487a48f371fa43cd478f8fd21e3a3ddc83b0f75201e41d88388fb720ec40347778fb61dda3aec82f0eb91fee41787fa900b215c402480390ae200a400c86710011f3643387cc8f0b21cc3c2475b90e61d6a078c87301e1209e43f88268fab21fc3ea47cf90fe1f3a234c85108d10836430820c901b2184406477b90da1dea3a8c86b0ea117ae42785ea904f21342f54553908e154a412c8450aa5208e421855289a320b4268480f904e13423ebc82909a11f5641184d08f7720ac2684785904a1342234c80f08d10bee3eb82fa8eb71f5417d420d8f760832078c78501e100263ad80088eb31d6400447518ea200223aec75d001147de389858f23ed49ce2b3861aa423018c90851dd82fa47720c7c57f031d470603191c08eaf0e0c3ab51858706461207ec15101f9199e38286668433060410c41d382fe074a0e8c17f03a106b60be81ac835705f40d541a782fa069a0d4c17d0351073e0bf81ce87470e0c1d143a987060ea22fbc7070bed0f061c283c0853b060c14e4471871211c20d2c17d034905a60a781688e371c0438d5105865e44121d2c38307490e861c183a0a30f14a48c352478b7a491a8afc07722bd45e61c19178a25b142c8965271861e0c24170526f804a158c0e942458efe1faa062c0c5004908fe11f8301048949b626b8454a4d716542555269807e0f940475267812202fa932c5ed0c3148962c89224a2270d6c88947b98fb61ee2931c405087949462db9250a4c300fc1f782e6a4bf17b4877525d8de612e292dc4e509594966202844e902721cc40943a787060e9a92bd12506d149568cc84ef01f611c21cbc37b072d494e19c8318a4a31ca436741d780e605fc16e81d6a42b163c90a524f81ae00928fcc17723f1482e2d0920aa49b01248cb524b9092172a8c3c637230d49262838456a3d701d48f5444b8896)) (q (ReplayFast.packedGroup 6 0x408c2d680630aba063c1d287a707861fd29dfc64b1b3d4ef68dc8082a77706a40be855b00494ee61a1836c920f05440a98907121600929d8d3b1084210746cb53b19b3e108c7494edf9dbe076c0f38d589dbf381c0f08d569d873b0c0f481e31c0d3b0e70c81db1c7535de181831504824ea40a881531b4e38fc76f802502fa157470e821f03b6233c9d88ea327663b0c2d68da702fa387410f88cf006215749db83a5078646c40468d76a76f13b426d843ca76713b426d93b3087a0e929d9c3e507c607ea9d8c303062a09040be8e1d1b4e087c27684db071610fc9d789069dbf0c0c18a82412752369c27684db070610fc7518edf2762387276fce3f070a3b0c2d683831d4600cc2ad81a903b23b7c77b81f51aee0f248d84edf8c9a3b7a9d4c4ed02a2136c0a9817f004a0e0c1c2855b087e4ea46d38ea31d8600cc9d98e1d035207640f781f11aee3bdc1ea93b58b3e46c29d9c3831d464ec610f890b275f107c76f53a787063a8c2c2821f00660e1476188d103e635dc1e493a6a75b0e1476183831d460f1c0f48839120a23443d6808d0eea35dc9d5c05701054ea626d84ed070610fc9d253a780ae4ad29d2c3831b26088c48593a38846108474953a19b56190c6c748f382a2054c47988f100494e7e1108d86a73b048c0b0539b814a056a9ccc33f058e0db49cbc7d10fc14e5638385f309dd4e4e0c0817f04cd4e4627c92e4a71f04b40998024a71b12fc254538b842a09b29c4c383070e10da9c3c6830d1615c29c2c513259e462429a466d8d3a19b437053838a22144c67153818ac2155434952cf86964b3a9bfd14f0a69137e27284df094d4df60b2822fa2ce14d2114c22f05de08a29bdd0f721f60d449a981650c4602dc22c525b8a46496c22c537986ae0d943a65377a1923d6c1e490d4a6eb03341de8452a62f1bec98b5373891a11429b8c46508f5104e267841308f109be31b826b84de0c24135536f8d72461a98bd3170e1d4db60e0936ba4e209a29b4c58d03594d9e3b584d0a6cb0d5413453638b7e07429b0c4f710514d7e23680fca6bb0ef4348535b80de073a9acc0a504554d5e8a88452a6734ce443a53558c524d4e1a8851b0e494d462e386e48caf1d9c32b534fa0d61c4c837534d881a026297bc0ff25ed124e2b08492a69714043875171816e45c29a4c073039d069e2c981a68f8f1e8c3e353478362095a9a2c6290e414d0e102886f10ee1f0c3e0876704b2089c0ef8650a683491c229533f834e165c2c9871aa59f144c967533d840a09dc11546098a02182289ec67722794cee264847aa673205423d5337881a032404c533583964762999c75d0aa54c1e28b9306a6630d14391532f90f64b6a996c3290cee1c32995c81f091121f6232869f08f621f43915321815a4c82994c20f01a618dc1b1826ca64f171c8575325832a0ac2991c6290e494c860548024a63f06540fb531d85220ad298dc4392633164491953178f7621e2891d1230e194b4628d92d0a62b0dac989d10b0e1d1f6e3ed8424a27b0ca489e870ca6231f443d0530f8b760742986d0f70e49412e0ee904aa617072c0658266a6131e6c40b53078d3e1c8a97dc5c725f54c1611d859303554c0e19785050bf21c3a980c19525fa4bfe389823ca5fb065415952fb84f641a297cc3bb0ae14bde33482b4a5eb06c416452f381fe0ada978c06f0049194e3148652a5df034c8e646538ca61c92976c6031056478411352eb86a21c8c974d0f902c94b9e8cc8692a5cb04140ac513da27a0a9a971c2b925c30c3c11e52df89fa19c438652dd899610a296dc67122094b663b28882a5af0d5413652d58d5e1c8a969c12705954b461a592cf8d421c8a966c5b503a14b2e9638144903f207c44347db8fb621e2964c8750eca1b92963c7930f114b1611d82130c314b0e02381a4a583046434c82e2a57f070413352bd8b1a069a95dc58520694ae62c692b7807a06a2420c58b10814abe2c492aea4a71a4c346829124a54ad68da9034a567151c0dd5279a4f20c623fcc06f0ff14ac601591b524f94abe2d786f10bb94a4623a9290848b01bc12252ad8b1a46a208ac04102294aae0e9911303a94aa60238597055e06aa953c04507454a562ca83a8a4fb15e481a52798bea086293ac599009648ca881c84b09231dd4041448d8922123427750178092440a225c1f1202d1116222844aa3f3169c8fc525d8b121bc42ed524b882248ee2c28394a2b7169c014915aa457161493e45a58b4a00a48d851f3880e17da8b7c29105c5456e12a9141810644568dc81baa08316948d8503f8b82074a3bcc7510ef2029a81ec05b22dd40d6018821f233d203e40a880ea067165c0d55031807a023a817c555035140b619b912ea04302c421d501f8b1a06a280cc5af0bb5405e2da858d03aa074c0d59113035140462cc81aaa01f0c241204fe18b3206a27efc03d03493f6e291922e89af148c25144418b4207940dd443b8876135c2204f978b5a018c12591549ee7170406981d29ed715dc92592149ed345cc20284d3089d1fe613285bb22d90fbe07980c523a909161329140837f11bc33280fc817f02fc7cb40eb82ba05c205fc0eb017e07cc03480e70b6a074c123922b07e20fcc1e19023037e01748178f710122107c019923a837f02fc91585c3037d030629a8785106502fe811922b0786) (q (ReplayFast.packedGroup 6 0x87c0fb8aeaa78b1fd47248edb0c8a375477d53c1805200b46cb53bf83ce38328cdd19b014d4ac675b83c91d2d49f601580291b0d445e0f392ba9b670f0c6d983c91d7a3adc772c5af23d936ce1e18e9d0b5e176c37b8e968feb397c6d987f5078639240a881531c0a164442f8ee51aa6355c6b6821f006207a493e83cb0f5635a43be844d1aaa10fc20883a09dcb1fd46d983d7079e3b92702ce0507aa0f5c7494e059ada0f446b24db38fea39246d986431af536ce1eb8db29b9f37bc0a18e048feb39243fa864d1b3d1fd672493af03da170c0a8815300521fd442f8dcf07f2193476a8eb11d26167c02b85770a8a020c3b787752346212c1d785cb0902445a6e7cdd51c9219346d9c6431dc51fd672493af0fea4ac49df8db31b9d4efe724864d20454ac60f685c309da138c26d84e91c2a4ac4321805500a23b1c7188dc7040209129d3d3b51d19373e0f692b10c860144777844d1b9d37ee9d381431bf536ce0f692b10c86014402993a71c0a11346d947f580521fd29dbc4ed09c6113a9d9c1e924f94ebe724864d1ad90ebe02b83aea75b0544023810ea75717b48dd53a782a2053c24b813aa74b15dc2bc8e4d009638229d1c19f0475475e0a881530ada475a916c15102a648b28f6c6f70bb540d600880130b0e0c442748f038bda176c8f685de9cbf000c72447f583da4ed2001c0031d0110fe04880a680070c0c18a82410fea000c21f864b1ad910fe6c984ed09b600fc21f8f03007e00ec6f082232762397a781c4db09da00fc21f803b0446108c77b864b1bc93bde0838bb29cbf00ec01e830306220ac472f46f58b121bd42ed40038006364a772ceb11bab1134074482d87ae113475e457f820e378a001c0030c96192476d4003844637543fa802706060c5412084ed09b60c4477b818502ea15fc0f390350f4e000c21e882d06fa015c95a83c9079a3a4c7728049057237941518b7f013e04043a8482d800616bc03c80e9089a136c181871b03ce15fc81a87ad22ee088c013831504823b3475b86f709da136c416843f1d1a108c1cc8bb90ce22eea001c1e70afe40d43d5877d0446009c78180a700064ad41e1858900f203a4226939f0dea40629cfceb7079a3b52781c1e70afe009c21093b11e060f0c1f192b500ae3ac2781c41123093bde11187f506060c5412084ed02a2136c0a98ef7250e217c023819b087e4e8c5bf81051bb91fb63f680829def3c0c77b92878c96408a77bc303062a0904276815109b6054c42f843f044638a473681e11ded3c0e78181f11c193c0e7818dd49edf108c7b74f03848a3a8e03c80e89bab0c541858dd501a609b271fc0e504d937563fa8303062a090471f863f1ba9387628a937c9b07360c0a18d849bab4e7c27684db1b5638847518dd51af600fc21f8ea708462bb40f481db1c3937567518dab004e13b426d81e7031e1eac3be8dd51bde012421f8ea71def108c5764dd59b5613b426d8dd49d4715fc6d5802709da136c0ec818f0f561eb43be91771d4600fc0248d7b1bde375621e8ee3084213b40a884e309b613a40a78b6f14b2029c05c8dd502863bbc702844f092e059a751cdab004e3a9c211839507323a8c6bd803b020e37ba751c3d31dc538fe3fa8303062a0904276815109b6054c42f803d008e10fc31f8ea71b5635ec6f78423044638fc0cd8e5f820a2dfa71fcaed03c207b470ece431df6369e2da81d29aef125417147f586060c54120815102a61fd470e817d10be4eec6bb80251cbe369c111863f1b55369e26d84ed087e0c541858da71e063a8c1348e3f049602944984ea383e2190c77b4e5f86060c541208e1d02a6054426d84ed10be10fc4838ea306060c5412084db09da054c0a88e1d10be10fc0be8025274a35da70ec7f506060c5412081510616054c72f93b7273e241c70e826902fe00941c193b107063a8e6d393af1d4538769cf890702a2054c47993ab250e3c0c70e824b006238fc0bf80250ac64eb40e98ef703b24e9a943c8f3120e13b40a884e302a61084771844f04960e149438e34a75723cc0a881531b4e36ac1258d8b02fe00941c193b0a73f4eac9cf8da6a757087c1118e1ca7534ea412682491c854ea627684e309b613a46db91938496375272fc303062a090427684db1cbe464c6c747f586060c5412084ed09b61fd472f8d8f1aee464e21e8e09044a241c2108e549aef363c72f8303062a0904276815109b6054c0be885f2776009421f8e4d03b20e14211857d006639446bb89b7072a02343f98d5d0eee4eaa6bbc3c70792396c0fa8d5c8feb0c0c18a824109da054418584db02a64ea46bb87f504ce4efc9d9817d10be4eec012843f070a4f046c58d811b2e366c02d9193078e0f246d181f51aa54f0611193c511e54ece1858303062a09049d487f504ce35dc276815109b6054c9e08223276623cc0128383087e4f164838423278738b41248dc2a783362c6c08d870492088447953b39aee088c1818315048235dc3fa93a9277e233c2ae84ed09c6136c21e8451120e4ecc9d853bfa75213b426d93c1087a4efa9ddc15102a64eea9e0c1d927811fd66bb8303062a09049d484ed09b610f43fa81d9277e4f066c581db03c6361c80f8da2a77f05440a98223120e4ec4210885f1c6a076c81147f5889a05440a993bf0446241c9d884210706217c71a8eb1004a) (ReplayFast.packedGroup 6 0x21444804d659ba2092471d48518bda186c31c827d08be21426a9ce07049236d2574c4ed09c6161c91e91a10956114242fce4917560c2c18a82670fde0c0c479823b0726217c2ae88f1043e0294709892d0956468242fc7f51c922eac185831504ce1fbc18188f304760e4c72f84ed02a2136c0a98d690872354c42f80251aca3b0c574821f1c220f4470c4ae981122ba26b2c4ed09c635926b4c15102a60e0c01f80249aa71fd4724830b062a099c3f7830311e608ec1c98e5f09da054427184db02a610e442f80251aa63b0c6b2d23d08a9354e045808915f52eae18a87ef060623cc11d87f50726392472f84ed02a2138c26d81531b360e1422a8bab004a00fc21c923d0c9a368a5d5ce5f09c613b41c987f506160c5413387ef1b3623cc6c38e491b16076c6c0824908aa0c0c11d855d11a6023449384ab09da136c21c8d97247a0f446d14907878a3a72479c39309da0544271815302fa00f4012838508a22346072839290bf0e141c98e491b363a3420f80e5070a38c418a830b04ce371c12489308feb0e4c0a881530fde3ac41c287f502fa00f401247f59c6a367c1c98e49062a0c0c185823b2046087c0ed80e504ce372c1248ae9011223ca3f7c3ab07261ea627684e301ca114237ac15102a6233c46880248cff0eac9db4393872635b433f8eb100ae1fbc7248d9f0fea39f427684e3089e114437a87fd1c6a09143d481d91af6408a37ac67f072635b43fa8e7d1cbe0f0c1d7939e8727397c72487f50cfe39f42c384ed062a054418184e302a60e4c20886f50fde113c228923d0476217c6d987a91b26107c7468e2d0ffb078490b47ef82a2054c93e885f27811bd61c984110fea19fc73e8e5f09da0c540a8830309c6054c6a9841f1aca217c11d8f728727397c3fa867f1cfa161c276815109c6136c0a983931aa635a437a8d5710be10e46b28033078a4edc2f6861908a21c4c6bf8581072a1fac8d191c11ab21ea60f882448eef034c07446f5872619fc27684e3089e0c0c18a81850476397c3fa8e7d0b0e17b42d7923d0c3646846f7857f07da35c22bfc1f70bbd0ebe2c38ee48727397c3fa867f1cfa161c1c983c3079a4e7c1d78ee51d8d0ebe27684e30c46113a1c9cd931c921fd433f8e7d1cbe13b418a830309b600a41c9818503ce1bd411d83af08723a3491e85a51d4d0ebe88b8e4907260c0c18a8185047619fc2bf890700923bdc1d78de28aff0e0c1818315030a08ec7248e5f0fea19fc73e858702a2054c2bf802502fe15ac30d83af03ce00a471880550e264ad42c18ecc8aff0c0c18a81850476392433f8049073a2eac1d7857e831b1ea40c643af83ce00a402b8d7a872739243fa867f1cfa397c27683150606138c26d84e9072608ec70a93bf00ae00a42c385a5010638843b785ed247a468c8dc43938cfe39c40148e490cfe015c1c987fd0eee020c0ec81e109da138c2278451048a38a21c9c4ed09b6054c0a8885f0872445c72487f51cfa483402b80290726078471483af0fde1df421f8dbf048a191474243af82a6054442f8e6d029e0e542a383af275a12046ee813b028637da1c9c15302a2217c736817d01062bb44718771004a454c023819f072637740858b0ea41b07c48e08e28a22f392472f87f50cfe39f410f91171c1946e630d91a11bde47047034def870616bc0a8831109d2054c0bf91bb004a0e746f785daa22f086c276815109c6136c0a9885f08723dce91e844e9e13015c7384d7ba43e4ad233fc7f50cfe39f237ac3d32456445a33fc15302a20e1437a817f004a397c18a8303062213a42c38d7b0bda46ec6f981f10476187430d91a1073a486c43686b50cfe199a6f9c587070a17b48dd85c109da136c18884e922a2210495186b70872199c33f86189bb340fc7b9826c9b9f3a5c1e98ed49b5707c42ee4da18a364baa3d9c5c10f66034c8b64d7b8dea138c276845501a6457c73c87b386160c448c091eb05c51bd672486f51ada37543228d7a8deb392437a81e11c511bd672493c50b660e1427684db0dea362c02a87b31b9e10e49e080830ede1ec48fc8dab1e120f9c6d04dcf8f661bd46c580551c9205440a9885f1baa49f46d58d83810646e48fc47b38dea367c9e283d31b2e368490691eb1b051bd69e285b3070a1bd495d87b31c7248348f58dd9028637ca3d9c6f5070a4f142d992bb1baa1ecc777920d23d6373a3d9c05506060c540a9815110be08ec0148e490616188c12591f904d21ecc8a5864502a6054442f9023043e063447981050092379295dc3c31c92397c27684db08723c2495d83c30b0e176c37b86451da94aee77183d31d4d3c2672f8587062a054418181530bda18742ef823b032e05f401246f59c924f142d98e5f0b0e0e14276831502a20c0c26d831109d2054c9e384390dea17b430e8619047605f40128571032e4a8c6f7c67f0dd6199a37ac0290b660e140a88153257605f401280472796015404187710ede454c3d891f91d4e37bc9488f091dde0f9c37a53cba576054c0a8838502fa009402393c99bb2050c6f991eb1c714aee01493c91c6a38b470392bb2457452491553c98052015404187710ede452c3d891f91c424aec75353c79c924f1418a81510606054c42f83e3047637549e3805527914f1e9e393c99c6a191472153c78052020c3b787b102a6054442f91f91c42)))) (q (q (ReplayFast.packedGroup 6 0x7bc01292271c9a06442d28e588ddf104441645a59c4a0c2c188918123d60f9c73582e91bea0b144b7419187a63952013ce49004e23440c886ef0b4a39c43d9d0411d091eb607181ee8ddf3a0402f86ef0b6a138c276800b03de1eb4132819108a11bbe3778191001607bc740805f11a20c5418587b30b5e1eb4406c0d304cd1ece00581ef008a38b471883c9004e410472146ef801607bc02281910dde4ac40d780431d02017c2c3807911a21ecc1fb85af0afd1bbe02a8191001607bc0138e8100be23442d287b30b5e1eb412386ef10163b442d59140901716b48aa46ef9d0223440c8805f035e169403c87b3001607bc02186ef03ee4a8a3d9c02700aa020c3b787b1234647e48e08ec68eeb16bc81a45a5801607bc02285a507920f4c75845a59d1a0f347494191801607bc02f8e8109da138c2d9877503220f9c81a85a4832316cc0208045001606440228dcf00aa010c01388d11d02020c3b8876f22a61ec48fc87b3072a385c77784111af6086c91e47b38086234474085470b0a06ec71082470f5b004400985870bda15c46fb86190166186a3bace8100be1dd473c85b3001613b427183e7206a1ecc22a477580be002c0f78041279116960718454832337846fd8e9680bf01e4740805f03220f0c9128e050322017c74083c3244a3a741e98eda8af305f402180248323064473e43978b220114405419180be3a040a985a50322009c016802b0af106462d2819100be0e5c3ba87ad070a35fc0228e92872f0e5c2d281910eea1eb671a80551caa23442268dcb277a21123bac5a510190e5e02f8191070a35fc02085a51bca23440c8805f0aee16943d6877122a6452c1cb83851afe010c2bb87748f5b020c3d6844d101b3b8c3218e548f5b01446e545a58c9a16923bacd831c19169602f85a50eea0114021804111a2382472693a51bb6038c6dd805101061dc48a9914b1b060e5a3bac05f0b4a1dd40c883851afe23444218e810ee2454c3268d848eeb06441c28d7f0b4a017c4688153016a086c40688390f5a1dd4421c08300aa01440718db6901b3a040a980b50472193470445a583220e1402f80791d02009c016802b1afe203470881ff1ac1064602f93b710960644013802d0056193474081530af3169405a8239252e38420c8c19110863ac20c8c19111a215e43b8808300ae01440718dc68af3234474084ed09c6136c274815322a6452c6c58579233a104405a821b047220e44218e149b172034740457991a24e9a0c8ce810bda02b405780430082011446881910ee23c24041419191a23a048a58d8b1bc238442bc81910c3a0a8c2c78ea89b17452c8a988d10aee0e5c4218de31c26360e08481909097234474081531ca2015c22080830ee21dd48a9914b1096360c6c280b5008a01049d28e4d1bb6172c94886db23ee399a6c2c411086a39548ce8e4c9b072344740821b047220e4704444182a61102421c8d1276920b610d80b48b4b10d47494441804e00b40158e4d1c1210d411c80b480bf23440f78dd11bb201bc02f8ded0882362c71885a51c85110646881ef1bb201bc02f8dd11bda20b42208029274111062d081ef009e2344041876f0f621104742824b23623942416c1ef009e396c6d18e3b1df600a46c1405f83de37640378dd1105a017c72d8ebd1b4638ec2cfc0290ff9017e6e88dd9105a07bc02788d100be1edc3ba8e190105017e4688dd11bb220b46c28e8103de01b4037805f0b3e46c40148db11085017e4688dd11bb2361474081ef00da01bc7188dfd00be3b446d8c5b71bdd361606581ee905b20b476d83cf1d61210e6d18d851b1636c41e788429c3300a46c94df79bde37ce18884e90e26199a6f7c5ed238937b66f683cf079a3b6a6f6cebd07ae3ac26eccdd10fed169e2d391f9037609546dd4dd180f207bc6dfc07101d136d68b0870e91a33a0442fc1d910be35844684d978d02199a6b0c0431b2d217e42f8d611b6a4efc7044db583ce39226cfcedf1c4a38240ee8d5c9aaf367c6ab8d729b671b2c1744d9f9b3e38ec0ee8e189b3f07940f58e069aaf35640ef8d56920f241c76d4d978b2608e40d44907920e3af242fc85f1b0f039c0f7485f89da138c032885e9b0300ec0874d7f82a2054c0bf8077004935ee2c28037236a467a6b4c51b02c920b61e6882c9acb011c9dd4bab9caa3b8c8fc8e3495d31414197870e920343f41b648f380ee40fa468c4ed09c607bc468885f01d1234606681ee90bf01ac22848518a364b4487c91948f5707bc3d580cd1aa91fd62c3801900360c4427485af1e051eae05b80e88deb10643ea43a58d72128a1c9c5a1207907be73a8393074a05fc6b48e4902a2054c6c986f503b207cc0f787ab0c9a3a7470c8ebd083e00cc10f8585233e0f148a483948fdf0f2c1e88e8c8deb39243268e5f074a13b426d839302fe35a421c86f50fde09147248d93062a054418181531d3a107c3fb8385004a00f401d823b1c3237b410f8ef68fdf091427684e31be6114237ac393074a1bd427684e3089e05fc0a881530f570e1404480248deb0e9418a830b1bb24eda21fc385089d0e9646887ef06060c54479823b0fea0e4c7248e5f0616099c5d5885f27522ba47618d530062087c6b293b30f561eb43be9177074a48549e143a58b2200fc37a808d074a104421f8dc7007e48b46b4859107ca) (ReplayFast.packedGroup 6 0x39f63018bb69cf30d8c73ac0df22c539c614980249cdb19a415c4e2d8d9238b2203c4e5089d08662038409043139ae1b187030d921b0c439d13110e60c6272fc3411cbd399e03781d49cc744941b84e5f867e2fd272dc36322c5396614a83189cab15642aa86d49c0b381415c4e51863244c41098570887f0e1c21f4e4d80e62132723c1a1047d390e03481ce9c770be412c4e39833e08fa71ac52d06ca1cba718c67b10ba2092319c6330ae138b636185709c53084c8f94e258d76461a711c76b06d938861ae83189c33084c2fb4e17825214640b14e1589ca10da709c6012695384604d92629c1b06741004e098736166a703c5710d7a07341704e05861e090a35ec6b70d7a15c26fec289056937ee0ca82009bef148c22a4df5876212a26f7c1e7256937b619792ec898b1bf48c54413898a104a6f2c3cb1ed525be1a79322920f10144b741bd837a241a6f1c5192739378619392e49bb70cdc97e416780da059a413c05b25111bfe37f882688d30e0423445eb8dfe17aa106c179041937661958d929b07146c6c14d55869635526e8c51f245d1dbe197876e9b9f141c9314dcb89fa4cb2420c5b31081371e01a92909077019c8ea406180c220ea6a9c52b1aa5370e2ca85789aff0e146bf4dbf80963f826ddc1f5257121b603b886c9b6f012c8ee4da386a243ec87b851b1b06058c34c8119094d366e27a845d0a6d364e281939a9b1f140c1b691252735362e27c8d85864e14d48a793909b070d443914d73865e14143c990ff02b24bdc8824d5d89fa041c19781589ab307048ec4d558a2e4b526a9c36101be05a25d5c5130a6925be9418438812b0a4c04a4927a6de1d3a425c51110c1211609a928a822f045c0b14843a1ee1c8415f87d2907314640918162901709f443847fd8a2a1bf429b918b1062188c87d91cd016e05923fac4050a16185c21e47ef8a6a1ed68c487228f670d6c95f47ab861e0bfc0ca823c812b09a4136809525e11ea619b92e105651e0e19b819525c24bf23bac32325bd1dbe282815a8ddf04840af46b382b61e6c43d870e8b57012498c45a78eda05922d2c365250115fe216843109dd0b3e2c793aa859b0b3c17982cc822b010490e81148af301241d4454782a2054c2bc44418b1e46b21d7c92b0c6e271a013c027075e11046b844e99d6e3a5c1e28ed4832316140c843af875e1106220806b1b0d12460588618875f009c22083af07ce4ebc6b943af804e1eac07180271d0212446b984ed09c60ebc22a4491804e1eac74092251c0a009c3d584411d0212446b980e309da138c274877508a913a66aa8d5d070a13b418a815109c60c2c0a98d7f1ab2099c1248927004a1fd422a4491804e4eba220c7a9004e20e43d541bd8fde3ac41e38e928373018c4054191806e211202fc0e703ed014601b8585233d009e740805f00a2009c9cf83c3075e4edc013c02700be3a04276831509c60c2c1c28d7f032207bc0388267092211520c8c05107863a04912805f0b66161c2ed86f71b9d01460288839037901460de80e3070a009c6bf819100aa01446db419186160e140138d7f062a099c0c8815302a2151c012817d23ae06f402f8e81244e234427481b91b8638b470882490056249c4698083076217643b787b124a24a242d58eac837305f402f8e81244e0e140138d7f0322234401680830ee21dbc8a987b1088206e4208923b072a354c95941b991a2009c1c28d7f00be3a04913817d088200b4041876f0f620c2c18a82670b6606442c3807902a602d410d857f1af60ec46a988d3037606e42ec85ab057a1b54711444182a6381c22086ef1af5151e0de805f1d02489c1c280271afe064446883150616054c027807104ce12449d484e9047202d42088e6d005a020c3b8876f22a61ec494f802d072a151c2c081bb1c8d124600c85b3070a161c2f686390ae20ed424885da89d313a43228e93175600b49de44e982a63884753802b1af6020c10d8771016a454c92544419c0e38b401587ed247506f66e888d1032216940f78e75037a013c00c801b1d02017c2c38d9b0052020c3b787b10fee01bc71891f91d8e17b42d78619088215c20dec1ef00f206f46df81ef0b4a064402f8e8109d21aca0ded1a103de013c2d2819100be234474083e31b3600a4041876f0f621acc2d787f700de01b47188dfd0b4e06f476846b38c8a3b1a2d2c5a500521acc6c945a58b4a1ace1d588388cff006c8e145a587563a0402f858703de006c00c867f0bda16bc2b885a5088311043948df28b4b07bc740805f0756169433f87f700de161c2f681910c321ff48d083ed1c7119fe46887b28b4b07bc1d5805f1d0219fc274c0190036161c2f685af0ae2176c2208491862213a4359925d0ccd110627684e30b4a18e20c8c05f11a23a040c88e51092211044258e63108607bc3c187b490973a0422081911ca212444689040888300a42208d8e908b0e548a4919e9087064441cc4ed09c620b607184508f6b483c73547838b5e169e27684e31bde169606e845089230f3472a41919cb212441e185a500e236ec1c280271afe389402a805f11a23a043fa8e630b4e09543da87830322499c6c74191a44e064472644918b4a01c46dd8385004e35fc712805500be23447408e5907ce1fd4731915b0b4e363c3db8441092116961c280271afe017c740815102a6)) (q (ReplayFast.packedGroup 6 0x513687d90f7206a0c3c7b5544b841e2154440879f1ed5097e082926684b7097c17a825aa89316242ee85610d1d511e2c6823ea88b18f438754438bf210ea9e7c34d279d51063cd887b225150fea1d8bc0a87b14146f04e678b6a399aa1dc32709fe042c0ac513d8a0a042c89e54398fbe467242ac32f0a0a1e4c87f88549ed70d447b554378f22378270bc3491c2d21563b788550e1d4f861b093e0a86b1e4c0ac501180964042a19c7950f9a0a92a18c7cd0f4150be2c4868ea287450c153542da20a1414a15c87906e63782a14c241047a010c819542783d2079c7a1463380860104158462d8c5a18caa12c339277a1c6aa11d19727ed508619c8013270e507e15a80470565507601d81f6a837146c1a881629ad30d446b45419807e10eaa0bc5c7282e4b7a87ec36d21fa46e2a0bc6712591505629680df2827101431b8454a8230edc1fe52f38cd24bca215c38b0855503e2c68589056d50361d891ad8a4646b2a05c12702422b52a04c623016e09aa9abd35704d5501e2b3855f0da950162c7861aa807222439253eb8e524faa9a6c215269950060e5933500da09aa9ffc7670ca14ff6292872ea7f741ac80a82251eed4c4698882c6a5d34d4c1a8851b25d14fe60f58f2ea7ef0ac49e381a8a7eb21444be53f397262f544288bd0a7e3164c30d53ef8d5e1c9a97bd2f70e494fb614886890d02381a8d9c70723654fae13182e0a7d318bc31a8570a7cf161c2ee93e58abe186a160d0f725821bf41a490fb21ee35a416080b70fa6080c13653e3826204ac01253e181be354c9ec93df80e6099a9eec2b527b70acc023919685830d2c28d8d830582058a72cc7051cb14f6613682670b7607529ebc3650a5a1cbc250c5a50942114a9dfc5f9277d4b4e35292d2a7ab11b427753d387620fe29e8c31f06dd4f3e87d87c302be095c08c81af05bd4f363d093cb8f1605229e4c66901fe4dc297cc45508a6102c97c51d786ba475a4e8c9d113aa0092078c28d01e140d628d835121f643dc81a53c78562165c15a53c58d3212b29e1c35d05c14f0603a813e9c430a4471053bf85660c640c28203044d1c4628086010e214ef61598593122d4d169a287a0a77707e4100806922d94ede15982b5008e4ed607b810ea767007408753afa60e221c3d18838a75b3b6c1154843869e1f0c4215333868a0dba0dac1b7036a4cca9d4c06d027109461a390f70f9e09443e942c9868e0b229d3c5b522d94e962938168a7431aec171539f86de4494805539da21644129cdc62922030d3c880534b89fe041c23f533b8f221e5487b881526761c929a2c78b028d4cbe03c8146a65b041c94053238a5648ba97ec347069e32d297bc373110d4bc61a6834f15c14bae08c81488df312cc37c52d18a5a447294bc5af252d4b1e892836c822f119428c8116a09718ac968501da58e0532805c4ff25d53c7678e901d20963ce278ecf1d03ca07ac80552ed89fe0c84975c10702b10ab618782ad047945c60e790429e470d1c8b84f1d9e3a077c79152e5820e4dc2970c1191aa54b562e39068a5a318c49c352cb83da078482952c18c464d4a887c32f221d4afe1d98452a57716d410046b588d61ad43408e84a5731bc43a251e786a2146c8f39352a56b0f1c7a9520d86a24832959c44d09513c0e1978f02a5630a4416f4e6d865e39b2359c32f0a0a1aca76fcedf0edd4a7e8d485dd252f16c4397529187624a2e291844ea5130c3c11d44078a46101a941c10f05614a06197910f0f364cba8a0c623228104a628c83511aaa04a48f3527d869e4c1a933c32f2596443a927c87906e63572925c2910d760b8291dd18b245b019c09f51fb8b6e47ea915c6990e4d48361078267227602dc311920d1ad1489e0d087a8a44b01a438c521f80d2075290bd0f912dd483e07f82b8a41b43e49a951f98c461c828f5c51712dd47762e28d0aa3b30d8488851d78d7e04d417151c382420b2a8d0d30f234146e628d9194a36b1404210870ea36301cc92d51ada39212928d0d15f26b6114a8b0c2911dee444c3829160a33b0cfc1b64e6da21e441407f8e6c909b14b41b2884ca3170a4c07982b0a3030c8c38651778d961cba820c623208145c6350934484a3094439051618522444c1ad87071c0d456e291886ca2ab065411f51538d12067415b514987660fda203c4070949450634c872e8bef102c31585f6a22f0ec41fb4ea9830a0aca426c84d1d5238d2820c0b7245d22267118888a07f0ec42294095860e0c3c04a50359b064b040b14fe18686495a7b9c1831ce13dae9a991711ad13c2621190949e0743fc3c985050ede1c3c04d85f9205939e631b8e789df71c1c10983189def0cdc0d0868905653bbe31180b71fb5210e421825881b7108c68940c581b60312772c5050e1d0b2614487d284a30be412882c89c4b38943a740dd81ba493a771c1510526444206cc505065e3b7c0ac40d581b2035276fd13722093b6e3e087969da301cc0e94ecd8d1a0ad2763c7c30f213b0e1a1890110713af687e81649d6f17b411e42ab866e0c3c155823a9d6311c4277484d83ae213403785a49d5b12cc6fa4ea98ff2213403981689d4f049c0a44e098c2a382274ec1b120853a5e1878301062a21ca749c30f06020aca06ac0d500493a36655812315353a1614a8666922f0acc15a80470351244e48989170ae1) (q (ReplayFast.packedGroup 6 0x5626a1a87deab0f0d2c5f6556d864255b282dc1e903b6416aa44c15129115616572932d15a5489e2c49226aa37546c419530d8a264c3429a5583892e54fa9d9d3b30169554eaa98534ab030d141a0833f17f55566aac92990fbd55fe29580d1245d55f67a783d11eb955ee0719262aaf30acc80b82b0aaef0cac0ad5575867a0c62ab9c2fd05c555c65488d55156155be00a800b016949be0bf926e971737645c5556da58e056aab5c5130a2a144456d5569a0ea3cd41e4907caacf13842285565a26e1822ab1c3431071558603991d4a1eb35cc3b7830f21e921961a18864aa83148c22c54ed8a46129226ec4dd29d954fe03a83c0a2cf459c29b55338b8215c20f5c1eb03ba416a840d07907924202799d53f1e9e55047ae4f2baa663d740f18f2a9e633ce479883c71e65557e2aa83c0aabb0ce438d47b58f6a14da986d30d1061556e18382fd05655566190836eaaaf144c1a29190aaab14e4aa9d18d06e1550e0be9542aaa3213c1fc554f868a1312aa4d5491c95553627084eb089d552e1ea90c69c43053c7104d8f8656363aa84c0b32a1210eaaa4cd6303da39faa82cd7310653d0e7a19504aa8f0c840ad553faa7e43341e490d8aa8b3d6480281431fa1550e0c0823caa830f1c7aa553f879e0f54860553d89ea13cc663553b89ea13cc60a533386464ccaa9cc5f9004d54de83281e71e7d54d62c4858d056554ce0f081ed20b954c608c84a4aa5f0d14891552da29a1c32a84c04b2a110ab619b82acaa5734ac9968d18a5970ce49c3871a8fdf144c3f74f43a5963d0c0f18f249e874b2c7a155298a1610da758c29306260a5475852d9a5b21b92a93c34d2a19545e18382b88edb05f4a8b41618a2a1db40b055258c6602d2a91cdd914a954860578024a56f164c95b4af1960a09d4578422f8a2a08bc0b0551f86421a5a728c3371ca1547623586c1094d3c2678490a8aa371e4c0ad5519999a37645d1551782fe07daa8ac7931bb1544e86990e1079e3d629d8d3b11d014b8e19b92e2aa2316441d0550f86be1b0ca465167a2ce058aa86c515045e058a75ec3431d794a6e38182912535542e2ca868caa130cdc02280491c09541e1878301057154168218f2f03ca41a2a81c3c10ac211c2a80d32d14c553fe036806f2561460627b9180a9fb13dc27a8cce9ce344c47388318a9f7442c1b854f98ac2155434654f78362413a891c323224553d63ba8323224d3de67bc8225203553ce1a68e1ca9e314540b052f5868e4bd2a77c4f709ea13cc68b537d8a2a0d0c9be54ed89ca1162a75c2b50cba3b32a74cfef1e6e050c7d854e7900e14e2766d3c71d99539628884849ed743dc87d820f06b63daa127c34d049d538e6ec912527a11e663cc896e9b2702943028d92a9c30d3441c53ffa7fe2212a6fc1af241953760c382811f51536e6df81a723c610eaa6cd2c31f5d535e04d80e8a9ab3a8c0a654d3839a18d4135534585160414a18931103ba4d12a18c28b064e04148dc943105494c461a88121262147468d485af23a13eae0888faa9dcb0cbc3c990ff0ede3b9404d9498a9a3460c3cf54cf82464f3441c51438cea450aa66c96f226a384aa65c2a10dc953260838148a98f140c6f054c5864e04142819434a6234c448dc424fa1f61f3c3e9815f049e0b1aa61c1c11019525e89a870ea8171414a15882a9d1b502c746513f8b0e44faa49d497292631f2a4bc673292d49e60e092710f6506b62c981ac803b007414b9278a98311341fa54bf8306008400c813b05d152f60d88e3b25e952ee96c86e2a8d70484a354f5b83be3d6aa26c35b289952e61449034a68b0d2c28d8121268a058aa31c36128c552de09a8d52a96b0c741b754b386461c3a8e1d1b90d421e843e891c2a9630d241a88cb4a95f0814192875aa3870a2c8e154ad8aaa164c9dd54ab86a24eba3dfc7bf0eb60a8411354a99cfa34943028bd29cfb180473e54a79cc637829cbd19d272e0b32a52c33b0631528e11d85ed2943164c30c5143864e450ca1d549f86be14a4a48862b0e5d52760828148a9371aec39754998bf208faa4bc67118d552561938105286750cc6f054938cea34e2a48c5290ae238b4318872ea91f21543ef544b86aa0ccca2550fd86a243f2a46c29905c149b6269926ca8070d14a0153ef88de199a8e5c34b27de1abc09391caa7330a2c9cc548b86c2037c9c954898e0a0a6c18c548798f621446215485a1f643dc7b554838c461c7aa40c20f01be1eca9f7c51727dd09461458250a8ff0ec41fe547d8652384aa3dd43b226e372aa3cd2c71bc151960be817f03f10be617c828928c9450e0859142a8c3049ca3042518dfa1a841285477868a0db2a3ac33f068a32d2a39c123029151c628c8d4484e3188c138533d8bf219428bbc35f22ed3b6e2d985709b274cf476d8d92a8df04447d75133838244ca9f5c30f27d551b62ec81fea6d70d6c0e0946d0f46221c6c193530d32188c9b5546d86a2146c6b48163016e0464a34d4690f6551ae1a487cf21f60b1c0af81af016e099aa34c30f1ab1519e9e58794a8cb0b840d78258a8835104a1e54638f9e1f4c1018d5301be046413381af058d51861a586af23963552a2fc105054d513e11d8593289d51760e58266a8b70b441335459852e0c62a2bc20f225e515611e804328a716340d554518c6e396aa27c03d0355) (ReplayFast.packedGroup 6 0x1d4e3a98577005a3b043268e528ea740c43a987eb1b5e35e23f5c7eb1dda1fb68188dae8fd701ac01e81b907d11d4e42c87530f623a840728dd301ce39747b78da48f63191c2bb43e987d2023a3a9c5770c8e35d202ac1e100aa4454adb45778e0e1c048188577005a3ad44368752805b00b473b47538fda3b72016c3ab0e0e13ac2708703163e00b42d786390d53034c228402da06236bc0168ef9006b192c72e402da06236bc58f8035075621640dc85cd048a00b490a87eb234647043238e40805b00b40dc82450d521d4c71381ed01c2356a3a9c02d03ca078c0708d5e8d5336440f18d8c8d3713ac270857c806b40c438387012bb63a842c68035163e1a6c2fc95db1d4216340dc8707062e1c14182817d0b5e15c400981a9048206e41228e2f005a393c0f080e11acd1a6e1d585cd89d6559a01ac6191d4900b601690310e0e1c0401a94a11d4915f61228450806b00b474a864b1c9d00b6818837d10b206e438387050e021c0c0be887d006a00b42be86a90b1a39dc20e8b371696238c46f8b4d072a15c43f5859d0b9a16bc2d88b490c7a17ec785869b0ea51aa6016887d206206e438086a90b2e1ec43238ee708ea2d543008b428f633b7477f841d08ea2d0a354c02d0afa21f401a903106fa21640dc87070e0a1c04381817d107e3b7420e8b4b11c6237c5a683950bf615c43f5863d0b3a1ec477e8753237616dc71e8f010d52484241fc02d0c8e00b43f6c6491cad00b681887070e0200b42bbd4a11dc100b6818802d0aee165c38387010c323bb22bbc87d005a40c41d58859037220fc3f6847516720fdc1fa8daf1d3500b643e90311ade15dc41f87ed0b0211d46d78ef91d3600b26d7c7070e02528241fc1b9083e041c5a14577a06235bc43e81b90aee107c5a1864d08ea39a22bbc87d1ade15dc07f81b9060a1c0418987ed08ea2d5433982b5162115de42c8de50aee20fc3f64d6f8e0a1c042cb86f30d1935ae8dd954c8fdb06e47838d611b5d00b642c81b91ade35846bc8057005a1fb490c487d9cee35ac43e4e9b8b1a21640dc87070e0a05f47308e9b0ae216d42d78e411f2e3c1274dc8dd07e63bb26b7c58d0e0e1c0430c8da89ad7107c20e8d9503723584741487da06206e45a1887d206206e43808b4b10b22cdc6b58671169212cc25a8b452b722d1a6b5cddf03724aa47444b1f8756553243ec1b920621c045a584fd0e062d344718859166e0eac383870509c20c3418984e702fa0fd42c685710b6a17342d882e11692128c58f8671168a0d2c43e485987863a6c8f7917910b235ac1e683c91d2935ae6b783c51acd216674d83c323de45e442c8d6b1d220f4c75a51ef878649d4818c1b909d6136421c8d61086d3a6e74d806509c2216427584509d77573c75083c51db93a6e1e181b9206135de74d8ebb078a3b6242cc3c310b254cc42dc1b923dd21666bb886d0786575493a8ea08efb216442d87530efa001c05355d59aee0f0c1eb92751d2954ce6bb83c32ba935de6bb83d107aa0f0c0dc91ef1add35de0dc886d2bb235d41e191ee90db05f42c68eda909345446bb886c837306e473b483f9092371a0dcc1b903e220fc3238e7e907f20fc2c98e82907f20fc0dc817d1ce6440e3838705070a54ca41fc83f1ac606e40f88e7f0372440c38387050b320e0c8dd8e4b0c863a1a881c3cf00ae07647258e6f220615dc32686db2bad57763268d6eabb7393c3268e94a20700b488147498a5e1d22aecc3d31db9575eae98ed89db71c1c38283851db506e60dc8e6f2b9a575c73f85cf2ba639ea0dcc83f03fe20fc6b195d91ce60f2471581d91c9606e42d795da8373392c71581d90372576e7cb8e868373076438387030c72091c0dc55d98e0e1c140be83852bae39fc2c68edaabaf20fc2e181feabab49d46b34df9858a37e2ae9c7010e0615143a255d187a239daae7d5cf07960f4474855cf9d6a0f1c74a483f9c9607d441f8e7eab9b1c1c382817d070616642b8483f8c9a39da413c5ad03b6209c41f80509ee308847b845cb88ba18046da45778aee0f1c2e555cb8b5e16ec0fd55c98b5e177aa2dc30f28b5571e5d5918d2339571608394672015567e1a284f72b3d570e1a0827d06de0bbc12e55c18c521312adfc3430a2a4642adec32d0c0636d2addc33310a956e6083910f0b0b453c42541938b0a064aadbc05503c2020aadad0ff15d156ce3c9910e9113222499855b18a2a14dc8c48d82ab5f061c80a55ad9e8a41ac0f39028ab57039c21d47b58a261ed20c9c193073101a603481d2ab5302c411f55a782ae453c29955a582420d24a864e05866e0654702544390661e4c87f876f15d2026ca215213a21e484c0b155a39bc2484c41c5461851651829e8c28327a156861a28e230a6d567e191959d9756388e711883c812b0a549f48094a6270c8c141860326264f42acdc6872ab956661b694e70fc9565e3188529089d565630591f2ab270d449835591863a0db23ecc6fd040a1f644b7558f8a2214d299ccdcb0cee4ce2ac6c32702b1369e0378da6ab170d3c3f75081a1020f541e79072a7df13cc27b8b549ceb0d8473a5391864e4e429a6c0d726990a6e14d93ee86070c5401385f9060609023fec3510ff94d0e13d9342a62f0c8c98b53738a464dca9bdc51b26f521f628b887ca6030cdc98043ef80da0fba6dac4f71b69))))) (q (q (q (ReplayFast.packedGroup 6 0x114a2f0c55b0786158c8f641b38706425a047c0090786006c009808f001206cc1e185630ab60e141c185e11eb23d347a983c7138517861e185630ab60e1447183c507a23d542f08f5691c70f0c2b1855b070a0e0c7a78f4b079617847a841b380120f0c2b1855b070a0e0c4e381b3106614e41e983cd07ae43042f090c2836700241c1879321fe06cc3b78ae9013617e421d808111c5271e004808111d506ce00483c30ac6156c1c28383036625c485f83cf218e270e9bb85e18dee178220dc41b221d27061488337264921b6ab28dd890b321644e5475b82f205ec3ad446990661e4c6ae441784fa375a1bcc5050fb62ba2004c46906f2270c00489f30046004c08781071fa100261bc89c313e6041c1bc89c313e621b400485050df60e141c19281221e286c3c8879b096621ec5028ae908ca27042fc87d50dee105c1fc95ab13a9270e2a284690a863b6476a853d2239267e198894d852235ca1bcc4690a7225341bc838328852536436894d106625c63c990ff0ede108c574494d88d214e246ec3f711ba0fd21d2c385071222cc1d288cc86f311a429c886d10660de44e54905816e378a445c793106614e2436c4690706425242cc32f0a0a172c709860109961f6a239d4e710f111a6004832f0a0a21b42348473120a222c4b8894d10b125c6282832f10da11cc482897113e5241625984b5140a24144f9488b836611cc436888b12e227cc4f689c302de267a4e1c79f2ac605b4458487d870a0e1c295887c93830e141c3850f0a3221f445b497190da11cc445832f0a0a4cb4504890588ca402c08388df8f2a205423c488b895e2412239c86d0a0a0e141c3888b082206cc41985350cb6143c28a84b308e64cb44e0488b90da141444588331386196c259897091170e0c3c990ff111511a6282838308d2237c42c89f3138620cc3c990ff0ede2ba404d85f90876272a4e1c385070e14d42878515138321f4458485990b2272a46fc469001221b419785050ad2158c2ad856d07060de4419894d12e212cc32d89d511be402a4b8c94d0a0a0e141c3932d143614d4287851510fa22f232dc65b0a69253643684b510b24cb44ed490594364cb44f948dd811a1772436c86d120a237442cc50710b1237638485690ab618640118013021e0cbc46e879b10f62ba4709864b1396041c7d848dd8ede026c6ae89cb08d22372482c7090ad2156c011801b00260e0c00f89050c3227442348601213524162b485630ab615b41c189f31aba237e3cd887b15d220ac2fc90211225237628f83832762237c2108ea511b9237e1c18d9911bb150c88e486d870621b425888330f2643fc0d9888b8ede2ba404d85f9087635744e5486d8a1e0e241c2865b09460e0c1fa83f70ac6156c04688258dd6177232dc5110a2a143c1c2838710fa22ca258c5050a6911ce22e89da83670cbc3c990ff236a1dba004c1b31382002446f85388013002419783830f2643fc3b78ae9013646d42fc843b136d00260d989c100120e141c383890f3e20cc42589bd0a4653b42288119016e0344a7888a288d3107c20e86b2883744dc57443798f2643fc8878475220906ce4dd832f02de05b44c888a306864b1c6ae40ef8cd203fc06c4009801221b44db89c3065e1c242b4855b0c3218042e58e131d022704437887906e6376448280ef138e150403d40efa1ee47ac6aa892b12e23dac0b688a280f71c0c290911c801321b44db89c31116141437d83790046006c0098383003e26f425889c10a6a20cc3c990ff221e1dbc6ec910515d203fc017809b0836027c48286690bf2108c30385ff0f0a11cc32d80ef08d220940048de1129a381481688dd24de023c03d81b31e4d270e1c283870a1e2c7c4de84b1138214544e14b1f8a1e0e141c385191387228c43ec0d108a112c625889bb265a270a436c87d10d9237e4198793221e041c4dd487d8a1e0e1442c85071382145445180d10d2121b6282838310b2141c4e094430a69216e80589ba90b30e1c1c19389087217e441fc09b0d650e6623a8398890742442418fee8fdb039c7c39023043e420a3f5c5ed0be209b23d8c5550abe1872329c107162118ee3b688d88b3f4204798459d865a180c27b870e8aef07a483241e384f6194a014c0291ced06e6197912715d10156725802d83c638aa014c029005a00d607285cc805b00b41f2885a8053358c2bb802d2b9a00a42e08e72805315dc01a81b91d063584739802d2b9a167442c85b90052392c74380551c5515de1d58707005a0e0c38285991ad600b4ae685771abe57743228d750b5e35f22bbc03510b206e4725864d0c8a1ec47828e450aee35842cf863a8f6300b4ae68859037216bc77c8e3d1ac2167c6d247538a5e1d1231dcd911f2e36b2014c0291b2915de73281e11c8900d60dc802d1b7e213c27584d90bf202c421e402d805a18ec4368577006a1ec431d457d8afa3be231dc7ed005a21b477c85770afb1934730405584960152016c75300f215dc818802d10b206e474887eb1d820fe42be8ec51ac23674729841f03da2cda2bec02d1d221fac76085770ea601e41fc903110b206e427584e1083a2cdc0f28e330afa18ec76547eb8ea600b474880790aee40c442c81b90e0e1c140be858d0fda3b1420e863d1d9616bc2b889b723521bdc1fb4753805a1d4c4368e530aee40c43258daf1d89) (ReplayFast.packedGroup 6 0x24ac451889f89f253ca1d2c0231b4a14a41d285390a520e1c1c28451113e03946b5489f906e1d9c41890fb016e0e0c2e1864f0bf2408444f88b38e6a24ea44fc51502ca0d3439a8940874b0e1c1c28451016e008c29c8831106e43ec3b383a501ca35ac2e18655113e14540b2834312490e9605b85630ab6176c6f683a51321150613d912a80f710dc0c78521070e0e14228801b01c615040f7807a8d5302c48ba44378d52158c2b486391c5e188c2ad8385070e0e0c45980d310ce114421c84370a3e02c430d873f02e122f627c8022916738bc1c283870706034c43384510872148c28f809b0162008c4598a31137622f2459c8b3142a2484425832b09f2546a459c9bb116620bc8c4884a93770d4427c930c8d53158c2b48639070a0e1c4dd851f0d512746014823c937726ec01189d10ac615a431c8e2f0c4624ec32d8a3786a24c324ddc5690ac626ec28f85230c7238bc0c781710e7e12e2500c0ff0136055a4ddc5630ad218e41c383850d512376195822302b522c61958d928cb7002451b43af8a26145446643a5907a1dac41887c32b8624aa0c7c87d074a158c2ad838507062374311885b0046063c4518515116220c487b865b26a60d341d748b1831e216c011853509e626ea32dd0f721f6216c0118385070e0e2428a816302ca4d4c08c80b729da1144294883914290e9642d80230c4615a42b18da50c72216c0118e2f074a36941c2838701a6114429184f90cb620c441990fb21ee1e4c50088cd116239043924a01a6a6285450088391c830bac8054e2f870a0e1c29580df08a13816285861a9b4b21f46d24941926218044a04ded81ca35f26f2c3231c253776191918e9ba70c748ce4daf8f264e42299c4f90a6524961a68924913f225413e889e9b5b0c84ae24da58e724a926cec3272b89366627c83212b7d36560048940941f00245074d7d870a0e0c6be9377078e36361e78f4c9afb0e141c190bf0fe643526bcc36702e135d680581072039289e091950c9443009c9204a05aa2a20ca475c14f11d527568a7900a8aef15dc85349d189ee13d44f045338a66269e8a7939092fb0d34ad1493b80122312489c28b292923ae38192d0916f50ec984847a8adb02040a641bd8d3245ba011c023134e0c842b687df0f2606f22b6c5690ac6156c2b6880b233a0db49dc8371127625f419e88b7050a0a0c4758913019e07048d741bd8046269c19081bc8bc309ec78e40238ac615a42f08a21140a24ec4ea89d10046004c39a8a270c7218a40868fc48bc31c242f04b4395d2286e89a9352940b28146ba8a26940b27544e885630ab6008c0098d7911d62d0c50d85dd0b8e04347e049d593aa23ac6ba8a27140a35e65a18a1b02d622dc9b593f49aef081413b8dec940b24ec6ba8a270ad2158c1c2838702d62d0c45b8a1b0a3652ac502863912de221c3d18d69016e55026bac7350bc127565a180230026043c0ec89d10046006c4ea897d02d622dc09c81211f4927564e88ddd07063eec6ef83310ab6004c2b6829106a64c749298ecd05624fdc1188233166e3d947e1842313a935be88593b89ad70e141c183f89acf1a948004d5f86624c726adc68716970ce415a4b4985220d7c9d04b438e7e178259bc3870706185c0589146963f0c8c8ce4a09852227ce1a982de93db065415b49db911637624dbc45d136d274608389f29397041c4e549c7918a02dca79894093870d3c98649bd868a1fba1d2c50f0a26145428883a492e30d7c925495f820e569a298d1890a6106ae0fa81aa90b7147c2b48563070a0e1c42d84510366034c39b863890b7216c2b1855b070a0e0c2ed85dd011a0fda4a8ce812239216e1c2838307ea063c42d816f1321216e1c283870a3e114419080b70a3e063c1c2838902da228c1a1885b0f2243ecab1815f2a6226f242dc18f10b5242e3008603121521660f481db20b9120e241907e904f19d47eb476186aa46ba2f0c0091441063e1c1818f212e0f1485244e9843e3e2a0c9c52509dd00de01b8192887f14541a491668367147c21f40098012023c1c2838707060e242a285430a7a35dc27484ee811f00240d9808f0ec20f441e283850bc242823b0c1b30012023c1e2818f870a427a047c1b3011e00241c2818f0ec2434c1e483c71eb243840fa81f32046416484180e50fda209c7cf476180120e141c1876101ce1fcc9bb809b0ede1e6c43d832f0dee286c96f89f28fe70f5495a47618012008c00d80130706007c4f9838d13a210ec1efc5f90733493c574418f83b200241c283830a7220cc3c990ff12e2443c3b7910515d200bc04d85810bf210ec1cc87f30ec2063c811943d12a20654485822320fa55a41e381f5210906ce1c181b3070a42fc86380090786158c2ad83df01ce21621efc38303660e1485f90c700120f0c2b1855b07be21667a683cf23da43221efc383036641d403c80091386432c42c879710060f7a42cc3830366270c86590751f06088c21d808f065e14148058de110b215a42b1855b0ada244c8aa895e87bf19241ef49c3865e17e4574887906e6201c29c81bda01627ca0d9c385070606cc0de90c30c9a41ca0dec1b307060e1400485e1218106ce00481b307960f341c28383138606f47a88ebb01ca117c1c2802300360e1c1c1886710fa4dcc45b813b140a048c80149c3801217840d948e381c6)) (q (ReplayFast.packedGroup 6 0x7e413381fd1c563704725854504922c1c5828b0115ea2bdc57c84f70652571a0fec317061a099c01485c303f20c4c17080550e8607f471587010e063a2c6e08e4b058609245838b05160213dc321930c83fb00a4189830505661c043818b0916462c945908e4b065219242754065806a26dc2e1802903f226dc01a80551cf6166c38189b7006a01545a08701167e39ec0148305061a0c4c27b85130a6a20cc87f80650d320b8458e9385167a1bcc1598a3080cb1c0c4db803500aa2d042898701167e13dc29a883121ee019418b830d2b161c7c1388afa80cb1c0c4db803500aa170c014806503fa2d043808b3f1cf60c5c18280e304762bac49a832d0bf213ac2cdc545167513ae27b85130ec501964db803500aa39ec2e18029062e1c141828701062601940fc924305622c344dd86f30d1e163c11e8aeb01c224d201ac9b70b8600a401a82010b9a13ac76885bb109113ae4db85c3005200d410085cd1cf6166c27584e1061a0c4c59b806f08a135ae74486dd1d1500d64db8e7b0b3600d259cc4650d3713f499c45cd8b9a39ec4db859b0d3626dc424ce7b0b3655322e6c9b70b8600a418b830d040238fc4db81c11cf6166c3fc85cc8b3705fc2e18029062e0c1418684d90e020c4c2e091032b06212459c820101ce241c11d861f0b362eae01f83a296731bccae94b378e320b8c0e74a31961a372c59c4a21a26a360a50ad0170562476a507c87906e64e424f3c555246527864f086030c022dfa4f0cc650c0a2e1a4e8c0291c1d272e6b1802903ce383a4e3c6f1285d26ee0148e0f1d120a8c6ef4935805224d47058d91044a39824dbce7f1cf61bdc90349998b6a07cc90f499183b638aa4c5c7050e02542a4c2ce5d1cae0f2c729496b8a0a55b24a8c1e903b638f24a2cdcd079637224a0ce3d1c660f2c71b44e789d6138426c84e70492464a49ac029128224d470f49418442087c6d4493b81ce08ea49ac2231b1124c608381569257000c1ad820f0522444c7718153060618cc01294ff28b924961ac93fc92430c3c18082b0919b061c11448c5800602aca904653820a194a45ec0030b264eaa459c0030a8e07ba15dc00f05752256001950f0c59224e44988951f0e10747c248958842108c8634893a1c63e2c20f90ce90fb033c0b847d98642467232dc69f266111661489034875f1f749dc4387a1f6558a1c2c3450a2613dc6ee438389f206ce5d58161a31a008a004d2991065000e00181b30011023e1b09168801321f4004817080470c84a3b4009912622f4047802302d611641d78537106243dc1c181610012196c462896f0ffa36520b0c893117a023c011816b08b20ebc29b883121ee0e0c001870102c223344b792ef1129058644988bd011e008c0b58459075e14dc41890f721f6000c1c2838702c21f641a6896f02c6059409180b72a8228520b0c893117a023c011816b08b20ebc29b88330f2620c487d83830666000c1aa91cd041e238c3fe80b702c205948ca939102320bac4c5896b02b245bc169814301ca35b23ecd0fb070a0e1c4a2835126f620e4291893488b322f4047802302d6116428a88b288b305ac39a893b0e6a224c04780230a6e20c487d83590006569422c80b71242149439786cb0fb111660018385070e1162490cde3141d22f604788bc9127023c011845d070a000c22980d3016e0e1c22785290a1e05ac1c18925166e224c4f389211261249649d865b1b2a248690b8d6888b314a422c491d86a645ba486c51312dd242e2898d8a91ff0d3cae048e386aa44ea455c121087d14c629892ce8fb300244c245698656402a2b1c35110710e26942838903d2076c829455b869e1f6229fc0d304d50e0e29f8003070a0e0c7b48003070a238a29fc08f004614fc2ad845f136d156e2b190a90ad2156c30e45638ac622ac2fc80030c92421a2b1c53f0ac6156c485873f0bb522ae00190e90c7e4212449c45d115514fe1c2800308a602dc1c3844f0a5614a42879291011e008c27c8535106220cc87d87930a7e35a44558dd911251d8e3b1870e91d70c5c4e8485b87960f5c7a5453f919a378c50a450d89fa11940849338886f079c0ed81e91e59104e014823a874b403480a81e11e3d0e2682181df20d1063e232810708261f52047c54510b501ee1a584c4803f222c9c8401ba92e4d4a001c387070610dc38180030036142ca9485f91441006e001843700f6008c1c284f9001214a431b869110fa271a001c43700f6008c001801b011e007a00dc0230a520e1c1c28451016e13e443e87350035007e22e89e080371174455937d1331004e1a193d0800714341c483a5086e063c39680030a7e008c6d2874f0a1614e441987930026006c6ec89cb21e1006e486810721e1004e47f8dd91331000e381801b0026007c475911d1d024e2405a890b00061ccc011891d11fe18144cc491d923a36643028892923b3664455450d886e0e9428685f90e062882286c5690ab6381430e4389886e1c0c1d2872d0e761cd41c485690ab6186c286890b12a10e260b584370e76008c39a84f9074a15a42ad861b0e5a1ca439c818f070a0e0c1c484b90a7224ec2568833023210ec3c9950d01360bac0ad490b9216247430289e0874b21f421b86370749228e05b94d6874b10dc03d80231b4a188c2b1855b070a0e1c2948451016e0e942ed80e51afa) (q (ReplayFast.packedGroup 6 0x51942b2855d011a176a472c76d28ca00b40bf818102fa1bc44c888d701ca23924c8d46511e31bdc83348e584ce0d84aad8e3d02e1235e46b88f10506248a46bc27704fa23ea162d0711fda0b1482148b99b5e22022bec205234d00b61ba802c80ab22e43398896805b05bc0168d8711ca1c04381857d00aa28cc485896280ab23946c3802d02de01522bec021002204342ae856f0e021a3c4ae8a17020a37c202ac021002204340b5855d0ade1c043478703137625844ae8967112e13dc1a888512a1a251c08c89f2805b361c71e88e50e021c0c2b5855d0c36015401694651c5e23b447788e90a26180c2be95bc80ab15ac2ae87010c3600d40bf80110ade060c4e386eb0bb20b844c889351c96367c46a88d713763a2c36b80549b3f039c4e5499182fe05f44678e4b1322383a6c3c8e5060a13b24a8c2b301de0ac2016c17f02fa00b472e8e0b03be389a016c17f02fa00b44a88e1a91cb06040c18e87066a0c6426d80270bf21d0438d873f1d22361c00c81ef0136053c0bf817d1b3e07ec44788e511d2233c28a84ff0a6a453cabb4e918aca15742ee925d011a1db2717c17f02fa38ba743ce8706ee361e0c080190306361c18c4e898c062602743c18103060ddc18c801903de026c0be817f1b3e053c3b6816f111e23b43b788e90a2a14149bf4e839cee28a44b1867513f139de73b89550ce22582740c0cf04cd39fe814906b043e3e0273dc3a51e5e07748214e778ce619dc4fa4e738a0a39c6a158ae89cd704147e14e698302060c19995432a720c6250bca1712ba19cc50e4e658c2e0cecaa1435786ae0cd48984e6182fe0064010818302764f0c09f4e579dca50e2729c7df16471e4c87f8b2293e705fc0c189f29ca30d0c1a288c89c9f05fc0c1835d026a1afc1744e458a8e372a71ece3d020e38f471fc10512a938f60b7816d1c7a1cf44aa899b02da38fc4608da50e6e232271fc3430de614144fc4e3d8e7a1cdc27f8e3d129236e44b34e3d864e50eca3d8793135a23043ef93b891c7238c71e8fcf07a63f2271ec3c9079a3f2a471cf131e220f1478a482d88c611e2379c32728f1151e43d876b2b2113b60088021030605f494144e38d96461a155c19703ed09b60e0917a81af01b403a8866808705440a980250f5a4e4a001c3550662083c15580030622138c27683030562151c71f882c80071bcc1aa820f066244c488880d700060d5419882ab01ae08e415b820f1cb2163c071826d0cf6099a001d0f30342010c00140d78de6444c1aa9111041e0cc4890823b033e238c57b80d727b1238e198820f04760d54379902d0b2639648988985239a01bc47142ab841e1bcc19883551c7a0aac18183189c7f01c403b82669c7b0d5437980411dc6043a71bce3720d24fe480a4e37a84e409c0f68f1e9c6707f46b185af07e938be0fc8389119d1bce198816f1c5e0c4c01482b30e0a1c0434686f31cf538be189802905661c0438186890e8938b6148892b0e0a00a447582cf056538ae2918e1f87621a42480c90102c5133e281810712620e343cb8795100a205421384cf08f1381e3c992ec9c0b085caca4df9a35a114c08c862323cd37b613a88709bbf18dc8e64ddd88da04b425346c78d8e1b040fe44a18c6e12848c34dcd868a1da698387690045372619193149b234dc46c888389b8b0ec4a764dbd841e36f26e0c20f22c636f6133912f117a08ea6dcc3212b12008a6d4c0ff2b6536961a28d99863a1414a3c4d95a79a058a6c9c321258e402a45bc4ff021622da08bc123022d364640a87a09b1318c431581fc846f08cc11b83188ccb16c433281fc9afb47248f245cd8abe0a442b085550b9935b66df92b7087535ae2d7927a9ac717b42dc81fc967f13cc29a4b3d8a362c22592c79110de2c8a58ec5052ada2c740dc4b238ede2ba458ec09b161b17e46e74b0986a243ec87b8d690e4a02dc3118dd0960f119428884868dab14548b3465d8cba1b9c36a45958a52102c3158454812b165438d400380060252581c0031ca12bee00192ca95ef000c7b94af5800639c2518c00327c528560019490936f000ca4f498b80064fb24c2c00327d118b6001862c928b000c825494180064be206ec00301b9031600180c481ab000c06a4873800621ca424c0031d2d1df600191608ec7000c71646bd800639aa2a3c0030a8d19ee00193aa859f000c16745cd8006381a2cdc0030d7915c6001938e89cf000c9c343ef80064c82186c00307dd0b0e00191c684e3000c8dd41fd800615c2012c003004906ae3be867a80cb00f40d540559bf238aa01ac03500ca26dc0728d6307ae39da01ac1fd00ca00d473d89b70b8600a418b8705061a07e4133827100aa0b0c7138db9049a3914928849512810b0e2e18705058636f412a8e6524a212544c242c38e0a09242739251092a251202ac699136e00d402a8e7b00520c14380870306262c1c5828b03058628541598af50ce6166a161c9b7058601922cdc59b0a8a2c022cdc4f70a261fbc29a82eb2a590b0eae88e6e84e30c5c18682670052170c0fc80550e021c0c18982e104e2262c7158e4b0a8a0b0c5808b07160a2c0c57b84f727090b0e1248dc507a23732138c30d062e099c01485c303f201546b58b031c9638ac1248dc083fb26dc01a80551cf6170c0148317060a0c34380870306261bb437982e10566) (ReplayFast.packedGroup 6 0x24b61a491c292470d7c50a48fb8b0e52b2460c011284100c60188dee9093161c9134317862e212231dc2990ccd12467118534826b23ec0c0818309220cccaa185f9004e04d41ba8918826b18ec19995430bf206040be823b01361acc09a48a78302060c3818359063104d60c0817d066608ec04d80b113ba140c453815701fe04d231dc63b12c60c9c0c0817d066608ec04d80b113ba140c0ad88a78f2620cc453816f1439229e0b58947118118ee0c0817d09db0ccc11d809b2a8617e4359449191f606040be84912a8643cc19d838700aa229c4d6449189da23ec0c0817d0bf218ec49182fd067a08ec04d84911cca09f446b892c924717e401381810306124448cc701294912462488337070e09f400c893d126e283c57448998bf206e231dc4ed1132248c13d80e70c7522662fc88fb030205f411d833b066e26b4739894889db13b447d817f030205f444c8333113724643b0489982fa522c44d89ad113225543cd899510f602c4a4c8ae89137226c0c081830e020cecaa185f9004e0c641ad836312da26cc0b888510e7a26a24aac32f11321e6c43d8e12914f51ec4cd48998a0a06040be876f1bc2026c88f894889db23ec0be817f06420a1444c8343121e4ee43ef87e51dca201c45384ed09f2251e28a8534914f06040c1817d0e020cec7329543047617e404d802711ae0c641b189e29133522c0c0818302fa223c44c870106763994aa1823b114e17e404d8503004e55d4ab64899864205f40c0948b1182395c44c891f86b6530a48cc0e3047523ee01688fb0eda0a14467490f9d424ee22b5c3211d8512462b5855d030205f411d84912a8523e6018919b233d235e281956c874b0e940ed81e71e492326734802c8ed309f43b448ad86aa39a244bc4af1be922461d88d7c86af053c3808356911b1e4c3f3c3210a0605623b4c51b0fce25ba36cc62923cd179e9ff935289db006450e438780aa25220b9c807109504d60c1817d066e0ac202ac019064205cc741805512ba258c4aa84f9230221e443d959f100e1dac4b3958f167e46744ac8515128e04d444b405582e600641c3805514390e1e741832109f20e1c276914305e651e2276c4f9064227e48948d6f1d1621e44568345067e201c4fe89752b1e04d44f44173864205cc27c84ed13f2258ca1d87931066212c505889128f113b6276895511ca43c4adc879312b21f7c4198b1f167e251c28a8e4f112d13b6a3d84f911ca43c4379879306860cfc41988ad12ea212c72789e882e7006450e895d00ab51ec4f74019803205cc4b0805509da05fc0c1817d0bce1b643b482fd05c21b2c464476982fa1da44a888f88ed30c8419f919d0ed23a2a276c96102e6247a02ac96102e6247c02a896082e7006471e84ed066e05cc4488321111a243c1b7488d923209fc3b688ec82e738f4276833705fa00641b38e3d02fa1cdc46b888d02e60cfc7288e4f130d258600c8e2711230d0c1a2833f118228cc09a8980870f28a44b0947b13e905ce0be888d02e50afe46983412625015619b86d880330e1c00c816d057e1414190889110f61c3402a83431d8651e44ac489186421dac3cd93b9221e041444b42bf830205f4448876f0136447c15f48918f3621ec57485f9030205f487982bf857e0d0c4488951850653ec41542bf8a0a0c841b687df21fe0afc76193131121247e73b88e501b1006639b8018870f0e1c71e8a0b12c63a0c4fc8465116d0e1e5058019123e0cdc4f988c112a225e41c3879092f327742818321030205f40ad809b0475254648f8337030205f4058823a923f24641418371121f1f7c3c992ed13f1235e0bf8181101a235a446c5052a5e4ccc3b4c6690fbe36a415b41738a0a4c4c0b986d9830605f44a842bf9056243a0b9c337123d00660b98e3d0aca05fc00c80210ade060c15f86d909da0bf416f86ad82da04ea2f3c3450642141435642bf804200640b98e3d0bce04fc190817d09da0cdc15f8a0b12f22844282833f0d5b3a2c9798db8857f0c840bf817d0d5a28cc4c3891f0df6141419f812720023f747f382bf0ed20da413f876d11dd1da63ee87df0fa61e4c10e95768d5b0d14190836d0fba43dc6aa898111f23a240dc45e782fe28b20b9c32102e625fc4e683450ed222345148a070a2e364c6d2802303723a2c3ee857b21ee1c9499885e70d5a1a9c7184a2d9cc20b923b4c9cd068a28b43b48a0a945b27341a2856f0aca1b3c190817f030605f42828dcd1d1636e4334867301fe256415c82fd02da52fa4e6ca33119328b419089cd0fbe4ee446449cda1fe4b6c4fe497f92fe28444c387d90fba43ec70b88c982da23224bfc321030605f41a280230fba1f7c87b879321fe25fc9838a0b03723a2c887876f225217e433480ff0136256415c8dcf066e2734052890e92ff281c6aa897e9d4b0d9c0754ea18fba43ec87b8e5c9d370c8c9dc4d6f89ee0c8c6b788289d2f1bc4a324e459c8a0bcc89e4e958a2a4652748c33f1b253a2e9ce836c9d0f1a9437049f3829e27ca72ecd6928124d4a71fc7911bb138be59e87dc9b670344422413586ba05fc0c181351b65389e6c989f89c3714bc3a74e0f85060dc2258c5150961382e09095c49be31a643714d9f8a261c926c3c6fd040a18a44214a17824205224f9c70306ca44c24c8cfa91ec608947da48e5820e38fa3b6c8e50eda)))) (q (q (ReplayFast.packedGroup 6 0x27ea491d5630f422074491481b935a25a428d89f30e86206a4f9c9ad12d2146c4da89b78686364c4ff481b945e4cb44ff448586fa121440d4969935a25a24c4c7dd1d3524061a1890092d31bec410838106fe141419787d50f0a1e443ee886f0f3e443c8058de10e1a46543348969277226724b4c0ff136e506c4b48d5f131126de0a1837b06fa427c84b83e51e8126b64c389ac875f1f541d749878686364c58e8987037126b639b873b13564cb44ce481b87020dfc28c87851036248a4d4c6b923c9266e2fc9144930b0c8ca5989850ce2261e30089c8930b384c4ec49418a3625024acc60115d12516300837892831bec1c0837f09a21eec98b876b110e4ccc31f8724903f0ec46fc4485890a207cac9482186f60e044a08813104224ae27f892a904312bc4a08813128a146449188210f4a558c091899d0e76506c4ff494593d624f627f893c928312bc40d89410982248c27f89ea928312bc4a0851b0a32284c4a289ea929319c423b881510ea4b6a4a2c93d0e76205c4d0879b25d9250640d838106fe248c4f5893d1022205c3ea879b0dfa284c39d92ed134124f61bd83811257041c23c492387020df4091848688ff0cc48df447d88fa130c23f485990b24a3a06ac0d502d1243e2d9845291e30a141b848ef8382243a476d52b1a5923a669d8d5128f631fa472c291169523861bf83810f09121626184c10d3e121218ec31d020a4b1c0aa48d9865e36d2429c60b00491a6e6e5869b10f213244038b3e8cab1954429935291ab01c443548d38a121c6a467d49318f634dc33b8d4c91930d6c9b648c58a26145456948ad91163572453c363227522560b68abc911f1804505477d8a3e49623b6c105020e315a3b1c5b10dd6176a008c011130d1b1e008895889c3004427046978022358a347c0111b1118b600886c68b9b0044719459b802217322b8c011125515be00888c48acb004444a455d80223b6a276c01115f5139e0088a3087df00444914387802226da186c01112810afe008898483fb004431641a9802225120c1c0111279037600880dc818b004406240d5802203520c0c0110ef905fe008876282fb00442cd4135802215c202fc01109cd015600883ee805b00441864025802207f2010c0110049006611b81a88023004400c8281026900660bf801102fa0e24478817f002205f41c481d90aca15742ee4011803200b43b681810306004401083332a8617e401388a706ea24643a24021803205c4008874f029e0064016876d0302060c9bc8918802305f4016805f002200840c0876d057e4484086823b06760e1c2768e9711ca01547dc89ad0cee266a15fc6970059017e016817f02fa017c50a4019805a1db400c833b2a861514389817d09da00440108183021e0ae44728fb0803305bc2ae856f111e38f434784ed003226b44a482bf0022008408681051f71223e01681810eda448434bc17f02fa017a276c02d0eda086c09a433d8d7238d215fc9a90ce62522016c02d11b20cf427688ed003223a49f7948b11a60d0451482bf119d13b601688d9067a522c190816d11a623a41a084f90de6235419c89f32b3a23ba1abc1051f5d00b60be802d0666060411e85f9067a0d5c476883f14290cf627687010d2e236401688c9115a399419e835911a605bc47088ef11d213d422e95c08d2f223c0bf83210d2e23bc516813504ea243c4694a2d911e1a5c477851b06420d0c0bf836f0fba43ec87b8e5d0e4a18a44694697911e13b41908a2d0e6623a427c8696946713e4a8f4a2d850604d2276c4ed11b200640b844ed91da06040be84ed005928a6191817d043604d450ec36f1dca1f7a50ac18102fa48dc01648f9812223e2508c3431b25283e30081b8941714046e44a07866e4a6a4fed09d21720f4485649f982324f124fac361123127be285871a93d31a7ca5d930693c7067c57b49dd83fe00f40fc42d785ae0b4418c49d182fa009410a82c3205e074a3acc05901221d624e6c29726bd26ce2c685b307d6177a225c0770895265627f810b08f5262e3348ede9303003c005813e80c301849028dc692b305441f783028f93144ca01472796322d8c5ae85778b0a4e42182c6010d650a1e2bb902280a323ac383835b22c6083c133870504e2161c1828dc100a2039caa4405186b64e4c18287051b82458c107826711d60b3c2fc8981130e1ecc028828689c328c46a942878136138414389bb12b205a43598a4a80a30c141ad87051b82026c475870722c6083c13382710b220b3c2fc8703272626040e5898b0c46261c3d98051050e0c744dd80ff12b20b8c34c87270d662d9a393c3430a361c9c440879302a90a1e3598b1680a3086c1238e4b1cde0a1c3e4914b00a227424c5c35b05fe0a5c14c83ef1b81261e1ad820f04ce072c380833b130e0fbc0a89458930f0cec380835b041e0c0c8be8dc093030cdc716497f876202dc08c91ac92f30c848c749759f7e050c7a0496d86be4faa11bc029046d24c627f89308cb7144c32d4967829e47623f9c3d10fe5258e183945a889700a42254665830619924b0c5271bb925761a9917a92b3010436b431786120c5a032c58d00c923ae18288ea92ab183c71447bf864a1efa0dac1770369251e1a394bc85f30bcc17c48438dfa210a00ec151003925061ad898a927b148c4a0431186223ac249bc31d2731) (q (ReplayFast.packedGroup 6 0x29c000837b0a923a6490d8ed71dd6190436e8ef10e523bd22a4c2f707b60dec1c0837d07c20f9c74f86dd29ca3abc24a89a089a311dc17b837b06fa3bcc7678eab07c20f644c7447787b613e4268889d0cd20f6c27c838106f6134429a8833102611dc17b899c89a319a405382f707b613e41bd83810a2213444d083d9131e26744c484771296204c0d48833129214e422e899689a3248c1ed85110a9213444f5454986420f6c27c919d067e1f94ab68807013614e438a871307b6498c22e89c889a325dc1bccdb30ffd029e17b8743014d000617b87430002029e05389b480031ffc17b83db0002152c35c8e350e621524268899d082e0de449994151391134600087ff0a961ae471a873109a215222a5c0010ffe0d9417b83db09f20e041be8811106220cc40c87931026378449e8957133a27ac3ec851129ca25dc2438699023245ba2a4c2f7135e0c8431b880b127d00063ef879305ee1cc439d832f0002402c4ce400187b613e4398873b0fbe1e4c3b790ff220a1b6c2a8854f0002152c2a4854d124637841bc882b03551cee17b873b135d204617b83db109627ac49189a0900311342d247ff85ee26121ecc3db06f60df42e2845f10020f6217bc16b102221843ff82f7115e4cb445d48618e6a204617b874302d6232a3ffc7ff05ef0f6c27c851512d2218448485350df60bdc41888332a1a43ec3c98119102226bc0918de1232a28344b28983134b1b2c48e48e18b161a3a430c96907b614543a184f9146a1bec470883310c12616002817092d30f6c27c896905e224224b4c3db09f2145429a88330f2605743a1800502e21cd480589fe902305740028d788e870f6c28984f907020dfc37e80c087b700144f88743134a0f6c51283451b251d0e00289f1020e13fc1bd83810e86204423c4743800a0f6c512874312d10f6e00283db143e261439a89a493130e0445b4985800a248c4f8493988d63a1248ac28b22851f56309871a87b700141ed89a50faa24544e99415130924563ea8005131224e473c886d1229262600283db134a14144c3c3410c0209f46e448b58db61d3a3eac00507b6269445a83430faa2864a7a89f08fab001445a83db134a1f5428c8a0326de261649c84170fbe1e4c8878005020e27c23eac00507b62694282837f07021bec3ea898887b700141ed873914310f6e00283db13e125a60b588b492930ec4202928a8e870e041bf86fd0e852516293813502d1151e2a394b292830ec439287230c461a644b448bb8e7222ea497c6cb22ee110c256492b816e38aa1bcc45d06f124261c0837f0a2a0302400c539100220d247ec62301a63f6a46dc8350a7122761c0837f0a6a227441882f10fa9230e334912c913b0e041bf849105ee030240dc06b2abe12aa3ffc16b11851f5e08c848581a2169223ec1b10599109e084847c884b03fc6af43db86f60e0427e8948800b00140b783db136a2674002837b0702041c27f8479102e1e6c6ae8733135d0f6e002848502de263c40d899708b605bc002881b132e1bf4242898f06f60e041be837f02da2274281851b0f0a1f5c3ea87ff100a1e4421284271bb237842fc809b11fa252c8aa88db01020f6a40dc00502de0dec1c0816d113a146c584899d102224aa23ec67508f90ebe94b85da800b0ebc0028909103524a659e8b24923738bc0094909930e0c841a1892306da1f7459e89ff0e6627ea454c343163922863c892ec9037248c4e4480f8a061bca3a1c51b0fa914064078478875f05b43a1437986f60dfc280400586f20574208800486f312144548379090a0dec1be881b02da230c46588a10e7a22ec2e283af0045240e1a286f286f30de424288a988b605b4450437990361ccc1bc481b86f60dfc4a247bb8506398c6ec437982da230a003c32124ae3782002c379000e00121d7c7e310060f62003c0070e76146c39980a7924627fa003c0070e6627ec40d83210686004c1b7891b04fa4ca449f4007800e1bf44db40078a060c841c0837f075d00161a18379000e0014000838106fe277c19088a912061ccc4f286fd0f761f543c288870fca1e443cf896f0026056c0b29245014d240e28d873313c922a627f89c886f312144548505068612141bc8601120625044f2490392060d0c13e841722461f7c87f87371309240e1a19313090a0de4300890886f30d0c989838106fe4c5c6e4851b04fa240c1bc89e5121324bc994890886f30dec1bf845b06f1240e49489c52652240a454c37b06fe2284454845b128912160b684848e77248c4fd4485890a1cec3a1c923115d140619185010e85273ea7d9128935b248c4fb48b78cea22da491c37b0702208627f810711be4bb240dce070fbd1f6e14891d68e8718043ed8e128e7705bc242816d113913462828742890b1cec24284d10e661d044da44d18e761ccc4db84858e761cf43a084d113561bf441089ad090a2682268c73b0e7a134441089ad0f4a27646e689ce8f4b2cf43ee802289a31cec3a08821135a134428d86fd07020dfc4d080230a064d9a268c51b06a21bf4091850309a11d0e1bd8381020e237c6ae44d187020dfc26887a502c51cee40d873b146a1bf428d89f3141a12145158743124626ba4f9c81b0e7628d441089ad8a360d4440fc81f016e05946d087a30d32221c96083b112d348c4948473b90361cec4d783431b26) (ReplayFast.packedGroup 6 0x37b2756c3b11c2914c628985309d5718045ec4ea18d6a1a240124e9fa81e17726d8c62b247a13b26c6c52325cd13761d884b30a46363475685a509ba1354373874b1b62557274cd1d30d2d3a5e311864e904743fc411467f86660a4423f8efb058604dc33f4e8f8c4640fa33fc67f22dd3a2e19785ca83bf077c8114823a606208a744c11913493a0e31489c29cef1afc7144e6f8a4645dca87868e9b830ec43fb8dc0940700944b48a029b830ec4291903f1c2e47246e04e698bda16bc31c41dfa0b6077a732c58f0571077e82381df2109398e1098eb69cc3149439484ac853b003c0cb829c9caf01b407c4e518d9625720c9c703032527163bd812d128a10344e24e4f8b0e511a723c4d323fd38f614a8968881f103c04c4e338a4a45da718c3fd07ee162c8d44e1f87621fdc70f4e2f959256946504e1f925e387a4ffc9ff1b4e0fe442782868bcb15642f24e2d8a4645dc36592b29c531b2c3a242ab84220262006c00d055647a24dbc52322ee1b2c4db868e8c7711ac31d42ab85562512713c1951339388eaa8820085572134155492f8a46385c2298451239212b449786cd1b81387e2918453239247f42564e178762219a4e6c12f13993856291845308a248c42058e148c771b1431d449583fe12540fb4cb7996e56945714829959e20a45684e158b6e4712368c4a908d61b4242cc859203641240ef908a9c1351541204e078bda060a6fcc58f1bb923ae382860f11d537d61078333260a45123dcc5550f7137be31f864921d11ebe0a887ae9bbb4b1411f4dcd8bde37da6e5c1951d2644826e3d15f26b64c3c0e79363236137069ca86389477293447f8a3a9b6b09042c9823a9b531e9c3074da1892618e43078a029b1b12b437684a49b132f9c0858c249afb0a2ca2f4d6f99b64cb46764d6389f214e441987931ac623fc6008d5d1811358e66d8d5d19dd11a62348b3e9ab7114c43385950c6206a4276893912d131d634393db1ab5315e19b911896cf0a4435f835b27ba45ba4f2c4d51c2909c61848315042627941389270969747a48cb45bd8b7a16c41fe4b258762101a4aac72912a92c661a2833f15412c262648b3e95f718c4347860f1c8d28d619f8bf09463041c68c4a2f83421a242e98e08945b142c276495592aa18b2515c6cb05c928a68058c70944b336ca1d8c54943f3204a1d8d3e943332f4a1d8c48892b16342ed437b892a0dea4fac20f13e9285600f8c54942743ec87b8d6920824d4a506c03f241502ce30780b3089a10ec4aa839f0049282e0a893d48fab101422789070d1d1a1619d86850fa928161fe83f70b160ea2501c213048123861d89291222e23841fe49ff9e7e413c0f090648b4f14542d349fba39212b2497c525125d27de07f92eb0b4927ce09b812f00410ba612282e893e33a4c11d429d853a15840ea49eba5c20522174c29105d1183e30a860f004919fe36686c50cfd16ae21c85ab0879279614886cd1605277e1db85d107e9276637382b493a74ddc3f98d8d217d27261a79586938b04cc09a82c3013103561b080d48d37042434d49b989ca4a42121c2130485199e235866689bb1374a7649b788d647924dac297123126be03c81f6935b083c11d49478d42251a163c1b1058d26ae34c948304d526869c88c74933b248497f82b6932f0654890823f0e263a4a089c0170016044a4c7ce6325d926268929546930b19d437249838a06001a4bbc0fb2781198e33180fb08e125a6309860d004922762ac9272908718a4102884310dd211e1a0889c8ebb20ac8f088468aa71d742a948238f2643d2106c20d104525965e689578ad234ca4a5cd931a6524fe1a2833f195d06661b0814f041e0cdc72c819900491e9e382917c8eb30d141a18ada86ff0dfc92a47518ea21e9a000c0010eb106d600081b48ea300043a848238002208a2a9c0010aa51fc600087f08ebb00043ae475580021d5249ec343068229ca499c5c50dc5248e6e7931922e924269968d1091b304140838c68905b101494e84ef071620b2465c349024222ee0839212915f438ca8890c6913b0cfc5f948619c8a34d2408c347220d04fe7719113027d20061a086f28fff0ca42e5479982321a6448e8be28ef3513441847438ce24b2496d473b923a55844ae47159056442c9e846dd8c2e498a2a8c0ef0565153e1a2827d0f3115363ef84168a974b7c8a68b3e8a9309f41a0919089a30cbc46c95570c7e553a23bc059017211663c990ff07b50fb63ee836c87b700041978505221e056c70980ed005e1de21ecc331052235cc17b438187820dfe00b847086fb28146cd42f78f3e22046c1941b014f1a6408c891c800b0d4c22c4001800a000417b89ad1355001600280a700020bdc3a740c1813655b2053c0a706fa03041ed84f913d6144444e4379867e1bca053c37d07b21ffc053852d07b60de422e80d11372387c4e4437987b603041be83790a7220f43b587d912ed0df649180c086f7200471a40c188ee1ffc053852d0e06053c17b83db018214444d083d9131e0ec44ce898912960ce41bd89970a1610144a489ef09de565c315861108d600921bdc3db08ba14e44198813127903061ed84f907020dfc06084d107b613e41c0837f018214d4418881905ee0f644c780a706f60df42a48eb91d1e0fb475f8eb30dba190476987291d91152617b83d9131e))) (q (ReplayFast.packedGroup 6 0x54940f74df9832a01548aa8df91b953b7600f8a8c9d3318043028a629d1f007c4ac8be894670d643658e3313ff39448b786311da10536006873f02990b0e02a8969048208fc10982c3034600920a6c45d029927e600f8a8e935337645cb4943803e311a0a6c14d118f14bc25f90a4829b053439f800c8bd737645324271a1ee43ec291937b2836360c27289f8829b1174138851309ea14dc4188e8f001a05ac4d4814d071f13d428988ff06fa293a0a6c5130a6e20c4747800d02d623fc00f8a670a2614dc4188e8f10661e4c87b83b114e228cc498862301360532138c45d001a05ac4d48271071e124e53d8b7b0a2a0df21c7c4f50c0e22c45324271801a05ac4d4827114f6250c7588c2884e326a4006816b09ea14e441a87650f1620cc409879310621f3c3e1880707620f0c380860715ca2b4c463801f201624c4083809f151e0bbc17582ed0136028c18189ff0c46474c24981b5154209c423f41b58a4604940a4866d08c6472408e8479016e108c20c838f04c217ac0da49ff82d60ec40a6d03f01ca265c4ff8a3a824b05240a68119024a047425687550d321dc497a80828c0f0d343034bfb80be3a12519d30d26a60bac1a7900b14e126e65fd95a514f526a639a800c91db188c4dc449988be2aca006d2a51466126474c800d01a2211478089a91dda003474c8499146603444228f01135213e46e0903f0966188c98688ec935314bc77f83b1239226a43a7429d80160a724cac675132900662c980189d33104476e4def89263a6224bc64b1bdd0dee24b837a9afb0c9c6be447f86a611fa4d4c4b313512c661a18b1890370f9440d49b3841e1eca225cd7f089509b61ad826c8b370d6c2cd45cd83ea26ca185c5ed0b99078e1a781e280870c2c0214571866e15c2785c45f19f53c1e22f8c0c9ddb3bb4289845f181a0c842a74eed9dda307c13e8a312ab1305605b80c31b4528ce00684991dba3054783845f181a2acc13e8a329e0f003476e8c15093203444228f011dfd3c1622f8cf69e030d0419f8bee9dff117c77ecd9319e13be61c18ac8982b30549524ef586820d0c5374c159dba1264068903f0c46305477684f9261a36c66c98d18982b13e406885a502323b7424c83212b8a305413e8341000e556462f80ff1b6106ce27a81b29de703446e0d03f1b8216dc4484ec586820d141a18a7a9d47364c6814db181a2169429183b108a2103409a808b207e18c42ca8e171d8a36c42768ea307f13bc6311930c9ddb0d041a28c1e9dd713e475a4ee78a2a469224cc00d09323b7422f8cba9dc353f466785130a6a20cc3c98d5d198d1266297849902e1356e0648020893312642598d5a8933126476e8ccf199a3b7e9968cc69d1f0d447474edd88ba0032756c105242527ee29189fa9d1f0ec429190fb21ee05940b180b7023240fc8e48623245612b270fce1d261a02dc74744998932003422e8bff19a2144c4868887100e2cfc6634d5b81a23ab224cc4992549181ea868e1d023202dc70f4499801a0d94398845f08ba333465d80d11d5a0ec43bd8845023212646428cc7122a5714625832b1ab62e6a2ffd1050cb21dbc57480a3013e17fc30385529db70e342134ed7a5da2a121c8c391071e154a767cdd9174d24be1d887f7125d3b3607680009d63145427a853710661e4c41890fb1262402c05182eb0b4e058c08d8000801b00349524a359bc229fa006ca351d6200340688ecf108a0c8c766833f17de11cc7094ecf908a2fe419f8d93184d3b3619195989d63257c51a4d63974e21b466844c5999e33bc66c8ba50a26131251aca35001a358a51ac00d1d6203442d2811914693ac666788ad198d28d651a85391d5f20cc87f8958946b14e441a878b1d61137614980ad021d003651a800d01a22114ac084dc82c3144c0b08536946b3abc00680d10b4a046442283212b32571451a4eaf92be00324e4d3cb1069257e1a084dd86425662262c4f512bd003600684dd17fe302c27a85130a6e20cc3c98ecd17fe13d460585130a6e20d43c588330f2620c487b80d1108a37845f689c917ba4b3c6038c01020e052408c8125023a13124d8c107020a313226ec9b1001a13e475788b109b926c600689b109f2007c47f8c549363003406888451dae54f476783470a7220cc3c98edd1db6049408e84c509bb23fc66844c5aa7a1ad4068852f098a05744d88cdb020e24c404f80a30eaa1e0405e8f8f09ba1d5c662838d1f353b6e29c883d0f1e3b6a76ec539107a1e3c08c8edb91fe236a262c4c50c4649b434281829daf0034769c52f0e993b3e47f8c8e91b7532466d400d801a2ffc29c88330f26236c766cdd916d5236e00f88db17b939366ec8de116f900360068539106639343c98ecb973615a46634ea38b221872726c00d106620d43c9878b01a216944a2c119128a0522585c5a502323a8c0a549459bb2041c5ce400d86ca149c4a280d10b4a21144e28e4d11b6003429c88330f264e4461f94f716153b2613d8e9c91b703442d281191d8a44343c588da9d8b25141b280d1138a067c760400d81120032760c33b047608fc187871305713afe19b88229d7720cc3c98321145337845144eb9a5da2f1a75bd2ed1bc22f8275ac32109213ace3ec92ed17e13ac6a648cd8928b0d9405680a901c625124afc0a512bd3abe47f8ba69d2f171474b4ded863e) (q (ReplayFast.packedGroup 6 0x26a2695c33f2b3134a618f94e305ea1b52239c4730b3932de3aa928c988f06141004c1b86b646fa579c1c1011a51b216bc2d7254929f631b86cc94730a5c16148c79bb23ae45d346cd81a640fa16bc2d70e72231c00686cd14721cfc5734a398d9a27ee289873f11ee366c00188331b5e2a32366c7390d9a145439f84f506fa366c5ec883300061e4c6f08c808d9b1cfc28a835513f643eca429195061e083c81a86cc93f714544188d9a8e3f20c441990fb0f2646544d442d7918e003416b871f13f628e453189db88ba276a4fdc71f13f6117439a800313f127ee38f89fa94731cd42f5888b88ba222a4fdd32915cd1c7e27a85130e3e27444a7938506fa294a4e8c51309ea27449c28d8b000629f24e8c4f5153a117403d862325dd1c7e289835509ea23d447b8335129e14d44188833106a43dc3c987651bb227ec4e881c104da1a6438f853f8c4614fa4e8c2911472171c37186e50d3219a48b782b5283e04bc087494f86fa298247bc37d14c523d600189ff1b162a3216bc515118e003427a88f511ee0b5c4a795a50a6a20cc3c987351351253e28a84f52b4a1b361be8b9485af145427a82d70e020cd439a8c1b0a6a20cc41a87930eca37644a782910d9a11fc0a9952503de04dc99a46cd85221cd419a8215042e27446ac826d026e04bc36688c100412746148835515e6171c37186e50d3219a48bd891d1d26507c0e5812f13a1306e1be8bd685af145427a8a1f0a6a20cc3c98dd917b22e1c3818e33134a3944198829100e6098c77682d691ef145400684f511ee306c29a87350006250260dc00d11ee13d49948f30943f14546c548f7800623dc4ffc0d3002123de28a84e31b16320247ac51506aa13d412389ff106220cc87d90f7290a1e4c8ca941b1b06083c6f08dd902321a6447a891d11ee11747588b8e91eb23d422e8eb1170127fe28a8d9a93f737846ec8a5093af20c429a494f9bc237645c4494382420d247564941906220cc87d8793232a378462348ed865e14542e548c79d5e231622e85388f6b026c18247539416008236acdd9014a4eb2304cde116fd0f6e59f809fa29e15a2006c3db2a76027c006816b07b629bc28a8609183e1ce460d95a50a6a2fbc419873521fe30742ce936116de2f7c1998e51146626940e38195231637e2304c09f001a05ac1ed8a6f06a208bc78387b50a721b54ad28699106604645f78793123a4e445ef43db89f222fc006816b013e0f6c56486090e6a2b1a304c3db013e00340b588bf159205ac39c8ac5265a2afa1edc00d07b61ce428a88bf02d6027ca7995271c5e02dc08c83530d7e24bc8b78f0b0a66319a1edc5152b4a53cca9380b707b622fc006809f0c12328439a8c9e8c13003404f88bf0ea6046449788c50d961cd430448c599f6171429a88350eca04646c58c671be224723a9cd291a550f6e28a85351066549ca7980bb017243fc2ce8793013e23143a9897307b51d4e87f93610b3a1e4c08c88bf013e00343a986cb123a253c1ed48c58b3a027c4eb83da917f13e47414753a1fe4d844cf8c668cff362c5414609993e24746c58c6485df37845ef409f88ba027a117c3511c3d06d62348bc6829b4a4455c4125900a4b7204fc09f045e0534463800c813f003404f8739045e18240a6816b096613d409285370a262b9c45688c4824b20c441990f721fe3c9c289834f1281027e33f822f0c120534006816b0ea614941d88539106a1d943c5883321fe204c3c988310f9e1f0c40383c309ea256454f8cb7117e2b441a381071262402c051809f05de0bb40da88ed024919fe0a68753001a05ac1178609029a14e441990ff0b4e20dc3b38e330c461b2c0b58331123a27fc09b812f076202347118df90b863a6432745a792b23b72117c22f001a1ce42d384f50a2a14dc41990ff029a181c1a984f50a2a14dc419883102ba19fc1988291206a30f44118492845f169c27a85150a6e20cc87f814d045e181a3ffc3b104e1181e27a89591e7d08be2d384f50a2a14dc41990ff0c12053400687530a4a38cc1d88607023204dc097822f016e1fdc228840d0042022c074837700aa025c94d8e8e8c0f1b2c48e8e8e8b4f13d428a8537106243ec304834d0b4e058c05b81190c0e12cca0646078c1213d430346098ffe00340a68609118f14e40b5883321fe256453c47ff89ea145429b883321fe00340a688c70c121ce43ff895918791ffe27a814d0c121ffc79f84f50a2a3abc29b47ff89ea145429b883121ee360c34c90fb28360464006814d0c12247433fc4f50a2a14dc41990ff1d1d182600688c7029a14e441986090cfe43fc39c816b1e4d1826304800d118e1ce40a687ff066214e441984f50cfe3cba3ffc4f50cfe56944a1467f89ea23fa304c00d029a231c0b5853910661e4c39c80350c121ffc35f835322de04bc09b8291066205ac39c838f1dee1b1c02a8ddd033e19fa3ffc539106643fc27a88ff15ce51f45474609918e00341a986bf09ea549c08c9239123a0d342d380b70a7214540a688330f261ce447f8a1f05c60a5c18782ff0a7220cc87f860913f61ffc5c449fb93f623cc03b8055266e08ec0cb80209e7f56945fc4f2f9e5e3cc6ad28cb89e5f13d43c988232b4a26a2796c01f17d13c9e4ac8ae69e3f01cc09c438f871e17aa4ffc35913fd3c4e2dd8ed09dff25645254eed82a6) (ReplayFast.packedGroup 6 0x55ac262853510661e4c0c08a7b144e0bac8058c2883030ccc27a845d2ad614d441990ff128a27e4793873f15ca060415d869f1476465c713469f84f641920c0c73f05220d4c50482e30b7e1b3c2ac86831bb6060451d44c5aad613d456d8d9b06fa20c44198bcf21f61e4c87f91951bc225646578c791a960d4c00182910e7e30c44d0834d2a1a046450482e30b7e1b3c2ac86831bb62d740c0c5dd25f501ee27a800d0a5e144c3bc8171029e01ec29a8831106643dc3c990ff1aaa06045c58de108ba23fc4ac8c3f17da32341b080cf041e1dec380813e83030d7427a85130a6a20cc87f87931062206487b814f1bb237843cc80cf08ba25640c084c51c9a1c0419c82910ef6388408c821509c22854a8c869f22362e720c0d1630022188c629882f030233aa3ccc4f50a2614d441987931bc237641ae90ff106220640a7845d11fe25645ee8c0916d60cdc148891901a21dec108811909ce2854603869f2236300203dc51309ea11746cd88ff06fa20cc6018b9f21fe0d84067895922c63384311801100f6321a3bcc51309ea05ac3bc8b7f0a6a20c441990f70f2643fc6aa87991bb2117447f895914a629a44fd89d08f3313d42898535106643fc3c9883121ee2dfc6ec89590f3227ec47a894f260e0bac8058a5a8f3313d42898535106643fc5bf883121ee1e4c4ac845d11fe29e439f8a77260e3904538477982d6144c6a3816b0a2613d43cc8d9b06fa20cc3bc8a5d0f26000c64e47998a2613d422e8d9b11fe20c44198a7321f61e4cad8941b1bc21e6209fd3df027d36be6408c3d00062f626b7c4f51ade048422e843e9a8f13d46a387091b5e2a6422e88ff270a29cc4fd8ad69b5f13d429a883121ee0d44ad28e1d26a602dc311845d11fe0df45f991cd1721351e27a8535106643fc6b795a51a8d35be7458cac9a8f256456c4ca192b22a7a64ecde1150d32466aa8a6924fa2a725cbc0cd010e03a25bfc351144d26864d08ae495db05ac6b78cee934330ec6a48945869a289a298cad91d7e2a1a24cc79313423afc6a3431f88be14e216bc34506862b22117d4fd15d900360068499019e211418f82d7024a08bc5bf89450e6214c24a2c0cf108a25145cb833f26de32825cbc4f926de34b49898bbc928b0d8406793a5026604b408c8845041e015413393d9035e44849b7894496ff0e0c18f4927864213e428a834309210c7e16b800d024a08bc493873119a22dfc5528361019e21149d2812d02660c7c1ed4b7f8e6213e406983db00222bb6ad28c84924f08bc092852f001a3b844938cd092db378462543db99a22e6c663851307b514c6650833f1b610c7e642834b0a26083c8b1805527b2188c89087251172312a16bc00d024a08bc24c8361019e4e9408c896d05ae0c7c117812519a20c84ae28d1885af033c42282d70a6125b6297822f0e9d25166688ca1126e319a3fec4f92b4914c627c85130a6a20f43b58531270a008c6424531907a1dac419879300465462250cef915491266952822f82d608ba239c26d15d908be092822f0e7211cc56487390a2a126459f8d1889331454418883321f61e4c8ca93911942319c39f8331052235cc6964473824a08bc23985130e7e2b1c2348abe88e700340928355045e034c27c847308be3b9c3c990ff146e188c8b186cd17521cfc41585691a2d11ce23984f90a2614dc3fe8831106643ec87f91951b5e20ac39f8c9e88e713e42898972845f0034069822f024a128456486370e6a377c3668ac714b2126423944a1824a08bc27c800d01a61454ad284a108be14c47178a7d192114c627c85351066138c6c5853118cd128609284f90a2a14d441990ff2b4a00342508e2f0e6a377c64f882b1719128629884a0896312c48a6859c8a63000c3c984f90a621cd45de85691a3114c600183310f2614bc3a28b971c662694abb896d026e026c0f7929a894343fc00f8c670e6a319441595bb16fd08be289800d024a128411784990cfe1b3427c86230c5e18d429a8df9261a20cc4a282eb0f26017c2128158845f04942988c9d10a213e422f822f19213276289800d09f225ce3bc85348a63049478284f9045d1286298853909f220cc6fc84a10f2622ae52c8569157d14c612383511c4622ac428853912e620cc27c87930ffa543470e85312aee046c70f48ab993a13e44554e238ef214e270fc0a1000137e656293851529128628984a113ad36be52c9195171934ae6f08a828a632ee42988b8c972f43fc5dd8bb926c225345bf4945906620c4a26899f158d128628980031ed619fa16bc361019e4e94099812d108a083c02a89c5067645949f04125824a0b5c006831f819e12820b0c19b0401049622e800d05ae04945cb80cf108a058214ed3a5025a04cc02a8845029e0a72092c45d001a0b5c18f816b09ea25145d38ecf0c0a0df405281250f2d251600682d7063e251250ac687283d251627a85130a6e20cc3c988350f1605ac1b080cf128a4e9218fc361019e4e94099812d02d62114107916300aa4f64311912108ba211427a831f14292e5e1b080cf108a4e94099820f172e4f6214ec33b123208ec14e89c4972f4e94096813300aa03a404489c493532e5c7488bc6934f0234074431f8a2601ec29b89a7187d058627a8161063e26a418f84f50a2656820b0c161172e0c8469549a9ab3214e419f88330f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b69948c2f068209f4aac81071a65172e09f832311da14442e548f786ce386a476c00d00f604fc99488ed08ba22b461048ed89ea261a472c20f2a8e23c404d91211dfd236e19085491e59231e0a78a0705d23a4a408c3371c411f5e41e876b10661e4c1908de1233a3112370c3412b2119761b392a48b4f249c5394485816e096a1bec127102104fe09f800d06fa121427a85110a6a20cc3c98dd909ea144429a883310261e4c41886f51739121627a8b9f090a37621bec16b00f604fc1be873500f613d428885351062206487d86e10246378c05b85a709ea2514288853510661e4c476865c8dc33a2c47b465d9bb22de21bec13f00f61cd400686e10a2a0df44768bcc8c0f376452e45a7a30e18dc298c4530d320eac245449981a6070413744858f2e1e4c0528805106611746cd860525b90b1e1a382c6827f12642d3860700f60034952865d090a0d940a787030a62083c067813e8a631cc419b884d0a6206544634531909a13d429885110a6a20cc41a90ff0f161f5c46d814b00f23d0c37b906703c2414246dc9591665197603d92a506ca053c381800d0cba1b2610780cf027e169232ec00d00f64a942968365066e13d44268e1b11fe144429a88350f161b240ca87d70296052403c80ff1bf64a5c32e8e6300be2394971465d86ca14b494b8e350cba501c72a866505711b2627a85110a6a20d43b2878b10621f3c46d81270d922be459883471d4e3a1c96980ff0cd237f2364c14b029201e407f86c891b72fb464588db163523fe22e8539106a1e2c06885a5023205240838cd291cb38f415c45318a623382463d23b03ed1b267a192971d3d181e0b5807b265201ec39a86c909ea144429a883321fe181c6508127001a04f422e8ff68d9305ac03d800d0e6a1b24370cad908ba22b4565460789ea144429a883321fe251430346c98a2a35ba24cc07b0e0614bc2d382910932000c4b38170893312642d3807b001a1b2427a85110a6a20cc409879310620a4419b807b06be1b8439888c7029e14b477d869f0dea300466b8b2b11b711742a0469f85220d7c34f48c789ea144429a883310261e4c41886f5154e251460046e189ea144429a883321fe20c414883370dc20ba440987930dea3364462d0ff0f2639b2370c4f512b21b82174c1950e060cdc710821106be0a440a78efb0342067c0bf84e71c6a0ba42d246e19812251455746c985220cdc1af8c0308ba14c4670873119be14e4952814f0a5a3bec2a08b2d0d3f376c02f86c9039245ea298c45d115a334a24cc5a7093201ec39c873502d614c427a85110a6a20cc409879310620cdc41186f515a114c627a85110a6a20d43b28833144e2514175879305220cdc4118159187203fc6af82b10cd206549a88b048933169c03d87390e6a05ac462829f09ea003441990ff118e1264a9385308933003403d835f023245bc34c883321fe231c41a87650f260cdc27a882309321b8422e869f0cd213145ad48c792b230ba2d3c5a7265201ea430c0e30b49169e03d800d0b4e21842d384f50a2214d4418883302d6204c3c988c7189a1bd6232900b1262041c37a48c789ea14446c2486182d6313c22e801e8b4f13d443085a70a2214d441a878b10661e4c51a894528e604145ee45a7918e117427a85110a6a20cc87f87350b4d231e27a8a2705d6251427a85110a6a20cc3c98de120162f82430c8c509ea20cc3c98861118e4e4454348c78a2a1cd427a8e8b1bc231da430cde1189d150641a8765106e1d9c2e3854122821b8a42ac8611a951c9e148819505624f246ed41b39b1e2f3a03dc1b300f60034393885509ea144429a88330f260d9c463485593b62f3a393c4f50e4e2154288853510661e4c190900b1d6a0cfc6544855927e236a393c4f50e4e23942888535106220cc87d87932ac623d442a870105220c840ad900b013623fc4b38c2891ff29ec181911290ab0c8427a85110a6a20cc3c9815b013620c487d956311ea0a4419b8855082635cc61e4413866e083c209896690ab2b9c42a8a7a91eb0d0475a48e58522249c56d88e51862259c067805091cb0d0446dcd931a690e3e148835d029e246410883371df60e3a393c8e511b6117447284f50a2214d4419879311ea20c487d9563107a1dac29789f9019e26cc478872691eb4e445f548db89ea31e446d8c311bc21d64067879b002221eca3e8d4a91cb13d41a088db0a223aec29a48db8de631e2466c30f06020ad23cccbcd08d22efa3c0c7d917e51de6107891e836706cc03d47558d0e239237ac47905e21bd238fc6af265517ae48e895d057601cc8ea93f68833106423c4533838226ac93c4493850223320c0c7550f0101ee006852f00f606049c18ce302e2212c22e837d106620d42998ba721fe1e2c62a895919de124c647812711b513160ca8dcb14020ada249c701066e053c1ae82911c423bec1088ed3071f1a1c77b941f02fa139c8b74181801a13d40b5956b0a6a20cc3c98181071e124c001871f0bd5124e41987931bc22504547438f82d604f427a956b098a14d441990ff13722514793873f1372251455081270da6359c4d0418189ea55ac262853510661e4c6f08dd921fe060412389591b5e0e3c2f58a2705d6402c5e3438f89ea14d441890fb0022241447a418189ea55ac262853510661e4c22e8181092625141c7418189ea) (ReplayFast.packedGroup 6 0x56c00f8c850642212c41987932016325a0dec1bd045f0e0c0d5c5a709f215c41ed815b003e563c418883d21f61dac117849103561f6466741ab824e563c41e876b106643fc3c988310f9e1b6c177829f0012007c0068b1f132656e43b7910f15d2441404d81030bf215ec2e586030bf61b248aa8bff165206ac23e4491803e056c2b885a709f2563c41890fb107a1dac117883321fe1e4c2888c9f190a52cc177815b0012007c0068eeb0a920dc2117c22f092213d429d8b1f1529169e2b881bd82b6007c0068c9919920cfc0de457187b61ce400443db87b6386a2a4cf0111ba1b245c643db82d613e4006801f02b60f6cac788350eca1e2c41990ff0f2620c440c87cf0a2212442a495a5114a2b1c562832f221e1c3457486a5020619ac33782cd09161b8c0a585ad00c60f3c0f280830ee217ec3f8454989f2563c41990ff0f26327c54a8ae9128a1dbc2fc8bef013645142588b8c87b73264ad283da85df056c00f800d05de05ac2b885110aee15222b8cc9909f231841bc8cc88a933104625833f1dd50bbe0ad800d003e0bbc288867f1b161ff46204491824e048c54a422f845e2a92239c69905f1056e004801f001a056c239854909f215c4288884b106620f43c9876b0b4e0c84976955309220d04478828317660a4438189670d3d169e41987930e6a3b2c39a8731199a20d43b2878b05220ce40a7835f05d21f5c59485c70dca19a406889f7057115c639a814f199215c44c78d108ae30d7c1428283168a1f5c5da454982b611cc00f800d070613e42a485112b1e20cc41e87930ed625b46f083212aa612441a08bdf11e20a0c58794810c11152627c8cc918c21bcc9c8810506821e5460b878b13d51406082810718bd11ce0ad852f02e20e0e39a800885df2b0428a8d8b18c1056e27c800d003e00240ad83832b1e20f43b585110e0615241778473199e0c84aa9880b050630742b88bba88e720cc87f852f0b4e172c45a883321fe2ba43c9876f107a1dac2808bb9082e23c435d847316dd172e2ce8b9a8b4f0a44174833711890bbe2a484f9001a007c004815b0706563c41987931bc220f43b590ff18963194a5989e1082e23c41779481161d15260ad92a489eb2b1cab18cce870713e468f8cc9124e2b041c18c6109ea347435d8e350a622ed498983410c6e305a298c291029e231c50382131dee1a041f744f59212347a1c1ccc90a5e1bcc1a08e25182d056e0b584f9001a007c1c1815b05220cc4ac788330f26007c6b98ac7144e0bac8058d1682b713e4006801f0706563c41990ff0f2634ac513894505d60bbc6f0815b18ca026c2ce870f133618221c1cd1f07060f6e0b58ac08707145427a4009803e00240068d210706334427c884b064220cc3c98a3102b10e0e00f8009070613e40b58e2e83571aac35881aa8707002400f800d07060f6c5648d210a5e13e442588330f26204c6f08c6705223464518856926e22ef4334838f0006376c25c8c1f169a117613d906687b7348427c884b144e20cc1758793201634621c1c00d003e00246908d2d09ee563c419879321fe44148878de10cd203fc6af8c6680131174004801f001a0f6c250838319091286289834b0d5e14c426187ee87b733241a281bd9b263442004c5490b4e1174250801f00120d742e5833905220e3c1ed84f918ea06f44de45cb803e13e4ac78833107a1e4c3b5802312d900262e5875501fe13e45bf958f00122a922e5c4f916fe2a944818a828b4f117400f85a709f2563c418883321ee1e4c48685cb0cb620bc1ed8bff0c4639d22e5cccd25da34522d3c45d2549152622e801f001a0e0c664445d82d6128400f845d09f22dfcac78831106643dc3c9890d1a5629bc00188aa88bb007c289800d09f22b0422e873f1a391286a77800d003e12842d3958f106243dc6aa883321fe1e4c2e5865d0c0e1524642465d999e4bb468b4607a1fe1e4c0a7890d0b3a15244b68bff17360a448898337005223122e5c16b0941169e68f851302d633241a284d1070a192c0dc4549868a0e14a59863f2619128627c801f0a922dfcac78ac7106220cc87b879321fe2434695882b14de296400184a08a93144c00f800d09ea347a29bc5130f221e4c3cd90f7106621ec9a994450a6d14c66aa81270e3d1406111837089eb11a4688445d86a24e146c587ef2a1a32640538c60882b01049d9413f827e24c420f84150a0104fe3c8813f0f29063e0829466827f20540c7407b8506293a00fc13f003e01ec006845d0a22212c418883310321e4c6ec92ed11b619745b88d53230e18dc06f81190a61117619084f501a2169447289db16e6461c22e9599067e09bc16e8b9089eb249c4458606803f04fc03d800d0b9613d400f851108ba19742a48e7909ea144429a883d0ed623c441988130f2620c437a85a70d3e3aca2d3ce791d6d007e994845d0b4e053c1b288e5003e14e4aaa878117c5239622e895e8b4f257c2d347d786761f5a34fc365029e0cec1488efb0d3e2bf23c0c83d050a1dac3c046c986ca053c38186c88f030cec3c08aff0faf0a4477d869e8b9704fc03d84f5001a172c47685110a6a20c4419883d21f61e4c40990ff0ed6558c3eb88f511fe39e447248ff8a2213d447f48f589ea144447a48ff8dea309a46dc4f511e9152619085488faf13d429a83670a5e1f5c22e8e2511b5)) (q (ReplayFast.packedGroup 6 0x13ee3c8856888071cfc17b8793081a100c13b8569184510362b194ab21f21d52201c50b0e0215a4166c51b184634bc20282050c52148c1669100872305c41b4801d05ee1e4c152c5691bb2344a00ec17106d20a441a98335043a1c0461b8277040a4bc44588d270a1600743c885691a75007661b90fb279e20e405b8d451fb60074152436982e208741b483910806103463544c7865618146ec86d50f22080ca42440387224dac19a84030a164cfc9b58111020a53745a8840d8ad251343c84403a6d60444082944d0f22100c1408fae880737645a3439198fe1cfc6a783911a4e034c69d856902f619d43ca8d450eca38ac8ee86e48723041419586051bb202943cb879501a61f043c5849316c6051648f81c128d2080c08c822d028a06144d7436982e21cfc1c8850b02e208741b58369022227342068c6b020e100a206c1050807101415280b7019203340718d69004210e43d1839d110e12fc9a98fd10c8a419a1c8c171043a0dac1a9840302220e42201cc6311622f921c8c1050722306413b8fae872304147d782771866308c6ec914329721e421b4c3510dfa0d4c1b48277040a18a49aa91e71102221408c81230f8a31cc12c94af035e0a2416f436b8e0230dc63f810525e222c469384050a161cfc6a794cf1a8a148c50582a5019203342b7802124c610e4389839d009234ec25f882686d330aca558c3282ab087c0aa42cd816e131a105c56d0b92116c32b878c836f100c69140f189f604841a48d95029206dc26487870f121a7435190fb0416204c0af8479017202ec0788390836f13ec09083491b2a052426487870f121e3c87d87cf0416204c434815f05960b3423c866d017202ec14681b70721087639a817084330864206821d0d3e08645db850b026235e210ec21916ea09f44c78bc084330c8434f83670e0235e40a7821906d6033c1b487cb0a1608743ce86110ee6149c41ac4051fb613bc23582be843b51d414193d10fbe1e4c9768ca5043a31aa3e5d4750eb7364c68943699af20dac10c82830d3e50541908c9b067e0da21b5c2191af20c8434f87cb06d6142c1b3875b10171e743dfc0d10a56202a1b5c283193630646938d870fba0daa3adce5f05061d6c3ef87930f7e142c42e809b01a220d242ec1552aee04142608c7f0a9e2f9241ac52b24c6202e9178def0d211dc628583650ee11f2e3e5850b043235e4380880b103703440c9480b86ca1cba3f8ccb1043a31ea3e5c69f18321f2c6f642199af21a7c3f8850b043204c606788450a56354c2028455026204ac348856f24aa4d348b9839d09c108666bc869f0fe2142c10c87fd86ba0344295877b080a1154098812b0d2215bc6f79262843335e4296869f0fe2053c3fe83392536025e380850b029e086427780d11b6611548e4809722e6206c07447fd85060dc43ef879325da1f843c5835d01a21dec08c949d18d51fc6141898f1a250876082828b04391efe6318c9b020a52d414587be8fdf061c52347d181a63f6c31193531a750da61b487cb8fbe1e4c9768d128f7f08743ef479dab361d321b5c36b10e20d1461b4785880a131a3c0c4ef09361a423b9c3610a161dc6380872f8a561cba3add47527a11d566a791eb18651cbe0a7840501a21dec277897723911bd628d94708c9f02dc2028523098f282c152c5231fb61a446f783bd0de9089619c85250a161c04202819314160324066856f0042498c21c89070092182c025864f0c5a1cbc3899516843b1f2c3c9815902aa0a9415384c7044a08743df41938a4a142c3808405245e1a445058595077a15bc21e89070d1e18b42358df303251c7e294871181a6504a37fce0500491bd62b792628d93184451646af8966370234fc6af0f7610365c9833f0d3d04d6068859506ca1dec29683b127ae385c22886310c9e13b420685870b2204d404583f88d5f1eec3578bd5068a1a7a358ca7518362a22357cea50f76297c190835f01a21dec08c95c517811aae1a18d8e8d3f364c5e046818a36500a33fc0cd0041106620c87848cfb1c4c9de40a386420d1437e80230fbe1d6c28d83210a060d14011956d120236e43ee80a301da43ec00081648cdf488483445f7842617da335c35f29351976347872e86c70d7c8bd916f1e261cba0fec20f06c60cec00880e301961eb48978db50f4e25a40fe81cd114d196e1978677287644dc3884551834215449e344cd899a058a327c62b03521a3c304c62d1271181e142827d160117f610893368bf72e4c4588bf4880722c4619420b880618942fe820b0dfd172e0528ba08b4f4a5c1ed85dc82f7119445b417982f205ec3e9453b8c5214ea2bdd1d3075115d61978517299915c622d85c50c9d1526314801a8a7722143e288830fa2251a27ac8d508a9130ea478e9a8923286ca5940ef832a44846e580ef1241122ea31879088fb084c02f4467895e445a156c2ad28510f6e19d86130b121c6a1e7c20f06b626d20e4c19503924c7c0fc80e70b6249c48904383a0c2419420f8f7683cb37741878e64837b145c2a7418f8f3a25620adc18f1bc1015e0d580090e62056c0de822f03561c24177829f003e015a0a5c4c32211015e0938511109620c441a883d0f9e20643c587650ed61f6466686a51d0e446c753848b0dc61224166814b0206015c0f28575079e119c041867d10ba1dca0adc1bd045e) (q (ReplayFast.packedGroup 6 0x1e5487d87d30f9a46e41048d7d1556160c03e84b31de501f64d1821b197e33541938d751b3a01fc040807d023a1d448cf417b81d602f46448ce506d6314205ec17b0a75016e02d8181017905ee0758e5f02f6044413e83568253148c1d884ad09ca11ac347929081d704a4075856d180a31446658aab020a140cac6879121ee36cc8f58cdc8adb03ac09483450ada05ee0bd8c188adb09f41b887dd21ee25bc8f584c1294e2a246d98c7285e74d54a628880825304a42b687311a4e31fc1798c368adb1cc4674417b901e2f92094c17b19d230146288ccb06be15b45558129058115b66658c5119ca0d3419381050a06533c6f08cdd0f2a20543b28cd51db6109c4c28d75197e0e2c2e1807927a5154e1af84cb89ce0b020bdc17b1a4631ec61982f3868209f44c1417b899605ec6d98a750a662b320bdc53b05e605ea29dcc6b17ca14ce1a08d9285e7140c37982f30682450c61144cb86861d6c1a18a11101e31aa263c71d19362a6c5fa8b210c5209ec2e386550bce107483c91d120f5124e791827b0a7511ce05887f4885302c436e440d818e4e2a201c0bb0172154a1eec32b0da90c5618a8cb48723282c2b7417b9a2605ec68d436b922a3352192c08d197d0b3608c82c181a21dea0a5c1050292052c0ad4271880a54a210cc0d30a4620d2053c2912a6a177491085b112b9007610c801d014e05ac5d040a7803a05ac0534217865657120a2cc37196a06c45b140a784320074053832b1aa6046410b40a7843200740538145180a22c4665821d8a16202a0a2c145003a033c2d2811904320cac10bd5c519a9051610c801d014e30144588ccb028a206c3b841458a5a0ce438080971c41029e00e816b003a08643808145014e085c665850b043a08b61b080cf029e14ac6a984050f021cba10ec219003a051405382171996142c098421798a20c9410e8c890516085c67486fd0696122c6ec421d8c0a033c6288731108a33a42e58cdd1bb2145c3c8879721ee1f042498533165d085e384915c828b086462880a7028a1c7c3a6414b82961e1a0a2c01d019e0864665874d0b4a04a608c82cc814f0864602827704323144082946e803b086410e801d1742297c39f812917aa146c1a8821917422f449f98353052240d4431814526d62bbc2e38bc1020e365405386e2828b0d4c5e88291206a218ca558bc916ea18a49aa91e7110e04643d1891d1ad21a6405b892f12662eb2094c21917421cfc0948b8517aa2f44a5593f3179205145db88fd26a622043c9943e828b2f449b58aef0b8e52ac5e48b850a0637843c8879721f643dc4018d6928364d4c6c180b70232188c34c86cd24b62eb41d5808108b60f72094cb8504322e8439f8bd516ea18a45e894ab27e64d548f38bc91106221c08c87650f4635a405b892f175a17144c28bc0803b05c439f81450252087400e8ae102e22b7410b822d15360d2c35080d3159a0cac2b495c50f223a3487b91f91fb508b60b8801d043a2b84094814515ba085c28582910806291ca1282810b8e1a2c83492210dd2257210bc32b158618146ec8503014a034c3c8879721ee1f04402821715361a841a58d550e421c8c56a862309961b34214845b156d085e01383350e02306c14894d30406085c1c8414582e21cfc00e8a8915ba051454d8155922a2b320a2c01d151205c40948335028a142c0aa8a47267e06de14095ae82ab00740948a89064a034ca3481192b8a2b320a2c105064a2b0c3028dd9014a034c3cb87950f821e2c2498145148d04a60b8873f043a00745708a750c524bc413b817115ba04a454d86a120da47ec8384129865608141a981290f2215a456641298dfa43dc3e187d308e61c8200ec1710e7e05c40db8155043a0074a58822d04e20b0465891b90f3e1e8c3c988870ad204a43e88d408583146ca5588511956034c7ed8ca50c464bdc2b4427184e246e43cf879310a23764691427186aa0cd464d8cb10c0a0cac6ec80a529561e443cb8cab290a09c43e08203061e085c1dd8390836f05c439f821d003a1c0411681b70a160a9428d8cb117ea52ac13b82050c5232ac3279100854b46e43d1888710a24d54619422d843a007465a81210656571469d4155803a05c410e82a50e7e0dac116948729620c941608cb1237250c4082879f0f2605543f842c1a96252ac4288cab020a034c7ed8ca50c4619d42b484ff267508b61b58355290e0c94116892d058238fc691422d864a1bf4a588c9b196218146ec80a5098e1e443cb879521ee52143e0876526a6080c116864329961f4a1b5ccb518fe0c5439f8d4e862b245469d42cd8a06056a152c01d02e2087438082a5062a142c39f840d06d209dc314935523ce22040908793188650ec1664315854a007418a817086d32fd45f2892d18650c5639f81b7836e21442fd8c9a854b08741b58170803b05c419a836905221cfc00e831526d651343c888630cfa0a944f786690d1615a469b8b510b8e1b7c34c895d050219ba18ac17106d2007410e831505022d8c201c2911ab2034c48f94d3042e017c46091971abd0c5669d84031a4e15a43cb87c106a60cac14883350e02034ca6983151c9211fa18ac701062a085c02f93bf1459100e1a9832b05220cd438086051bb20294013879708fe46cc06987c10406534c1c8c22d00be3aa200ec17106d2087400e84030721) (ReplayFast.packedGroup 6 0x9d41028ded2ab21f743ef87c302021e4c8ef9547012200bc02d409d8642034404e815517ae06ac0bbc7c90c464c8a0aac05701a2027406893230c460c843e48bd902aa2f3c0b4d5b9178d05563ed89a8813b13e41a0815d04ea08146f695590fba1f7c3e187932a8e00bc04e810100b6188c991805680b7096412e817700b504762a58be0821f13cc61340f184fa03ae27c897881b7188c4a440d5967e309a003c505000d02f618b826881770d0c38a40939c6a1bac3a7408faafa3d6203ec0750275018652f87ef1511007600e8473003a0cec380807d0126053c030820f011e033c1b089f51cb236f41338ee3015a01542dd81c300e625a406a82ad09a65572030c09302d603ac39880bb003a01f4049838f00fe1a1c19d80f101b64bf408e81b102aa018442783a90d0a184c269823d061202f2030c01d00fa02ec0758093071e1a1c03f873101e24bf408e80db03620554087904322be07449b185b5039e390c039859f20de41847f68faf20c60184838410f821e005c8b84155801645c208ec11d165d04d60568e38817b08fc97180ad017903ae05d809300fe1d34075884d208603c406d81b1165e263c5a840eb81261d349bc814f00fa007419d829105d23bec09a80eb057104d600e807d0e9a024c17480ff026a08fc0568154826b00743a680930a5a4de405d85f90e2e169c05d807f026a0dc40b487df111a306209ac07d0126332c6728b2f0b8e082c8458cbf026a12e20b4c34106e2364c3ef888d1a2504766c98b5081d71a0c34583ee8177007403e819501761a1c74980ea817b465c071816881770074049807d0176036c0788347023a1d342969379032a053c19d80bd22aa1eac0568efb02aa0ae402f929701ce37ea0aad19710c102f638980bc823b33946c98d3681e330146118e5f1b2502f600e807d032a0cec1a380f119aa344c3ec88d70fbe026c3c980bc81e30074309860d0bf201f40ca8093020e364c66580f1029257143c3878d05da1f3c3b392d30596337434c86091c6a25a431195cb0ae20c92078c01d0c261834049852d00fa046409385a519ba03943048dfb252e25a206dcc891cbe036a05dc14f06ba1f5c3a6409380fa00740b88003003a05c4049807d023a1cfc39a80bb01e229d45708add0926291a05dcbf51962329465a8b210c5209ec2e384c7020e41b405d80490af503c61528d4f186e288c6938d3b020e03c208ec33b032a265c4ce80ad023a0a4c087411d932e06546ed93010d061a2c109802501ce4aec98f40eba24227b426e8dda81b7364c65240bda2421f9c187920e8063160c0184093803a01f400881710e7e0cec04980a70e6a02f453a8add25f6291a05ec07d003a004439f80930676029c07582f710261e4c05e86690e260474954884f01b605ec0aa8931184609ec5a8417b983209ec5a3415582aa05ec083827b184505ee7e184231f7505565a881072696108c7e140db909e1c04724934f08fe08c47d790611eee041c06d411d803a08fc04d80e7126238dc5a840eb9a9e30dc97d8b62817b0a446af941f232e043c504891d002e1c62049c29103924c0423e8dda80231c04008911301961b1a03fc607180a09ec597407d80fa05ac39f807d01d601fc6218c7b1512214439a8c7e80ff007403e80eb01260d54107807f017a0a2c08e815515b90476a6f9310817b326c54d8503290a50da03fc0eb00fe02f2075c07d01260d5400e820f048e0cec380801103fa032c36383cf0f4e0b0c0e680eb0d62483463f40eb803a01f404981fd06aa083c00880cb0d8e2464144833b079e015411d8185023a1e9c16181cd241a03ac561411d9a4e03ae2819494812701f439f8092817b0c546a74093812601f403f80bd188631fc0b582a5151102f6049807d017a05ac08e80eb19620a9456e411d86d229d2075c0eb064e09444968791298e2b0a075cc9b05e62a6a05ec09300fe01f461b8d27196a4bf4281816b05160c9c5708de102421e4487d84cd049d024e03e816b00fe01f41a9801d01262f9463d8c7f151252ac3148c7323ce4d4c08c8883110e1d943d18d69016e24bc62c85c51be20cec9c682e305ca0eec03b8299147102ee7db91d11f65024e00e807d00fe086c05d8d271586024c27f8d12817701fc2818de10f221e5487b8815017629d45708add25e218a439284c9132a2b3205dc01d00fa140c10d80bb012737843c890f721f60d4c37e935306a235a46c194b90b4637843ca87cd06e604141939495054e0bec0ba85830cb2024c2f48253041902ee03f80bd186e4bc46a785031bc21e5440a879121f602ec05b81650992265469d40bb986e353c05d8b6304f6171c83485e323a240fa05dc01d186e086c0ec85031bc21e5440a87cd020a0c9c0888d3b1f1a19d476d8427017635d46bd82a8817b140c6f0879121ee43ec37a80bd0ac625bc61540bd986e25f46a2407f8e6a01f603e80eb18a2007410780bd191201fc674817128c2033c1b08cdd053a099a075c07d01d61cc405e9475023a364c635411d803a01f40758731017a04741078171019e0d8413381af25c224da08ed475023903ae075874c823b310c4078c9a81d701fc03e40bd803a21f4008408181a60afc135407fa652007203ec0bd01d63224665817b180a1cc46748c51051618a48e58cdd0dfa140c0828327068e0074a4a81590f22)))) (q (q (ReplayFast.packedGroup 6 0x7c533851501aa2f8c0878be909ee289c175811c821f001400f8a6729562fac39a805a81ab001400f8a670a2a03540a08be881ab0014177805b003e299c39a8beb06a213e404f405b800a007c533892717b9001600f805b012e1cfc39c8155000a13dc28a853501aa267c41940d58a2a13dc29a88330662208c08740058a2a30f406a90fb1d2a00145fc41558e7229ec289873f14f211a4538410f89ee1454ad2853516d2460c41940d7929a20ca02dc01f00b6025a04fca371dde387202dc05b14ee13e404f8c3b0a2a569429a8bf7000a20c204fc4f914ee145419895a50a6a1cd45fb8833129a30e202dc22f0a5e016c0878745045e142c2148515013e0d4c14884f90a6a20c441990350f262dec2b48c28813f145427c95a50a6a035c04f8bf0821f08bc02d87350a2a0cc40878535106605544118515021e14d441987932b4a309c5fc900b05d6289ca868e89185d055628a810f0a6a20cc3c995a5066205541488d73184e15a45bc405b82f6016c53c417b89f21cd453d85130a6a20cc3c98a71126215a404d87f5149d035641880d4821f13dc087415597f212c45b4409d966e282204bc01f2549016e9968a70803f016c04e801f02d62f7200fc09702d6007a04bc16b012e05ec6048155012e05ec604818116d63004adc81a9180506062ce887906e615a4600417b86721a1c3988180812f301c04b8c09265a300204bc4f90a5e025c60581c90a262dac600809f0a69025e04b852f02f5007e00f8bfe82ab302c2898469180105062348be081af2dec5bb938516d102760b580d7013a016c0a081d101621fd462981d101a23134adc88ad189e117c7158c4882832df40a081d10a5e05ec6278c4d06562754425414196fa1cc46268c53028205520e8c01f1895035e0b5809d00b6315428981cf013a016c0048c55121a221c403884b01ae313a0e7cc4d08d2314a0e1c3891fbe3d0a0d6c1f913ba06b2096c4f31899027604e805b025906ae13d908a83530d94006833d0d6a073c344868e825b05ac2978057025a05ec04b874e82f7206c3a7412d80ae14b4068922f0c620d94160840508a201d42ca8703025a0cdc058817b0a6206a4a9f872f130228bc26a919715ee27646cb868e83531ad475081ce825b015c39884050a5a034422883ab06ca0b0408c816b025a06a442588311066206487f8b07173a167466c41a999c22e7c669924f105504b602b852d01a248bc31883650582101422880750b2a1ad40968ea10d1e15bc0e1915303a105de09386a5091105ce09386a5221220c20aac1fd201503c63c990ff01e204ce69f856917b103c627c832f08d21c3c3018bc6813b027402b852f02d6087204ec00900b602741a784f91de255fa04ecaed02d633bc068852b0f7e55fc34891d30b7218e42fa809d2042315c66d92332b721abc671409d99de02742ce887906e6357466d409d82d62e9a02dc4f9013a016c06880f117c6212c8a78eb681e321145ed8e9117c1016e04e82ef013a016c09980f10a1614b41b28703029e0344202869105821cbc2778075025611c42b7855902aa10e2099c05b10360274078c0d1026603c41a0827d082e55643f2817311b103c61a08c770a2203c2099ce2b068204cc13e84172ab21f943b68807063d04ce6c98c6e80b7002402d832109f20274068852b245e188c0998c792b1e453c514413386421f2202dc05b01af142c380852701a21e1202dc527013a05740688691245e188c02d80d701621efc8e981550875035e5c08b871712144c234409d8266015c04e817701ae06ac296836501a21a4404b82c1075604640d485310412212c4188833103243fc5838c270b3a2dc2104cc2f18422dcc97681fda26e16720d4c1a9109620cc41e87930ed607f487841a9908e364c61040d783520d74068852b0f7e1a443fe82c1245e16e406b812b2a7e18e42b785f508764cdc1ce84e68353034429581a9245d06ae616884b10661e4c9768c2482ef02740bb81aa83fb041c3ec8bf082ef0d9429383670a5e206c0688691245e05dc160859507760ef41bd874f12c23a8435a856f0d1e070c8a981cf03a303a46b682b6839f149c06886910776183c0e841c3a32e00ec07441ab81a24c8c6d981a98c46560427c930d1b2630a204ec09d0267015c09981ab0386025e28583390a5a0d94381814f01a248bc39781a9253644b404b41c38356089409941ab8db623da0bbc52d06ca034434882c11c56491a099c00903861b6c1b38748813b027402b81330e620c840bb834104fa55641b787e5100e041c4258d3082ef0894099c1ab02660d9c297874f039e14c405880ef02ee14b41b2834104fa105caac87dd0fca041c3e187cf100e212c5a78ca30362034420282c108aa04643118e3b058d074605880d12a1227120e7c17706420d0413e955906de1f940838807109634ca0bbc6b5067a02c41b280d1138a1a3c30a839f204104ce0d5813302ee13e41a081d10a2214cc0e741d1868203c20e7d313177d05de1a0827d06420dbc3ef879301d614444b2413386820d941608133025a15bc068832106da1f843c58b0a813b05dc04e41c98a16185c3ce41c386ce14bc10e41818f7e27ba0bbc3670a5e087402b409d80ae05dc04e417b842249fa0bbc0b1066e0344295922f0d2216e46d04155895603a2048c32101a205da02dc4f90682) (q (ReplayFast.packedGroup 6 0x52627b832f0291053627c81810a2a11a45c781211d2a10fc8f3879f0c7a56d2078c0d701961ad414f800d01e2166c35f8209004a1c1c12d40f1839213e40c080f10b39035e19881c9041a13e40c8814d02e6297453180d72b1d05ceab584f9033605cc573420986621a245b34191841a072427c814d2ad606440cd8a5d14a61284532419b8b3a21e4403819a8323064456c4173841205cc0e6c32d0c0613aa0a6c20d0392053428981cd14c611a452d41cd8a260732104c7930f3620cc43d8b3f0b3a2b420e6c1c9041a13e429a88330f2643fc2ce8172829b08340e484f9029a2b9a0e4c0cb0e7e0834952419b967e563c56540cb8336015a063c0cb0f59026610a80c7081202ac04c41c581ce3d0a0cdc29f001a1c7c0e4820d053e0034297874d0e8a0cc41aa850b01a607140e694d3123e070413692b1247e066c8cb931c838b034c127850b0da608240e285610ace09720e2c081057e071437f420984124d5c8a88263057e1fdc72c41cd85220cc4a12868304d21b3c0e68a090576508a134c291066217aa12ec05f052a4edc5fd41c9853e003438f852f03920a7c00687450a16093c10c80d302a20354129425b85220d54198895d123a07340e5812f10e6094e2b781ee84a3034c715424f8aaa155c364420984d6099c31a862f061e0822118c291183600a4159422da86a20ca106c20d00ad08961eb83cd21b108768d9830c82c302240b0420d853e0034a0a829f001a05ac29781770e95082e073931b012f02bc04b42098cfa13b20acc32b09f205620fec5d10bae00920bbc70102ed066e0cd941d1241072638187010e8905ee1078337274505de2858127826208b204bc03f087100360068005024a025c00f8005001a049c39f817702f5064654f84a115cd05ee0bd81c91d0656e456941778e72049a094c7030a52115a093c1250662049c094829102ee13dca82958e82ef049c02b84f92b1e07240bb8831106643dc3c9881324fa2b4c2b492e5118629920bbce8315c904a60948ad309422a5a094c5111096119441890f71032324457281771541049e198812909ee563c419894d090214bc25c813d2b722a5c0938ff88253120429784b9066204a439a817b15c62b44ac788331026064439380a7264e292a0c8c17b2b1e20cc3c9817395a215a453141298a221cd40bd8ae315a22a7cac7846502e5049627c8944801b001400f8097001a04a40c881250a2a0cc402b84f903fa14d474188331046352a0fec4f9069a3874a8680b70232145427c853510660cc441195a5080a14a465684550e5224720c8c47300ad04a600f8005012e0034092851502521e6427c85150a6a20cc3c990ff0b3a255a094c4f902523a0c39a8bce82531cfc39a832b09f20d3474184f90a2a14d4a8695a510660464657879306a60a4416f891d02b216fc91f8424824b015c0928ad902522974058833101de06444118881121a1ce456d4191948a2b5c2e3827b066241a442480a724423a7454c41298662049456c832f0df6081413b882b0c0621bc43b88790f820dcc113910f030a03fc3bf82b105922a62092c4f91d061cd456d400d801a104409240f1a1fe3b9a006c129012e00141988191001a148c28a889f016e043c7ed869109f2188c1dd8535138620cc07880b11b4106461a681fd001a148c27c87390a2a14bc70e85352a1a02dc41981191fb638ac87f89a5097e064428a95a508d22ba43018b8e83fb0034291873509f21ce41a6852f1c3a543405b81191fb638ac4d284bf03020646058951d15f5060628a84f90a6a20cc3c995a5194e15a45ca41498a6e0562094c097000a007c09487390e7e05240bd8e83029b00345698d5d020e11a43ca879b0992205443d84790b3a2ba41c58a650bf240820a4c17b039104a604b8005003e07f40c084f90412003420281290292298456780b11aba22b4077879108be28cc52487c31572053454e827b036238ac311848482934cb452d80b10292117c55a89490c562bec2ac86090cd2441443a876501de4d445214149866214e441188328253148c27c8a6315a202c4083819108be2aec4a4862b15f615643608609025219a408c820b0a6a132423d88170f1e0522105c1071391064653180b115a22b8c1ac84f90a7220cc41b85410f26204c3b38a4b032a455426290230bf2185433491592696249474b8190830307f427c8181041307247419584830309dc00681810b3a21bc43c87c306e6201c6ae853908be2ad47158949016e188c8ef825b068e06bc7288a96830309dc10d8ad10ad21e443c9879b0f8620cc43d831f030238ac4a480b70c46477c12d8347035e394454f41fd83fa003428587350e02148c202810f141603342b792630c2e22fc53241fd8e6a0814006850b0e0214bc13b8523080a043c50580b7019a03242b7802122e601241ce84bf03fa144c9cd41fd95a62af408381d188be3f420e4ce8315cd06a64368b9c8327081413993468303295c4158aba82f713dc2798ad0816702c42fe84051fb64dd49458021077602ca0aac6290bcd0476301832d0a9102e627c834d0a2a543470e853500b202e441990ff023905060648450823b20ac22c410f8a461c0428581930f090356291935c80b709f413b8a54800b043c02d8005003e299c06a8be3023a2fa427b8b7f0e722faa08ec10f0e7e016a087c00517ce) (ReplayFast.packedGroup 6 0x4992106c16d155d073e86392a71f0d066e3828707004905de7f38fed03c23c6a0b9c321273d05a60d8904c829316346d54131892a178a092c2fd201d042e73f822104463db2081c58d03ea177a076c00515aa2b848f58a7481d70014a3d8cfc81970a0c4e740b98162373a04fc6051549023e047809f21c20f4c866409f87ae552a030c00500c102460488b550ce62c42048c6710cea2c5a02bc51f09dd007e1a29306801b180c3008b9a8013083c19b841313c608ea002c0cb001a05ac05c80050e1214bc3a54005801a05ac00f800d00ae0024002809118a50016006805702ee001200fc005001a015c00480b902ee3202006c009003e144c04f800d055a2a32006c09f001a03ac02b8009000a14bc06982510a462a140888a810d221cfc083845f23ea3f42075c009000a015c1618a5106562a1c42588330f26402c542409f803e0034002809f2896144c234832f09f200240028247029214dc08181010ede0004437859d1701027e00f809f09f2042a04fc4f9003e2dfc2898057001200141238c7705862e0c0768b3f18d1007e00480b9151e145416080b90012001402b8c8105862e2419584f9041a041c638400d80120034289809f065e007c53f825b058e1f2204fc009001a144c02b8005003e29fc54683450586294414180ea803f13e402b8009124e0d445bf809f189d003605c8c55124e2a3a004c90b143e0024092801f02d6003200fc4f927221e4c3ef8005003e1a6c0b4815b1ba604640984169817232a2092ca1f0012015c00280b90e02142c27c93910f2a1e4c3e687df106614d4092815b1afa374c08c866902620cd40b5871b2ad617e43088027043104c605c8d53156104960938aa08013242c004410f81624512085c351013e015a004c10b064e13e400280b90aee0414106800d02d652dc42a80088217015c285800505860c9c27c80b9272204143c9820d0fbe20cc29a810b296e2b4c532817304a2383c572873f0335042e02b80b9026255aa00fc4f9017233bc1bc8cb8801b02e416640098172336c0b48c54800b00140b5810b017200240928513000a14ac00f814f001a0344abf87bf0c46043c19394030459043e05c8009080a1c0428584ef08c6043c1388c2118060e2c4104125800a14ac085801f029e02e427c822f00124e440828c310f2a1e4c40a8833054e30a4380850b167e0c7c0b984c9182630ec23c89491c5612cc416838b1cd25302085c0b90012042c1a78005003e55fc31188b91b3d042e002816b000a007c085869b09ee02e44008cda821700140b580b90012001400f814f001a13e49c881050f2a1e4c40a87df0dc233bc66d8ce30e02142c29387bf1059003616480058172042c006800514f6144c9c8879310662cfc538400d917e042c00680b9151e0b3408580b915a6042c00680b9151e13cc17b81730e7e2b92085c10b143e0012085c00d0216049402b851508d213dc5bf81cf18d2148c50989d6839f13dc19781ce824b042c006851508d20cbc27b80b9039e31c2085c8bf001a049405c82fb061232040858d3e8613015c08780b7113d0bee05c8c79021634d217bc00d01722a3c5588ec50de50b36573869b15a508be2bb8004845b0014604869b1801073e082820c825b27cc25340b9845a08bc00280b9001a007c096827d06e21f7c3c98ed6825b249c05cc22f003e02e4096800d14fe145439881ce825b08bc002801f017214bc02b800d14fe0d3409689451c3a313c05b810f0e9d04b611780b9025908be117836509f20b340ad41c986860722117d2a5017302e4116c71f00ad07461078333228a0c0c6d440b98e6a0034116801f000a1ce411781d101722a2c636851508d102e69968a8512a602e20e8c4f90a5e2a344a2834d18ee387405b811118de38ac0838c5b097e0742116c739045a05aca3d832909ee4e443cd887b020a0834414422d8e7205ac9c8879b10f6287c27c822d10510bce2da82e485df019c09d42ed81ca02fa165c2ff2ae50b262bb801e858f19141c242c38162185c19d912e858311a463842ad88d22a12154c52d0cd61d3a153c005185251ec61e42a584ba19fa0e1c1d90385029e19880a6853b0c3c1564299807250620c9c347032509d62ac860883230d0c0c8417b815a05ea06ac0cd01a909ce28a86f484d300145f2400d853e003212ec0a90bf9096e27c84d0849f14a43ea410b864e042a116c17315c5042e279810b0419085610a8f7904463dc210ad03909d24232106c515045a14d2104c2771b0d0736a26886e83930d0453c40138fba004a0dac6031a59066e18f8aa283230d441a68c0a82b3030c6f791c881db20c487d941b10661e4c27c832b02b255dc05080ed000343ec37e835102f200020c0c28314c901ee02d807a82e750ec3c98833161222da0b4ccef1672338a0a6c17f22dd04ce7558bbc81e317547064001a83600046b440d79d9e3342065c52f053e003410680cb000605c2065c057041a14bc0b880cb0e72072406b80f10266145427c879916fe05a45ec413381e2035c28a81c9029a13e4099859d10f2201c59f958f1a6904ce6a585850265053606b81c90a2a0a7c00684f912e607340c040f181ae14540e480f1029a06d45ec414d8a2a0a7c006835501960cc40e4814d052208249b582f7206a245c87f88310cd22cfc27c8bc5065e1c320a6c1c90299))) (q (ReplayFast.packedGroup 6 0xe6630083988c1b18344e987f310b51a8e5628ccd14223452350c51b299915e642782b90b2215e234fcaa9155a27a4558469d9e223c541e88f188d37426c854841f1f011a2e24695028d1330041a68aa68c1b274c30683d3078a3d5a306cf51079a430a121c33b0c1a090a343c0ff08351a161a288888297052c260815a8cff1c0c1749507102119ce339843904fa158233ec4a104fa152a33ac603083519ce13b8283067919b613d82770755001e0b6800686bb3afc3ef4007829e00741928035000e09c41b080cf0cda08bc1078267035e05ac24985050ce60b342d281190cea14cc88989b3055a0d7414294a68ceb1f6449b87df1e060ab2339c035003a0c9433985330fb236943ef8ebf055919ce00e832522263694156466d8cda00744a88324800f0074003466f9b26144a003c325000e19b42828341082e4c4c3ef8ebf045d001e156816b092609f41a080068cdb05ac249466b833e3772017c601005d196e00e84568cb312bc0e74657884e061c234421d86aa0cc4148821d056504062c782b281430eac302860306d227bc1bd400190561acc20d886f0142040400046558aaa4f920dac5072539050e7fe8fc302863d12099c1330c0a06d2327ce9914b2180c5634313862600a41584631a5921c2a315c4570ce2109a087c01d021e0ca42fc8505000639c42564617816203ba304c01d0e9d181e2a08535163e12522fecf3303fe3d0c1ae417988ae10e458f845882cb180420d402f865e256420d86b310de00bc87d817902c63b340b24497892e473c322864d21d917ee1948959098917ae300834e83c3404c0f08f208bd317748d492be8bcf0c9416382ad0cb6144a075c32501d60ab22e8c2ff2511172e058843b24ea56a2059ca0b08d61a3c05945bf8e02215caae407f8a32048c45d4005800a01fa0a2c00502890076002801c8b7300142e545ab800a233a2d3c00511d1167e0028e8c8b3b001473e459b800a52a22cac00528e9161600292f08b07001472f457b800a45722bbc005195515c6002897a8adb00144884561800a2dd22abc00514e9152e0028c3488c300142304549800a35322a0c0051a4914ee0028d228a7300145fa4537800a310a29ac005193514ce0028c948a630014644452f800a32c2293c005196514560028cb48a27001467e4511800a344a285c005159913e60028ca489ef001466a44f3800a308a275c0051a6d13a60028d3889cf001469d44dd800a2f2226ac0051a09134e0028d1a89a3001466e44cf800a3502266c0051a8513260028d44898f001455b44c5800a2b0a258c005153512b60028a88894f001456e44a1800a339a24ac0051995124e0028cbe891300144ad4485800a2e12240c00518c511f60028c6a88f700146394471800a3142234c00518f5118e0028c7c88bf001463f4459800a2e4a22bc00517a510fe0028a5e887300145d04429800a2f02213c00517a1109600288e6884700145ac4409800a2c4a1e7c00516010eae0028aee87470014523438f800a2c821c2c005165d0dee0028b6086f300145b1436b800a2d421b4c005168d0d760028b3a86af00145af434f800a30621a3c00518550cf60028c04866b00146194329800a2b7a192c0051a110c7e0028ce8862f00145704315800a349a184c0051aa10bf60028d4e85f7001461b42f7800a2f52166c0051a150b2600289be858f001467a42c1800a341a156c00518b109c60028c0e845f00145d6420d8bca1d8a0e7c51b103d04fe11f92650b0e07ea06dc20f294644ba04bc005012e15146734097812e036c66c4097800a025c6708ce702da048c55740db800a339c28f809719c205b45578107039e036c901820d1bd2101409f8cce81b7001404b8ce702da036c08381cf155e147c670822f1bfe38047d38e03027e333c28384050b5613bc07b856e845f00140838aaf19ce147c67091d5027637ac6f38de901f604fc9248cce841b480c0668fa700ea11420e7d005045e3f4204bc0db1986025c66c81cf199e0e3422d90c6839f00140e78ce7012e45d20e7c00519ce336408380db198613fc0b68aaf0136039c49887910f2a1e2c40a81cf015e02ac1068463276a11e47e883d31e2d08360028ce70a3a368c677812d142e3232096c6cb0259073e66c809b199e116c267409799b20014673851d01b6330c0839275039e00d413882a71bce3f447b38fad1f62083410f9511263210b42bf8ba5001e025c235860f01663c5c1dd85af04490a9e3ab8049124509c607392a7008a10bc9198a0b0b1646f47ea8fd107ae3c5a106c215047e2e9206dc00519ce0834257827102da2abc15380db024232341d882ad246a1d1a06dc00519ce08340b68aaf01b633bc156c4af0e6e14741d8871110fe1df444b8e2d23f90a9e0028ce7041a12bc138850702da2abc08c80db19de0a9c09781370ade241c4db42a7800a33640838ce7095e2d2c7df40db81b6479a138c27119b2041c002820d19ce12bc7df4271800a339c10684af04e20ec46e2940d08da03948de83f684e300140888ccf19ce08342579209232e4934045804707fe224c30f8587066e3772106c00519ce083466c8ce104b7048c08394cf05d6571209fc10709fe119428c813e845f480c8ea41cf800a339c283884f0716333c1e183a3254e4614a88803f047e2e940528f891e1a0f5c0e7422d8b0e) (q (ReplayFast.packedGroup 6 0x22f4040404381e6010c1878297021a008406e809912c61ecc0b480551be905a60b7801d034a04fc30f819902d205e20ccc61f0b36050a0b4c0e702d105e622b947b085105a6082810b132104fe231848510da1202021c04302de00740b5862306b603cc17082e30382099413181190dae0c643d38703005201440a789bb0cd2271c09f80e71c6e04140bc414f895a479c22f413f8cd20b3c49a8457285a1212079c003066205bc00e816901fe03cc4ae891d04da04fc131814f0cd24aa495781791c6e00ec8cb413f81e625740e5816b02d21cec48e816f003a0a44198835b081a24944f987450c66011c0f7821c81e705a407f816f003a05ac00180f305ba04fc22b843f01b20f6417b87390c5610a20a7c1c103960a441598d65046103ce0b4816f003a05ac148833106b64ac407981990e5206c494991d51076059c159807504ce17d43a286ed0dd605f42cc814e83631ca400e86bf0e890666148816b02d205bc00e94011cee47520b4c331052206644ec816f003a05a20ccc33105220ad43bf831302de00740b5800306b6257448e826d03964fdc45982bb236611fc1868263124a1d120bcc0d906f5053e1fd85fc827f0a446ac814f027d05a614894ea829f0a446ac891d02de00740b58331029e0e8c30188d1083603fc4ec93c70d7a1d120a7c291123a0cc40a789d901fe19d20a7c2911ab205bc00e80a70e8a26940a784cf08460a0496a414f824612e47fc413f923a05bc00e816b06f60ca4140813f06121ce44d28549014e13342e381231fe104fe34c871d06a2360c3a288870d7e1e8c41c84cc826b50ec274412b800a0ca2093c61f0b3642a2068c5e5041a0e8404740cf9dfa32ea04ac3a12a220252062c10708f9030630188430e1d02a630888528013425c85283d1215d0016004816b04de00142dc8438801309bc4a8826f000a00242b0816b0ce6375c3ef87931aba10a2002c005024e09bc0b580090256125423886011ce500160b5801d024e1a94093800904de03041378009024e03141a0800504de14146eb8dc90fbe17e43c981352a8e026c0688125138900160028127001209bc0b580a9064603140608341111e0c540de84d2818b09f4060c5eb019d02a619e8495063e15d42684093866e08fc0f2823a800b09bc0498009015209bc0048127012604ac28280c50b06030400480c5109a024c2c1826f0646049c0b59155000a4c542f586010a6a3a741b440c581260d943818127001209bc062812b026a204410884ca8257141406785eb0c0209f425040c58126002413780a98bf2033a049c127001209bc0b5801d092a180409580a901260aa4932858f083603fc082867f08e1024e1b2801d029e14c4426813f046e08cc2c992651c6a024c3a786990d721344574886f0f9e05a40cf8293224203141c285a5245a3d0a0b4c33d06fa11c209fc84d003a05a409f809303f104fe0b4884d003a04fc03c832f1aea13da0b4c84d0a62125419e801d070a00140d88f7502d249941168591208a107c0ef416981260e22054c12b02d6002400e80a9015a08e42a9884d02d2024c1c481f9070905a611c8127003a05ac004833d045a039c0fd85e1070904ae0b5812b04de049c245412b847e09bc0b58127092a18040048168824f09bc0b5812b024e05e20b4c33d08360414238915505d20e140028531109a05a2093c52d024e0f7c27b41798012034429587bf07c904ae004826f019e17e4068852b07c9033e28283230e1e106c067887b01fe1dac20b87d911e214e44e083ce824f03441f240cf8a0a0c8c387841b10f604143b5841704d100260cc812b02f209bc0048505019e0c5427086011ce6117a067c12b068a09bc0bc81990a0a36946c984e108f900266a98361041e3a040398e750c6a09742958323019e007405883e511d600242d385f9024e0d14278870f0a8e21e423e837325d90666095860702f20bdc1a28d93085104ae0bc816b063e04ac298834b0c0e10e473a8361041e3a042dd826f065e141437d8d5304ba18bc9f08073082611c40cc800909171ed424a44138516122c6f0412b82d6181c21c8361041e3a0413780cf296e072c2688d530256258c02a841308e2143427b460784de180c0bc86070a0a106c9898345020e139a303c26f02d616e6415887906e6357427b417984de05ac0bc44a1a94e12020bcc01d1c4a1c7c994859b02f212542dc86b282f3166c28294b310f61dac30387bb02f109be0b5801d094219f406786df0b4a0c848c386e104dd1b7e33e8361019e05ac00e84a10612354c08c83210dbe0a0c142845706f639d410789b30c463a0429381af126e500c23184c109c11b7e0b5801d09420c8418483450dbd19f60b5801d09420c842a583410cfa1b7e1b787df0f261b7a370c1190d3206bc16e93970a4d1b7e97684e88b2b0cd499684f289c3354c1b0820f1d0201cc12e817b0012138404d85952ad90f96058869101d240841f285ca8d4335743cd887b065e4cb47098ccc805f0cbc350802e82ab2a9c0aa8cda8dbb2a9466892d926a9028e3b480a28dab1ccc76244778c524d548f392e908ee2202017c51b0dfa00ba367c5e90bc50e6666b8399199918f68e7863d2176191c85b463da39e18f432090b48c7b18f48e746c98be610f2360c3cb1eb907ae81181eb1eb63ca2358c17f05c11a96250849509ee) (ReplayFast.packedGroup 6 0x1cf466140cf800e00dc0638aa306a2124c0178929197500de0b7801d064a033c00384c7006e084400e83250e720b3428d88cb0a2500de1648007098e0074192803704e206b41668739019f08e49968512818f037c0638733019d037e00380df023e04bc6f2887b0ed6105c74d8a6c825f04bc00380df181a3bd413e8224823f037c608827d000e072408f412f864204bc1a0827d06de1f7c3c980c71646402c680412f800e037c0638a6d11523042067c0cf01be304c13e83710fbe1e4c11b411f82e6340206fc137023e037c05d80c7025e1484399871119f104de06f86ab023d04be06780df06863a8a06fc0cf01be225406340df823e031c06f812f0e662aea097c0c70e2a0cfc1118210823f047c067812f17622af41078343026e343c1618cfb0416087462e88d7013644845a085e3050a0694834421d8686033c09b8d0f0586203c67d420b8e7a031a09bc343019e04dc6cc8c5c826f0cdc261412f818e1ccc0979329175d04be08f9329018e087452b40df9aa6037c31b9341230d033e067812f026e082c0518ba8841704dc190820b21fa0842105c20b026e0c841a28f6b07d9082e19081370a36153c09780a3181904be0678007018e141c202812f14ae02e423980b115762c8c3ef841714da082c3bb412f8f4a031a067c3450f760d9c06780c7068a4f443ee8007167a04ba103c229045600ac1038cb6826f031c0b68345025f364c55a411f82da031e00e83250646001c263826d0a2609bc08f82cd1c66001c2638343003a0c9401a84fd1c8a0ab41438b4912e204bc09b85bb262608bc063805506064aaa143c4c7068653d411c426f84220cfc337411f800a00741928323098e047c136cec309a9047e263851b003a0c941a2832305920db4480868528061f743ef811b023e188c2d190fb0f2643fc6b480b71fb617fc1634239858208e40b78cc0847308e467f8a11157108e60b682c0846f4bb468142318d3a08c47e583d71f9908c61ea83d31fa5056e6ca815b0a36146463c40c5820a0312112c1731a02223c678421d86860c8c112821d06dd089605d87df0f2643fc3b78de515d2026c5868ba8843b02ec1428aeb04fa2db41918b1f0422087447784e31761087610e822392a2295c11187df082e23c45368779147d088e87f8de516462aca10ec21d0fbe3a6a10ec343064643fc6f28ec3163a33ca108c211190614cc0b68a930686364c649421182de14ca0f4cc831982214455141e5998232f49968cc2839b05b4002409d85220d4c04e41cb8bd6152a0e1c3310efd06b6282811d08ed069e28188130f26402c083846505e210620d2c5c70b922ae467b80a31a1906661978a1c8297382c27440f386921f4c101946a818f015407740bfaa2608943608f54812302440f48b6480a305bc01b4043833621ca01bc0bf041e010c3638333006e0d54069826700a20b4a05fc0c7035a052c01b8699017e0eac1bc832f0a0a05ac301870f14420e8a05fc16b01e600dc0d681990dd6070c16e81cb0d7e031c0a58377034a38dc07280e7017e07bc1438061034e392c83482d30c82098c83641a78502192c0e682f6834b00740d392c31fbe08740a14199818e03ae00e8744818f00dc39587290d961aec38181ad029603cc1aa837701d60664107913b1cb6031c1694199803a066410881a7034a079410ed4db0b35084600e81991c6e0bb414386570b8e077e8348645216d03ae00e929f0b0e515c075906b2176191485440eb83a25104075848483a3180c21341ad8932070400e803701e607443a28af30dd61bb40ff81f9035a039c6db80090876179a0c3c6eb0e89052e00e818706f603cc23180370d3205ac194936b06121b2c26681230295061e00e80f308c600dc0828187042207440ef845683a300dc1aa8333041e1d8489d80e30b6e45146da81d124c9084601481cb1166077c22b8333041e0b4a0efc1d90436069c95e92c323c606940f28f6504463eba0c3c0f3003a118c08281df0422115c0c38faa842300dc0e58333041e08ec36382d301ce272c72541df803a077c22b8333041b083c44d41df81e60074231810503b2086c0ef41ed8a1200720f4c70901222d4c33b8b14806f00dc079816b02de00740f484ad03da4bbc24241ed88c603ac0e6918708bd07a60b7801d02d600dc07992ef03d107360e68ae883d3041446481df287a1e443cd887b225220ac21f8427289a1ce417b41df86f6115c14094d92b5d042e08593fa8363199c14d813a82d310fc8f382f681d7180c231403781d6010c1bb803680af141c202805680870d6c985403782de007407580f30086003c0b480370c3e06c40e0814f03be166c0f2d06b216a07a40f69029007a3d120efc14f0c3e04fc95792bd0b3640a485e81870546106c22b41b186b603ac406414f86f60eac436836881d7098c93840378086003c2b781ef02d203cc1ad87a7029e1ecca6d87b306b6099c3d3841102de007407980e900760a64045803f227e0b3c0cc80eb0b9227f483490991efe3f0481384750546087c01b419986f60eaca058408829f010c007856f02d205bc00e816b0c4603cc072826505ca04640cc81f7036210ec088839d073e57242b2869503860284735814e836307dc2fc913f2112070c026868706f50666a6d8db703fe05e689f843a82d30d6c10786c700aa1e9c897823b1b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee19786fb0afa20aa03dd06520d6191c834405b80b601ec5354159a4e245ec17082ff1c1103f600e832901fa0e8c077861701360c1426240fd803a0ca407e85c70e86142a07ec739094d03de2d8882480a7141c21e404b809616641d48029009635fc93a80530b3212ac07483e100ee112c2b784350c7a03dc224922281ef03dc07d803081eb11bc15f405380521664025844b1afe49d4427805301ea0f842558077088a032401080f7006103d6218844d0c79014e4278029009635fc93a83e1089603d422680530862125c83340f5809601dc6ad40958936127c2bf408f9e6a3ce43208f3a80a703ec222404daa6e408a01ec089010a0082018c9751ff1005e04783ff000d002600480ad002e065c11f8713003a00240568017067607b42a2803d00920224239816d032e08fc12189ad0e66025402982bb29d20f0c2e885790e7a05bc0268031136209f46c44053876251fc0fe8e690c7647a4203404d83da0cec239803d012a0f0c00480ad002e065c024801d0a8a02240b682bb29d25514018864d009900c678b8f671fae3e9c7d680530061013600e8009015a05b419d8017032e26b423980890a8a00f402482bb29d208fc2e885790e6605bc4d888d90daa09f44f48158807b002405680170676065c11d8089009a3a4c088403b9fde40143229008802f007400480ad002e1b6c01e823f0c2603f401d804901e903f600e816f01fa15148338fbf13620a1432940fd801202b400e80170db63b0401ec03d0346012c07ac54502f6001c2f1808e802f0cec00480f5002e11cc00e816d02de1ccc06180fc82f70ffc8a485dc81fb34f466b86a301462b3a07ac0ad02f644bc107944f0eed005e00e873d0012005c0238473109e0074056816d02de1a8c0838fbb1f7a107c7b240c38e7a007200bc01d001202b4399823f0bf211cc0b6816f020e077c39e86a316622ab46038ced002e064432c851b03c6017e22d8006802f337c07a8aac8013007400b80fd01d206fc39e81e500120234061805e83bf1b546c940c38aaa0ecc2f483f480bf007428f81bf0e7a1ccc0f6801701fa03a4004808d04ba0c0c0f2833b0e02017c38d8613018617a427783f50886060e0c181df214d060e0c181e920c9060e32686432155017e181833b0e021c4c11f8125053a165c81986831605002607e805f0011030e8e480c300d611bc0104009837e001c0f2800882b700240034159820a2faa061c159057e030a07ec01d0e7a039400e82a5002e0c0c0f281ed0e0203f4063844508da056c2a283fe82b7001c25d808e81fb00742a280fd02b616cc072801703ca0fdc4cb85e281fb03f400e851f02b616cc22784e50b6211cc07280cd03ca07b419d81bf07ee128c00381112702060c38d85010bf2116c8698f59079222ba0dfc5450039056e00b8e4f003a0394152830303ca07b419d87011406176c2378445245103f607282a5002e0c0c0f2801d0a3e07b419d8701089a111c06384ef1c9e16bc2378a0281eb0644a6740d188423c2200bc0e3002d017e00e873d03da0f6c0684017837e007419d80170e7a234c04d81e504ba05b4073854501ea119c108821d07fe45fc1da802101fa017c0ca840b1cc6386207ec1ed07b6170c239801d06761cf439988d30cd205bc349865f0cc203f408c813d13fe081c0ad86a304161b745ff420b863a364c62f415b840e056c46b89b0840f0bac0c88ec52b8a2a9a0adc8d70d3e140c0ad41bf803a07b400b81e50a3e097438080e301ce03d4108821d076a1b1c01080f709de102c276811081eb007439e81ed000e081c1ed81be802f039c00e873d002e17e4013861303ca09740f68701044608741da802101ee03d4222820a8447038c103c00701a206fa02ac5af121d005e00e81e50c261cf400b82a500aa081c1da821c840f001c06880e7037f151404740d1a032243c2ed4017803a11cc30987330e7a1c4c11a833b002e03440df89690446001c25d80e701c6081a111c01d07660876073922881a303440738466837f0a6ca4481bf05b61b4a0c1c007046221ac47140d1939a001c07380e30a8a023c06890190536060a108c3b3257e16bc063420b803a184c39e87130a8a0ffc2f48ddb0221081e047886b2032114a0f2c47303ca184c1d441e98c8241b20f2c33b003a11cc94a88d2834b002c00786ac82bb139423682ab004104de47d9264825f51042a5411f820a041c5c040918c42194c0488fc68237044431085ab018a3f1a06fc4bf0c4204442d580c51fad02fe1fe80bf000d033e34d8f7b083a3df2063c3f90c1a001a02cc38d000d00de28d862926aa156c13b88850f8a0be2008c35d1bad001e06380370926001c6628737006e031c0f280c7006e124c00387331989001e06380370926001c0b68aa2800f001c0088238800f00dc0638cbd0a36001c10880591196330a02cc037018e1cf4249401182ba031c01b80070db607a2003c0c7006e033c0f28037018e001c55183510a36263406f8cbb197a00443c8879721f643dc3e0941b1ad24d4c4b787230232016408d80b70c462ff434c89ff22662e64593832b014a181414082071ae9004601b80c7000e2a8c06f8cbb197a041c28d8dd9143224c45cc801101362ff44b7862911064ba43c580b729a9037e01b80c7000e2a8c2498473167a2e6427d8cbc819f00dc0638493019e) (ReplayFast.packedGroup 6 0xa9628d8942850f0ebc06585e284730d2437740f381e61e420b5c3cf0a7209a417d816b268a155a0bec21302fa49c20d3c4b1122612b20a3c0630549045e07480c7072e18f2019c4ff020e119428b812306a2158cad181171b221e7c3d086a70f26204c3c5881d126211e40a38487034e16040198239050e1d7c33c407f86a201fa16bc5ab09720b5a175c3a3071e382c1b542e9a2f255e212ad0a920d6095432690b484ab426c854825507e642c212ac2350886428a126c433072106660cc824d21be08d4873424d84de08dc86b4199a1a2431412190ca8197175c2ea9207019642920b9c1d10a9103468638f590472434a065c5d70b1a162c2c385890baa032c068843b2b52026c0b986b30c06192c0e884290ce212fc84741738b0e03442c581b481a3032c2eb805f0baa034429d81730c06192c5dc8e4f013605b4282832f158a06646668fe12a8d06662ea80d10bae017c0b7853a82e717542eb805f01a2032c2c3817303322ee20b9c05f0a7605bc02f853b199a0a0c12a40d181961c242ea80d10e9e034406585d700be161c0b9824d01be017c384825505060c3212ac545211909360b980cb033320fc727417381a2032c38485d700be1634301864b01be05b418682550331037e1268b9a81a3032c2eb805f0b1a161c2c4816f01a21674199823d28823a4c24040d1883603fc08282b70901032e2eb805f0196034400e854081a305bc06840cb81a2175c2c6858b0b0e16242ea816f2b52073400e865b06520cac94e84db09d2037c70583310e8a032c29340d18bae017c2c6858b0b0e034400e8005012e1504194843b2b524a741a1809b08ae13c44c493d081a3175c02f858d0b16161c0da81cd01a205cc04b800905d22e6a0b9c1b502e6002412682e98a8a0ba410a4173958e0d0c0b940d18b0e162c0da85d700be163432582eb0506093472780e701a10bae04b80091736151410a82eb01ce3d7a174c54501ce0ba218cc283131d0c4e59e8d3482e705cc68b430d9dbe025a182ced504623ba210cc90704310bc61788f5e85f312d41fb42f184da436a176c0d31ba1034606890a8813f027c52a42eb84e2433a068cf4504e2426a067c69b01a2033a006c00d012d0ba683b908304e23cda14fd0fb053d0b7619b855085b73af4432429f8a96538426641258b2a152a060c27701810486002801d031a167c09084b1018a004408380d9083619a42fc86010c06131421f80b10f0640b41d185571b8e3b22090c121024a041c27c41258242001400e818d0b3e031420d860308b217e4300853501620494ad480d90cd215c419b902d0342090429c8213035a1454292821d0c5a19720c6c3290242149a041c83f01dd00ae6fd8849000606540ec800504360a7c00e83290a4e152c090802b0e721b64184402b8bb63f7478d802b031a020a095d18b1e3d031600e811b003a031416d812b08c614dc6ae8791000a43ec25691b903be169a095c0c5003a0b6ca3d8527064e402c3c881df21f60c248dc812a85b713a427c847d0a0a106c145822b0bf2180430181850a2256a421442d78c4203140888fd685a7081413b875c81eb147487d8c151ad10246088809081bb037402b80f50ef904be19a812f04d10b3e02882cd839a05c2164c44723310a4e404829284ab3bd499482d6849b09343ef879325da2eca126c865039a2962124c255059209341248fea85933e441258f9484ab3f947fa82551f250b1e6df92771ac2455a130c0b702be1f1c13042c386ae0de4428838e85830ad49da8e8481973a4c94d40118a160b0416182c7159e007c52d8011150a142c0b78aa701961ccc56842c78e6e142a00fc50b003e1cdc0048ad100222a14a208ace803f2b4c163850a8023142c16082c915a2004400f8ad312a2296c0ca93291dca153453842c98a1605bc55382c30e66142a008c50b059a1ccc0088a5b15a20b244a88aa6859b142c16082c3803e2b4a008c50b00120044538932902de2b4c1618aa6802300245688a4304f60b240088aa6858f0b1c16042c982de142a160c16f154d007e1638a5b068a142c161828327a21c0428487bb0fba1f8c55f90f70ece007c0618ace803f1014285851f0e3a007c56580d5141615bc6e785f9059208bc32882c10c5229c2164c251129238ac2578e6901ca51fa163c00905872b4428283452626296c1638a71041e0b0c1428a430592283c55f42c9816244846cc8a8485870c8c1a2850b05860dba163c3450a1609f420b82c3911e394c55f42c181a637446e7862326790a3e31d80a8851b0cac9ac419383260a341478402823b001400e84e90852142c273850502390ab66bb856d05ee11dc21f42ab89920c5ca7082fa855300243a342a5a40209d20ddc1bb0f6e1fec13a42a38b1640620a0c51f02810a7619b8240853740ec82f81db211d020e1e1808285270f0c230428787860e5213ac3c30759001e2e4800684e30f4c003426f87a2001a136c3cd000d090e1e5800684730f240034237878e001a11ac3c5000d08c61eb8006845f1714003422b864e50ca114c33713e108961af86b0825b149409641878e52061a111c331056105262da8148843b159c13a421183da13b2105c49d0cc5081e399801c83d307b4aae41e583362c0a0f1cad719be2f2c6a4891b17961eec68e41df8e6e06fe00281a38e7205c20cbc0e511c1)) (q (ReplayFast.packedGroup 6 0x401c31f900881f3007407c8745034f249430440f9800a04f425e81a6810f042401480bb1b76001400e85e3010e076c09e80f922d618243a283590a4a4a7c2c480c506620ae20edc0290176178c1f88293021236ec10f95ab003a166c0908fe91fc6076c0a7421f805202ec2f183f307e20fac1498109003a087c2cd81211fe5087e0028e4713ca12942cf8fee821300a405d8dbb021205b42f183eb07e60b34002801d00a22824097866d202a01840ee81b71c5212a20eec1231fdd06de21184dd036e11ea0b6c0cb011a0bca084c0290176001400e87450c120d7c08480cb011a406418f892502d9042605d860900a200740148dbb0bc6029c04583f3025e512433685ab053604220d3c2c5090615da0b6c2e1017b0a5c17740bb8dd602f42e78029019602ec93882cd06a60b841278297004a00f407280e7081d02ee01486f70dd636ec378806720ce02ec002801d0242069c0b6832903ba10fa0b6c1210dee419c00e821f0cb60c94141857b02da0c2210fc0291b761bac37b86f100ce419c05d8121034e077410f841b01fe041415b8484843f1bdc8338121000a18fc0d1816883bb180c10f86b2834f40ac7ec40bb800a0074258852708b20b4c05d853102421ce40b68514817b0b3437580bd0de21ce47258e49005236ec03c81a700a249c4172847f023203dc0e8c25f0455069e014806702423fb2033c00500ce45ac15b80c4817b19b416680291b76007439c80bd250e40a40d38587227e186c14085f126ca158205ec0291b7602f42fc864b05fa076c82740bd8cda00740d3828103b6158482a83550b0e02f20d3c005003a0dec1d183cf06f214fc5a1415982860dea087ce93056e1ebc6c040bd8caa44fc44e80bc81e7001409e80db8b3e3fb2014c2cd003a00a41ba815900a2048406d80f30e720c22079c02906ea0564028812101b6043c00287390a2a1bdc378837701e6117c00182f70c06106c07f88cd056a00c472b826681e70cbc37d828b01e650f2087c0050e720c5a06dc005003a05b40d3843f066644ec3b0810f01c6036a0d3c005003a0ca430181dd0d6505b629f91e682b300a40b687390dd60b9408c80f7034e2574115837505c2041420d85f903a2056495e41d183ee061414481d084570014256845f0db209a207bc005003a03dc19441d1820a1414115417789e651ec134416d80521ce40148005024e1bdc0bb81a7030a0ab40b641a783ee0a940a14177824e04840d38177030a07dc1528256834f049c0028ebf0f3e069c2ab941b05f5069e093931f08ba050a0b1c0050b0a058c0af941b0a1e02dc1f2831482ef14140028121034e05dc28d86d904ea09a20bbc5151226117a0a1c005074610940a183ce82db155c17d85390ac253448dc4143835a0de2093c005003a0ca40c680f786121b642a5402986ea05dc00e80a1019607dc07b80eb2a1e00a40ca83311ca225743b1925102fe1cac098840b08aa43bc071921b07ce10ec83390b30c8a049a098c5f90be2009c94d402981ee05dc05080eb2a1e032c098833300520e1c1f785f705aa17e40138efa805304c419980f702ee02840fb80eb2a1e00a406582df05ca0bcc515830f0082050a098c0f702ee02840fb80eb2a1e032c9b4816d02620b7c17282f31456050e33292510e5600c41f390ee8263001473782ba81ef00743a280c502ee02840fb8005003a065407b83290cb6149c195814a81ef05dc05081f7032a0014098932d01ee0042098c1d10836041c27540f782ee02840fb8195265a03dc301842881ef4cb40bb80a103ee065400e8ae90d6621bc04d90fb01ee195409889a7016e08e427c40f7883603fc359809b0a0a0cc42e18005028604f4292828701ee19a431840f78286001415a8b9701f10286002801d06f60e8c1ab944108120cc405382c3024203dc42485890b0e503c050868681ef0d5c1c78005235203dc9fe8423027a359a0bbc005003a076415283750e8a163494f80f70a4a0cd42cf813d02ed0cd600280a705ca0aeca294325803a196c13b854a85fb00741bd86010c060da4ad483aa85a7116413b8538854b0e9473d41cb803a072a149c01d27cd09d67568943069a14e212bc00507460e3c1bc82a50811093e35b948c808f0074023809684331e0c2fc808283f70bf499684e6821b0d9c16640478836041423840418f5e043402380410ba10426204836b0dae04247d8416d83ee07fc023936882ab0a4c13a408f89ee05b40088155049e023c66d415589ee05b4008815519a6086466d892903f6336210cc4f702da023a0aac4f702da023c27b850724c617e4013816d0022336c1a889290cb2336401a80090e7a08645ce8cd7180208bc13b8154849f13dc4948cd90e021014283851f01c648bc31191e70246334c06a839083f700441a884f70e7a4ebc66b41dd81361dda059c84f047e1644932408f864a0cd4344808f180213dc3998cd90a421c0c00880b10d5202e42028907060615fc591879f29c202cc669408f866a300427b873319b21cdc5ce882b05a635dc102827710de026c05281850f86331c9319173120e2274844824f1ba212ac90d80b7011e095c0d781dd03f62caa19ac4f70e663364994871f173a21b466343258a8613da191c46510410a3e8fb828e85e70c7c17985da863f178c0659138860b0c146b840a9815207a2017c351005d) (q (ReplayFast.packedGroup 6 0xde00a86431ff500ae12e8000805303947a140038002000c1664001802a00a42fc801d0b3618f43118001059e1c7c002812102d2180c0204029805200743a2802b009a00dc00080d301d2001400e82cf02e20d543f583770c3650149f8890709b2043c0624037803a013444e8655005600a40138001015e011c16782cd06aa0cc401b809901a609ac917845322b601dc57b9357011a03c402140378c46039c01b404d80560134023c001021a011c027c051018901360008029002a18f431180370132009c069800502e20a6407383550662498c21d84d910ce01ac255926b15ea16647494037800a00743bb809b02e21acc0288329031a00da015c02900020054002801d0c3e00ac028863d0c460484026877701361acc020404d80520014000802b06aa007402680150c3e18f43118051024205a419880e7269a24d4027814f050241aa027c0150c7a18d40138161011a021457a8af704c60ba40fc8199033a0f0435a8080809b005400e861f0c7a188c014800100560144002801d027e0484082841b00830ca401bd1e7061100ae00e874a8053000400a801d0c6e1c7c30f863c800300740008125000200ac00a801d04ee00a401b92d50a9100de014802b065600040028037094e505c0084037805620ac43787c3005235dc0c4818b02ea180c13b832b002a0d340bd93430836189431380ff03264b540c282cd0002195c0e1852e8053001416680010056007401b8549094e013407f8105005211a201bc02b04ee0b3400a8005006e35dc0c28041009e0e8c0468200809f180ca20932d083603fc014847c8083000400a804e806f00dc01582770002005400e837b0082013e11784bf2115010600e8005065200ac13b82050656005404681ff040206bc0c280410bf2227445e822712920a7c3de4041800a0074194834d04ee081400a863d0c4613a412c8ec70ad100de0158277002a00742cd861f029e424c117808d006e22c42a04037805600546238d7680030b340158005003a00dc2ab854b0e720bec1968603000100de39c802b0656001400e803706520c5c30185051aee030420d8185096203fc08281c3095900de015832b006e180c20d8107023900de00e8127061203dc1a98123006e1afc266402b8ac2001421f856d003a115c23b82f7003a115c0ef8427265a10a2014c34d02f635dc14481850445005600a8041018900561668041005200540f881f30b6a0014198812b00f2000c8b6804f005603bc10c809b131501e6014801503e200140208331025604847f68015019600a42da81f1066202841598295004a3a4c03c80ff00820484002801d010e106c2fc86030b3618fc8f9868f02d1028603c80ff0cd20364043c65b0656010400e8527000a052c1944079805200540f8800500820cc409581f30196007411182b700c247c2026c01d0a9205cc20d4041805200540f88005003a07040e3804105220b3419881c3056603fc33486f101b20ca4026832500f2475425c81dd099901e600e8041059a005401481f1038603fc1488331056619a406c81c10a96013432d88b10a824ae44d28e33249a48240bc404d803a005401481c100820b340f881c301fe0a4419882b30cd203642a5800506520d3495c85b524ba0d4c0e380cb033606bc363847f03ca080c361916f0e7604649048e330c4609844d34041859a007408d801506a600a40e085b50196066c0f98005003a1bdc3758739009a0ca4231830901ee152c1938037023225d422b82cb05c60c3c020404d800a0134033c4ad28f60042026c0150e721bc401481c102ee005401481f1003a0134772888126aa169a026c0050b0a0ab40ba81ad05ee117c13b817b054241ba00ac0290b6a0b3400a804d00a2074c7688067022616d4768806900c1019e375891c809b005416680290b6a00149668e6722a207541aa800b00e6013480f80670dee1bac39c84a90b3e03cc8128ffd0c7e08840b44067803a161c3f5861a80c31bdc018404d805216d40ea800b1cce4b34166801d0666000c8e68df528ae02c41164015805200743a28015259a4ca403080290b6a00540ea807322a22664166801d0e8a0d642ee858b2542052400280a12b5a166c4f2804d1cc2192c06d4061805216d400a8e67259a0b3400e917f02924b5c18783010566046a00ac01d0e8a00a42da803b02920b340028051014e369c0e988f31da204bc033866d202a018400a8e33036e048c7f64015801600543968b970d2202d2033c0290b6a0b340288ed1003a1d141ac92a102920ccc11e830f00ce061c1714067859a029c00e87451c660b5a01dc5e30196176a014c2cd010e00a40728761017a02ec073803b00f208fc39c86f11cd208a4033816b0242092203cc087005203943b08333017a02ec03c806501d60c3c39c86f1024e0ad407f812124cd03ae043802901ce0ccc12085cd01ca1d8405d87391cd2114a05ec0bb0052039c04382cd06660d4c375927122f6019411d40bb810e00a40738e4f01ca1b3c01dc0050076068c01d802903ea032c043807901760b3419980e7041a049c09080ef03a102ee002817d02e20ccc49d403b803a1d140658029011a176c2d7855f063e00140d384bd007605b405e8224807700142cf813d0075021e0148005003a02ec0848087019602342ed831f0b5e16cc32a80f901d6069c2cf813d097a) (ReplayFast.packedGroup 6 0xc202ac01f089a000c84190e50c7e438c2c88055074e551202ac0e300e207bc0e6800321c63b641c588af2632025415d401f803e09b4852401fa1a6015417880e320fe02fc00f80690113077c02f401f803e01a632290dc80bf1ddc7344055817e038c2fc8003010a4612001c05501fa039c0728f991f3e001432580031f4501560ad906701fa015401d802b03be030c08190a5039a039c00280031126085411f8a5917762ef45cd86450c9614142484055816e015202cd13f010d007e2d7803a8007007c0018587009e497c30e80090c31007e07b8015022615cc2aa85910b26005c03583c10056007c02f80690fda438406f8059045e2f0a034c0f70226164400a810c80bf005400b80e501ce00ac10d800904ba1d1ca28805f10b201a408d80ef04de415c044907681df433481b8fa1083e23e2044c26f0b4240f47ce40699f0e43848418f9f0726416202fd16d00d202240ae812c803f005407b81130b22005c0e6802b0aaa01ac1e081df0186047430f85f9003e017c083841b158e34b404b81051141007e00f805f1a3203bc68b411d802a429208dcf8504de3e2208bc097174621b4666411381ee00540899511002d044e03580e5008e0f0408980090c3a159c70341138c3249946e640f7809e014400a80350b66161c92e927b0076030c30f8619045a17bc27a80f701ca37da07bc4f51bee0ef43d684ef093600c40718dcb0221000e00a80f7141a000a02cc059218d034606881131e9e08d47aa411381a209b413890c0821f1b44a76410da12e09bc8574109876251fc0fe8e3081df0cbc2828ae9003603bc4374105a1ee4d4c077c62301dd04060ff804b040103f6852909704e23d0207cc64521d503de07b90c72182090c86640f781ee434c11b90e081ef08d413790d8800306d400040f586260002079c2f9000103c6163800081df03d400040dd81ba0002076c141000103ae0f1800080a7014c00040db834a000206cd1b70001015e02b8000818b196400040c18d52000205cc0b9000102f615380008177119c00040b592460002057cb230001029e469800081431df4000409d90fe000204ccb3d0001021e6e88000810b373c00040838e82000203dc51d000101e6257800080cf148400040518a860002027c53d000101362838000808f1ec400487b8808700042dd85070cf61b24012404181ce005a01ec2ed000100de000840501a637448db85af07ce1bdc01d402b82de0002014c0010efa37441f180e322e900761d883f48033180455240158a8a0002003c5870ab900168ba8000800700042a280be800300041668003009d0006001801d000205dc2a540018002001400e8329000e0c249aa88810f26000c09a846280030004001800500cd000600380030002086c00a8007287a51ec3c890f726aa139a00ac48908ee117a003c003037e007408d4003859a00ac00c80030002005400e800705220d4c8b78a090e8a1bb43738ddb244a23cc05f40078032000c0908127000e00dc0148ae9226a0102003c0070006001400e879f0f4643fc44389590bf60d3c9aa83148053006400181270002048401b8083028600ac6e3802928360bec0a28050806f001c0018001000a17e40e5860102c61312015c0190006000400a8119006e03dc0a18ebf11021e7c020802b2692071401e402b800e00ac0008337003a0a444f982dd0c6619aa020c00501da506c155403d8002010c0cf8119000603dc75f879f02860054002813d269200a47a1941b01ca0b9c35781fa806f00ac0008337002a06546fd918b007900a6002855707463b242584019806e04640148005000203f40038003002a007400c934903061ca40208f43079e0dec1b4834d1d7e18043cf86b31146057a020c00101ce03941818043008e005403d800523d20b9c0c1813d0e06001c00188911c2e123c930804d04aa09ec0e54019806e00a41ac8005000600540208e33057618f4148800700020cdc00e85f90262009c30c801902010106396872906c500de01483590006005401b80e301ce01048b78a090e5223cc08b404182423fdc7f6864d0081014613d8fe4806f0004181802906b2001c00e80430342067c028801924ca0a440908fed006e3ffa028c001008606841ac83370482084c0a6801502423fb47fd86491ff9011e00081a1000e005400e92650305010e0038001066e007411f85d102023772014c739000e000400a801d1bf6039c6e5844122a9001e015800300020cdc00a801d0162001c0ca9155059a37ec01e8dcb2316185c3f4891d024e4eec39c94f8800f0b34001801d00861ce40ac8043008e000c003834d06a20bea003c043008e1014000801500a2172c00385230d6a183c1dd928b08a209140144007800e000c00a801d00f212dc0d5854a80a3010c02380010162000c5cb805100f2049c07b8119013901e6139800300023afc440879f107213244b7834680a3005471583b1096603941fe40478006000400a8005003a0ca407e8557062e3afc2c28629110203b439086990022041c20d80d90bf219a437c85ca808700743a280430006468400080b106060cdc00a852906b2011c02683891e860684072868f07ca08cc72c404d800a00741bd832f05d5011e00a818280870004058830300060cdc00a801d05220d4c3a28efb0a520d8c394817f0c2a18f2020c0151ff5)))) (q (q (ReplayFast.packedGroup 6 0x3404e8021039a04ec07d800d007202fc02680e30252028402f92628043018402a800d073a009426b923101f6006e06a80ed0041003603080550086073402a803500aa009426b802b00c2213c2359231039a00ec00d80bf0b16419c0168037001a176401f89b700321d1a006c0bf001a018201bc1e720490036427803d006e003405e403d803202f201bd50b056e0242012c051006e011401e849d00f601b405f80610b1601542de819b039a1eb42778a0523d21b14012403d807a0152022c03700aa0184021c0e9008a281201bc09d017e01842c580550b7a066c105806d006d00ee09e93a901f6135a01ac2bb140900b605f802d006a00ac229804f0c6e1a4400c800d0e8d00d6016803503ae3c3c22980bf00c2162c08e80551e7a3d2402e85a902aa1044325801924ca3d7a016c0bf006a00ec06981d7007e02fc027806103ae038c03987ad005607349d382d100aa17642c58051005a07f402185f3272a006407d874711c2059a016c04f059206c200dc049003600b201fc055014202f4918803d81b6281201dc5b501a63b4201acf3d017e047402a803b1e4a16b4031864502aa3d1c208800d006900ee792811d00aa16b403181470076092c0aa82470c96104485982bd017e015400680191c6204dc7a2403b8b5a018c0dd40378072015a001c015000602342ec80f8800b001402b80d502a215ba01ac1d91e864ab41524017a956336a007c32f0642025a005c07b28220ee40cd8752800f00ec00b800f00160ed4919803b002e003c038808703b200f4420800b076a00d402583bf006e0ef400385991aae00fa025c5910d2d00d62ac9232801f005c01d81d91082003c1d98037007a001c202803900ae00d4237805901e2012a02cc60f017100d62b7801700760764420800f073a008401e80c901d1003e01a801700761014027804d00720164246800e80b3001c0ec803b002e00f4795805b211500f60359268802f01348b980e7007a005400b403d83b2000401d85b32542030c02c403b809a076404e80a1007a00048b9803b1ad6038407992a2807b005401e404b83d63c7421b864d03c100f604e80e5009a00f4050809d03b202fc2c585af2352177c0cd81df073a0374734957a807b05440a988d10bf200040269263008a008420280cc80770274026917301c2031a01cc15104a500de0cd839b0069001e0ec8069007221040ec803900d20004003885f00ae00042c3804d22e601a447985c100ee00f42b785df006e11bc185403983b200ec71b804d00d201dc934917300720fa4020403b80d2012c01d4069813a091405040658686073c001406187ee034202dcf370462420a01dc0011ac20012018c7591b25006600480311b760062018c5af001a00ec030807900b600c4427911680b716bc01d91a90b1602ea018c0650b5e003401d81ed00c201e40e68207001248f40418623019607dc01880e9016e111c03782650f5a363408880a712ea419c18d805b0322479c03a815e806301e40718115006201a40e08dc080d355bc8f4921d027101960f685af001a00ec0308079039a01ec004923d0e0207a4108833922fe17cc0fb8a0b00ca03a4ab784150efe04e401840658ff21dfc6e180ba80c316bc006803b001248f40f6806103d2084419c917f0be602340328015009e0c441588dc3082a37541fb4065802a07a442782af03da073401883f7009e16fc0a8807c80c3002491e8015010604448589067010a192c7de40198b5e003401d8009247a020c1f880e702160252006c0c30032003403081cd0c9d018600c923d00d1006e9da84d6801b005400185d903be006491e86eb002a00ac00d862301a6224400683210d0204cc761906b050a2d7200dc623032200341908681026606e40448bd91a5234b2006c00d012e0cbc2828ae9003621e41b980d680330054001802b03be17642d78623018608b403280b300c218e40e683b1042603f404d8081012e00640c8808b0f221dba045d0fb21ee20e49a98ce28033025c00c86b281033b141908081011629e456c81bd15cd022e1908ec311ae347a040cec512d501d63cf90fb0f261f749dc8a248033006404b4061841e030c00a800300ca02cc11685d901fa1bc437581cd002a000c2e985d901020444a2b806105fe01d40d882be8103038c05686f10dd6083c00a80030ba60cdc3d4844b04ce0c1c067808080cb030c11680150006077c2ec808b01ce16bc11f80ef00ca02d431c40cd819a036207ec0e9047e0a74226901101e502ce00a80f3140a02b405940f9802e040405f40f786460042077c23f205a514a05ac2130539003e026803f0afe4c6405a800f00161a2a060c465020e24c427f88de80b3000400280c101c60162012c40b0049033ea0f82c0817b013c22740b5885a544204ac0cf01bd0226578827904fe2de2042c9b10506047a034c0152161015600a8002807f021402b8045246615642aa8380803f33b42b18aac8007007c001803f1756039c05a401f8006007c0748035008a4a9c91991ab013a021c2ac830500ae0dfc217804f077a093200fc003003e02fc2c583a1003e038c00180bf0142021404482a2803f007c79b8f59089a19147b0401f803e07340018055046201a404a953f0576279a04ac0e300e207bc001849b012a162c2ae80572309025622680f9211501a60718003017a) (q (ReplayFast.packedGroup 5 0x9445354017803600ac00080130186015403c820705b2182c0048005039a0a3c31d8025002e28f200dc0550026003c01580010026030c02a8079040e0b643058009000a336c5d3832b1c16323c147863b004a2cd400bc08d03fa03e2009c009000a00ac1038013173e334c2b48791000a00ac67181cd01322aa2009c015040e001401580130036096c00b401b840e0024002804d0056073402a8aa714aa2ac408384ff08ca15a43c8879521ee205441784790c460e2c8b980290081004e002802b039a004c0618aac8027001401580130186335a009c123040e00243848005005600cc10b8ba6801f0d440624007868615ac4a54005800217e40028007001e4bb43c987df020e0c840e68d93131e106c9dc81c905064ca4531400f800e001400085f9020e13fc97687930fbe0c840e6841b1b724ee45734007800a00240e68207020e13fc6c9898f1b720d0c0c04005800a0c840e68ec3002100160158055001e00b40028d330026009c003801b011a2d52013c6b5043a1d1a00dc005001e006c1908d33002a0154000802b000e2d54001874727721f7487d8027194e38cc2f68108804f01544958238802700140078d330002163c00980070d1a000c5aa4013800217e4013870508d6015a002c0130036081c0008713005a0054027834300aa073c000860b0e0217e40138055000a15fc235800701522d5c1db808d03fa02fa002c701006211ac002403180aa001c05489df16ad004e103800900362efc07a8012805b07340088343001e00b46998c692b221f7410380f4805b0d0c02a802d040e31bc379831d0982026c16d80b7000e269c5aa402d80aa01e400084051c560ec494880e501c6017c05f401b839a0042007c1cd00220d0c44c8001802a0002005c3190069000602692630002006c0168107001e13fc04d81570f2210bc05580e700aa0e6c1ce838b009a00ac0e68031017e002c0608aa90132338a018c00100aa10bc07183e301b1003e27f809b02ae1e6c43d80b10056077c1038097001e4b7c20d8603174500b600d802b011d006e190805500020e741c5804d039a00b4018870300ce081c01b8011277200e420283b11416006a01cc7df015e34ca01bc031040e00040ef81cd071600b46c9898f06860a0c01a8037265224f201bc00100aa02c4029839b12aa137c08c8dac806b0734a808a608063073402a802b006200446c9898f1d8a2c641a28285050629345328af3055100c60188343009a1304708956c8063015400081cd071600b40188321120225fc16d4031864207343ac803106da2b2c07a87dc805b0c8476180f6804b001c0234021801a0084036809c8043) (ReplayFast.packedGroup 4 0x1f7c75f8c5e800b00141038003068600046c98d1700060c849dc87df0f260d0c6c980051b1e235c40787e7013603fc1038001178a31bc9948093184e213c13e8382800b001400183431b260034003800a801b000c00283431b26015403c800d039e000468c400d8012000c1a18d930146363c5e3400b80aa01e4001800100ca34b2003c0a31a7d0016003800306860c847618d93000a002400580a30365002e0008d10800f081c002c003000e000c1a1832100023b0c6c98a0f1a21000e0e680110002041c015805500062a940b280970012030c52a809f2a462ab445887910f2a29ac87b878b040e034c0028aa900f20ec4a068119265e0032001c1cd00224bb43c987df002623c43ec800b0006292c54f8d930ef20722001c1cd0006004400092ed0f3621ec1908e130eea2b12005c1cd0006004c00580108027002410381cd00224bb43c987df131e008c0c040038026030c0014013839a0044976879b10f61e4c3ef88f10025000e0e6801125da1e4c3ef88f10006292a009c1cd000225640018a40800b00ac0e68001154a22c453580d315624c1cab8882f05ea188c1ee826b0502070451e4001800a00ac0098097000217e4574887906e635740474013800a00ac0e680550012004c103801b154e2954558832b0ad21e4400b8a910412))) (q (ReplayFast.packedGroup 3 0xc32006c00500060004015800d012e358c350800f805e331a006c00b000a000c000802b001a003c42894ab190e33245cf86051162376460187910f2e0d6c87d90f70f82521472e820303820a341408b2c801f0014001802b19c6096c66d400d800200ac0068ba701ae1e5c4028cd100aa0ec403c804f000200ac28186051162029460580d30d9a114400c840108560072006c003001e0152005c0050006000401581cd00aa002c08b95190f2243ec103801f19da1ffc075400b800200ac00280090732025a003c05514fa0ec403c86cb136e38549188559032d00160018343000200ac00287151b32283c74d8d9301be) (q (ReplayFast.packedGroup 2 0x1e44668810500fe3322004c003000200ac0078cda800f001400180010056002c0068009012e1a840038cdb005e0c32003c001000a00ac0068009012e1a8400580032652001c6698c01061a063ca70400780aa01e41d880071c2a0394010810f16490036006820700160014000802b012e1a840d480010056) (ReplayFast.packedGroup 0 0x1c0ef80050056001c0618097002a00241978003000200ac083900b02ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35717 : (runProg 6 (evenMask 217) (s35717,get4 s35717 0) p35717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h88 h92 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35717 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R (R Z7351 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4672 u106 106),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1871,(R Z5535 u106 106),Z1871,Z1871⟩,⟨(R u56 Z2748 56),(R Z6267 u44 44),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u12 Z161 12),Z3882,(R Z7654 u88 88),(R u12 Z161 12)⟩,⟨(R u56 Z1214 56),Z5237,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨Z2976,(R (R Z6514 u28 28) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4330,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1486 93),Z5335,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z5772 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6668,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6030,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,(R (R Z6987 u28 28) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R (R Z7513 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z1108,Z4704,Z1108,Z1108⟩,⟨Z1940,(R Z5566 u106 106),Z1940,Z1940⟩,⟨(R Z2786 u120 120),Z6386,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4215,(R (R Z7699 u28 28) u92 92),(R u14 Z264 14)⟩,⟨Z1316,Z5257,Z1316,Z1316⟩,⟨Z2235,Z5679,Z2235,Z2235⟩,⟨Z3006,Z6548,Z3006,Z3006⟩⟩,⟨⟨(R u12 Z518 12),Z4368,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5358,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2411 109),Z5806,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u64 64),Z6800,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z927,Z4531,Z927,Z927⟩,⟨(R Z1759 u106 106),Z5459,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2579 49),(R Z6074 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R Z7152 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,Z7554,(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z5199,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),Z5589,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2846 56),Z6432,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4246,(R Z7734 u44 44),(R (R Z324 u8 8) u39 39)⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨(R u45 Z2297 45),Z5714,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,Z6580,Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),Z4416,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),Z5381,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2474 80),Z5854,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3306 128),(R (R (R Z6832 u28 28) u44 44) u92 92),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z967,Z4572,Z967,Z967⟩,⟨Z1815,(R Z5489 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R (R Z6128 u28 28) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3531,(R (R Z7242 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R (R (R Z7633 u28 28) u88 88) u92 92),(R u1 Z103 1)⟩,⟨Z1174,Z5219,Z1174,Z1174⟩,⟨(R (R Z2052 u8 8) u39 39),Z5619,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2928 113),(R Z6476 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4278,(R (R Z7797 u44 44) u104 104),(R u72 Z380 72)⟩,⟨(R Z1408 u92 92),Z5306,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2320 109),Z5741,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6612 u104 104),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4458,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5410,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R (R Z5986 u28 28) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z6865 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z995,Z4616,Z995,Z995⟩,⟨Z1846,(R Z5514 u106 106),Z1846,Z1846⟩,⟨Z2678,Z6194,Z2678,Z2678⟩,⟨Z3616,Z7314,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7379 u44 44),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),Z4684,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z5540,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z6354 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z179 72),Z3886,(R (R Z7663 u88 88) u104 104),(R u72 Z179 72)⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R Z2212 u44 44),Z5658,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2987,(R (R Z6524 u28 28) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z475 12),Z4335,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),Z5340,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5781,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6690,Z3158,Z3158⟩⟩,⟨⟨Z895,Z4511,Z895,Z895⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6048,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,(R Z7016 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R (R Z7517 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z1118,Z4722,Z1118,Z1118⟩,⟨Z1948,(R Z5571 u106 106),Z1948,Z1948⟩,⟨(R u56 Z2796 56),(R (R Z6406 u28 28) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4219,(R (R (R Z7707 u28 28) u92 92) u104 104),(R u72 Z276 72)⟩,⟨(R Z1333 u28 28),Z5262,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2239,(R Z5692 u106 106),Z2239,Z2239⟩,⟨Z3012,Z6558,Z3012,Z3012⟩⟩,⟨⟨Z531,Z4383,Z531,Z531⟩,⟨(R u29 Z1507 29),Z5364,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5814,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u128 Z3242 128),(R Z6810 u104 104),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z932,Z4542,Z932,Z932⟩,⟨(R Z1763 u106 106),Z5464,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),Z6084,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,(R Z7203 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R (R Z7571 u44 44) u88 88),(R u65 Z70 65)⟩,⟨Z1154,Z5205,Z1154,Z1154⟩,⟨(R u103 Z2020 103),Z5598,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2853 56),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4250,(R Z7742 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1382 u28 28),Z5284,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2302 45),Z5719,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,Z6587,Z3043,Z3043⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4426,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1565 29),Z5387,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),Z5861,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3313 128),(R (R Z6837 u28 28) u92 92),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z971,(R Z4595 u106 106),Z971,Z971⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R u56 Z2647 56),Z6136,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3546,Z7248,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R (R (R Z7637 u28 28) u88 88) u92 92),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z5223,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,(R Z5632 u106 106),Z2107,Z2107⟩,⟨Z2946,(R Z6484 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4294,(R Z7804 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1412,Z5313,Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5746,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R Z6630 u44 44),Z3080,Z3080⟩⟩,⟨⟨Z776,Z4467,Z776,Z776⟩,⟨(R (R Z1627 u16 16) u28 28),Z5419,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2516 113),Z5994,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,Z6918,Z3337,Z3337⟩⟩,⟨⟨Z1002,(R Z4650 u106 106),Z1002,Z1002⟩,⟨Z1853,Z5519,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z6207 u44 44),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3620,Z7327,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7494 u44 44),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4690,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨Z2777,Z6362,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R (R Z7671 u44 44) u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5247,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z5663,Z2220,Z2220⟩,⟨(R Z2995 u106 106),Z6536,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4349,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1494 93),(R Z5345 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z5796 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z6754,Z3183,Z3183⟩⟩,⟨⟨Z907,Z4516,Z907,Z907⟩,⟨Z1730,Z5448,Z1730,Z1730⟩,⟨(R u113 Z2554 113),(R Z6056 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,Z7055,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,Z7525,(R u1 Z41 1)⟩,⟨Z1127,Z4728,Z1127,Z1127⟩,⟨Z1967,Z5576,Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z6414,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4228 u106 106),(R (R (R Z7713 u28 28) u44 44) u92 92),(R u72 Z289 72)⟩,⟨(R Z1354 u92 92),Z5267,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2274,Z5699,Z2274,Z2274⟩,⟨Z3019,(R Z6570 u104 104),Z3019,Z3019⟩⟩,⟨⟨Z555,Z4388,Z555,Z555⟩,⟨(R u93 Z1527 93),Z5370,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5840 u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u128 Z3291 128),(R Z6819 u88 88),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z941,Z4549,Z941,Z941⟩,⟨(R u103 Z1796 103),Z5472,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),Z6094,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R (R Z7231 u44 44) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R (R (R Z7581 u28 28) u44 44) u92 92),(R u1 Z89 1)⟩,⟨Z1161,Z5209,Z1161,Z1161⟩,⟨(R (R u103 Z2025 103) u104 104),Z5603,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6458 u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4256,Z7754,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1400,(R Z5296 u106 106),Z1400,Z1400⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5724,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3047,Z6594,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4436,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5398 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2504 49),Z5868,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3317,Z6842,Z3317,Z3317⟩⟩,⟨⟨Z984,Z4602,Z984,Z984⟩,⟨Z1830,Z5500,Z1830,Z1830⟩,⟨Z2664,Z6146,Z2664,Z2664⟩,⟨Z3575,(R (R Z7265 u44 44) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R (R Z7641 u28 28) u88 88) u92 92),(R u65 Z127 65)⟩,⟨Z1200,(R Z5228 u106 106),Z1200,Z1200⟩,⟨(R Z2133 u106 106),(R Z5637 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2958,(R (R Z6498 u28 28) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R Z429 u13 13),Z4314,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1472 29),Z5325,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z5754 u106 106),Z2329,Z2329⟩,⟨(R u128 Z3089 128),(R Z6639 u44 44),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4476,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5424 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6002 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z6952 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z1019,(R Z4655 u106 106),Z1019,Z1019⟩,⟨Z1860,(R Z5525 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6224,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3639,(R Z7337 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7503 u88 88),(R u65 Z26 65)⟩,⟨Z1091,Z4699,Z1091,Z1091⟩,⟨Z1931,Z5554,Z1931,Z1931⟩,⟨(R Z2781 u120 120),Z6378,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z244,Z4206,(R (R Z7691 u28 28) u92 92),Z244⟩,⟨(R u93 Z1293 93),Z5252,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z5674,Z2225,Z2225⟩,⟨Z2999,(R Z6543 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R u93 Z1499 93),Z5351,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z5801 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3199 128),Z6758,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z922,Z4520,Z922,Z922⟩,⟨Z1737,Z5454,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6064,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R (R Z7111 u44 44) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7547 u44 44),(R u65 Z62 65)⟩,⟨Z1140,Z5193,Z1140,Z1140⟩,⟨(R Z1972 u104 104),Z5584,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2835 u120 120),(R Z6422 u44 44),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z314,Z4242,(R (R Z7720 u28 28) u92 92),Z314⟩,⟨Z1358,Z5274,Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u106 106),Z5707,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3031,(R Z6575 u44 44),Z3031,Z3031⟩⟩,⟨⟨(R Z559 u76 76),Z4403,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1533 93),(R Z5375 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5845 u106 106),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3297 128),(R Z6823 u88 88),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z957,(R Z4563 u106 106),Z957,Z957⟩,⟨Z1800,Z5478,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6120,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3506,(R Z7235 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R (R Z7605 u44 44) u104 104),(R u1 Z99 1)⟩,⟨Z1170,Z5213,Z1170,Z1170⟩,⟨(R u103 Z2029 103),Z5612,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),(R (R Z6466 u44 44) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,Z4270,(R Z7776 u44 44),Z343⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z5736 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R (R Z6604 u44 44) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4446,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),Z5403,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z5978,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,(R (R Z6856 u44 44) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z989,Z4611,Z989,Z989⟩,⟨(R Z1839 u44 44),Z5508,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2674,Z6182,Z2674,Z2674⟩,⟨Z3596,Z7307,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7646 u88 88),Z141⟩,⟨Z1206,Z5233,Z1206,Z1206⟩,⟨(R Z2158 u44 44),Z5642,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2968,(R (R (R Z6506 u28 28) u44 44) u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5329,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5759,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3102 u92 92),Z6656,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4490,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨(R u49 Z2526 49),Z6012,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,(R (R Z6975 u44 44) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4666 u106 106),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1867 u104 104),Z5530,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2734,(R (R Z6252 u28 28) u92 92),Z2734,Z2734⟩,⟨Z3645,(R (R (R Z7346 u28 28) u44 44) u92 92),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,Z7356,(R u1 Z8 1)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z5536,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2749 56),(R Z6268 u44 44),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z164 u8 8),Z3883,(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z164 u8 8)⟩,⟨(R u56 Z1216 56),Z5238,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2209,Z5653,Z2209,Z2209⟩,⟨Z2979,(R (R Z6516 u28 28) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4331,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1487 93),Z5337,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5773 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6674,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4507,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6034,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,(R Z6993 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R (R (R Z7514 u28 28) u92 92) u104 104),(R u65 Z32 65)⟩,⟨Z1111,Z4705,Z1111,Z1111⟩,⟨Z1943,(R Z5567 u106 106),Z1943,Z1943⟩,⟨Z2787,Z6394,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z265 14),Z4216,(R (R Z7700 u28 28) u92 92),(R u14 Z265 14)⟩,⟨Z1327,Z5258,Z1327,Z1327⟩,⟨Z2236,(R Z5687 u106 106),Z2236,Z2236⟩,⟨Z3008,Z6550,Z3008,Z3008⟩⟩,⟨⟨(R u12 Z519 12),Z4378,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1504 29),Z5361,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5808,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3234 u64 64),(R Z6806 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z928,Z4533,Z928,Z928⟩,⟨(R Z1760 u106 106),Z5461,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2586 49),Z6078,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,(R Z7153 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R (R (R Z7567 u28 28) u88 88) u92 92),(R u65 Z67 65)⟩,⟨Z1146,(R Z5201 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2015 103),Z5593,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2847 56),Z6434,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4247,Z7735,(R (R Z325 u8 8) u39 39)⟩,⟨Z1378,Z5280,Z1378,Z1378⟩,⟨(R u45 Z2298 45),Z5715,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,Z6582,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z567 12),Z4417,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1556 29),(R Z5383 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5855,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3309 128),(R (R Z6833 u28 28) u92 92),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z968,Z4580,Z968,Z968⟩,⟨Z1818,(R Z5491 u106 106),Z1818,Z1818⟩,⟨Z2628,Z6130,Z2628,Z2628⟩,⟨Z3536,(R (R Z7243 u28 28) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R (R (R Z7634 u28 28) u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z1187,Z5220,Z1187,Z1187⟩,⟨Z2083,Z5620,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6478 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4280,(R (R Z7798 u44 44) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1409 u92 92),Z5310,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2321 109),Z5742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6614 u104 104),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4462,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5411,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),(R (R Z5988 u28 28) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,(R Z6905 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z996,Z4618,Z996,Z996⟩,⟨Z1847,Z5515,Z1847,Z1847⟩,⟨(R Z2679 u120 120),Z6198,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3617,Z7315,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7489 u88 88),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z4686,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5541,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R Z6356 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z180 72),Z3934,(R (R Z7667 u44 44) u88 88),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z5244,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2214 u44 44),Z5660,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2990,(R (R Z6528 u28 28) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z478 14),Z4336,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1491 93),Z5341,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z5782,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),Z6696,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z896,Z4512,Z896,Z896⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6050,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R Z7017 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z7520 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z1119,Z4723,Z1119,Z1119⟩,⟨Z1949,Z5572,Z1949,Z1949⟩,⟨(R u103 Z2827 103),(R (R Z6408 u28 28) u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4220,(R (R (R Z7708 u28 28) u92 92) u104 104),(R u72 Z277 72)⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨Z2240,Z5693,Z2240,Z2240⟩,⟨Z3015,Z6559,Z3015,Z3015⟩⟩,⟨⟨Z550,Z4384,Z550,Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5366 u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5815,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 Z3243 128),(R Z6811 u44 44),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z933,Z4543,Z933,Z933⟩,⟨Z1765,(R Z5466 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6086,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3491,(R (R Z7204 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7572 u88 88),(R u65 Z71 65)⟩,⟨Z1155,Z5206,Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z5599,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2856 56),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4251,(R Z7743 u104 104),(R u72 Z332 72)⟩,⟨(R Z1383 u28 28),(R Z5292 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2303 45),Z5720,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,Z6588,Z3044,Z3044⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4427,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1566 29),Z5388,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z5862,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6839,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z979,(R Z4596 u106 106),Z979,Z979⟩,⟨Z1824,Z5496,Z1824,Z1824⟩,⟨Z2652,(R Z6138 u104 104),Z2652,Z2652⟩,⟨Z3564,(R Z7249 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R (R (R Z7638 u28 28) u88 88) u92 92),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z5224,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5633 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2947,(R Z6486 u88 88),Z2947,Z2947⟩⟩,⟨⟨Z406,Z4296,(R Z7819 u44 44),Z406⟩,⟨(R u29 Z1468 29),Z5317,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5750,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3083 128),(R Z6631 u44 44),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4468,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5420,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2517 113),Z5996,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R Z6947 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z1005,(R Z4651 u106 106),Z1005,Z1005⟩,⟨Z1854,Z5520,Z1854,Z1854⟩,⟨Z2705,(R Z6208 u44 44),Z2705,Z2705⟩,⟨Z3632,Z7328,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7495,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,Z5550,Z1925,Z1925⟩,⟨Z2778,Z6366,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z206 1),Z4196,(R Z7673 u88 88),(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,(R Z5665 u106 106),Z2222,Z2222⟩,⟨(R Z2996 u106 106),(R Z6538 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4350,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5347,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z5797 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3195 128),Z6755,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z908,Z4517,Z908,Z908⟩,⟨Z1734,Z5449,Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R (R Z6058 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R Z7056 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7532 u44 44),(R u1 Z42 1)⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨Z1968,Z5578,Z1968,Z1968⟩,⟨Z2831,Z6416,Z2831,Z2831⟩⟩,⟨⟨Z292,Z4232,(R (R (R Z7714 u28 28) u44 44) u92 92),Z292⟩,⟨(R Z1355 u92 92),Z5268,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2276,Z5700,Z2276,Z2276⟩,⟨Z3026,(R Z6571 u104 104),Z3026,Z3026⟩⟩,⟨⟨Z556,(R Z4395 u106 106),Z556,Z556⟩,⟨(R u93 Z1528 93),Z5371,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5841 u106 106),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u128 Z3293 128),(R Z6820 u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z946,Z4550,Z946,Z946⟩,⟨(R u103 Z1797 103),(R Z5474 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),Z6106,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,(R Z7232 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R (R Z7582 u28 28) u92 92),(R u1 Z90 1)⟩,⟨Z1164,Z5210,Z1164,Z1164⟩,⟨(R (R u103 Z2026 103) u104 104),Z5606,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6460 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4258,(R (R Z7769 u44 44) u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1401,(R Z5297 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R Z5732 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3048,Z6595,Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4441 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5400 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z5954,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,(R Z6848 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z985,Z4603,Z985,Z985⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨Z2668,Z6148,Z2668,Z2668⟩,⟨Z3589,(R Z7266 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R Z7643 u88 88),(R u65 Z128 65)⟩,⟨Z1202,Z5229,Z1202,Z1202⟩,⟨Z2146,Z5638,Z2146,Z2146⟩,⟨Z2959,(R (R Z6500 u28 28) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5326,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z5755,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3090 128),(R Z6643 u44 44),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z830,Z4477,Z830,Z830⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5425,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2522,Z6006,Z2522,Z2522⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨Z1025,(R Z4656 u106 106),Z1025,Z1025⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨(R u113 Z2719 113),Z6242,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3641,(R Z7338 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R (R Z7505 u44 44) u88 88),(R u65 Z27 65)⟩,⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z1934,Z5556,Z1934,Z1934⟩,⟨(R Z2782 u120 120),Z6380,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z247,Z4210,(R (R Z7692 u28 28) u92 92),Z247⟩,⟨(R u93 Z1299 93),Z5253,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,Z5675,Z2230,Z2230⟩,⟨Z3000,(R Z6544 u44 44),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z513 12),Z4363,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨(R u45 Z2398 45),Z5802,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,(R (R Z6768 u28 28) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z923,(R Z4526 u106 106),Z923,Z923⟩,⟨Z1750,Z5455,Z1750,Z1750⟩,⟨Z2574,Z6066,Z2574,Z2574⟩,⟨Z3458,(R Z7129 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7549 u44 44),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z5194,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),Z5585,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2841 56),Z6426,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z317,Z4243,(R (R Z7723 u28 28) u92 92),Z317⟩,⟨(R Z1359 u92 92),Z5275,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5708,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3032,(R Z6576 u44 44),Z3032,Z3032⟩⟩,⟨⟨(R Z560 u76 76),Z4404,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),Z5377,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5846 u106 106),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3300 128),(R Z6825 u88 88),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z959,(R Z4564 u106 106),Z959,Z959⟩,⟨(R u103 Z1808 103),Z5479,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),(R Z6122 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3521,(R (R Z7238 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3845,(R Z7606 u104 104),(R u1 Z100 1)⟩,⟨Z1171,(R Z5215 u106 106),Z1171,Z1171⟩,⟨(R u56 Z2042 56),Z5615,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2901 49),(R Z6470 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4271,(R Z7777 u44 44),(R u103 Z344 103)⟩,⟨Z1405,Z5302,Z1405,Z1405⟩,⟨(R u109 Z2317 109),(R Z5737 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z6606 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4449,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5406,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z5980,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3323,(R Z6857 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z990,Z4612,Z990,Z990⟩,⟨(R Z1840 u44 44),Z5509,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2675 u120 120),(R Z6186 u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3613,(R Z7308 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3879,(R Z7648 u88 88),(R u12 Z149 12)⟩,⟨(R u56 Z1208 56),Z5234,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2159 u44 44),Z5644,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2970,(R (R (R Z6508 u28 28) u44 44) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5330,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),Z5760,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6658,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4493,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6014,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R (R Z6982 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4667 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1868,Z5531,Z1868,Z1868⟩,⟨(R u56 Z2736 56),Z6254,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3649,(R (R Z7347 u28 28) u92 92),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R (R Z7370 u44 44) u104 104),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5537,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2750 56),Z6278,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3884,(R (R Z7661 u88 88) u104 104),(R u72 Z173 72)⟩,⟨(R u56 Z1219 56),(R Z5240 u106 106),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2210 u44 44),Z5654,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2983,(R (R Z6518 u28 28) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4332,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1488 93),Z5338,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5774,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6676,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,Z4508,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6038,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3403,(R Z6994 u44 44),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R (R Z7515 u28 28) u44 44) u92 92),(R u65 Z34 65)⟩,⟨Z1114,Z4707,Z1114,Z1114⟩,⟨Z1945,(R Z5569 u106 106),Z1945,Z1945⟩,⟨(R u56 Z2791 56),(R Z6402 u88 88),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4217,(R (R (R (R Z7705 u28 28) u44 44) u92 92) u104 104),(R u14 Z267 14)⟩,⟨(R Z1328 u28 28),Z5259,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2237,(R Z5688 u106 106),Z2237,Z2237⟩,⟨Z3009,Z6552,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z520 12),Z4380,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1505 29),Z5362,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z5809,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R (R Z6807 u28 28) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z930,Z4535,Z930,Z930⟩,⟨Z1761,Z5462,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6080,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,(R (R Z7177 u28 28) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R Z7568 u88 88),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z5202,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),Z5596,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2850 56),Z6436,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4248,Z7736,(R u72 Z328 72)⟩,⟨Z1380,Z5282,Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z5716,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3041,Z6584,Z3041,Z3041⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4420,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),Z5384,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5856,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R (R Z6834 u28 28) u92 92),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨Z969,Z4587,Z969,Z969⟩,⟨Z1819,(R Z5492 u106 106),Z1819,Z1819⟩,⟨(R u56 Z2645 56),Z6132,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3540,(R (R Z7244 u28 28) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),(R u65 Z115 65)⟩,⟨Z1193,Z5221,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5623,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6480 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4286 u106 106),(R (R Z7799 u44 44) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1410 u92 92),Z5311,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2322 109),Z5744,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6618 u104 104),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4463,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z5415,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z5990,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R (R Z6906 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z999,Z4619,Z999,Z999⟩,⟨Z1848,Z5516,Z1848,Z1848⟩,⟨(R Z2680 u120 120),(R Z6202 u104 104),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3618,(R Z7320 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R (R Z7490 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z1065,Z4687,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5542,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,(R (R Z6358 u28 28) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z186 72),Z3963,(R (R Z7668 u44 44) u88 88),(R u72 Z186 72)⟩,⟨(R u29 Z1266 29),Z5245,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2217,Z5661,Z2217,Z2217⟩,⟨(R Z2993 u106 106),Z6534,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4344 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),Z5342,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5787,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3181 u64 64),(R Z6724 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z904,Z4513,Z904,Z904⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6052,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3436,(R (R Z7042 u28 28) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z7522,(R u1 Z39 1)⟩,⟨Z1120,Z4726,Z1120,Z1120⟩,⟨Z1956,Z5574,Z1956,Z1956⟩,⟨Z2828,Z6410,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z285 72),(R Z4226 u106 106),(R (R (R Z7709 u28 28) u92 92) u104 104),(R u72 Z285 72)⟩,⟨Z1342,Z5265,Z1342,Z1342⟩,⟨Z2241,Z5696,Z2241,Z2241⟩,⟨Z3016,Z6562,Z3016,Z3016⟩⟩,⟨⟨Z551,Z4386,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5367,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z5816,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3245 128),Z6812,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z934,Z4546,Z934,Z934⟩,⟨(R Z1788 u39 39),Z5468,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6088,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R Z7208 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3801,(R Z7573 u88 88),Z87⟩,⟨Z1158,Z5207,Z1158,Z1158⟩,⟨(R u103 Z2022 103),(R Z5601 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2859 56),(R Z6454 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4252,(R Z7748 u44 44),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1384 u28 28),(R Z5293 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2304 45),Z5722,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3045,Z6590,Z3045,Z3045⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4432,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1567 29),Z5389,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2500 49),Z5866,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),(R Z6840 u104 104),(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨Z980,Z4598,Z980,Z980⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨Z2662,(R Z6140 u104 104),Z2662,Z2662⟩,⟨Z3566,Z7251,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R (R (R Z7639 u28 28) u88 88) u92 92),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z5225,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5635 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2949,(R (R Z6494 u28 28) u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u1 Z408 1),Z4306,Z7833,(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5318,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z5751,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3084 128),(R Z6636 u44 44),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4470,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5421,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),(R Z5998 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,(R (R Z6948 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z1008,(R Z4652 u106 106),Z1008,Z1008⟩,⟨Z1858,Z5521,Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z6210,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R (R (R Z7332 u28 28) u88 88) u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R (R Z7501 u28 28) u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,(R Z5552 u106 106),Z1928,Z1928⟩,⟨Z2779,Z6368,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z4200,(R (R (R Z7689 u28 28) u92 92) u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z5667,Z2223,Z2223⟩,⟨(R Z2997 u106 106),(R Z6540 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4351,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1496 93),Z5349,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z5799 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3196 128),(R Z6756 u104 104),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z920,Z4518,Z920,Z920⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R Z6060 u28 28) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,Z7064,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7533,(R u1 Z44 1)⟩,⟨Z1131,Z4731,Z1131,Z1131⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨(R u103 Z2832 103),(R Z6418 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z298 u78 78),Z4235,(R (R Z7718 u28 28) u92 92),(R Z298 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5270 u106 106),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2285,Z5701,Z2285,Z2285⟩,⟨Z3028,(R Z6572 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z557,Z4400,Z557,Z557⟩,⟨(R u93 Z1530 93),Z5372,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5842 u106 106),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3294 128),(R (R Z6821 u88 88) u104 104),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z953,Z4551,Z953,Z953⟩,⟨(R u103 Z1798 103),Z5475,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),Z6114,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,(R Z7233 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R (R Z7583 u28 28) u92 92),(R u1 Z91 1)⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),Z5607,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z6462 u88 88) u104 104),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z340,Z4262,(R Z7770 u104 104),Z340⟩,⟨Z1402,Z5298,Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R Z5733 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3049,(R (R Z6602 u44 44) u104 104),Z3049,Z3049⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4442 u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5401 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z5958,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,(R Z6849 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z986,Z4604,Z986,Z986⟩,⟨Z1834,Z5502,Z1834,Z1834⟩,⟨Z2669,Z6154,Z2669,Z2669⟩,⟨Z3591,(R Z7272 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R (R Z7644 u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1203,Z5230,Z1203,Z1203⟩,⟨Z2156,Z5640,Z2156,Z2156⟩,⟨Z2962,(R (R (R Z6502 u28 28) u92 92) u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z440 65),Z4317,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z5327,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z5756,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3092,(R Z6647 u44 44),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4486 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5426,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2524 49),Z6008,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z6959 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z1031,(R Z4662 u106 106),Z1031,Z1031⟩,⟨(R Z1865 u104 104),Z5527,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6246 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3642,(R Z7339 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7506 u88 88),(R u65 Z28 65)⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨Z1936,Z5557,Z1936,Z1936⟩,⟨(R Z2783 u120 120),Z6382,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4211,(R (R Z7694 u28 28) u92 92),(R u14 Z255 14)⟩,⟨Z1304,Z5255,Z1304,Z1304⟩,⟨Z2231,Z5677,Z2231,Z2231⟩,⟨Z3003,Z6546,Z3003,Z3003⟩⟩,⟨⟨(R u12 Z515 12),Z4364,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1501 29),Z5353,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z5804,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R Z6794 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z924,(R Z4527 u106 106),Z924,Z924⟩,⟨Z1751,(R Z5457 u106 106),Z1751,Z1751⟩,⟨Z2575,Z6068,Z2575,Z2575⟩,⟨Z3460,(R Z7130 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z7552,(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z5197,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),Z5586,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2843 56),Z6428,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4244,(R (R Z7724 u28 28) u92 92),(R (R Z322 u8 8) u39 39)⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨(R Z2293 u76 76),(R Z5710 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3034,Z6578,Z3034,Z3034⟩⟩,⟨⟨(R Z561 u76 76),Z4414,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5851 u106 106),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3302 128),(R (R Z6830 u28 28) u92 92),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨(R u103 Z1809 103),Z5480,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),(R Z6124 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3527,(R (R (R Z7240 u28 28) u92 92) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R Z7612 u44 44),(R u1 Z101 1)⟩,⟨Z1172,Z5216,Z1172,Z1172⟩,⟨(R u56 Z2044 56),Z5616,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2921 113),(R Z6472 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4276,(R Z7778 u44 44),(R u103 Z345 103)⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3054,(R Z6608 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4450,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5407,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R Z5982 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6863 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z992,Z4614,Z992,Z992⟩,⟨(R Z1843 u44 44),Z5510,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2676 u120 120),(R (R Z6190 u28 28) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3614,(R (R Z7309 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3880,(R (R Z7652 u88 88) u104 104),(R u12 Z150 12)⟩,⟨(R u56 Z1210 56),Z5235,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2160 u44 44),Z5645,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2971,(R (R Z6510 u28 28) u92 92),Z2971,Z2971⟩⟩,⟨⟨Z455,Z4327,Z455,Z455⟩,⟨(R u93 Z1484 93),(R Z5333 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z5769 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6660,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R (R (R Z6984 u28 28) u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4670 u106 106),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1869 u104 104),Z5532,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2737 56),Z6258,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3651,(R (R Z7348 u28 28) u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z7378 u44 44),(R u1 Z14 1)⟩,⟨(R u29 Z1050 29),Z4682,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z5539,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6350,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z174 72),Z3885,(R (R Z7662 u88 88) u104 104),(R u72 Z174 72)⟩,⟨(R Z1222 u8 8),Z5241,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2211 u44 44),Z5657,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2985,(R (R Z6520 u28 28) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4334,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1489 93),Z5339,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z5780,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6680,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z894,Z4510,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3432,(R (R Z7009 u44 44) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R (R Z7516 u28 28) u92 92),Z35⟩,⟨Z1117,Z4708,Z1117,Z1117⟩,⟨Z1946,(R Z5570 u106 106),Z1946,Z1946⟩,⟨(R u56 Z2794 56),(R Z6404 u88 88),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4218,(R (R (R Z7706 u28 28) u92 92) u104 104),(R Z270 u8 8)⟩,⟨(R Z1330 u28 28),(R Z5261 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2238,(R Z5691 u106 106),Z2238,Z2238⟩,⟨Z3011,Z6554,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z522 12),Z4382,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5363,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2421 109),Z5810,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,Z6808,Z3237,Z3237⟩⟩,⟨⟨Z931,Z4536,Z931,Z931⟩,⟨(R Z1762 u106 106),Z5463,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),Z6082,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,(R Z7181 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R (R Z7570 u88 88) u104 104),(R u65 Z69 65)⟩,⟨Z1148,Z5203,Z1148,Z1148⟩,⟨(R u103 Z2019 103),Z5597,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2852 56),Z6438,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4249,(R (R Z7741 u44 44) u104 104),(R u72 Z329 72)⟩,⟨(R Z1381 u28 28),Z5283,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2300 45),(R Z5718 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,Z6586,Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4422,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1564 29),Z5385,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z5860,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3312 u120 120) 128),(R (R Z6835 u28 28) u92 92),(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨Z970,Z4588,Z970,Z970⟩,⟨Z1821,(R Z5493 u106 106),Z1821,Z1821⟩,⟨(R u56 Z2646 56),Z6134,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3542,(R (R Z7245 u28 28) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R (R (R (R Z7636 u28 28) u44 44) u88 88) u92 92),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z5222,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2095 45),Z5624,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,(R Z6482 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4293,(R Z7803 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1411 u92 92),Z5312,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),Z5745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3079 128),(R Z6620 u104 104),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4466,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z5992,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,(R Z6910 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z1001,Z4620,Z1001,Z1001⟩,⟨Z1852,Z5518,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R Z6206 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R (R Z7321 u28 28) u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z7492,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4688,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R (R Z6360 u28 28) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),Z4190,(R (R Z7670 u44 44) u88 88),(R Z191 u76 76)⟩,⟨(R u29 Z1267 29),Z5246,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2219,Z5662,Z2219,Z2219⟩,⟨Z2994,Z6535,Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4346,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),Z5343,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5788,Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R (R Z6737 u28 28) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,Z4515,Z906,Z906⟩,⟨Z1729,(R Z5447 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R Z6054 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3439,(R Z7045 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7524 u44 44),(R u1 Z40 1)⟩,⟨Z1121,Z4727,Z1121,Z1121⟩,⟨Z1957,Z5575,Z1957,Z1957⟩,⟨(R u103 Z2829 103),Z6412,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4227 u106 106),(R (R (R Z7712 u28 28) u44 44) u92 92),(R u72 Z286 72)⟩,⟨Z1353,Z5266,Z1353,Z1353⟩,⟨Z2273,Z5697,Z2273,Z2273⟩,⟨Z3018,Z6563,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4387,Z554,Z554⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5368,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,(R Z5838 u106 106),Z2435,Z2435⟩,⟨Z3263,(R (R (R Z6818 u28 28) u88 88) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z936,Z4547,Z936,Z936⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6092,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,(R (R (R Z7227 u28 28) u88 88) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R (R (R Z7580 u28 28) u92 92) u104 104),Z88⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨(R (R u103 Z2024 103) u104 104),Z5602,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6456 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4254,(R Z7749 u44 44),(R u72 Z334 72)⟩,⟨(R Z1385 u28 28),(R Z5295 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2306 45),Z5723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3046,Z6591,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4433,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5397 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z5867,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R Z6841 u44 44),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨Z983,Z4599,Z983,Z983⟩,⟨Z1828,Z5498,Z1828,Z1828⟩,⟨Z2663,(R Z6142 u44 44),Z2663,Z2663⟩,⟨Z3572,(R Z7257 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R (R (R Z7640 u28 28) u88 88) u92 92),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z5226,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5636 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2957,(R (R Z6496 u28 28) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u1 Z415 1),Z4310,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1470 29),Z5322,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z5752,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3086,(R Z6638 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4474,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5422,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6000 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨Z1018,(R Z4654 u106 106),Z1018,Z1018⟩,⟨Z1859,Z5523,Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z6218,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3635,(R (R Z7336 u44 44) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R Z7502 u88 88),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4698,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z5553,Z1930,Z1930⟩,⟨Z2780,(R Z6374 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z4202,(R (R (R Z7690 u28 28) u44 44) u92 92),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z5251 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R Z5673 u106 106),Z2224,Z2224⟩,⟨(R Z2998 u106 106),(R Z6542 u44 44),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4352,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1497 93),Z5350,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z5800 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3198 128),(R Z6757 u44 44),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z921,Z4519,Z921,Z921⟩,⟨Z1736,Z5453,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6062,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R (R Z7084 u28 28) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R Z7546 u44 44),(R u1 Z45 1)⟩,⟨Z1139,Z4732,Z1139,Z1139⟩,⟨(R Z1971 u104 104),Z5580,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2833 103),(R Z6420 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z300,Z4236,(R (R Z7719 u28 28) u92 92),Z300⟩,⟨(R Z1357 u92 92),Z5272,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5705,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3029,(R Z6574 u44 44),Z3029,Z3029⟩⟩,⟨⟨Z558,Z4402,Z558,Z558⟩,⟨(R u93 Z1531 93),Z5373,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5844 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3296 128),(R (R Z6822 u44 44) u88 88),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z954,Z4556,Z954,Z954⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6118,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3505,(R Z7234 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R Z7590 u44 44),(R u1 Z92 1)⟩,⟨Z1169,Z5212,Z1169,Z1169⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5610 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z6464 u88 88) u104 104),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4266,(R Z7771 u104 104),(R u103 Z342 103)⟩,⟨Z1403,Z5300,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z5735 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3050,(R (R Z6603 u44 44) u104 104),Z3050,Z3050⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4443 u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5402 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z6850,Z3320,Z3320⟩⟩,⟨⟨Z988,Z4609,Z988,Z988⟩,⟨Z1837,Z5507,Z1837,Z1837⟩,⟨Z2670,Z6156,Z2670,Z2670⟩,⟨Z3595,(R Z7275 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R (R Z7645 u44 44) u88 88),(R u65 Z130 65)⟩,⟨(R u56 Z1205 56),Z5232,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2157 u44 44),Z5641,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2965,(R (R (R Z6504 u28 28) u92 92) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4321,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),Z5328,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z5758,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3095 128),Z6654,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4487 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5428,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2525 49),Z6010,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R (R (R Z6971 u28 28) u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z4663 u106 106),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1866 u104 104),Z5529,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2731,(R (R Z6250 u28 28) u92 92),Z2731,Z2731⟩,⟨Z3644,(R (R (R Z7345 u28 28) u92 92) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7508 u88 88),(R u65 Z30 65)⟩,⟨Z1107,Z4703,Z1107,Z1107⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R Z2784 u120 120),Z6384,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4212,(R (R (R Z7698 u28 28) u44 44) u92 92),(R u14 Z256 14)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨Z2233,Z5678,Z2233,Z2233⟩,⟨Z3005,Z6547,Z3005,Z3005⟩⟩,⟨⟨(R u12 Z517 12),Z4366,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1502 29),Z5354,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5805,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3232 u64 64),(R (R Z6795 u28 28) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z926,(R Z4528 u106 106),Z926,Z926⟩,⟨Z1757,Z5458,Z1757,Z1757⟩,⟨(R u49 Z2578 49),(R Z6070 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,(R (R Z7145 u44 44) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z7553,(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z5198,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z5587,Z1975,Z1975⟩,⟨(R u56 Z2844 56),Z6430,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4245,(R Z7733 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1375,(R Z5278 u106 106),Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u106 106),Z5712,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3035,Z6579,Z3035,Z3035⟩⟩,⟨⟨(R Z562 u76 76),Z4415,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5380,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u128 Z2473 128),(R Z5852 u106 106),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u128 Z3303 128),(R (R (R Z6831 u28 28) u92 92) u104 104),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z962,Z4569,Z962,Z962⟩,⟨(R u103 Z1810 103),(R Z5488 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2616 113),(R (R Z6126 u28 28) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3528,(R (R (R Z7241 u28 28) u44 44) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R Z7615 u44 44),(R u1 Z102 1)⟩,⟨Z1173,Z5217,Z1173,Z1173⟩,⟨(R u56 Z2047 56),(R Z5618 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2927 113),(R Z6474 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4277,Z7782,(R u103 Z346 103)⟩,⟨(R Z1407 u92 92),Z5305,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2319 109),Z5740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6610 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4452,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5409,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),(R Z5984 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z6864 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z993,Z4615,Z993,Z993⟩,⟨(R Z1844 u44 44),Z5512,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2677 u120 120),(R (R Z6192 u28 28) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3615,Z7311,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3881,(R (R Z7653 u44 44) u88 88),(R u12 Z156 12)⟩,⟨Z1212,Z5236,Z1212,Z1212⟩,⟨(R Z2162 u44 44),Z5646,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2973,(R (R Z6512 u28 28) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5334,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5771 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6664,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4502,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6018,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R (R Z6986 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z4671 u106 106),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1870 u104 104),Z5533,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2742,(R Z6266 u44 44),Z2742,Z2742⟩,⟨Z3653,(R (R Z7349 u28 28) u92 92),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35717 ok35717)
