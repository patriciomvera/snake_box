import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1425486) (lf 57349) (lf 57349)) (node (lf 134702322458773) (lf 1130517866820010022) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 1153049060304551992) (lf 1810587) (lf 1810587)) (lf 3162371)) (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (node (lf 12953559213) (lf 140754334384208) (lf 12953559213) (lf 12953559213)) (lf 7047258181) (lf 3490125)) (node (node (lf 118209782145159) (lf 9150539923744552026166) (lf 118209782145159) (lf 118209782145159)) (node (lf 5436416009) (lf 9002839847275296391180) (lf 5436416009) (lf 5436416009)) (lf 16577896691) (lf 1597518)) (node (node (lf 319525) (lf 747682759824424974) (lf 319525) (lf 319525)) (node (lf 14027423944) (lf 7231952429390097743908) (lf 14027423944) (lf 14027423944)) (lf 13872496543863466164280) (lf 1135019264605519939))) (node (node (node (lf 7158066364012550996100) (lf 12886392886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135801968418983) (lf 1044936279022436408) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 1153056757691367492) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 1215988393071165446) (lf 963864888861179934) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12819292319) (lf 140754334613612) (lf 12819292319) (lf 12819292319)) (lf 16040911015) (lf 3375457)) (node (node (lf 1269907) (lf 9371909876321398472788) (lf 1269907) (lf 1269907)) (node (lf 15772246155) (lf 1153003977911222292) (lf 15772246155) (lf 15772246155)) (lf 139104664576213) (lf 107215269888028)) (node (node (lf 466953) (lf 1044920335634071572) (lf 466953) (lf 466953)) (node (lf 7852433429) (lf 8560226089090658467876) (lf 7852433429) (lf 7852433429)) (lf 1040507) (lf 1135023667417153620))) (node (node (node (lf 11074183301) (lf 16913006716) (lf 11074183301) (lf 11074183301)) (node (lf 12416639157) (lf 1062957274601717828) (lf 12416639157) (lf 12416639157)) (node (lf 8523603999) (lf 9076861048134287851600) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 46732801187861) (lf 9150548917749667250206) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3449251)) (node (node (lf 1302685) (lf 1130511267736879112) (lf 1302685) (lf 1302685)) (node (lf 130306155323533) (lf 9076536757075279380502) (lf 130306155323533) (lf 130306155323533)) (lf 69826975031351) (lf 1135006070465912884)) (node (node (lf 1062952877763674252) (lf 936833944711200790) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003847) (lf 882796791127900198) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345000124) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 15033172046) (lf 10134610055) (lf 10134610055)) (node (lf 2056381) (lf 138004682096710) (lf 2056381) (lf 2056381)) (lf 843877) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 963886880033259604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 98531217821735768226848834) (lf 7674728314962298044424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140203773485231) (lf 3539327)) (node (node (lf 1466531) (lf 140754333794312) (lf 1466531) (lf 1466531)) (node (lf 61028197523471) (lf 1153035863883120662) (lf 61028197523471) (lf 61028197523471)) (lf 140204310192311) (lf 139651064529022)) (node (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 8120885321) (lf 1153056755678101542) (lf 8120885321) (lf 8120885321)) (lf 141304359002361) (lf 139648580960286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644423800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002839869819446395028) (lf 1071947981182058534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 9076870042139403075640) (lf 1826971) (lf 1826971)) (lf 3227907)) (node (node (lf 112711552835723) (lf 6715326497336932417564) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091061) (lf 1130534363923857512) (lf 16980091061) (lf 16980091061)) (lf 7852564549) (lf 3178833)) (node (node (lf 1237129) (lf 138551351017550) (lf 1237129) (lf 1237129)) (node (lf 114912455598217) (lf 6051207674188580175886) (lf 114912455598217) (lf 114912455598217)) (lf 16309182643) (lf 14362894422)) (node (node (lf 466983) (lf 137998239318030) (lf 466983) (lf 466983)) (node (lf 5839167571) (lf 8707691955289546227748) (lf 5839167571) (lf 5839167571)) (lf 141303956300009) (lf 116561319460942))) (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (node (lf 7010591510958326464662) (lf 1130534360702631992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 140751447654470) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 86871016292486) (lf 7379508364282998194206) (lf 86871016292486) (lf 86871016292486)) (node (lf 17114325151) (lf 6789068426640514777096) (lf 17114325151) (lf 17114325151)) (lf 991337) (lf 3514795)) (node (node (lf 1279055281468424212) (lf 1130480481410842632) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 44535388872717) (lf 6789149498030877360148) (lf 44535388872717) (lf 44535388872717)) (lf 139104933028021) (lf 105563720015902)) (node (node (lf 1400875) (lf 140747891441684) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 8781695104366632828964) (lf 134704470204565) (lf 134704470204565)) (lf 2056427) (lf 1144050653250650179))) (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (node (lf 16711622839) (lf 1130537660042870852) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 8781713156148537688168) (lf 17114587351) (lf 17114587351)) (lf 3440927)) (node (node (lf 14295408787) (lf 139649655079038) (lf 14295408787) (lf 14295408787)) (node (lf 97926681079912863791333380) (lf 9076545756577952743432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127639757) (lf 3391869)) (node (node (lf 1581213) (lf 1130517864806744072) (lf 1581213) (lf 1581213)) (node (lf 8707854109071898132676) (lf 9076545764274534137878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905775538359) (lf 1135007169977540662)) (node (node (lf 131403384938639) (lf 1130537656955863062) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 1062940778772873254) (lf 135804116164759) (lf 135804116164759)) (lf 14093884496544902529118) (lf 11544018974))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (node (lf 2056383) (lf 17180876870) (lf 2056383) (lf 2056383)) (lf 106994141370981130044981282) (lf 3227973)) (node (node (lf 47832447049751) (lf 963870387493060662) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 1044909887320539144) (lf 1646665) (lf 1646665)) (lf 139654017663150) (lf 1409187)) (node (node (lf 98967590576290) (lf 1130494775330652172) (lf 98967590576290) (lf 98967590576290)) (node (lf 1712209) (lf 1153051257046138902) (lf 1712209) (lf 1712209)) (lf 9372063017957968232630) (lf 954873085252239432)) (node (node (lf 1482805) (lf 1098968479434702884) (lf 1482805) (lf 1482805)) (node (lf 8120967241) (lf 936849882932101176) (lf 8120967241) (lf 8120967241)) (lf 141304358969537) (lf 13691617356)))) (node (node (node (node (lf 1335429) (lf 12886376500) (lf 1335429) (lf 1335429)) (node (lf 34638441930775) (lf 140748629696550) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056395) (lf 1044942872669372484) (lf 2056395) (lf 2056395)) (lf 3326211)) (node (node (lf 112711552966797) (lf 954858788983832604) (lf 112711552966797) (lf 112711552966797)) (node (lf 9298023808193998979228) (lf 1130538761970434152) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7047274567) (lf 3277145)) (node (node (lf 1515669) (lf 963880277192065096) (lf 1515669) (lf 1515669)) (node (lf 114362699776136) (lf 7231862345302922264590) (lf 114362699776136) (lf 114362699776136)) (lf 68727597867093) (lf 16643981379)) (node (node (lf 7046897703) (lf 1130493676355878932) (lf 7046897703) (lf 7046897703)) (node (lf 16309215443) (lf 882795691616272420) (lf 16309215443) (lf 16309215443)) (lf 136905641238713) (lf 138546787237955))) (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 140749837656120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338127) (lf 1108015258624950342) (lf 6510338127) (lf 6510338127)) (lf 3162391)) (node (node (lf 783713206178758790) (lf 918839887703670814) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 17248559289) (lf 738665110377365512) (lf 17248559289) (lf 17248559289)) (lf 16644907238) (lf 3457393)) (node (node (lf 1302559) (lf 1130484879457419272) (lf 1302559) (lf 1302559)) (node (lf 12248998395249496195084) (lf 1153022669609173012) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1135043461982863540) (lf 11678351523)) (node (node (lf 11745452171) (lf 1130493676490096662) (lf 11745452171) (lf 11745452171)) (node (lf 1098995421161226388) (lf 828753595599355942) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1711436586065756220) (lf 11544002588))) (node (node (node (lf 1543626759) (lf 139651399532616) (lf 1543626759) (lf 1543626759)) (node (lf 16711688377) (lf 140750642700356) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 9076870070726705397868) (lf 6510338129) (lf 6510338129)) (lf 3162407)) (node (node (lf 14295474325) (lf 1135006073687605300) (lf 14295474325) (lf 14295474325)) (node (lf 117111478853765) (lf 7674674271766769500168) (lf 117111478853765) (lf 117111478853765)) (lf 138554371817676) (lf 3506557)) (node (node (lf 123158188507292) (lf 1130533257969762312) (lf 123158188507292) (lf 123158188507292)) (node (lf 8707854107422429315212) (lf 9076626829067826954262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905775440087) (lf 116561320345684)) (node (node (lf 1071952929991475342) (lf 747687708499165220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135254360342678) (lf 140748629000230) (lf 135254360342678) (lf 135254360342678)) (lf 141304358953199) (lf 109961766567966))) (node (node (node (lf 109960357789828) (lf 139652204838996) (lf 109960357789828) (lf 109960357789828)) (node (lf 1400987) (lf 1062963871671484496) (lf 1400987) (lf 1400987)) (lf 1892515) (lf 3211591)) (node (node (lf 12282159251) (lf 1144024268192858184) (lf 12282159251) (lf 12282159251)) (node (lf 5436416071) (lf 1153049057083326472) (lf 5436416071) (lf 5436416071)) (lf 909417) (lf 1572899)) (node (node (lf 10847144912192639614982) (lf 936833944040112140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465225) (lf 6789149506826970382372) (lf 5436465225) (lf 5436465225)) (lf 2039929) (lf 1135017065582231619)) (node (node (lf 64324987297813) (lf 140748495478820) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956272712) (lf 1098979471933358136) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 141304224555201) (lf 15033794656)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855654) (lf 101165472202808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 1153035866970128452) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 918828892453707914) (lf 819749700785061918) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953575607) (lf 1099008061853302892) (lf 12953575607) (lf 12953575607)) (lf 16040927463) (lf 3391835)) (node (node (lf 237595) (lf 963886874261880910) (lf 237595) (lf 237595)) (node (lf 1663051) (lf 8781388847497343172622) (lf 1663051) (lf 1663051)) (lf 112434528969722038816768052) (lf 17046683715)) (node (node (lf 860197) (lf 1130511268542185492) (lf 860197) (lf 860197)) (node (lf 5704933397) (lf 1044925280483328036) (lf 5704933397) (lf 5704933397)) (lf 1121531563521933496) (lf 963886881576763476))) (node (node (node (lf 13221568645) (lf 14228652116) (lf 13221568645) (lf 13221568645)) (node (lf 8120639543) (lf 936856485035114564) (lf 8120639543) (lf 8120639543)) (node (lf 8523604055) (lf 8781695128555888640080) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 14161436819) (lf 1135012669817847838) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 6789149491433807593480) (lf 614467) (lf 614467)) (lf 7449976939) (lf 3252619)) (node (node (lf 86441664369572064459407374) (lf 1130494775062216712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 112713566560397) (lf 6789140491931134230550) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 138551552737404)) (node (node (lf 130303739076749) (lf 1130504671606538262) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151175) (lf 8781478932684030279718) (lf 5839151175) (lf 5839151175)) (lf 141304224653533) (lf 112160655638556))) (node (node (node (lf 4765048839) (lf 138552156323916) (lf 4765048839) (lf 4765048839)) (node (lf 1564861) (lf 127553751547974) (lf 1564861) (lf 1564861)) (lf 15101305041) (lf 3424567)) (node (node (lf 99516339626117) (lf 954873083708735560) (lf 99516339626117) (lf 99516339626117)) (node (lf 918844288368394372) (lf 9002839845076273135624) (lf 918844288368394372) (lf 918844288368394372)) (lf 138554371571884) (lf 3408255)) (node (node (lf 417827) (lf 1130537656016338952) (lf 417827) (lf 417827)) (node (lf 44535523106831) (lf 1044917583901933590) (lf 44535523106831) (lf 44535523106831)) (lf 140204310421687) (lf 136352529645688)) (node (node (lf 1466419) (lf 1130511269615927332) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 9076861025044543668262) (lf 5839167561) (lf 5839167561)) (lf 9445881521099734106302) (lf 117658348077086))) (node (node (node (lf 13624254603) (lf 139652339056726) (lf 13624254603) (lf 13624254603)) (node (lf 4094074909) (lf 1098992668690514000) (lf 4094074909) (lf 4094074909)) (lf 1990851) (lf 3342663)) (node (node (lf 12282159239) (lf 7896026217641687826484) (lf 12282159239) (lf 12282159239)) (node (lf 5436416069) (lf 6051171644292049518604) (lf 5436416069) (lf 5436416069)) (lf 893009) (lf 13423370312)) (node (node (lf 819750800901554310) (lf 1098963530625744908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510223433) (lf 8781397866791225835556) (lf 6510223433) (lf 6510223433)) (lf 8121147449) (lf 112163272900684)) (node (node (lf 134702322573461) (lf 882796796832153638) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 9002947957855609290808) (lf 1827037) (lf 1827037)) (lf 9482770506747171569856) (lf 12081020980))))) (node (node (node (node (node (lf 155653) (lf 14228504660) (lf 155653) (lf 155653)) (node (lf 6936804533563976614036) (lf 1044926383417786406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 9076861034940148318264) (lf 1827027) (lf 1827027)) (lf 3187075)) (node (node (lf 42333143932939) (lf 139654620758136) (lf 42333143932939) (lf 42333143932939)) (node (lf 16980123837) (lf 1062977065811017832) (lf 16980123837) (lf 16980123837)) (lf 7852630117) (lf 3359055)) (node (node (lf 7896026205551422750854) (lf 109964048318536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874249) (lf 1153029266142167052) (lf 57729796874249) (lf 57729796874249)) (lf 16443662515) (lf 14227767363)) (node (node (lf 3825524773) (lf 1130494775464869902) (lf 3825524773) (lf 3825524773)) (node (lf 15034097868) (lf 828752496087728164) (lf 15034097868) (lf 15034097868)) (lf 141303956300021) (lf 1135019269370642508))) (node (node (node (lf 1089541) (lf 112162400469046) (lf 1089541) (lf 1089541)) (node (lf 135801968418967) (lf 1130531062167699512) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803997) (lf 1044949469739221062) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 1216014781350232070) (lf 1135001674701570078) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 17114325175) (lf 140754334629998) (lf 17114325175) (lf 17114325175)) (lf 16577781927) (lf 3408225)) (node (node (lf 1269899) (lf 9372062998708729348180) (lf 1269899) (lf 1269899)) (node (lf 1053954476615417994) (lf 6125057704176870785044) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104664576181) (lf 900827138327379996)) (node (node (lf 860217) (lf 1130531059751780372) (lf 860217) (lf 860217)) (node (lf 64327135043605) (lf 9076734923155465437220) (lf 64327135043605) (lf 64327135043605)) (lf 2072827) (lf 1144030862041055299))) (node (node (node (lf 13221666949) (lf 17047224446) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297269) (lf 1130533261996294212) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321431) (lf 1153051260938453072) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 10182981059645083369476) (lf 9372062969021915398174) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 8707610875103090622472) (lf 1613893) (lf 1613893)) (lf 9224444023324234301610) (lf 3187075)) (node (node (lf 12953313437) (lf 85221278531592) (lf 12953313437) (lf 12953313437)) (node (lf 130306960629957) (lf 1153011674626949142) (lf 130306960629957) (lf 130306960629957)) (lf 113038991888536552793096246) (lf 1144013269854871604)) (node (node (lf 1062952877763625100) (lf 1044920335768289302) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 47834326425623) (lf 8781532975879558823974) (lf 47834326425623) (lf 47834326425623)) (lf 9445872513899808129212) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 16643981390) (lf 11208351879) (lf 11208351879)) (node (lf 1564851) (lf 138005084799046) (lf 1564851) (lf 1564851)) (lf 942181) (lf 3547567)) (node (node (lf 1237015) (lf 1135023665873649748) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 8560172030501967134728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773452463) (lf 116561319460899)) (node (node (lf 1351717) (lf 698139315498287116) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465414) (lf 9076843001849941131286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 135805189939383) (lf 918844280247222307)) (node (node (lf 12282388627) (lf 1062939682415673380) (lf 12282388627) (lf 12282388627)) (node (lf 6510256201) (lf 882806686732550200) (lf 6510256201) (lf 6510256201)) (lf 141304359002337) (lf 1425580)))) (node (node (node (node (lf 1106053) (lf 16912859260) (lf 1106053) (lf 1106053)) (node (lf 9002857884217955877012) (lf 1130534359494672422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 1153052358839484472) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 95118293049477) (lf 9150296715071022415900) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992669) (lf 1099005862830047336) (lf 12684992669) (lf 12684992669)) (lf 6778560549) (lf 3424599)) (node (node (lf 1515671) (lf 1135024766727454806) (lf 1515671) (lf 1515671)) (node (lf 128106595131529) (lf 1153003977508569102) (lf 128106595131529) (lf 128106595131529)) (lf 9224480056519836713138) (lf 15033172003)) (node (node (lf 319497) (lf 1130517865209397262) (lf 319497) (lf 319497)) (node (lf 14430150867) (lf 9002839860469435924516) (lf 14430150867) (lf 14430150867)) (lf 141303956299961) (lf 117653516173379))) (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925158) (lf 1098979474550980664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9298167940976408625308) (lf 1071984262045827142) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3244303)) (node (node (lf 95667109314694) (lf 7527082316872943042590) (lf 95667109314694) (lf 95667109314694)) (node (lf 9371810785588483047582) (lf 1153003977105915912) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 860233) (lf 3162467)) (node (node (lf 1279055281468424204) (lf 698136016694919176) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 59928820162573) (lf 9076545763175022510100) (lf 59928820162573) (lf 59928820162573)) (lf 136905641074869) (lf 107215269904414)) (node (node (lf 11745468587) (lf 140747421474836) (lf 11745468587) (lf 11745468587)) (node (lf 1098999269653364932) (lf 1153049058962374692) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2072701) (lf 1144052852273938499))) (node (node (node (lf 1006706695) (lf 117661166649416) (lf 1006706695) (lf 1006706695)) (node (lf 12953526453) (lf 1107993270875504708) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 9076861061328427384936) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 117110136283283) (lf 900818893063913524) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 1153012773199069192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127639725) (lf 3416479)) (node (node (lf 1843357) (lf 1044920334828765192) (lf 1843357) (lf 1843357)) (node (lf 8117504253868195217548) (lf 1153012774138593302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204444672231) (lf 112163071557699)) (node (node (lf 131404458745999) (lf 1107970730551590934) (lf 131404458745999) (lf 131404458745999)) (node (lf 135254830145746) (lf 1071947978161831974) (lf 135254830145746) (lf 135254830145746)) (lf 14093884496544902398014) (lf 11678236702))) (node (node (node (lf 1188989884648439812) (lf 123159530176596) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466539) (lf 17181925446) (lf 1466539) (lf 1466539)) (lf 1925351) (lf 3260741)) (node (node (lf 10256777031044682629126) (lf 109962840358984) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4899528773) (lf 140746615734280) (lf 4899528773) (lf 4899528773)) (lf 139654017630382) (lf 1597612)) (node (node (lf 94569074278532) (lf 828747552983023628) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412365) (lf 1153052356557783062) (lf 53331750412365) (lf 53331750412365)) (lf 9150697582724241866934) (lf 963880277192015907)) (node (node (lf 31339638464533) (lf 1130537657895387172) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449786155080) (lf 1044936275599605816) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 141304358772929) (lf 1409102)))) (node (node (node (node (lf 1597573) (lf 12080234548) (lf 1597573) (lf 1597573)) (node (lf 31339772698647) (lf 140754334040102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 140750642266180) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 774704907278172292) (lf 1144009973333737500) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228309023) (lf 140754334580840) (lf 4228309023) (lf 4228309023)) (lf 7449927751) (lf 3293529)) (node (node (lf 12416360585) (lf 7896161336625625464904) (lf 12416360585) (lf 12416360585)) (node (lf 127556839309448) (lf 738668408912248846) (lf 127556839309448) (lf 127556839309448)) (lf 68727597867061) (lf 16644595832)) (node (node (lf 7046750217) (lf 747682760227078164) (lf 7046750217) (lf 7046750217)) (node (lf 14430134419) (lf 7674728330355460833316) (lf 14430134419) (lf 14430134419)) (lf 141303956185273) (lf 138551552344142))) (node (node (node (lf 9463472261) (lf 13423345736) (lf 9463472261) (lf 9463472261)) (node (lf 9076653868811560468630) (lf 140754334187576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 140753863868486) (lf 8523620447) (lf 8523620447)) (lf 3211543)) (node (node (lf 1543675923) (lf 105563720106014) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231151800) (lf 7674584199774221926408) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638249672) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 698140414741495816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12249124497688531386380) (lf 1153049057888632852) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1117027414004367540) (lf 13087654060)) (node (node (lf 15772016811) (lf 747682760361295894) (lf 15772016811) (lf 15772016811)) (node (lf 9003002017000365523092) (lf 7674674288259443916838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065690684) (lf 98966515908636))) (node (node (node (lf 4764852231) (lf 13690847308) (lf 4764852231) (lf 4764852231)) (node (lf 516157) (lf 140754334285892) (lf 516157) (lf 516157)) (node (lf 193520556818512) (lf 9076897092324469669996) (lf 193520556818512) (lf 193520556818512)) (lf 3309863)) (node (node (lf 12147925125) (lf 12886310990) (lf 12147925125) (lf 12147925125)) (node (lf 117111747289221) (lf 8560117987306438590472) (lf 117111747289221) (lf 117111747289221)) (lf 138554371817644) (lf 3539325)) (node (node (lf 303139) (lf 1071941932593037320) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 1153022669743390742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905775440055) (lf 117660831973462)) (node (node (lf 1071961176664260750) (lf 828752501791981604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135254830145686) (lf 8560226090190170095654) (lf 135254830145686) (lf 135254830145686)) (lf 141304358953151) (lf 112160789856286))) (node (node (node (lf 1006739467) (lf 123159664394326) (lf 1006739467) (lf 1006739467)) (node (lf 2056363) (lf 1130533262801600592) (lf 2056363) (lf 2056363)) (lf 1990891) (lf 3227975)) (node (node (lf 14429642899) (lf 116559910174798) (lf 14429642899) (lf 14429642899)) (node (lf 7047028807) (lf 9076861008551869251592) (lf 7047028807) (lf 7047028807)) (lf 909393) (lf 1573027)) (node (node (lf 100617059360903) (lf 1130517865075179532) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223439) (lf 747687702794911780) (lf 6510223439) (lf 6510223439)) (lf 66528440393833) (lf 1135017070347386952)) (node (node (lf 93091568025198314593337364) (lf 140754334023716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248956256328) (lf 1107986671322316856) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 141303956119745) (lf 16644407416)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855638) (lf 138001057890360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 1153049061109858372) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 918828892453707908) (lf 918828892587393054) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953575599) (lf 1130537662727225452) (lf 12953575599) (lf 12953575599)) (lf 16577798375) (lf 3490139)) (node (node (lf 253979) (lf 1117009263874179150) (lf 253979) (lf 253979)) (node (lf 5302231115) (lf 9076536752677232869390) (lf 5302231115) (lf 5302231115)) (lf 139104933028083) (lf 17047249022)) (node (node (lf 3825508361) (lf 137998641971220) (lf 3825508361) (lf 3825508361)) (node (lf 46734814781461) (lf 1071946878650204196) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315186360) (lf 1008922877850550356))) (node (node (node (lf 10000375941) (lf 14362869846) (lf 10000375941) (lf 10000375941)) (node (lf 8120639541) (lf 1130517868833275972) (lf 8120639541) (lf 8120639541)) (node (lf 6376054815) (lf 9003056057440805912656) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 9150485867354883948574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 7231871349203642138632) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3277175)) (node (node (lf 12819095695) (lf 828747552714588168) (lf 12819095695) (lf 12819095695)) (node (lf 130306155323589) (lf 738672806958759958) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511255) (lf 12886327363)) (node (node (lf 846771849111306380) (lf 882790749182656534) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7986667591) (lf 9002839861568947552294) (lf 7986667591) (lf 7986667591)) (lf 139104664527037) (lf 10469621788))) (node (node (node (lf 9597689991) (lf 139651667968076) (lf 9597689991) (lf 9597689991)) (node (lf 1548467) (lf 138004279394374) (lf 1548467) (lf 1548467)) (lf 17248821469) (lf 3277113)) (node (node (lf 117108525670533) (lf 954875282731991116) (lf 117108525670533) (lf 117108525670533)) (node (lf 954873085387358340) (lf 9076626821371245559816) (lf 954873085387358340) (lf 954873085387358340)) (lf 1957999) (lf 3441023)) (node (node (lf 1351843) (lf 1107970729612066824) (lf 1351843) (lf 1351843)) (node (lf 61028331806735) (lf 140747555258390) (lf 61028331806735) (lf 61028331806735)) (lf 135805995245751) (lf 138551351017539)) (node (node (lf 3691421747) (lf 90170355925028) (lf 3691421747) (lf 3691421747)) (node (lf 8120885333) (lf 9003083055948826001446) (lf 8120885333) (lf 8120885333)) (lf 9445881521099733975230) (lf 123155906297886))) (node (node (node (lf 13624270987) (lf 136354475212896) (lf 13624270987) (lf 13624270987)) (node (lf 8389107765) (lf 1130537660848177232) (lf 8389107765) (lf 8389107765)) (lf 1990819) (lf 3375437)) (node (node (lf 14429642887) (lf 7822320306140008218676) (lf 14429642887) (lf 14429642887)) (node (lf 7047028805) (lf 738667309400621068) (lf 7047028805) (lf 7047028805)) (lf 860241) (lf 13690830915)) (node (node (lf 1035927981531652258) (lf 140747891376140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502292552) (lf 9002758795676143108132) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 8121131113) (lf 954875284275494988)) (node (node (lf 101716973625493) (lf 1130511269750145062) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 9076734934150581715000) (lf 1810643) (lf 1810643)) (lf 1157564759124213952) (lf 12215238710))))) (node (node (node (node (node (lf 155655) (lf 14362722390) (lf 155655) (lf 155655)) (node (lf 9002857885867424759972) (lf 1130531060959739942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 1153051259327840312) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 1207006482449645572) (lf 139654889193596) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12685058221) (lf 1130533264412213352) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 3457359)) (node (node (lf 1237141) (lf 954873085050912840) (lf 1237141) (lf 1237141)) (node (lf 7047028745) (lf 9076861010750892507148) (lf 7047028745) (lf 7047028745)) (lf 16577880275) (lf 14228676692)) (node (node (lf 2617548809) (lf 828747553117241358) (lf 2617548809) (lf 2617548809)) (node (lf 15034097864) (lf 7674674287159932289060) (lf 15034097864) (lf 15034097864)) (lf 136905775554793) (lf 1144026463994478659))) (node (node (node (lf 872488965) (lf 12214452278) (lf 872488965) (lf 872488965)) (node (lf 135802505322663) (lf 1062950677531951160) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 1071971067906097222) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 96217938911371) (lf 1144008873956327454) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819226783) (lf 140754334695542) (lf 12819226783) (lf 12819226783)) (lf 1108016365787996326) (lf 3473761)) (node (node (lf 1286173) (lf 9372062999808240975958) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 738671707447132180) (lf 1679437) (lf 1679437)) (lf 134706483601589) (lf 85767142006812)) (node (node (lf 860169) (lf 1062934734143586324) (lf 860169) (lf 860169)) (node (lf 134704470319301) (lf 1153035864822644772) (lf 134704470319301) (lf 134704470319301)) (lf 2089211) (lf 1135024762163740739))) (node (node (node (lf 13221798021) (lf 112163608428616) (lf 13221798021) (lf 13221798021)) (node (lf 12953526455) (lf 1071964473856475204) (lf 12953526455) (lf 12953526455)) (node (lf 17114603743) (lf 9076870055333542608976) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 10537312403) (lf 11678351438) (lf 10537312403) (lf 10537312403)) (node (lf 46734412161093) (lf 8781397851398063046664) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 3219847)) (node (node (lf 1581215) (lf 137997836664840) (lf 1581215) (lf 1581215)) (node (lf 121509793800333) (lf 6789149499130388987926) (lf 121509793800333) (lf 121509793800333)) (lf 140204444672243) (lf 105565330628662)) (node (node (lf 96218744414351) (lf 1130531059885998102) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 936839987327451174) (lf 65426780905495) (lf 65426780905495)) (lf 9335178535360133824700) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 16912449614) (lf 11208417415) (lf 11208417415)) (node (lf 1564843) (lf 138005219033158) (lf 1564843) (lf 1564843)) (lf 942183) (lf 3178821)) (node (node (lf 30238650327047) (lf 1117010366875762774) (lf 30238650327047) (lf 30238650327047)) (node (lf 98531217785703672605851654) (lf 1153029265873731592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139654017663206) (lf 13087506460)) (node (node (lf 10773348927598900822020) (lf 738675560435449868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100948774286038799349235726) (lf 1153049058022850582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372063017957968363734) (lf 109964249645128)) (node (node (lf 16308953267) (lf 1071946881670430756) (lf 16308953267) (lf 16308953267)) (node (lf 8120967253) (lf 8560172056890246201400) (lf 8120967253) (lf 8120967253)) (lf 141304359002305) (lf 1573036)))) (node (node (node (node (lf 1138821) (lf 17047076990) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424645268) (lf 1098969578946330662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 9076897063737167347768) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 112710479093893) (lf 918828892453175324) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980091053) (lf 1130537662458789992) (lf 16980091053) (lf 16980091053)) (lf 1892455) (lf 3178841)) (node (node (lf 12416376969) (lf 1144050657679884408) (lf 12416376969) (lf 12416376969)) (node (lf 128107132035209) (lf 6125057700878335901710) (lf 128107132035209) (lf 128107132035209)) (lf 2007157) (lf 15033172035)) (node (node (lf 860199) (lf 1044920335231418382) (lf 860199) (lf 860199)) (node (lf 16309199059) (lf 9076626836764408348708) (lf 16309199059) (lf 16309199059)) (lf 136905775456441) (lf 117660831105102))) (node (node (node (lf 4630618117) (lf 136351656640566) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925142) (lf 1130537659237564472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1108013059601662022) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 95668115988618) (lf 7896017198347805163550) (lf 95668115988618) (lf 95668115988618)) (node (lf 17248559295) (lf 6125057697579801018376) (lf 17248559295) (lf 17248559295)) (lf 136904835915977) (lf 3285391)) (node (node (lf 10537312397) (lf 1130481580922486792) (lf 10537312397) (lf 10537312397)) (node (lf 59928551661581) (lf 7231952420594004721684) (lf 59928551661581) (lf 59928551661581)) (lf 139104664330421) (lf 918841536971112478)) (node (node (lf 11611234443) (lf 140754333892628) (lf 11611234443) (lf 11611234443)) (node (lf 990909030104334484) (lf 9076861023945032040484) (lf 990909030104334484) (lf 990909030104334484)) (lf 1711436586065756268) (lf 1144052856904466556))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (node (lf 136902151184565) (lf 1130538759554515012) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587295) (lf 1153052362060709992) (lf 17114587295) (lf 17114587295)) (lf 3522847)) (node (node (lf 10537312389) (lf 918833291573428276) (lf 10537312389) (lf 10537312389)) (node (lf 117111747322053) (lf 7231952413996934955016) (lf 117111747322053) (lf 117111747322053)) (lf 130307900154029) (lf 3441021)) (node (node (lf 15101075613) (lf 1130531058946473992) (lf 15101075613) (lf 15101075613)) (node (lf 8707800064226900869260) (lf 828744799506333718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140204444672215) (lf 112163273834572)) (node (node (lf 855780147877691534) (lf 1130538756467507222) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122060220809366) (lf 1098969576328708134) (lf 122060220809366) (lf 122060220809366)) (lf 14093884496544365527102) (lf 98966650126366))) (node (node (node (lf 13490004103) (lf 136353669906516) (lf 13490004103) (lf 13490004103)) (node (lf 1466523) (lf 1044949473161969744) (lf 1466523) (lf 1466523)) (lf 1990887) (lf 3293509)) (node (node (lf 10256777044238822162438) (lf 954873083842953288) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 8560226073697495678984) (lf 57729259987013) (lf 57729259987013)) (lf 7449976913) (lf 1425571)) (node (node (lf 98967120789636) (lf 882790748511567884) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436465229) (lf 1153055655092715542) (lf 5436465229) (lf 5436465229)) (lf 9372063017957162926262) (lf 963880282359513160)) (node (node (lf 64325255864357) (lf 1107975678689460260) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054145634376) (lf 1062950674377523256) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141304224751841) (lf 14228488276)))) (node (node (node (node (lf 1138823) (lf 116560312827956) (lf 1138823) (lf 1138823)) (node (lf 65424767508503) (lf 882806692436803640) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 8560226106682844512324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 918820095354028164) (lf 9150404801462079504412) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8523341879) (lf 1071986464089030764) (lf 8523341879) (lf 8523341879)) (lf 7986798663) (lf 3342681)) (node (node (lf 1515657) (lf 9150539933640156676168) (lf 1515657) (lf 1515657)) (node (lf 127557309112456) (lf 7674584203072756809742) (lf 127557309112456) (lf 127557309112456)) (lf 66528305913909) (lf 16912449603)) (node (node (lf 466981) (lf 828747553519894548) (lf 466981) (lf 466981)) (node (lf 8929188018558074372242) (lf 8560172045895129923620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153058410315284712) (lf 139651063988302))) (node (node (node (lf 10000343173) (lf 13691781196) (lf 10000343173) (lf 10000343173)) (node (lf 1515577) (lf 107762541969476) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 140753998102598) (lf 6510338079) (lf 6510338079)) (lf 3277079)) (node (node (lf 12013707411) (lf 954868684722700318) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 8560027915313891016712) (lf 565315) (lf 565315)) (lf 136355080093896) (lf 3195253)) (node (node (lf 10551960982613777399830) (lf 738675560167014408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912724082885) (lf 9076861015148939018260) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513849524) (lf 112163273670732)) (node (node (lf 15771984011) (lf 1130494776001740822) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653250196) (lf 8560118003799113007142) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304224719085) (lf 12886179868))) (node (node (node (lf 2617434119) (lf 117661435084876) (lf 2617434119) (lf 2617434119)) (node (lf 499739) (lf 114359611818054) (lf 499739) (lf 499739)) (node (lf 15101321425) (lf 1153055660998295662) (lf 15101321425) (lf 15101321425)) (lf 3424565)) (node (node (lf 14295408773) (lf 139650863038590) (lf 14295408773) (lf 14295408773)) (node (lf 954875284611965122) (lf 8707691939896383438856) (lf 954875284611965122) (lf 954875284611965122)) (lf 130307833036972) (lf 3359103)) (node (node (lf 319523) (lf 1130534357481406472) (lf 319523) (lf 319523)) (node (lf 44535523139599) (lf 1153029266813255702) (lf 44535523139599) (lf 44535523139599)) (lf 136905775308983) (lf 123158390112352)) (node (node (lf 1071961176664227982) (lf 1130504672546062372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 9076734924254977064998) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204310388927) (lf 10603839518))) (node (node (node (lf 5033271307) (lf 136353804124246) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150015983770) (lf 1071971070926241872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925315) (lf 3260743)) (node (node (lf 12282224791) (lf 117659421818958) (lf 12282224791) (lf 12282224791)) (node (lf 4899528713) (lf 1153051256106614792) (lf 4899528713) (lf 4899528713)) (lf 7315726417) (lf 1572931)) (node (node (lf 127005875364007) (lf 1044920335097200652) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436448841) (lf 7674593222366639472676) (lf 5436448841) (lf 5436448841)) (lf 8121147509) (lf 1144024264971190339)) (node (node (lf 99517816152213) (lf 828753601303609382) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 8560226100085774745656) (lf 778315) (lf 778315)) (lf 1157564759124410592) (lf 16912842876)))) (node (node (node (node (lf 1204363) (lf 138550545711156) (lf 1204363) (lf 1204363)) (node (lf 101717107859607) (lf 936849887965347896) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 9076861041537218084932) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 1171471) (lf 94568603828254) (lf 1171471) (lf 1171471)) (node (lf 17114341567) (lf 1108015261108060268) (lf 17114341567) (lf 17114341567)) (lf 15638257831) (lf 3539291)) (node (node (lf 1286299) (lf 9150548947436481200212) (lf 1286299) (lf 1286299)) (node (lf 15772262603) (lf 9002839848374808018958) (lf 15772262603) (lf 15772262603)) (lf 136905641320661) (lf 94568469520412)) (node (node (lf 7046897701) (lf 936833944576983060) (lf 7046897701) (lf 7046897701)) (node (lf 7852433477) (lf 1107975676206039076) (lf 7852433477) (lf 7852433477)) (lf 1153058410180968632) (lf 1117009268907638868))) (node (node (node (lf 11074117765) (lf 15033958496) (lf 11074117765) (lf 11074117765)) (node (lf 1405189058262908980) (lf 1044942876092203076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8523604047) (lf 1153049061915164752) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 1220629) (lf 7896161313535881281566) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 747672309632122888) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 3309943)) (node (node (lf 14966579343) (lf 1130504670667014152) (lf 14966579343) (lf 14966579343)) (node (lf 114912724033677) (lf 7674584207470803320854) (lf 114912724033677) (lf 114912724033677)) (lf 69827109511223) (lf 138550143057987)) (node (node (lf 1062952877763674276) (lf 1130511268676403222) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839052823) (lf 9076626837863919976486) (lf 5839052823) (lf 5839052823)) (lf 9445872513900345131228) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 14227767374) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 129752774836294) (lf 1548459) (lf 1548459)) (lf 17248821457) (lf 3359035)) (node (node (lf 117110136348821) (lf 1135019267827138636) (lf 117110136348821) (lf 117110136348821)) (node (lf 954875284410613892) (lf 1153022668803866632) (lf 954875284410613892) (lf 954875284410613892)) (lf 8523735119) (lf 3473791)) (node (node (lf 1368227) (lf 1130538755527983112) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 8560226081394077073430) (lf 61028197556295) (lf 61028197556295)) (lf 140204310323415) (lf 138551552901244)) (node (node (lf 12282405043) (lf 137999715713060) (lf 12282405043) (lf 12282405043)) (node (lf 6510272585) (lf 9076870032243798425638) (lf 6510272585) (lf 6510272585)) (lf 9445881521099197104318) (lf 136350046027806))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (node (lf 8389107741) (lf 1107999867945271376) (lf 8389107741) (lf 8389107741)) (lf 1089999768120737954) (lf 3391821)) (node (node (lf 14429905047) (lf 1116998272918945846) (lf 14429905047) (lf 14429905047)) (node (lf 4899512329) (lf 747674508655378444) (lf 4899512329) (lf 4899512329)) (lf 1657385143260479568) (lf 13691805772)) (node (node (lf 1035923583015338118) (lf 738668406630473742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085556937) (lf 9076545771971115532324) (lf 123709085556937) (lf 123709085556937)) (lf 8121131065) (lf 963882483530252364)) (node (node (lf 134702591025317) (lf 91269867552806) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 8707908139066776682552) (lf 1810635) (lf 1810635)) (lf 1157564758855778496) (lf 1573038))))) (node (node (node (node (node (lf 548871) (lf 15033811040) (lf 548871) (lf 548871)) (node (lf 9002857885867424759956) (lf 1062940781927301158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 9003083065844430651448) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 95118293049483) (lf 774706007795548188) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685058205) (lf 1071984265065775208) (lf 12685058205) (lf 12685058205)) (lf 7315693605) (lf 3490127)) (node (node (lf 10134659209) (lf 1008916280579457096) (lf 10134659209) (lf 10134659209)) (node (lf 128107132035269) (lf 6051198666989325418510) (lf 128107132035269) (lf 128107132035269)) (lf 16577880243) (lf 14362001475)) (node (node (lf 7046750245) (lf 1130504671069667342) (lf 7046750245) (lf 7046750245)) (node (lf 1728595) (lf 8560118002699601379364) (lf 1728595) (lf 1728595)) (lf 136905775554745) (lf 1144026468625399884))) (node (node (node (lf 1409359877) (lf 116560447045686) (lf 1409359877) (lf 1409359877)) (node (lf 135801968320663) (lf 1071957876786708536) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 1107999865461932102) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 96217938911367) (lf 95668115456030) (lf 96217938911367) (lf 96217938911367)) (node (lf 17114325167) (lf 6124985639985762959368) (lf 17114325167) (lf 17114325167)) (lf 1908841) (lf 3490145)) (node (node (lf 10478020865789331144716) (lf 698134917183275016) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 59928820162629) (lf 7674584206371291693076) (lf 59928820162629) (lf 59928820162629)) (lf 139104933028053) (lf 1144000075715338268)) (node (node (lf 7046897673) (lf 1130537656821645332) (lf 7046897673) (lf 7046897673)) (node (lf 134705007206597) (lf 8707908128071660404772) (lf 134705007206597) (lf 134705007206597)) (lf 2056435) (lf 1135043453861691459))) (node (node (node (lf 7231862348606289805445) (lf 13422411848) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 136902151184567) (lf 1130534361507938372) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321375) (lf 1153052360450097232) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 12147925139) (lf 117659422523478) (lf 12147925139) (lf 12147925139)) (node (lf 97926090784102505085681668) (lf 9002758780282980319240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389501005) (lf 3375485)) (node (node (lf 1843359) (lf 936833943771676680) (lf 1843359) (lf 1843359)) (node (lf 130305886822541) (lf 8560036930209727168534) (lf 130305886822541) (lf 130305886822541)) (lf 136905775538391) (lf 107215270101046)) (node (node (lf 131404458746023) (lf 1062934734277804054) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038389123694614) (lf 1044926379994955814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087) (lf 139648446742556))) (node (node (node (lf 747680011046158471) (lf 17046683726) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1564827) (lf 17181139014) (lf 1564827) (lf 1564827)) (lf 843811) (lf 3195205)) (node (node (lf 47830836371463) (lf 100067235708982) (lf 47830836371463) (lf 47830836371463)) (node (lf 98531217821732469624815622) (lf 936823494653034504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407344877742) (lf 10603749406)) (node (node (lf 99517413499013) (lf 747682759690207244) (lf 99517413499013) (lf 99517413499013)) (node (lf 100949364644900102929465358) (lf 9076861016248450646038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372063017957968363702) (lf 954873077803057187)) (node (node (lf 8929043885775664726162) (lf 1130534359360454692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120868937) (lf 1153029269094957112) (lf 8120868937) (lf 8120868937)) (lf 141304358969569) (lf 13423181896)))) (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1130538757541249062) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 936856480001867844) (lf 1728667) (lf 1728667)) (lf 3318163)) (node (node (lf 112711552835717) (lf 819750800162471964) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091037) (lf 1108013062084804712) (lf 16980091037) (lf 16980091037)) (lf 7986815079) (lf 3211609)) (node (node (lf 1220745) (lf 7896125307828606435400) (lf 1220745) (lf 1220745)) (node (lf 127557309112516) (lf 6789140487533087719438) (lf 127557309112516) (lf 127557309112516)) (lf 68727597867123) (lf 15033983072)) (node (node (lf 3825524745) (lf 1062934733740933134) (lf 3825524745) (lf 3825524745)) (node (lf 14295916691) (lf 1153022670682914852) (lf 14295916691) (lf 14295916691)) (lf 141303956283625) (lf 136352529055822))) (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (node (lf 9076626847213796245654) (lf 1130538758749208632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 140753058463814) (lf 6510338135) (lf 6510338135)) (lf 3277077)) (node (node (lf 95668115988614) (lf 9150404802561591132190) (lf 95668115988614) (lf 95668115988614)) (node (lf 17248559293) (lf 6789140484234552836104) (lf 17248559293) (lf 17248559293)) (lf 136355080093896) (lf 3375473)) (node (node (lf 8117414155484147122316) (lf 698139315229851656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12249124497688531386436) (lf 9076626827968315326484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1135043461982863572) (lf 107212987547678)) (node (node (lf 15772000427) (lf 738675561106538518) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269653364884) (lf 7231952430489609371686) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14020088513050675347516) (lf 86871887822876))) (node (node (node (lf 4764803079) (lf 136352864600136) (lf 4764803079) (lf 4764803079)) (node (lf 16711622837) (lf 140750642962500) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1153055660595642472) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 12147990677) (lf 954862088592457780) (lf 12147990677) (lf 12147990677)) (node (lf 112713432342661) (lf 828737102924939272) (lf 112713432342661) (lf 112713432342661)) (lf 139104127393965) (lf 3473789)) (node (node (lf 1843393) (lf 1062934733338279944) (lf 1843393) (lf 1843393)) (node (lf 8707854109071898132620) (lf 8560117995003019984918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204444672183) (lf 12885540931)) (node (node (lf 1071961176664260774) (lf 140754333909014) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 1107976775717666854) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 115457101795695841518534718) (lf 12886196254))) (node (node (node (lf 13490004101) (lf 138552693194836) (lf 13490004101) (lf 13490004101)) (node (lf 2056371) (lf 1130531063778312272) (lf 2056371) (lf 2056371)) (lf 1892547) (lf 3162439)) (node (node (lf 84023517546408279781031942) (lf 963880283097710664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 40136939708425) (lf 1153035862943596552) (lf 40136939708425) (lf 40136939708425)) (lf 909421) (lf 1597614)) (node (node (lf 1368103) (lf 137998105100300) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 1153056754604359702) (lf 53331750412361) (lf 53331750412361)) (lf 9372058511608756486326) (lf 963880284506996808)) (node (node (lf 64325255864341) (lf 1130538757407031332) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248285167688) (lf 1071957873766481976) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 141304224751809) (lf 14362706006)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 1130511270958104632) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 9002947964452679057476) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 918828891447050372) (lf 1135012669683630108) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341855) (lf 1130534364192292972) (lf 8523341855) (lf 8523341855)) (lf 6912794663) (lf 3359067)) (node (node (lf 101165137297544) (lf 9298113886230101524552) (lf 101165137297544) (lf 101165137297544)) (node (lf 1044949476249731208) (lf 8560027918612425900046) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727329169461) (lf 16913031292)) (node (node (lf 303113) (lf 1130504671472320532) (lf 303113) (lf 303113)) (node (lf 1744981) (lf 936838887815823396) (lf 1744981) (lf 1744981)) (lf 1153058410315284664) (lf 963886879429279828))) (node (node (node (lf 11074084997) (lf 1572942) (lf 11074084997) (lf 11074084997)) (node (lf 66524279136309) (lf 138001863196740) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376054863) (lf 8707908152260916215888) (lf 6376054863) (lf 6376054863)) (lf 3326231)) (node (node (lf 12013723795) (lf 963875883977457694) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 1153011673687425032) (lf 581699) (lf 581699)) (lf 16644907208) (lf 3309941)) (node (node (lf 10551960982613777399822) (lf 747682759421771784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130305886871749) (lf 6125057705276382412822) (lf 130305886871749) (lf 130305886871749)) (lf 1135043461982617780) (lf 116559776604244)) (node (node (lf 95119232770189) (lf 828747553654112278) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 8707691956389057855526) (lf 1761367) (lf 1761367)) (lf 141304224719037) (lf 109961632350236))) (node (node (node (lf 4764917767) (lf 136353133035596) (lf 4764917767) (lf 4764917767)) (node (lf 94905178124558540946620442) (lf 138002668585030) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821471) (lf 1153056760509939822) (lf 17248821471) (lf 17248821471)) (lf 3359031)) (node (node (lf 14295670933) (lf 918844286689706056) (lf 14295670933) (lf 14295670933)) (node (lf 7822338331541218279556) (lf 8781478916191355863048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1135037413930401964) (lf 3383707)) (node (node (lf 352291) (lf 1098963530357309448) (lf 352291) (lf 352291)) (node (lf 61028331806791) (lf 936831191234428950) (lf 61028331806791) (lf 61028331806791)) (lf 140204310421719) (lf 136352327729219)) (node (node (lf 8781505959233624260750) (lf 882795697320525860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272597) (lf 1153049059096592422) (lf 6510272597) (lf 6510272597)) (lf 9445881521099734106334) (lf 116558836432926))) (node (node (node (lf 9597722763) (lf 138552827412566) (lf 9597722763) (lf 9597722763)) (node (lf 1548349) (lf 1130534362313244752) (lf 1548349) (lf 1548349)) (lf 1925283) (lf 3293511)) (node (node (lf 14429708439) (lf 963886880167477332) (lf 14429708439) (lf 14429708439)) (node (lf 57729259986953) (lf 1153056753664835592) (lf 57729259986953) (lf 57729259986953)) (lf 893033) (lf 1597632)) (node (node (lf 127005338427527) (lf 1062934733606715404) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510223437) (lf 8560036937906308562980) (lf 6510223437) (lf 6510223437)) (lf 8121147497) (lf 1144024269602144328)) (node (node (lf 134702322573477) (lf 1130504672680280102) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844098957338) (lf 8781587028970692018232) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 1157564759124410560) (lf 17047060606)))) (node (node (node (node (lf 1597579) (lf 139650057355316) (lf 1597579) (lf 1597579)) (node (lf 135802102669479) (lf 1130517868027969592) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1153051260133146692) (lf 14832804045) (lf 14832804045)) (lf 3227913)) (node (node (lf 43432789794827) (lf 954857689606422558) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819292335) (lf 1130538762238869612) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 3318163)) (node (node (lf 1302683) (lf 9298122900026426048596) (lf 1302683) (lf 1302683)) (node (lf 13758980235) (lf 9076861011850404134926) (lf 13758980235) (lf 13758980235)) (lf 136905641320629) (lf 95667981148188)) (node (node (lf 7046733833) (lf 1130517865612050452) (lf 7046733833) (lf 7046733833)) (node (lf 5704818709) (lf 140748494782500) (lf 5704818709) (lf 5704818709)) (lf 1024123) (lf 1135023662652096579))) (node (node (node (lf 13221601413) (lf 16644571256) (lf 13221601413) (lf 13221601413)) (node (lf 106115288719541) (lf 1130531062973005892) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 8781713142954398154832) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 29139004465157) (lf 9150539910550412492830) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 7674593206973476683784) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3424633)) (node (node (lf 8191210140077751713934) (lf 882790748243132424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306960662733) (lf 8560027923010472411158) (lf 130306960662733) (lf 130306960662733)) (lf 66528440148023) (lf 105565196410932)) (node (node (lf 1062944631225090188) (lf 137998776188950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7986667543) (lf 1153022670817132582) (lf 7986667543) (lf 7986667543)) (lf 9445872513900345131196) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 14362001486) (lf 11208302727) (lf 11208302727)) (node (lf 1548443) (lf 138004547862598) (lf 1548443) (lf 1548443)) (lf 1153045214564942032) (lf 3522875)) (node (node (lf 117110136283269) (lf 139649520484430) (lf 117110136283269) (lf 117110136283269)) (node (lf 47834058006599) (lf 882780298453483528) (lf 47834058006599) (lf 47834058006599)) (lf 69826438291535) (lf 3506559)) (node (node (lf 1400995) (lf 140747891343368) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 9076734915458884042774) (lf 43435743043599) (lf 43435743043599)) (lf 140204310323383) (lf 139650862661699)) (node (node (lf 12148170899) (lf 1044925283906158628) (lf 12148170899) (lf 12148170899)) (node (lf 8120967255) (lf 9076897053841562697766) (lf 8120967255) (lf 8120967255)) (lf 9408965512754617893054) (lf 138549069316126))) (node (node (node (lf 7453250302387237781643) (lf 139653010145376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953559221) (lf 1130538760359821392) (lf 12953559221) (lf 12953559221)) (lf 7852597349) (lf 3457357)) (node (node (lf 118209782210711) (lf 1135012671428460598) (lf 118209782210711) (lf 118209782210711)) (node (lf 7047094345) (lf 828739301948194828) (lf 7047094345) (lf 7047094345)) (lf 7986913395) (lf 639043)) (node (node (lf 1035927981061849222) (lf 738668412469018638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159329734856) (lf 1153012775078117412) (lf 123159329734856) (lf 123159329734856)) (lf 8121032761) (lf 1117004870861127756)) (node (node (lf 103915996881045) (lf 137999849930790) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 8781695115361749106744) (lf 2056413) (lf 2056413)) (lf 1157563659344150720) (lf 13423198280))))))
set_option maxRecDepth 524288 in
private def p21535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc302806a8c63199c02f8b7503122e12310c49306c20b92302c61b0d8618c431086610cf218743628605056e0b9c07582e308ce027c004466795662e143338065031e2dd2337c3c5042a3452333cb97167a2acc5c286671746349c559818f1a722dd2333c2150cdd118e15a84628c231554117417f9a822acc5d08611174a05fa1dac15d199105fe084817e87630ec41fd83b488c70e7c01783ef0d1e1a4c362869f0cce1af416584630a8505fe5cb8b3d10960ef45c2830b1726015c2b8817f16ea084c34a417f90962e5c59e83bd06162e4c25680570ae205740bf820f0d2b346431bc0b3073e03b41f786370cc21a52425cb3d172e212c5ba8b850426125c02b82b7077a0b9c33a86ad0c6a03b40598d18909712740ae817f167a2e5c1de884b1a1f15541e84653822a2aca308cba11a822acc08a8d608c1b125c02c8155056e01cc68786110c1a1814330869f0d8a19e4329862905ce05c407480a09ac32e1469c8d5f83122dd26aec0a31ab718ac3394d59881610141e54d5784d607326aac25d0399354e017839f01660b2c07686651a8b1b0c3184345857a00fc1a246778cee35142a14d518cce0e7c362868f07e5353e05980ec9a9b11bc2388020868b0d1c16c4339868a0ce420a413d827a02a26a5c4e51a93151423e4d47809e34b26a0cd41174119be24a866e9a8b1a7c35e466d82ba05fa307c60f0cd9350e30e806a99e333c40354d41972e06845c28d4103162dd2337c04f056e0ef433782e69a83013c15b815d093a08740bf8b3d041e087c5d18231078a19be33786750d861ab430d863500d6000c0764d3f8976135269ec21f02fd34ee25d84e69a7312742584d1f9a3e134269bc5010b6a14ba69ac111164d2e962c98ba499e333c43334d3380523472698c49d043934be24d84b09a5b0adc24a83bb05cd34ae107817e9a53010c08b4d278b122e92692cc990ce1348e20283489a43134c68fc4730a5d347615a8489073a0b2a1e9c56709c211f21e8c3d108060f4a68dc38b079d34660878b269a2f0e7c1654d158462344c07642db857a0b6a689c20d0ce908c624a83c505cd08be1178263046134462c884b49a1f014403980088d7314bc0f085368c571ae43154d0d8a02161c2b5420d8d5a18d2104c20d04b60822685c0d108460eba684c307095d341e280853098770a7c114447b88f600825fccbf918762fe45fa4c3b8afa30ea5fcc57f0af62fe22b6c40704e915a62b4846d0ad91b8614d8cae8d830af420b841905b9197e37082570cc6197a32cc6c10cb1341603b80949a07048c08e80949a030e342854cff8ce21ad636286b499fb01dc0544cfb82be06b40104cf9803211f2172c2b705c933de15b805905cd33d60ee827499e70574250847c90df21bc40e8511102921be289851510dd33c6362861c8d1333a43444cef8cde1b0c30d4cc7802e331a676c1ab039933ae51681eb134d1afe24c84b08c27184c35f42c9856a0b22170c2b705c133a6361866e8b5f167c2d74ce7893212ba672c52d0b81338e07b844b027d026e22682a90bb9026604c800d0135338620f82cd0695337e2d284490ac2176a2f5c5a10a7617222e1c5a5053a11142f585db093e0a0c20d85c30976335266dc44519b533762d184210a4e171266dc5a50bd6336614e85dc825304641d0812899af10942e14cd58b461704669c50108f933460ad803703fa05b2303c0090c0e1812667c4c1064533362d285450bb6100c2854cbd88a61734003c6d50d410006003800119790e9e15385de843b057410e817e874b0e941d384149997113c0a84cc9893a05fa663c01d015133160f282749987107c1a7469183ba08aa305c60b0d220fba659c11d1965177e2d285de8cb71ab432d4cc1857a056c02280208cab001400086548c5b1b1431646b784fe0542307c60f0d6d32fe02282d88cab030c32a83ee80ff048c03f4cbd87de323c1654cbb8d5a1a42659c41504c204ba322ccb30c8932e626d81d28c33186432245ad8b3e16b265bc4bb09c932d6251817e8d071a0c659c6d70d4132c606480d5004132be0d581d2995b107c1d64cab88620d9430c8682995332542294ca788320df41a54ca58cd2189e35c862699471b5c341462f8d5a18ba650c5010a5d327e20c834a8cab19543164c9d88360a2464dc5a30b85326636286668d0b18ec35146158c2a1a1230cc619192f1a842294c958d921a8a345c6130d15324e1408c7899230fbc647c6670cab1b14347463d8caa1b0431e45d98b4a1762646c11f024602a22d8c51304f616c2645c4bb09a5322632a86c10d99321e0d581ce990b11b423984e49907185c3684c818102131463c46b18c2a1ac263fc6d50d8d31f62d0843d09ba1722636c27918d931ee0af816104e931e60d581c098ef0c7c20a4c758b460a3426785c498e7167c2d84c7180b601c400680a898df01840544c6d8b3e144c2d8463b8d9618ea635c2bf05821052355c0bd0a1a0eba328c1dd0c0706ac142827489d7046409444e98d861942057c4e908d613aa056c0ad002a02ba234c6030d5611a2634c2a7053617da633c38b075d1b2636586c898cb016c0544c618b423182631c6d70c89318621f811b09ba0a5c2e6813718bf1b7c325c6a90c951b5636b86d48c830a140de46178c2e190262ec3730862114a62dc31d0691316626182710829) (ReplayFast.packedGroup 6 0x13c4628460d96262d9c0878b35016600ac1a9806d00de0ba454f8a9d032a2eb40d18c4b162e30c43068bd8962f127458ac66d02fa05b4328816a962704546018195175a00dc038805f03122f62588c039061201c2587c69f077a182e3058674961302cc039802b056e2c5434f4b07821e2cd2425c039061601c21a9c11518050d361a683fd06a51b2e43a887b07ae21b2075c1c90d9501d60758b1301d6212c03a82e916222c6424981091612015c1de869f0cea083402f810f022a2c1c5878d4f041e085433684a316352c4615b805f05d21284336820f021e04245838b0900ae0ef46a7820d0cea1a7c23084911aa62c5c1858b108d3f015c34f47678a3611f2231c57908c51b0e27f8d1d0a861a6c3354637877a2ce2075c17f01d60d6408486c310be0ef467287670b122d0a075c109021e01d442586c300be0c2c59d8051164a2e4424e866d041e0ba40bf84f317362e7c35f85710b1203ac31b4d0185320aca310c0531aba1882361cd0102fe1b0c1ac885f077a042459f4d0189f605fa652c1dd04051b0e361817e98b3079465f4b0d836611f257dc46b09a1212e4258b0d03122bea5a0c48500e600b40428ca50591212e0bf8115021231641ac8b411095316608a8c58966f0ef459b4ce5877a34bc3b34ce3873e0fba66fc49b0b0a12c2669c2a304e92e76642856e96ef106c2de4b41877a217a57dc115161d2be634b863892ff3544353497d882e0eb2488c4190691243e24482ca8013002405146bb80720b6225ac49b0b1a12d203ac6bb00ea00cc0848b7716122c4c1de8057021e045458386d7161e2c3410984971a9e344c17348e7805e3472425cb3903122cda3b3c3bb16811d8e47a80e911cd1b5e02f80708cc3126c2c286608d8b0574250866d0042078c05d44518dae2e1c0c68b708423118416440098c56002203ac075021205fc362821115f22c44584832916260ef4487810f160e0e7c4258912842305fc03a86c50212043c228805102fe08445c88afb164a0ad40168073065202cc1cf82c70cca18043b187671097107c3b5c3ad08160d2a228cb3b06b2211a108c359077a2442075c3bd077e2e7203ac10916ee2c2457c86bb02fe01d458b8b13077a244466c884a80eb2c244be897f00722c4c15b8057077a12443b582e70ce219d41068cbb19a611440878115160e2c3c059802b1a9e15fc075860704220fbc03a8137073219341fb4cd387da0e5c16d4b7796ee1aec0bf884719b2334a5bbc6bb021205fc5bb83590d852dde4888b77077a337a5bbc11516ed337e27d8b3e99b701cc3034cd386b60d645cd46bb8d762e8c08a8cd299b312642594cd399a605fa66bc49b0965334e1788c5893bb0c7c03f49db93b6277420a46bb8d7605fa62ccb7303122e0a5bbcb7717052ea627d84f317512dde0d18b98967b126465b484b86b20d5c58c46d7834606245bb46cb894205f2362c2f905e22e42361c4fb17311aee17f82f117310f4e24f83d28d6716a462c46ad857a2cf2354c2bd19a508c615b82308bd7168c67245c38b86336a0b2c4390bd504de08d813682a7054c0b2412b823204aa093c119024d0b1e15a82c68273046c09c4135823604d2099c11b026505c60aa817085cf0adc17345cf8b42173a2e5c5a10b9517262d085c88b63167c2d842e3856e0b8a2d9c59f0b6517362d085cc8d4f0bec42546638b0634da326c6630c99190e33186428d331aa434c469d8d521a9a343c6a90d0d1a0635486808cff1acc33f46098d96182233ec6cb0cf91a5e36b86968caf1b5c32b469b8d5a1aea312c6c50c491806361860087ef1a741fb46978d2e0fda34cc69b07ed182634c83f68013182400446018c020022667c5b51a411886029862099930bd46a34cbf8b4e340265ec11f19c532d615f8cce98eb168c66b4ba58b4a33625d1c49d096502ee09080ba8a17169c28545d78b4a175a2edc5a50bb517762d285dc82fb05740be417b82ba05ea191c2bf064504be08e812e82db056c0b6416982b605a20b5c15b02d505e60ae817885af0af416b42dd857a0b72261c5a9098517062d185c08b7f168c2df45bd8b4616f20f3c16103cd0e561608394827f047c09f45c58b4617125d0c27d18e50b6615e82d885ab0af416a422780ca089a5cbc0651a612e4e1518cde8137169404d4b85857a32fa5bac42518e92cf619e82d88d7b09ac132822a83870e2c1e5417f8d7a042459e817f00ae2e5a0dfc1bf04ba070a425c02f1095194614f8650964f017c34a417f8d7a043c0bf466f863e0d3a0bfc17f022a1af231ac449074d05fe0bf8b850c6a06445ba4635972e05fc5c282f3164e124415b86bd02ba017c5c98b3d01660ef433782e7174619d425186ad0c6a34ac6a74b9382121af2113c15d044e32d2337c2b70cdd2c5630386709567057410f84a302f51a560ae869490970ad42408d168d3f0adc34f42cb856a0b2a35ec17f034a2aca34fc3bd05cd1a562518d3c8d2712ec2e884e48cbb12f420a4653883e0eba318c433197905fe5cb817f0c620bd4329463197422e14318849d1abd18c60bf8ba105d212ca302c4890746146212bc6d70cba095a0bfc17f174218c408a86048cf302cc061c39f005e030a333c3a107dd18165d0860502fd198628085648c0b18145ba818b15651816318804900ca018c5cb8b3d15662c541de8d35004e)) (q (ReplayFast.packedGroup 6 0x252c68889568417104c2008927007200dc01a835109ee25d410588cf064e258c4b68401081e0eb41cf88da919f126418684af12f5082e4b1896512da097c200826d081e25e410583b3119d2396472801109ee25d424c897504be09c40e0818b032e06844b3896512d619b40b489a9848612c2472c0110e6223944d489ed09ee26344b881c90316280a4f6c4f713da28f40228a0d832e277a4f6c2ef13d126a627b8a5891cb065c47241eb864a0b5424c825f1a1212bc2c8852b19ba27b451881eb135127b626388d091cb239403489d10e62097c13881c108260484200840f024633040208351034227b46d583b3031627e44c98a0d065a0e8c46d49ed831627d2472c1a10022126412f82710382048409180eb0cda2394660816909622e8c12182e9130a28544f4c32d1681239624c866d04be09c40e08409081e274c5cb8695135e27b45d683cf13d20efc2ba824911c91ace136840f0d2a36d2008c7310022004c12f82710382104c2048267080209b420786b31b62073c6d98197034a068427789e5150e289c24e869508fa36d66d5850a9b671cc42778db2919f0e8c0f888ce9b67254c6d98195022a289a6d9c953006e27924ebc9d7008a00e449a49d7927e00dc4eb4db19b6613bc4f28199030236c26d9c731006e13bc4a9818b034a36c65048a870e6712740be47318e66097c13881c10242099c0918731039e0574375802092e3048c08f80b08e67097c13881c10e6632346d8432792e20cac193896c92e325c41968a389b6309c413381cd0e6127464e88181032e24da4e8c9d1031624d26d7cdaf033206344e84daf93be0604501473584e2099c2738c8d03991cce20981210802048c0ae8021057a0d4439989770e6a1ce60b589e28e6b0af452084a10e6a0ca453881991506065c259830d129d1cce2008413057a0d4439a8daf0e66100420982bd06a21cd46d7825f098e1ce44bd4daf857a097c200832d09ee28f42638a4f0e731ce461885c49b5b13dc51e473389ee25d2398c12102461ccc39880208bd7108414485ea8c170eec3058d2c9b5707f40b44da987c60f944274da785820f326d2c5a91b47130420a4da18866168408c86089b3f0e2c1d64d9d857a0afc1a44d9b8a4611f2342c68508a50236046812e9b33102c20283ce9b2f305457682ef184536562a681d58892176a0e8c1d504ca07426c9c3890d2d361e2b08d869b2303441d64d8f888a179c6c6c2a70bb9245e2898515122d362e251817a9b130a0c64d4d8781fa08b26c2c2970882173269ac0bd1a69197e2d0853d03b6197c2e540b58a0e02d265cc09d1971360e2a785da9913145c644433386360cca6c0c5ed1aff14a42e04d7d888a177a6bdc1731875351e21c8d469aa310f46a84d798da634526bbc27b0a2e31ca6aec41b051a11142f182a31936176c2ee84cb1ab935d621f82971aa135ce0ee82069ad7149c6b54d718d321b42672c44119c935be1d78d6d88160d3a6b5c28d0bda106c2e046818d020cba6b4c31b065d359e06b83ae9acb05bc10c4c8984f632246394139852610ec074853f0272086c6b1c6590c913586250817a9abf018c0e94d5d893e33526a9c38f0175354626e85cc9a8f14ec2e54d4182da06ea69ec0cf040d34de1c583cc9a6b1434103436786360d9a698c06300412e7624f8b9c9a570a5c2e58d2798be04da644cc8903e5348636c86c90b61346613581bc9a2f14446394d158a222e82689c6990dbd33be2a085ca99cb0a5429e85ca8d9b184c36646818d021b42191c323082932d6367867f066532460dd81af09a1314e1d5804305b1314607185390459312e1cf802f19220b2a620c03702d502d605a81e6986312642c784b0983b11142ed490f8746243a075c06301d5300e01e816a9673010459c4bd9801605b25d6c5910d7d140e28181e6843b019410e4b9f808208040b64b9b808a0b725c8c07919692d9e23985329677011416d46ad860e00fc3564b3983f605b2257c58f095d2cd624582c8963f035c1034af3863a130a0e2c1dd0459013658f804d038a2bcc0cb8bad008a0bf460e404d9672312c011800b038a2bcc0c581a1032e2f646018bad093a2e5c020866d16ce2cd4107804d016601ac30d8d4501da0ef46184b39838a06945794b2596360b9258fc1c515e62c7c0cb8bac963f07145798b2518062c7c0c58bd8964b07140d08af2963f071457981a5189612740b6824f09612c6e677806a8c03180431180849633077414f822c96270a1463c4b0781ae319a582c0f30175183601b805f162d0d4e1cf82ca838b042461881c50c1a2c1401983d1160e0d4c36b8bd886a706241a94b0785d22d9c1de8b1f00a22c4c625849105ce19c464c8b1918820c2460e86a7160d2c665b383bd153e2c7a589cb67077a2c7c1868c41153f0d6442f41c58c1a2c140198b6700b601c417481c517b2015461883bd092e0b9c3388c990312300c0898b3503022c645d68c4b19a20c2c62988e718390716618805b01d631443068b05006601c4174807716ce2a7c54e8057077a124c173867119322c4c625830b162e127460e8bad02fa122c01882c9038a0c9404b8d05051606f2306c60d163e2c6c02d8071006e2eb40ca8352963730c45b3860d163e0ef41e88b1b1632312a58dc08106160c3460e8c41069a0ca442a4b1980b606345ec80eb1627) (q (ReplayFast.packedGroup 6 0xf3449983bd11ea24cc1de8409081e0f34493832902a623ba462c09d009605bc0338189021624ea194c27104be102420782f305d60b7c4a5893f093202bc6848d3b0382231c105c54d0795054e183893f1a7627a44a740b18b1a34ba025c011009602c40a9816380720c240b1415382a60ca402588c5006e082c0d18199022a274a462c20b00960484091802103461024200840f021e042408a83ad132a0f344db8a1514320e7c2c8c3bd0f31082e025859111ee082a2c8c1530653056c0ae8dae8417054c51e804b04e2048412f8401081e048c08783ad13420e7c38280210fda00dc0dd41538162012c138825f0812099c18684b30932127424d81530bbe00dc0dd827104ce073c46488c509ba27940c08a088163012c0088413080216440ae88f7069602c42508329125e29b4105866c925f012c2c8815d11ee0ca451c80b109421024200840f0cda24bc01b816d14aa068c50e8695043a33440fd824314fa27041ea8a79133a0ecc1e2857307462472497c3290c3706640bf432989f600442c884130802012c0ae88f7069602c4250866d041603ac30d8a3d0652263452c835910a5082e25084bb0812099c105461b8b2202c425080110976104c200804b02ba23dc1a5840904ce19b427d897504171afc30d84d08163259c0588a7509e229b2058c04b0b2209c41338123023e02c401b8153125d02c6025859112ce104c200815d11ee0d2c138825f037625b410580b1148925b627d897492cf164413882670246047c24e892f82fa02a40e948f78242048c15e803900411dbe2f085c08cb7056c01b80208b23323402582710242097c1338123039a1bbc3768021006e06ec3f1446381fa045a17bc26d081e12ec35f847d0b22163428540b189e628e2025c2f708c6012c138826714b225b4058448f83422882058c2f708c6252c0258a8712ea048c08f82f50c4202c44c64463809609c412f876f0376259c49388f71286254c24981230242330449f802d04e2099c25984b105d218844958971039e19b410784630cb6256a231c4b10ae212cc17483bb0d86255c2478b9f1276118c49748f782460484660827104ce127424d8153039e0104497895b128624fc2048401081e0f2c1d6839f077623da4b3c979191a012c4bd849d12cd25ee4bc8c8d04e2012c13381d302fa259e0c58967141227f4310898092f3048c090825f04e21dbc0dd8cc1060525b664681d28edf012c1388267191a1cd60e987e28d67164c258461d832e06844e9448f8b2212c211ec16b0082081a025c0110976012c11e84d3091e12642048267096219b430dc4e50bc2360a247c4990e6908f6008804b05ee252c25d818b032e068450189df14420574250816b0d66004c23e404b85ee09c4090825f024606ec660848f047a1dbc4ba8a3d004a062c0d0896d1406288454784a101d619b410e898d041e270c02583bf00d6187430d8c991a8a34746a78a8b173e26824b6c18b0342280c34a8a2091af1264272476f8932004425d840904ce235c35f876f081e126412f8271037600440ad84bb04da163c285847d11ca13924b2c70907ae1c12472c5e90ded235e24c84b10932004425d825f04e206ec09181211982104c08e82670802047c2c4858d0b0a0acc2e084d10966329c0a8423d85ee004425d825f04e206ec2478123024233040ad893f129612644a1823d004211f4020892f09620e7c2b888d7126e016432d89430c16256a46bc571128619b407585491256256c029860a847b250c24c801311ae24dc336816d096203ac12181e90ae224ac029823d0cb716244af423d9276083c4a1895b1a5a19d432d823c91af004c4a184990812103c258816d11ae256c1e583bb03121d4c126893a91af1634327c1891275123e091812119820c0c4a182eb127d0c0e17e82f514690bde00882710242097c091848f11ae0bdc1818cc10376193a181c30512860bb449f42f7891e0bdc17f894685ef123c18182f714a9235e247830511ad135e23984d691af13c44a9462180e60d8431048cf893e1a4a3b7c5db09c9123e0908123091e069449f8cc10e63066449a464f867634fa247c1a50346249c49d802d0332063449a8937091e1a9c68e892f173e255a247c69512b6123c3328ce909e2254c250821d12661a7c4a14487897633ca23dc2bd06250c9e1de876e83d70484091847908f5058e19d82d882a704840918d4c80231cc412f82710382104c200801112ee054c1a88a4102c6253c01b89e303d6082c538830d03322a0a105c3290fd107ae52e82eb0fcd058e008825f04e207040b18169834a2a0a0b1c19713c6062c0d08169140e289424e89a90cd9054e01c894f008a010e0cb89e280231cc412f82710382104c200801111ca082c021803906a2058c0f58153061a36b20f5c32d0fd1058e200803908260d4401c838102a70c9c3f4404384be09c40e08731002223941058163090e054c19689d7127e010c46783250802103c16a81eb075d054e47280110e62097c13881c10416121c4a1802311ae275c49f8043125e054c327862712c63234495496380e6021246bc41308020b0c175835111ad121e398801111ca097c13881c10416058c209840112c60b0c1968351090d258e49f8307119f13dc4a5448784be09c40e087e882c713e44a34153890e058c0a9819513a206640f8893b0942) (ReplayFast.packedGroup 6 0x15430e821302a6012c032810b0651006600c8267093a102424c85df02f61874109804b001605b402a8153065207f459c840f02d610041d78763096e0ac42fe85f716ea2e6c22e83108ec7187402a821302a6006424e88c482f71874109805502a6127419485931189006630e82130096002c0b6805502a61d8c35980190962090c462827104ce018c0e9817a8ec71874109804b001605b400d805502a6056c138826704da103c11684b10652018c0bd81d3097611f428f850a8653062c1944213807a084a30ec05513a2127430e8935032a24ec359895e8c3b01544e881970c3a127435989f08d2b09c41338ab31abe1a52302c92309ba246a1a0c60f0c09084e0dc816a80ab042408783410ec60454204840f00aa23cc18583cd0f2e23d4453805f0096065410989ae91eb017c20984090802103c02581950426276a453c1230242017c0ae8021077a1c223cbc409081e0f344538189081e10041d681210246264c4fe879713f123ce08a876300aa102420786d700e2016c1e688a7031227f41de827104ce073440248a7831226ca02ac8a70dae01544fa48a7932a26dc09084090802103c091830b075a28541e68a190f2f0e7c1de87990f2e01b40104055936e01540aa89950812103c038805b130a0f3450c83bd092e229c0b18345143a25ac1788b08914f2654200840f075a28541cf82eb12250d061a08763801600cc02543418ec6045451083410312280a3b1c1150682068c0c689f48683057402f88f700960d042c8c30f00e10d061a08d02864f0d843b188a685ef0e8c4794213837231020b4c3c511e9010e24f84e680232464538821305d205a4520801113c600c42458043129e0c345418a5d09220674512810d138e1a7c3388c9906a6044c4d240438086004617b800b007a004217bc2f7173e084c1748591150624645388a5d061a253c02782f7134a05a4520839f064e05b40fe8a250e7234bc54e47398af2182a193c5710b0a182c02642f7923229c4109859115060c344a78a5d02d22904174825f04da2a64699866519d2332454e849b064e05b417b8206864f084c48c8a7114ba0c344a782e902d2290454c8d330cca33a46648a9d0cd632ec1ce8b39144a15f40c783ef140e0ef4193459182b605a4520821302421024200840f024606944a78a5d0e722a641d5839d121e01b40838021138e369c2c8490f842606944a7873902d2290452e849109020ba412f826d134a00bc1a9866519d21a7c4e3816d021a081a39cc213034a253c52e8169148212041748cd1144a15fc5cf89a5189606441dd83bd140e2a74193c227138d05a648c8a7104260c244a7830702d1084e48783270426271c02e896c84271ce44a7897114ba038c503840904ce09b42078115079a289411483bd042620a24b8c90f064e017c4b6ca5d05ea253a487c90f14820c9c024891914e21ce44a7805b00be01744c78a0714ba271c32d810f02aa125c4bb8b0913491ce60d28a83121e2904193800b123229c4356827104be07040cb8738921f0c9c024800b12e225b402f894f032e06844f18a25121e05b24b6c97912da281a4bcc971064e09c42048267081e016c02e81cd14ba271c1e683bd11dd25c61758a5c864f00441938a5c8cb700fc19e8d02864f25c4541891914e2026419e8a4105da25c4541827104be0474204840f024606944a78033012604240de89c7079a0c9c32d409984e2097c08e8123012a026401e81bc92e325c452e8c8d131e0d8466c8a9485df0bbc1724971923229c44b8894f14ba012c3568a4105de211a4b8c011125700cc0384919923224ac4bb836904e2097c4b3c1bd12a7104c08e840102460264049803f06912466495897706d2104c0908401024600f44a98a5d123209c41338967131e0d640e6880092cf016c4a789190316281a48cc92b12ee00f44b3806300be01944c7894f14ba0d640b689190342289248cc9c714ba1024200840f167207f44d28a99075e0f341de83a11231243e0148b3903fa269454c8cf1121d259e4958977024600f41b48401082604844a9ccc10692340a495c0811256263c4b3895312db062c4a74967940e018c02549539256263c040805b0021196e09081230cb524ae040827104be07044958a5c925f07ec1d7492b86b21faa493c441026d232613e85b2918b062c5084623831606945014329834227d20a9c04b0016054c495806304be09c419481c102d62742194c3290096054c495806300c209c413388c5039e188c4af88c78936162425848c58652012c0a9892b00c624dc0c4801912750bde2c684b08033006400d849905ed0ca6025815312560ca44a54623926624dc4a1840904ce09b4207895b04660f541e2821711d10ca6031818d126d054e0a9894284230cec0e041538096102420788c5126e019449983cd077a054c54f894682a7012c462893700ca24cc204840f079a054c10883bd04e2097c0e087ee842309c404e826703a6012c032892700920ca449983bd042234fa194c271013a099c0e984bb009605dc0328933077a249c02480190016006c12f840104da103c0dd8cf302da08442688d9b0a161a4c2e04211864a0cec49f802d05d6258c311862719d219a410882e682a7012c0328933077a102420783cd02a6254c1b088f482a712840a9894b1a7613dc4a7415389421024207804b00ca)))) (q (q (ReplayFast.packedGroup 6 0x297614185c085470a8c52e4767884a31d42e084c90ecd373e29385bc94fb178453e4d2b854234aa6e6c50d18cd372e0b981cc9b9300dc0b64a2598c61b54512826b1421371e0d58c810db2191c5084dc58aaa370e07e83d09b8307c45d04d2184f203042754c8981823222640c27d0c761b246404a11852e28424bfc29312fd32064878c810b6533966908ce49b7f0a546a84dbd893615ba6b1c19f180110ee022816c843703a421d821b1ac604d231ec29b056507ce31e81f28b5f09f42d7890e9b7707046dcc1bd1b6f00f40b64db58332065c5694db3880a0d2a6d8c2c1057a0eaa6d7c03d0076080a6d6c4dd087a14ec36a85c8932b13844ca423d851208f26d5c12d1805025e00a800b012d32b622082970269249e14b892681bf0b4c06f8cac9b0f107c1a8840b076500c617480309b0711b42584d7b83222b2a6bcc47308d615aa6b7c38b1acf0b346564d5f82be05740e74d4d8892177a06ec287133a03746014d279b0a0a5c2208d2682f7074c0bd81ce9a9705ac10145cf8a82173a6a4c38b083e0b341d54d459a8601940e649a98b4e26a26a1c1d3039a1284336476f851214a43b7450f8a1e11a2046c427050e023269ec3930829300e60182029a6b1b1c2d94a2588820a5c63186d5144926060ee89809a671b7c2e74d31883e0d22695c44b01fe04fa688c4a30acd16be32185ae9a1710341ff83ac9a1311346354cf980b6017c0e64cf181f235ea677c26b03ee06f2660c5a30c3e026c226849f148132e6237847509c92a2e1428167151532a62f282b2991b06840d2818b1769317e0c48aba98a309f42754bad8722151c28f89d29683163c2fa4a09850a2822513c2970882289c6c2493b95e2066455b40b18162252c0d1893a966b103c20483cc964b07741144a8f81022a3a506c27d141916be36985ae961b24f40d1894c96131afc258849b0bbd2ace25886bf0936176254fc49b0acd2a7613e84eb0c8635e254cc43b052e1a4c0748a26952b07d413a4a8f8c2e243a545c03303752a1e24e81ce9507017c3364a55854e295253ec54f0c3d2676211899c94f30cac2d941799b1605e403283d094e3107c6b74a5d8ac2177a52cc52b01ae08221d3c4e3074d295627184e1138d291620583cc948331ac66a4a3d8b6a082251ac103022d28c607d83d0944f317c09a4a258e62314409a4a2187f6102c1a84a1982c22742508cd851972249a506c5b31906243a504c0cf1381281e2d481af04e9280e02d8070938302444e049fd81c6346a4fcc38b1a1527d60408cc293e304840ef8602814f09f44f884ea814b029c05240d982ce034c104408d81b202324f8cc83174115ce1668d9e868313fc2b9834093db01940be49e98a5e081a4f2c20911ea0ec24f1c4bb0379277e142826b03ea06ea4edc26b04ba09c44db40a5814a00824ebc33b0625274e0f0850a86830d04473423d847a081231ac54d0c6927460ef8020938f0a143018c7b03c211f24e1c41f059a25e41d549c1884e04ba4a9c1cf1366074a2afc4010826254c1a74559854e16942af8559136f31ec58682749367018c33649af82d211f400f80aa9353078413a49a58c3e010c04d49a1889a0aa42ef499d81ba04ba4cac4e308f9264e1c683aa931f06bc579498d974202f428683b0930b0a2c04881c093030a8413a497f81d225ee21d813492f3102c1a44977898e16ca4bac0d7076125c60ee80f5045925b60d586408aa715242a9847c8c631684318496b861a2e8a4afc2fb12fd253e1518d86926b0e2c6c8433386d60cca48dc4411a5524661438d3c86a700bc1a9473188821cc2349c2950d2516fe14485be921f09f4095403180622cd247bc2fd1a6508c602b823091eb01140b548f386161aea3cbc29718c61b543cb48c59aea001c62e479788821cc409a853901c60f3a3b1c37708a5036e06d812e8e630a5c2e5469584fa18ec36484eb1a6a2e82349c43919dd19ce22282a30bb518ae29583ae8c5309640de4625886a168422986310d42136c63186e1013a04da311c0070b95187e22682a90bb518761fc84030a56359a2dfc5290b7d181e0e781d300ee34c2247c4cf18e90d0e2a58d48866f0cdc1a18414827704ec15380ac8147048409180a288cf149c2e0430386761342177c2ef14aa0be451a42ef85d60bc451c417b80c633f20b4c01b19f1054e268808f09a5028e0ad803d0041021624082c880d732a42d9405586762e12013c0110033006402a80a30426012c00580b102da07f40fd862300c60194024801b04e21024133840f034a29644d0897513862634013808500d61a540e983d502d22a3a042c07314b2097c200826d081e0d841ac8a8714da12ec2508cf30a161a4c2e084d1064a0cec04283030c4a350a051c1a51419015600c805502a6252c109873080d7006431184a1016208740d2819714b226344e189df056e013c109804b12ea002c012807302da07ec4d080b3014618a431586250c0e19cc30f896308ce0bbc0358325147a0ba45c240b1834a123a00cc61d02b6084c025801b0032126c05884bb1a961afa058c61d042601540a980b102f60684513417b80aa187410981530162012c19488a70f2e018c3b1836102f5229e0d08a188f2f0ba45d14763834226120bdc49300aa18741098153016205ec012804b00922c920bdc1a112d502c605880198032) (q (ReplayFast.packedGroup 6 0x283a287c50f0cc924b620683ff0756101c1e58a9b148624f402649298b4e168c5cf8d0b0a5d244e38b84c70df91ffe66c823304e609a45d181cf0ffd1b0e0c58a0a864f0c9c489862b042616a42d28941125224bc1be88d7005a08cc2d482730b4e09a40ad8955092618844968931096226bc4a9820f12c216242c7895d12b20eec36149318b46169425685f512c124be25b8ba3127206244984913864e244c4a843278b5209cc2d3840704d2103401b830d19b23834038805d1c8e075c0b4849b064d244e20383ff081a2504242892f12b2244c258849b07560f2c4ae893d873a15d41dd891c9227244c72f895c922725644a082330b52169c20383ff081a056c29c83ab07960e741dd89130f3212b423e4931927a164c4b0492f928208cc2d385a3173e24c4685852f0ae216144ae83bb189518ae2d485a309a108ce11982e90c562cec72e48e988220ffc1a58213069118ae315804101ae05b2315c8e905d212dc119862b08763972315c3ff081a18aa474c8e90466253417a8a5a91d308cc18282f3128908ce01b816d04d239ac02d805d00be006c2d482730b4e09bc0ad88e913fe26fc4978a5b08fa073424d823314ca085c3fd492f9cd6017c4ff8191125d23a617988e8925f0ba41ff840d1cae396c59d8cd1125d23a6735826900b6101c02e805f04e610340e68e6d1cde126c24c832787aa0454134826f0466101c09f8327136a06244dc4327864e260c0c48986864f0c9c4fb8a0f078a08544744327864e06245144e6f822a28140c48a229cdb39ac00d85a90b4e056c23e4e6b806e39a617480709ccf399c17c82eb14ad399e51b82f1147539962d284e49cc7169c2d284a30ac90c0e2d485a309f613dc4a4830312a1398627d8a3a951313cc544458b8b162a4a72fc58912c123c626e88f085930cb41644e5d9cba250417a8a369cbb0bac17e89449cb70bcc50d4e5989e229da72bc2f305f628da72ac1091389394e50d805913ed3946500805914ad393e2d485a702b60af423e4e4d89e22a5a725c4f114c11206240847f1491392659d837d1735391e02f8e0e9c8b0ddc263806a9c870e7424485188a870eec24a85429a67192c6994a558b4a2952702c4351c0939061408c809b030a2420d8d809c7f18ec3648129174136de0148485059511960fe8db687df2c3c1de846507de146435a868e9c7b09b413382289c6b38d461482f9182538d61788e349c770c741a74e39877a0fba67bc49719ed38de24d830d096538d660c82eb185138ce20b83aa9c63060c55f4007886a114c00387309c5f102c1fe83aa9c5b110c69b4e2b8806117a70dce1b1255188e21986229c53107c1d5484586f22112713c05f02f9348e20c8d2308bd389620b8c668cbb13442d4865c9c4707741208b1e9c2b14a470a4e218bc2145430f84c90685379e2f78de69c3f0a9c2ec4e1d89922bca6c8c2971a8d357e13c84ea98bf108c6c84bd384e2009c262825f0381189614b86248c0f357c30346c38aea1b0a5d7c19903022f4a2aac555079529661278a5895a7031c5694acd98be2ebc0c58acc98bf068462f47e1886610d43f04e1b802a002c04946458c8a114a70cc3ad007e0b620dac1b50985385e20583fd075d385614485c48c47188c2294b0582b62c1268cc4290b8933be13581dd12a5032e00781df0196352a4cec2871339011e0b38046997f02540b38d191b5d0e3e1c78102991b078465f4981823e2602586cb0d034206945114b0582be06f2569c393160922fe07e8b24917b22fc1ef83e5117922fe45f83d7118124961428cee9247248c1ef83e51241248e49283d712452b061448d9b0b8918666468619031a068c55c4619991a2b040c48ad2826710d430c8132960b077c5824cbf8a4a32fa709c209040e0a140b54e118722155c1e7490b8c7604aa47fc8ff12fe242a707c03700e1191632281349c1b00dc5014cd38b4a07746694e0b822a0822704c0f7079901860308063164936a64bf882093a331ec4e88274909336a443683e910911b2e22786cb07be0f944344e0780c2016c08b4e0588a6380e32281369c03081c28089e89b9f005c00580e08a3b147423e45158842373a111c11f044604fa060c515018131fe63f85b29bff03e40b9822e9bfb03440974935884624d2111c275016f088c05b4dfb801a002c0544df9940e010a6fbc1e704e937d618983849be70a745594df1848a0aca05bc0b70a0f141c0f34def83b6086e149821a9bdb10841d54deb8a562c7a4e0c28b1381036e211828b0116036a6f4c2790351173e14a85ce944b0a7c512424785060a641234de7850607ca247c28d091d3796146851b0b81378e14682749b8337042754ddd883e0d446ee834e9bc312ec26840c184f203046904cc18552169408f8c7b1982326a055c01d002e02aa6efc54d1a35377616683849983132c6604ddb8ac2346a6ecc5090726079a6ebc251056536ee14684cf1b75371e14d82811b8d11de238847709c9375600e800f0129284663186d51421374e1c683ae8b9f10e42e74dcd8a4e2dd26b2c4eb174202f46e6459b9a42320c6bb44678aaa166a123c5ef048e0aca0f9c42108cd030606081f28a7b078c11641a98a7a06a232fc2e907091966293859683530a5411b81db02361104398891b0cbe1b6c04e81a90cb235940e644a58ad212926e8c5010acd) (ReplayFast.packedGroup 6 0x126c537418d8d463172042c003087606340fe88f5010a2e1418483071619063600188f5031a2ce41ff840d075e2e6c042c33d067602120c6c00311ea09cc130818d17360cf410841fb89ba2a8a0c6c003087609841378b1e82b7297c1dd804c805313ec014415589fe34b467f8518805300a40018e4f080e0ffc20681550616296c0ad8cd116722a341d789a307422a2424f8a9107960eec434415b8052000c0aa830b057a16a42d38a23031228146798a8882ab000c727843b04662cec0ad815501ae0e5c0f4826104de081c29584b71446268c0c48a0509462a442bc800682b7000c59d8b85005210346688b390ca5055652d849909e62982014c3690006393c21d83ff081a055424e831516762c340fe802882ab000c7278155060613cc4a6849912a9055627d84f30d86000c727849903162812075c3cd0ad102161398261038100a659c83ae8007000c014836911d213e43158a5e8053000c014815b010a296c0fd8944810b056c0148085000608cc51b8a5b056a12140c68b3901d6266c53188e70cca05543598a6a82ab123424c849b093a298453289ff097213fc0aa8468831b000c0d08a1a82b700a427b808481d7169c2d182e0810b000c51b8a5f02b6296c725821312de00b40ad8a5b046618ac19280850cd2189c4b1898901d606344ff415b8b52169c2d2815b03f625140c589ff093a11f465c87010e36137453041fb861a25ac25b89ff031229ac2c98a1a8053295c001c00303f6087c0148a6f059229ec11981a5034606344a48a1f140200dc5938b3902da29fc163899e859306940d1894919a2287a014c00311d218ac10f81fb000623a411985a904e6169c13483ff081a056c53982c914ee0d0423e849b093a29fc5008e51005225cc0e7818b0312252450f832719a22ce44c58a7b133e0ecc1b082f680531214014866519d234b21a0c01302d6087c0018a73059229dc25c849303f6121447482b7046609cc13083ff0b4610340e08a810682287c59c859308ca267c1d98a7b0746239c3d086e30a1e1e721a0c01b04e609a40d081891292280419381d30e650b262d484991cc9087e2d485a50592235c00188e90c56087c27c8a84843f000c474862b059209cc1308353068202040e08c4109ea087a1a9c5a904e609a42d284e5015e12840e64341800603ac1a0803d031a069449c805b0b210d060c68968864f016c01b8d05028233f2164c4f3000623a431584f9152d0b1e0f4834083f7000c47485a90b4607ec1638a3f000628ec2d485a509da235c52342c7800639820fdc4d1148505c627d8a84805300b41644003805208cc2d385a300060b1c51f894d009e05c40fd8b9f1a16268c29a839f03fa045c3058a231522063c1138a0483f705c401482c7147e000c4a6831304660ffc20683ab151a0e7447b89150cca19ac6748cbb199238e454889c5044e28140c7858b144505c601482c7147e000c189823307fe168c206857112520eac54689170afa0e742ba88fb14462a440fd817113450b1e00182c7034a2502163c0290006169c2d18b0d058e0b865cf81fd1a1614d2163c02900060c4c11985a707fe10341d582c7034a25641ce818d0ed224e424384f112a90b1e00184f7043f06944a84003805208cc0018b9f1252334410f82c705c2068c4cb42c7846600a40018b9f12523344163821e85c308cc0148003173e24a4668821f0922342c353839f0cca33a419382e10b0628ca170c5a90b4e101c2d2840d079628bc1dd8d2d0f3224841708e5319e613745144327846600a40018b9f1252068c10fc571147e268c1cf8109138a0ef458784611895001e1dd86550e71000e014823307fe10341d58003147e2a340038e55144615f424483bd1896043c4d14007873a122411984070b46103408989a306a619ac3178cbb021a0f344e283bd19c619e4289891e800708cc24884810006292410f869f139204340018006843f08cc3388c9906a6269c0898007834628b2001c003000e08cc248857b031a27ec1ce8b0e800f000c0038109136a06444dc4007821a06344da40038af6124420683ff075608cc00180070d3e19d434d821f073a0e84526899909fe150c10a8b39142d087e1198b0e800f10341ff83ab0902000c2bd8233000e04344e689bd01df0e74000c3bb0002182a003c40d07fe0eac001857b005216640d18407081a0f2c5178a1707762472001c49104662c9c11380030d3e03ba001c4a31506083c2068407044e0f3459385390af60da411985a50ce219d464c820d1976087c02b82c7073a34740018006858f068c50b421f844e2c9c077c1a31371001e1de892107d6001c0774171947e087c5028059092e1694473866509d233a467b83b70ad2083c0b8421f8b4e1694251821f0acd05a62d185a5056211742fd402982d20c9c11983bb199219c433a8c9919760684014857511ee199c50b8b39133100a619381690ffe14e42c28929034233243388c9904662924516802916720e7c4d34029805236dc163892d064a18aa48ec39d123916162d485a702b612b423e8407081a14e41e583bb0e1105a63ff8327046616a42d3815b126212b423e8169002605b42c28a4d0b1a068450b458583d215c449785850b1a24f411381a1031627da49ec1a1145a26e4244839d07dd24be497866d048606845174931864e34bc69c892f8316))) (q (ReplayFast.packedGroup 6 0xd043a3401380221d5415e82c100ea1d4c1eb801280eb00441fc875500ea04f43ac874d098e11d42d584d1057a0b0410583cb067e17ec3b085390e8e307c21982950b961b6436485ad11920e7439084230ea104f63aa82bd05820f94009c75118be004a03ac4270027087c3904011858e004c2328481002600442d1833080270afc008841b057a01d41a5801f00260bbc267814b012501d600885a300ea12041d54075858e1be40a5801103f6116420d845f088611d412e84d5051a17043308013003e025415e8311027a11bc08a8109096236040b6807508de006c0dd81ab02fa1c240ca818117622ef41e28b4484bb004420d845f027a11d423781fb09ca326c12c825d051a1cd20fdc41b088a178c22f4011802207ec012c2c70e2e009437241fb823a1074181401185ee0b1c008847508de139423c87830f261eb41b684dd14ee29d40fd4479804a052c37242f7858e0044177847509a60af420c82bf0696024423c86e505ee1c5a0fdc3ab188d004623a801108ca1342008c1fb06620044232891283f7117423a846f09ca12141be876503f61dda242c45d090a1de42468792890b11d423784e508ba12143d68787091b131c550448588ba07ea22cc2bd08fe0c3c22c837d08ea11bc24083310606168c27284d11226393454244818036004c681804a88ff0b1c37c44798ee6087c391446586fa1be222dc44307990b2614d8cec858f0ba423782c9058e12cc22d42c985d211bc17582fb05f20b24163c2c70cbd116e15e845b18220bfc607445b85e60bc460a413d8036007c09e43eb85ea0c1417e8c108767112420a43a385d60bcc57143538a4e0af41608dec84171124105434d85f62ba2198c2bf05820cc21a0c4350526191219fc2c10aa90bbe20c8d9c843f009410f82c7858e0af41a0833f05de11741758a6686830b1c15e8e6708ba0bac535433f857e0af416083ab1c6a0cc622c845508290b1e15f82bd05820b1c1b48e3508b6115c73382ef0829087e012821f0026006c73442c98966308a10fc2c9004a0af410f832d15be0bc4570432d85f20bac573421f8592009417e821e864f0d4c62842e3848222fa164c65f004908ce34088c8804b00941648705064e08cc387420b8582082a119c23306620cb41718025057a1a8c31d86c9068231444878ba1119202f4040850d098a361c382432d804a0cfc351863b0d92243c19688c8867f08cc198c453085a10d4217843105820cfa171c233069a0b8c229842d06610d3601282bd0d460d0424043318582114c21784330efa082c3c34025804a08cc16382bd07d60d341d186a306621c3a1a6c465069a08cc16383b30f3511961a683eb004a08cc16386f9058211945d086d10c2e1a7462880bd1ace1e6c198c33108a511961a6850d0e0a107c6d8434d87d60094119834d0662114c1fac6a30c761b2462883a117410fae119842d069a114c351863b0d9231445d083a1057e0af4216823307f20d3422986a30d922324262863b121e02041a883a3076711943bd434d84660b1c3874331858210bc21884330f1a082c3ca402584660b1c13e82bf057a1c3c012834d121e18fc31d86430cfe1a8c369845311920fd421884c506620b8c698878f1a2e1e221a6c081004a08cc163870f0df216ac15f8479057a0fac23f834d0ef2338429783b30f110d3611982c70e1e009404083eb08fe0af413e843108a61a8c36488c91a2e13141a6848187461dea23fc2bd0efe1e3c1a68431098a11a62298c9511910fae11982c708ca1c3a012c02504660b1c38782c1121e18ec3518453085a10d42178431067f1cbc704878c85c7114c21682e30efd009611982c70e1e009419f80810e260fac37e846584fa39144bb84c707ea1a021f5c2bf1bba0faa19fc2330b5611d426288c909a217d4368833f0b4a1a74229842d086a10c4635811f0e5d0b8e160845307be10d43be8e090e59009611982c70e1e0af45278a53004a31ac21684530d461b2446482bd08de13dc2588c1a804b1c4c15e8233058e1c3c37c81250026007c1ef83eb0746107c351809508a62c0c2188025061a306c2bf811517cd009615e8c1315ca013c0128b1b05c50fae1f28704858f0fac22e8459058d0fae15e8c19147628e41d543b38a22305a17bc37d05ed08ce11986f885ef106417b423386d208cc1d982f708321c3a1d9c6fd06da1c021d5c45708b631aa119c36907660eac119896487670da415e831107560bdc1fc81091b4d0eae1b983770ef10e8e31d86c9131a31421b0c44b1c110d4e64188c8868318ec3648c5107462e82193c2bd0582105c19383ad0a1a02f40534327857a0b0471943038b4a111463542f7857e0af46ce834b098a0b860408a0c85930e741cf80a6858f0af45278a5308aa31aa119c2bf057a0b0420f83ab1a620d2c28684c5010216ba10fc2bd06020bd46074211897612fc0e941fd80720b6a042c2d9075900a60ca8bf4800700a404281fd143e000c0d18a6e80070214014800303fa287c727849d031228020fec21100520214001843b03d2393c11981fd167229ec4cf83a1043e29bc23f8e590942127c52b8e5102aa29fa10fc029010a000c21d81fd14f62ce44cf83a107fe10341d78b3b0422393c2d28499095a181453b4211805202140018e4f0876087c50f81fd14f615ec2ba8210843f15e42bf821194fe) (q (ReplayFast.packedGroup 6 0x104c1a48cf900760c5406b82da825b0a6c0d581ed0c8209fc10281f504ea048c0968cbe865b0fac196826f87462b7a0fcc1f904de068c0d08ab484df07e45c381a5155d07e60ca8db483db0a6c10284c5004e180c0fc81ab04fe26a401d89f1068a0acc25d812d082211bc0f6849f09320b24682815b899e16640ad4205829e09bc13f8003040a080c2d185a505360acc5a0810f1619025600a800b012918160ee8241040d175e2678984836706cc70e45c38852031409745ad8a96138c70f459182d2176a2c5c55d0aae044a2c2c1ab039a071463c457d8c761b246b2448588a6121419745798892175a2bac63b0d9231443558c728acf178c14485c08acb111420d85db02d217722acc06f00da00822aac3f91b6500b601682ca8aa70a346f28c9b0996044a0b4c49f193612ec0b4454f8a9e19ca29ac1ab0c52321a298c443038514762c984b6846308c41e2867680230044710451980222b02288c0111431143e00889d0890f004428e447d80221d9a238c0111329029600880a488df004452a44118022271a203c011136d0ffe00889da87a700442ac43458022181a1a1c0110685028e00880a2858b00442a94269802232c2130c0111b35085e0088d5c841b0044362420b80220f4a0f8c01119f507b60088cf282e300442e1416980223352089c01108f900860088020821b04340898003034606644ea40eb880e169420680ea821b05a4086811302e211c425941718022169c2d48cd90b4611f424e81ed02e2134c10b8003032e06844ea41ed84e609a466c81cf0006169472e820d145206544f3415b829e17d2086c1690226043400185a704c209a42d1826f0212043c101815b00661b5c114820b03e207b42c7853083e3103420383cf000609bc130820303e2000c1a289d483e309a41378229000607c41a289b083e3000c0f8834513dd07c610a83bf11f1056e001811304c204342d4827308220ffc2d185a5081a06ec26984870a1e23cc0ad41ed800607b20adc5a30b52134c0ad41ed83da27544f581ef1321056e2d185a7000609bc1308203081a0ffc1d6853502b611bc0f688cb11a20b142638a4283db33ac0f681f1132d056e00885a90b4e101c2d1840d0e6e238c23e84c709360f340ad88e08a1f0ffc2068407082232cc1398261000606ec1378113040604342d185a5090e23cc46e88cd111a0eb42cd88da890f0d441a7803905b611745a083ae889712745414345832a06044fb420b8b12143a0b4c113000627840ca8a22822704340b4811282e3000c139826103760d1410541138226000c24389e102e2112c0cb894c889709cc1308003037627842258181140905c6089848714de05c454485a31915121e00184fb0c35112e01986d682e3044c0b884f709f229ba0b8c17114e5085e4aa84ef12a1044e089810c841b23c447541138b4616942c982b10bed04360088a6b0a222a4c22584b5154a125408989ad000627cc2d485a7080e10341e583bb090e14643b6867508fa083424e8a13030a01644b0810d139e085c6a7448794d6000c4f984870302284a2a1c49b0ac9146667b82e71426015c5cb89ce8a23000c0cc89f28a1f169c2d28a9e890f00440ae85a90b4e0bcc549849d08f9112e001844b13e5044e00189f30226112e0ca8a328227000c4f9819702262582030c011053e06ac0ee865113e2048c5e98daf004201846e5425d853a353210fc04511ea2c4c0b641c58022121a0a1c0110146012a012c2411631007e15080f504820712008c0110ded006e22285d68023004400d801f0e36087c0a18024803f053c387801f0dfa097437580110866114c3508ca30dde1b8404e870109ba0d9a10fc44d09d1007e375801b02861b940a7870f04ba047c10f87170b46123c19884250bde1c6c63587130866112c22987010e1236b4350401b8dd6004400d801f01521b84377425d829e097438744d58532135227ac23f0d21125e14e849689db0a6c64344e98bca2e9226ac23f038912e60d3819d156d11462288195033206045da447f9422325a23dc29d0bb111d661f84f1186d11be00189d9073a27aa105c273041511965b8818b155d0bbe13f82ee88b30a54318442798fe3612198c5e5091d0b0648586a28417000c0de4013851235fa008c47508de1394160820b0022004c19881508027004c160c20b0dca087c38b80110e1e0b0422c836909b60a0c2128cb9053a17941988c75098a119422986a50d6213f425382b3070a045423d42c180220e0c22c420b88ea11bc10584e4857b000c13982610379082e008870f0416169422c82bd05820e0c213844918be1b2a22cc0110e1e32e4105845908fd125e1418ca888b311bc15e84b1061d0d4e13f845884bb0dcc380420b91ca082c128829d04ba0a0c159420b84ba0d4c3a8820b07ae1d4a12ec25d0e2d12361bb8844890b19fc3524481851a326a23cc36b08a50cc608f8330805306640144465886210d43974427823a109c6354459849a0aca20ec36d063632d21d5c00316290cfe150897086631694684430381a2270217bc28f025d0bbe11f8d00858f09fc163421b83b608dc29f821a858f077411f8206857f1b1c6bb425d8dee087c0a486e4827b09fc126829d056501d62958974802700443aa80130eba10943a6837708421d441fc82c107ca0f5c3ac87531c120f3419f872b01c6) (ReplayFast.packedGroup 6 0x10201ac001005a164c256849b093a12640c4818b15b6041c01a83bd16a100060168593095a126c24e849900022ef40d08ac9006a041c1de8b48800300b42c78593095a126c24e84990ae2186c0008041877600d2000c60d03422b1c0ca84f309de2ab455f8ac3008201543078acd0912000230dcbbb17720eec27984ef17662edc01a8ab9032e33245b8867100aa326447b8acc806b041c01a83d114060744477460d97722f745ed860d158a013c39c8397073a2cec5e1460f872e0e7416d8aba8c1b2ee4562819b16f1181e020816c805b12742c9802d0c1a181a016c58f0b26126c24e84990ae2183c5d88bcd17962f3c0ca84ff09e613bc5b98bc5179237240b1821303d22f040168afc8c1f06240c08bef17e22fcc5c184f309de13fc6e48be917da07a40b1821317c62bfc016c489073a390c307802c8c1b062c0d08bb08c0f2b3c0c48abc84db2d341dd8b5082bb057413642f782ba0bda2acc15d0ab1162e0ae858a82d305740b4455382ba154a114c15d045101860ae806080230574008451982ba1462243c15d090d11f60ae847c88e3057423840a582ba0292208c15d08210d0e0ae8342858b0574162426982ba09a2130c15d04c1085e0ae821684170574105460382ba1aa20b8c15d02e1044e0ae81128043057401045f3832e2b2a2c8c18b156d161e0c481951559159614485328a9f099c20485dc8a93060c5eb450f98022efc0c38b8e8a170a14669415f854a057a039c4250b8900260288073001113d62da8d1e845b15240f2822c86730474224838b067224d2255c28f1a310836078820c805300a40bf44838892120a246c0e3144d0e8e17a83a2890703f46ed4201882e08020dcc421037111de140863c88df0a6427a427384ca09ca235c0030c19119e2f3854e882713344c744118b462902200c2791b810ffe1438daa87df098c6774367849e37aa1a4c24908cd0d161468cc084e709cc1ff42f78892162c2ed426d88920a0c14e826c85830794285426d8bca164427442398bc207ca118c29d0bd2365203aca5911ea01d2114c5e30ac905760ae86ec82bf168c6f1415d8de61ba40ae84ed02be169423b4215854e09d2103c4650302065c55c415f8536057a102c11107590806221845e82c310a417b415f82be05841408b05003209d20fbc443082e0e2c6338587079d07b60ed8c8883b30df422f41b98a4e319a0adc4491bbd05562fe8c9a82a70964114412d8aba15e2077c36d06cd02c62968b0681470de41b9884680931fa426387f4807701245e98205053627c40d5827f04da36bc1a282b30076081c1018c31014633e40584049840a0a6c4f881ab0c0619440968081009203bc3208925007a0d1426d846f02a602445ba8155028a056c3e3815b08b21894444415b82b610cc318845304a60b020adc15b0fc2114a0adc6a31c8222120aac14506e61f543dd88651b8e219a0a9c1ab040a1944096829b01de190401e814903b103be14d827f056600ec09681ab1352081409c815301de051467e415380ee06e410485b5035612ec0a98e070a1d04e60e981c503990126096803b053609fc1598049027206e451e4139853609fc024812d040a194430181ab0c8224942e2803d16ea10a40ec4049825a0a6c102865104fe27c40d582b302aa190401e834508de04e402485f302b504e60d581550c8204b4102829b13e200f41a2846f0ca204e40f6815b8292056a0f6c12d0356190401e829b040a194413f82b3029a11740ec80890a1e33e418a41d99a0a02546a1413983560554320812d040a0a6c4f8803d068a11bc3288139170a02440a7815b90fa20ac43f88610f8236fc72086d8827306ac0aa8641025a00f40a7815b140604e20adc29b03560814328814f039a350c02f8139827221341c284ab1b2d0556096829b035609fc4d4820513e206e40aa808f099a0d1420881c5093211420aac03b025a06e4104850d098a020414d8205035627c426884bb068a022c0a7887d0b5e1f0209cc84d06e22182096c27f035606ec0968205162604e40b3829b162e13b425d8499082104e614d82050c0609fc0d581bb03ee0acc589815b0b32055408483d10271056e14d88cf09da128c6774139853609fc0d581bb02ce0814301812d0ca2350c0a78c7b13e2029404e81d902b607b443d882b10e608e409c41ed83da0f7c416886301d207d61b9813283db10d442f882918ba0a4c701415b8fba1f641ef87da82ab081414d827f18f606ac0dd816713e219440968d43014a180c0fb8b13135200ec1598619038a26cc23584a303da055418a8599013a059c0ad82d909a20cb42f8811701c621342468bf9026622ea0f6c25d1469055622e838313ae0e12096c29b04fe06ac4d480ef0b0a00ec70340ef8dc2018c27640499a721afc276403b8356081413f829b0076277c5e982748077081414d89f1035609fc15981e900760d140f6864103ea080413a80270146012467c812d0692336417486bf0ae2162408280ef067a055427c8a1c82ab06844ab8943126608544ad40ef81de05540d08a2a82ab009c24188a702aa0e745258a151376085624a84ff042a08c20aac3ef02aa272a077c957128624fc4ad848901dd0d2614d81ab03da190413f820503ea09d40518cf905660d2422e865b1be90d260d581ed0c8209fc14d820503ea09d40518401025a))))) (q (q (q (ReplayFast.packedGroup 6 0x284442a86a10ec504a614d81ab130a28442628d34824b231442f40ed849600ea05fc43f10bd029e0a6887280a30044289805118da029c36880b3017e185c076890f19b618ca020c6470db21cc4656853901c61352008c0410c3618fc00840418cca010430d82a9056e0ae437f81251956027465e41258c360dcc37f40118e220d6c00881250ebd004602080110a9a268426d81250c36189c3a74011802218c430d40118082056c09881290e2a010409280110e9504a630d812902d21a8c31d82770e2905a63b1861a82630d9430d811905760ae42cf827d026205a437d8707085e1a5c31c86a10d8e243c53c845282d3186c094836504fa167c30d811905760ae434b860b0c721a8436380bd121e114c5d085b301020da428684c514e104c60ad8040825310bc314404180821ca4092c65f0083186c21a836502320aec15c8041024a167c13e83f70d32190c3688ba102521c0a092c0410262049430d879f07ca0f5c3d386410f49010609280410b3e1c52020c1250c3610d41b2811905760ae434c80410da21a8c229816f02d214345d083730f2105be1b281190c3610d415c82bb07ee190c09280bd0c16357c06b874082d30d9430d843505720aec08c83f70c9a04c4092816904a609e413e82330eb61d0407182c70e9225fc31e87a482d30ec41b2811905720aec30d84350d321b440928169098a23240b78781059a194c3b8838b07ba1e920b7c36502320ae415d861b086a1a6436884c511920104351812502dd05a61b2861b086a0ae415d811907ee190c09580811c2e0104351845306d21a643688125198605a4464878102df11e43c8416986ca186c21a82b9057604641fb864302560104351845306561bea098c1250c3610d41ad836502320aec15c87ab0b3e09f430583f70d32010405e86430da21a8c0958ba10b66114c0408a790a1a04a426283690f0a29c43d14125897604941c58421026205bc22481d702d215e4096841082d305a41e541d78892096412f85dd1b4a0bda0c7c449071610842d18c9b04b2097c17b8da30bb905be0928131084212ec30d843506b605bc3d483e90eea063c05e85730f0a075c6c4875e83af186c2628484831f0d941ad85eb0e8609e42108119056a0aec15c84eb0c721a5c52889ab075229743af416f86b604946f3875e82630d6c31081310eae17943d4413189760494210861b0cca057409884830e8a076c11b860f09760494210815d09061d1414984490c3610d422983410d42038c63186571a3604dc29c85d30ba2155c2ae809d043205bc39d827303ad04c621080b10e7d049625d813106ca04940c781510cca08c432d466586b61c62330c5290cc912ee30d86310976198438844bb8c3610d41ad836502320aec15c866707ee190c38c82778a4e10841b285e10472145412c827709d602f41d784030bb6177425d83428ccf379c1ad875f056e1784534466585121812330c63f0c350d6e15d82b90c360d946d086d90cc2191c6c284330d46114c493835b0dfd198637a865f828a1b9a32dc61b0e060f94388462f8aa2151c089460b86ca046415d82b90c15153e1c889d2882316942ee854f04b2104420a84bd193503060ed82370181056e07b815a80f301e4010436586ca186e0c7870c86cb18bc39283730c5e189c62e84db09ba1a84393871f19460a9c1b2809d0c5e186a313c3730c4d170e14781610b8603340104655820a0582322c5d102d119063c883730c4e136c31a873c890b0ad415c8377090918fe1ef87068c7b112469b462798ba1a0c31346318e0e0f5c381462f82921bd2315c5ff0c3d18a6218878a8c4f0adc15c843106c518862f785e10ebd186e657871c86cb0adc15c843106c9183e1b9874e8c1b0c74089460b95f231421d6c4431a3509a6134802105a60eb2303c52d16e9163e1df873089ff17b4247448986da0d8a114c26704be08a2232c2a704510b860ee8241129d00de16680370a1a270c71784c505c233821d0c50d0b6613144e1423382360aec15c83f70c9a04d20ecc41903b107be36c8d74831f053c37a4163898e232209fc4c70465041e22285e708bd0166052813e80ab3004578818f17ad010615c82bb0c1100de20f80a7174202f43688a8f0ed500d62648112805b106c2e24023877e0eec5a64007887614ac59d4001800200b42c78593095a126c24e84990ae2008c0038bbb16522ee41d084f309de2ecc5db80350762058c02a8ab9032e2dc201ac90511da13b446c4007806a06540d08037158e001c5534037877600dc7078b23000e2dea01acbdd177a2cac5ef84f309de06840ca83a117aa0134564803516f9008e000858f0b2612b424d849d0932008c0c5818903022b6c5978c09181a2e341d084f309de2fec02680359c1a01540e883b111d9008e01680590002163c2c984ad0936127424c85710312062c0c08d2d0ce23264011846515ae2b6455484f309de239c5688ad500aa2b32011c3bb006e008c6038b8b1c1a24ac58e86211601008e69686711932008c305839707420e7416d8b2c8047008c68e8034806f016c02e81d107a223ba01ac03700722e02003c3a103de001a000c001031200d401680010b1e164c256849d093215c402080590316060456b8ad908ca34b427984ef09fe181c3388ad115aa07a435a80551c862b32020c035005a12b424d849d0932) (ReplayFast.packedGroup 6 0x13de5848618876716941d941f189360f4205dc26b017607c2261cd3b0985137e22482a289a31afc18a403f973600fc16e44cd8ac608ba261c51709cd121602e8d36816f0e2c05b83ca85830e442ad82c088eb169c1d482bc830b05fc23a8ad1030a2eca23ac19b1c610eae2a884b2837f00e416e41a78a1e06fc0c8819d16fd015602a81a715ba064c5df41bf8a922eaa09cc1ab0502350205fc29b017e06ac11882810dc200f464281390b0a06f60de808f02d900f616486e109420a6c0d585ef04620a041088095190a04e404c81bd007a0eaa01fc03f037d11a620783a0882311b425942118536324c10884d0881b11d4200c4ef09ee30e20dfcc91037d06260c48aca87fb00441d4410182e6040430843b1835602a467e800d1a810e862068dd904e906e63178507140d04be41f87b5104220e4060881081ef09ec13c8896808f03dc023844f037103de15587fd01ee04ba1bfc27d06fd03de023844f01ee05421bfce3f0db102c621080b086d70fec4bc436181ae35ba197c49b062906362e8818c83730d840a840f7854a06ac569824f01ee32f405280d31516045a0c6c4130b1504be023812f10221ed441b8279031a20e462e86a30c7619f43648d5f025602f40408d6f106a0c6c1b581b9107e31b4420828d0842367c161832f098a12120dcc837106a204405e8839086209e40dc8e4510810636690863b03190d963e183e50f790d6e2ff8b92825f011c227883310221ed441b836f0862114c351812f0c76348441c8d5f017a1b2413c835b10821004639857d0a1a107c1d8837f170a05fa1b0c38b06c10d6e1c584210a4e06e45ba8c52858f33f4145c08f00cd08966e7811682bf06ac0af412f907e0fa441940db90de036a096c81110721ed42cd884081a3034443840db882221b2068c7c7103e166c44240cd824234f2043c7af0f9a1f5c2cd87de80cf08940448020808f0a2c0338449008e0e2c21180db01a204bc04380c586560f32048c37306ee214a045c5611b8501fe21a84310fa9011e0488067008e130c0664047889e019c0488a0907060b1c2ff807f008e022c1b2800b00da0b74188408b88920fec1e6404795a6033c0a0828b01f60d9404583fd0216042406280470baa2acc18a40478892176c13282a7008d02461638067012204b42c580cd899a10a40a08449051628c41e78d9907220e4c04580cd09be0d6a048c2c700ce050422785ff0f9e024421a8468842b16940d58214819b0a2c04581f1019a04ba03fc2c71091011e05683a100fe011c19543a1973606ea163c0670516151c16380fb01e60e82163c2c700cd151e2a6844907f60f2a28cc3771069145e0d781c089bf04ec05685df09c608dc63c44cd81f603cc0458654898710a41b280fb08920a2c2ab855d0c8a08dc28c81af0977291426144ab846e06fa096c4cb16ce12aa062c4490af212ec2ee40b580861772048c14108920a2c08e80911382282406680c5016a0a9c6c684e10b16176a05acb93089202b411280b504ca04b42ea8a30825b15e409685570752070205ac5db0bba02d46fc44bb84c63802033c84300ce12563e788c5106d019e033883508661d8c35086d5194612544108d2b013a20dc26e80ee892b36fc41b448598f21ff2094c823104e203c41281291aed11a6242888110ae218c0948468890b0f9441c43658516033c569836488d3206c6bb886c8823220428b881a855720e41f2883e84430cac1e84067812210444e08141019a03141128105021e0f4403384a3044237142a383a905560a2c63c42ab8946151c50489c1016a0a2c08e82ab09090ea626681128443270408283d10822043c04880cd018a089403384a308d2156c110422587520082110c28b023a019c1108225090b281c0894469938203345048091051611a40d58d4088d3050450489c1020a0f4407580b50822031408780cd05160474155827503e205e40334411938228240a080cd015a05b40d58091051606ea0d3c1a700a9101e0018a9487ef12b40894059854a01621d4c1f113b90cae07d832a874304141b2c12f0117021c045435b80fe170a198cd611b160972195c0f300410bde1bb8856858f15341e842bb8be62dfa15cc2991be10ade28a865909920b1215ac37d059a0c4213bc175080d07ce14681f28117022c01042538bc2154c6f284710a96387a126c54508e108de2658112846709e409542238bd2375a10cc09519f9076e2628a20834f069c6bd40118b4e3312004c0110011075e20c837d020d05c626f85c9092a0d8a0b7c0811bb902ae50382230156079a0adc27b1c8905361d08c728263077434a40bf849a00ea053c83b014e05143ec40a790761fbc05f828d014e0a7419881710bca21cc6eb885f070621d41b984a9156630f205fc0bf026221cc0a7883a826304c443b41258c761b2409241318262052441d41318fde1efc402885f06e6317423486a3098a18ec4878081192620ea094cc9508f1029e0538804824b004413e8c51025625dc059802b0c01029e43c81290fde049441d8131014d04a63f7887710f204940a6881704f620ec0d5829b14221b1c4bb812910a90536076883a824b20ec3df814d10ee056c0b785f1024a21ca0b7c7bf102e09e414d816f10ea06a441482831be105be14181698bde375a0adc0ed0fdd05366e387ee82630a6c22081ab0bae)) (q (ReplayFast.packedGroup 6 0x73424c827284ff147c2c1827e86cb09ac0f08471039d09fe23889a0827b1afc1da81d081bf0e2c06f4131864a012436487b111921fd204bc7ed07ca1fca020c7f9012e0cfc3fe813d0f9620341d087e304fe01841b283ab026201021d5ca990ff50d96030827f07ae05241b2889103ba0d9a1d0c7e307420eaa09ec7fd027a025a1d5c80b1bce200a09ec5e902790e861eb806086cb224c54c888e813b00042cc409790121f8c1ef806080f30e2c04e8e19089216941c5836115a60474211899d18be004404b841505a201e21a8c0fd0ac60f421a0c0e906810cfe0a287fc8593185416441e78a12079a055c5a5023e26940d780aa86730f5c41c41db921e232404081da866314fc41843218a76150441642c987720d8a15fc285056d0af621284cf02a906b60d689dc817f10cc05f42a1850a093c08f82a103ba0cfc50382c4856f093c29583671c4616742cb81e11b79004e212801284d3107c13442b181e214f2156c4c513e9096e3068cc2801f003c005810283c72bb41798ae682a7096c0a940c983c603246a942a3896234e424d846e82ab0a2470a815484df178411c85270a2a096c12c8ccd09920d0c08985d909321652130c249056d06ce15385e10b5a11f412d826108e206cc08942618bc2146c666423f8bc208fa12bc36d1ad1031e06380d30041094e2108279051a357c09580bd01020ebc2da8c78848717842df8529049e132c1a18596847f0a9c12983f91b1a09342ed41598b16153a0abc15702b2095a116c4dd084d087613e842684330e246b88d168423059c01041ff886e364a080c44102361684080879683f3105c1d741b5836a25fa0fac27d0ae907962d083891a26351a09cc6e102f637ec09c41bd87d609ba0dcccad124e35d40044131848604c20dac64b0dbe173a079c1b101e5062618d883682f3137441b417582ea13b2099c693115d04a626e8a2680a331b43638c63195a01444934101870e1a5a079c29f19e903ae1bb8624807708fc01d40bf8862237a05bc32f1ba102ce2188478813b169419c4099856207e204ac3ab096d021e27c840080ff07fc20340618022029a023c27d0af9010e1428060807f0a2413085c0801302cc004403d864206d2008c047050200fc14d80110566051407681490572094401e80eb043900f614d81ab0a8e350c005809502710046023803f0356113c0768043048a03f4008803d037a05e422482a30ac20d4201ec24501fa13340a481450536040411683a9017e33f46494011807e011c021824501fa1334076829b03560a04227807f02fa004401e85f5046e36e4649403d829209140768145050204041d8803c80ff011c01f804302920914076814505360a0411884490bca120c151894f00fe02440f284530a8e161435180810c760d9448784e6808700fc023844f0086026404380ed035605e2043c14901da051414d81ab0bde02dc04e8dfb010e0e2c079812308120312079c145016e331c6fd80ed053606ac14081b901e605ec09c40f3990a079c2b683ca810f03440438c611422217440982bf10c902de0a480be8133010c023803f01da05140d58281029202646fd82191a81026614d82810dc20b2464281c50b0a02640c44043808e1794118803f028a0a6c0d5844f008606f46fd80b70246103c5e9832b07aa05ea05bc047028a331c04e8149089208c401f80ed053606ac14083a1042a141c1e780e30a060414329808703ea0cc2021c047007e0a04021817d0429010e023803f01da17940a4814500fe08c404884530d461b240948043089202dc04e8cc70266141c4fe40b7808e00fc07685e50292051403f82310122114c35186c90252010c22486e10ba202dc68d40438122011c01f829b03560a04227842b00860a4c702809d0dc208445c881d501e6009a0eac3a10765062614d81ab0502324c15e8dd51bed05f601380f317a504a63ee87cd0b621f7a021c129105d00fe02381450a92011c1408449053a010c0238231007e112428b829d0562075430c81091a6d00fe0238145007e152205dc0bb177e062c56e40bb8342062201fc03f008e0a0414e8449008717742ed849f008606bc1598d3b0502092c6dc84c2807f00fc02381450a9100fe02382ad046211245848047089e0ac41568231089217940be884909ee042405d8281061e0f440c6803e8663218c42e88250f760304409417f975e05fa0eac449161105f6140844906620a8c2b084a113da05f40ea84d517b1139e119881c83ab075427345498f9611d640088c51019065e0d28197175503ae23b810b05020ae4076829b03560f440758cc70a91087623b829b03560a0437082c90942087423a80ed0572350c1e880170a93141c59a82748a8f37ec10c80ed0271143e0f884b0851712e457841d5835e278a021c0af008607520dec0ed035605e416486e105360a040de824502e6253c0f281e3051616120dec29b0dc20b2425081ab037a0ea41c88d4301f60f520dec0ed03560a040de8c9287ab11242e883d4899b05d426643238b72132c1914351839208ba079c4c5013102ee0a280ad070603cc087810900da01bc033839315a60f3405d844902f336ec2fa40f38706051405682ad0562143c2fa8b7501e607e430c8b9f08c605e2079c42516ea133c1838cdf146235641e8835101e60a2a287c50f0a2f022c0bc450f8892) (q (ReplayFast.packedGroup 6 0x29c081c3df103502de0a281490336113c08185e5016e02441c18047047e11dc6f98115187a06945774103827a011c1408061008206c435186c9008e0a040cd804103d2076c640810283b7011c030828100820f7c44041b1885e0f7c17b8452827b04f402380610502010401f413d808e0a040cd804100c20a740d8801103d204e427185d103b60f7c36584070f8620b4440813d0681076e1228dff05620b1c0d9c1ab0502324c5e983fc827306ac09c41b1808e0a040208061007e011c0cd8477022208d414082b9053a0104030801107be0f5c0d885db174a14e424f856b1bde34342828653120106c6023806107f2100c02380110d96101c1668204835b018402340b78bca123c05b40ab889a02aa0cdc0470022029c1ef8281008220220cbcd45044905ee198888282ef108c6fe414d8d8e05320b8c763115505862e883ca82bf0ddc3114155886611fa021c2410085025e04b826880ab090402a4131823e057a05cc0b903cd037604481ac8147168c1914073887a05c2023c4010fca052403987c9086a011c3b181310d45011e02387e880e7028c21080730fc9011e06e8435016e011c0b080a3083e1fd43f380bf806e0b341b484530d4618ec3648154816f1f94051841f00e7100403980b702ba029a05bc0b70f9101ce05187e51bce01ca023c04707d21fca023c0a30fca379c0b0841f07ba029c11880bf008e114c1b787ea808f1a8c02387f480a3339402841618fca05243d8415583b607d209ec369006e0242099c3df014d040e3d985b10f85028e05180dd016f02dc3fb40dd88021f22031c0630091033e46181331181032e2178435116d0326147823881770f5c3eb40b386d202cc1b980ba818f03c406440bb806e242205bc8c50fd502ce1bc83731205025e0918096816322a41ee88ac8153318c36a858f195902761248dff053e0ac40104097883e105418f8268811b0f7c3e1407996be0ef4613407589ba2002020c29d0445004e0f48013008100fe1ef87dc8027004c03a803e80e70f7c3f94013811a0274200801301622292009c401013a227c03c8097049e01cc44c83d707c62284009889b06ee0eaa04ec079012e02a403c8097013a235446288d2813b0a6c2f7835280e7093c14485a300aa1982009cbad0a520a2400980730992044c317809c816301e401f80a9854e17843b781b307aa0fe469f85dc80f3100403c889f0802228c2008887113a0fd462e40798f621fd403c87ed0fee0dfc14b8d510fd501e63f6809707ae01e405340a38fda025c3f283d70462029a04cc8c510c901e65d684710c6900fe01f8079012e035c2968c411c15016e02d8cfc80f301e4046c1490fc901e604b80d70fea1f943d887f304fa092c1ef83e913ca029c3f3850d06c231cc3f487eb0da21a74059403f807e092c03c808d01620aaa03cc03f0496113c20081510216090403c85f9013226743e480a3014e24d44fc88f5107e0fa40cb86ad07a202dc41940a387be23f454c890c80f300fc125844f08020544088808d013226742118078813300fc12582aa811b00fc1258065814e0f7c41f40498cda127418a403f889e100403280490b460a1c02a8105007e023404c850f0c310266065817707a234446e881e104790236227840100ca01242d1828700aa035c01f80a9014d0196024803f089e045c046814902c210a42fe83ff02aa02ec0ee821300ca031a046c44f08020a1c0a8829b0566113c2008151022e100422782870092033c04680fb014604f435f8098819f0a6c2d181dd19e2181465282a30a4618640a182768093113c2008287007e012414d84268153248c45e83df153220b204cc29b1bf602a46a5816b03620fbc543809881970f9433640498092113c2008287007e05442fc80cf022e023407d80bb0cda12740cb838502d5031e336849d018e0a2c56e40c7818e358c5c740c7833612e45d5408d801e352c13181df020501262278401050e012414f844f007e109a024c1dd089e1004143803f02a217e4067891901ba352c297808d09ae012457a81a1180901560ee8cf101e6031a01fc401089e00fc24b82a702a2033c0b083ff04d607840bd403f80aa100401f80d7054e113c14382b30d96112458480a2807f045c02a803f089e100414382a706ca032c1a68103801e040c6a58e0700ca355a1b2c055089e100414382a705660d94051c0a301310d36153834d0565015601f82a70802113c2ff8151019e045c5598055044e019433684a11c3d00fe2278401050e16940ee8cf101e6031c3028c0307d6148c0b0847102a213a401f840907a50fae227840103ba33c414385a501e6031c6a583eb0546077467885a501e6031c65280a391ea0c4c05143eb889e17fc0a88385811a10920bdc47102f5028e22780a3070a0faa01fc5e5053611ec2ed84e309c20fe401f44278bea0aca1b2c4b11a7211b41b289e881e7048c0794287850e1ada13fc51f04fd109626c844f01220e0c0248c42881f0ce4053440787be0f744274401828a1f921f5c3eb15a206945fa43eb8346068457643ab88b2137444e434d84ba0eac646834c87cb128c1e843ab854e17442ab83aa84bb138c2ae825c8747316c272434d88e209720dec1bd07d60e8c1a643d58bc216fa13fc27f08e2026a1d9cb61077a30a21d8c3fb1ad90eae1398952832f065c49d43a183a2) (ReplayFast.packedGroup 6 0x2ac2fa8d910a760a0c21086db0dbe08ec25486130c9609142c08cad077a143407185c5015602e426e8023119e2fba052c0b103d20a642f2803f18da1b4430b890f010202fc15780b7014a04e20b0c0110536083c0a280cf028602c405d817b0bea03b4064821b0182029c06880bf089209741c581ab02c2254a076c0ed002105ee008829b016217940558de9019203b607680be828b05140204143808205140a1817b0bd205420bdc15104a205de0bb8010828700440a880ab01760944067814302ef11dc05f41438bde00fc6e380be80fb01f413a404d809a13bc0a14175895208ec2c041739a66249a0b8c2bb030216420b7c16f032a068c5d3416f97fa06645c44131873e04c20b4c0391a51002622085a1098e09f4116800882bf13041a7415b82b60c0417f82f115d1056e0f1830505ea308a011c02317e5055e1dd83bd16c50556263841d02c505361208462816b111413281ab035e02d460e414b8836159a0a1c4f91889002608c84c7001105061be8090826f2f445a583c517c104d665b83a28097012c0a1827104be009c2628966801309f40b18327141a1b1c0158c6302ae04d40048136810f021c20684f309f6312209ecc510c861b4c0b14133861607f2000c57f000104c617d86a7191e03d208fc38b0836168c2218229031e105425e858b03850006000895e823b00043854103800220aa07bc00106f503d600083ec81e700041f840eb80020fca068c00110d5033e00087da8197000448340c98002206205fc0010fe102ee00087c08173000443040b1800221ea055c00110fd02a605480ab030e2d3c1de8bea81572ec41de8b44815318dc5c140a59bc231e204dc48d079d02662ae83a68123106c2f6845e811b169c2d4811280cb01940a787fc80cb179c032806b854e3072032c24d1b1d00f62e8803d0b15018614f81731aae33c2023c14b008d01662cf8218808f0524020c001107900fe000887c803f00041ed887a80270c840bd4011900e00060238001002601940768041089e01842d585fb00b2000400980650356004401f82a5003e06b407682850082208434983df06fe20fc15b883880c3011c000801300ca06ac008803f054a007c0d680ed0082113c4208821057a0a542a0815f10690166000801300ca03b408f40478002004c03280ed0149007e14282a1130203d4120801f1cc62c9201fc0010026019407680c8800301ac04680610002019402381ad00220a04217803f028a01646408dc701621a8c0488170811b01ac03081ad000220746f3810280d700044084061800220541eb81ac80b3000405587b2807f0004020881e800300fc000808d00b2026c0d683dd008e019403581450132371c3e8809100c1026604c87de80d701ac0f38091106501ae2b8806a813700040468059013606b4217804700ca02a46e38145019502a600081de8137011c420814500ca216407587de8123107c0d6842f017d01660488059011a06b41ee842f000202ac02080d110a2107c05f4091800203da02cc001035a10bc02c80f6811b06b41ee80470002023405d809101e609ec08f814500ca0a6c0d580ab0f6e1ebc3128a1106d20532048c1ad07ae02ac3de408d800203cc0d6842f0156056c3dc403f827a00040328047011a026c0d683df1102371c0d68145007d0236055808d03590006000828300ca0a6c0b480b9035a0f7c0008065008e0044020811d026202442678c93028a020411986390daa02a40674091800206b41ef804700ca04740d5829b028a0242098c1ad0156225454c8145111502e60d683df0002019402381ab0536091c0a2811d1b76024617b81550fb9000609e80a50002047c13c843300ca011c0d681e70842149c6e68133026202e41d780bd09d60244342413390422a643e7411f81561ed2000c13d008e09240d683dd051a079c0f9852719ba132c1628c590b32000411b411d8082220a07bc041110903ce05587c4817702ac05d40c98156332a05dc0410f8d02ae0a480a50292050424a40a58082210a04dc0410266220a032c33f00c901ae0238841107e37340f3406181760182032c7cb008211d202cc04110b6056c40f40418b4a02ac0358013054e27c402a804103560a1422780c9023e11344d480650136093c13f80d9014a351402c409b8bfe18ac105809a80cb01ac00980410486019400940c98082113c064815080ab0a1412080f300aa07746528cf1042103260358013008201842178011050a02ac2d2811d14121944064851908a61a843518c630cfa06cc2cf8da9116222cc2638e4506360ccc12a81ff010205dc45a40c980d6004c05585a5023a19440208a0900c2090c0d886a118c602ce6d487ce80d701040358810815701043fe406b8082011c0ba80c9034a07a4055819b03b603dc0f3804700c210bc22781df083e02cc035816f08a5077e0238061085e077a0f3c047067201820edc04101921ed20cdc04103d20694023884101570aa42f08a7d051a08fc30f8545015505be35184c50c7607d4119840b02dd05d6064819a8197056c3e940c9828205d402080cb03b6069406480470606077e420815b1069076e0ba8041081d06ce47f88b8834b04cc020883e826705d4099419b8082332a0bac011008d04f602380658022019205bc29d0366138c0ba4041808e066c07680470502010405b80470022)))) (q (q (ReplayFast.packedGroup 6 0x2d1a077c2110081036e15a80408143164c045c2070342161a03dc0f7036101de03d8077194d01d61c9845a802301d4008808b029e37142fb4011814200440ba40a180ea00442fd40758082053c07e807503e2343c258407597260d240578041107e01d4626857b0aee028462a8c570482044410585368143302c2bf8808810716bc3da4035808200d422e8146806b00d40418040806b051c05082c11b8a03f4020815301de0f442b18381096e055c01a80da82af30cc0c38c4e82a703f40a980a502ab05a416d415381fa084425a83d0806b00d45bb414781fa051c0f68040828f37140a384b7018105460d2818102b62b7a0a3c041022a03f41e88563011602841608dc5028e078c0a7815100be391c03880330bee12ac116415198e2054c2fb85c5046e32dc0e887e2814303f402084431a6e028200fc103003e05360a68a6d02ae251a0a6c1a5028a252a050c0fd07a2053402081510ac612bc2ad85b708ba3714060810f014214ca0a8c14d0082053c6e2853705c217da0a6c041029a03f41e885630ab638b40f18dc502aa00d40a8415581fa110c0f1838108bd053607e8e2d1b8a14dc07e83d10ab608641a8844308be37141c0814d006a32720a6c0fd07a238b465040ef8482043c302820904b2391c17140a184820774041835108860b8407e814d0c0a32947238b25045e30ec132855b0cc6044c05784ba8107110c07e8d3680e709f44bb86cf0d6219fc3638ca30daa131c2cf8119063635d41b684dd087a055463e807301de35a434b84fd06c6020c0bd83c100a602846ad81b280130a5c0044239817220d2119cb5b077e30d2118c3b108b508b605c87e48453051c02041ff883219ba052c1ff031e02946094225844a2b840c78c0e844b02940bb8ae6829714b40a5422399ae070a03ec07d082908661fd80fd07f20f32108c0c108ba07ce0f9818f0421006600c855e84232bac0ab8c2e841f09646aa40bb8176191a105cd071c4901e603c83bf07762d5a102c1ab1b76133c58941ff95ca05dc57541f395e2061c57540e19c4a0e3c0fc407f80fe03820f7c5f715d60eec57b41ed80a2116a075c39d11ee323c07540f78d1203da011c26d077a008a0b9c8f51222084c64f41438d82041a093c1e50082111c3e781271082111442188371aea1b640a1883907f2100c0fa4127824e01040a1883902e6110c0538837088a210c22387cf0bda13740da82611041049e0208443014e20fc0f3883f0082110c053840502e6049c0cd837d19c1049e04080410886029c41f812703cf0f6c41c4127907e010422387cf088a210c14b8443014e351c36c863b02e6100c0cd8d67017a035c02388110f6a09e40934173906a010441b831b088a210c2d084470f9e046c22180a7085a13741b68d750db21b7416486088287010422387cf088a210c41b81ef0082111c3e781e7088a210c49381430886029c41b845508ae0e242d0811b085a18240b983551851079e0208837088a210c22387cf0c961b7c6ba414380821114223814282e70a5c1af835d078a05ca0f2c0470f6901ae02085e303ca01ac3fe41e58082178c0f2841b072e15c42808151008216ec23287fc83cb01042f1841b0b820a343f24121824604842ac41e387f6116a042c03905ae105c04241df973205dc5ca41db986a05dc61040f785d203da07ac2e901e903ce17480f2837b0ba416540eb85d203aa0d9c2e905cd06c617482e4814b0bf405241af85f602920d6c371014906a61f380a4834b0c04052419b87c202920ccc3d90149063e17a80a4830f0bcc052418185e202920bdc2ed014905de17580a482af0c14052414585fe029209cc1570289033e067813882eb01941ad411f8bc6047a08ec4210239056623981588297052c0204099889202620b0cd810081057621c81e48147133c051415b85f20292032c0650081054664d85650b7905261be8040828b2d641df8c2c828720dc42181290f9d01d603a880c82732ffc2798bf4825707c4187411d8a42264a081c32d062e0292076c0a5096e0cb2068c3750149033e27d84f117ed032e20d804081930b7c05240138026029a060c31502b6029205fc1bd0149010600880408177107c13e863b0d9207d409588c908160ab2052c0b9014a032a05cc14f002102de1c5865c8163110414b8c630daa32b42e58d9101c614e41d680a681570a7c08689f100a902960a7883280a30fec715403f904220e442087b503da204201dc2a71af9007e16d8603074a0c7416c40118292029407680510206007c0528145019e050c05880bb019209e406080d10076004401f403b8176050c0a2803b014a007c02880b1019e040c064851319ca02ac14e84490bb614e463686cd02e90046210815d0156004414d81a880a3007c1db80a5007605140678143016202ec08e8b93015604e40648051016e00fa00fc0a7014a00ec0a280cf028602ec05c80c90272040c00f897f01a2191c2f5863b0d9200fc46484c5121e020405f8c93002104e6052803b05dd02e605380a50076051406781430162086c081824502ed02de14182b8807700ec052c14502a100ee0a281430176058408180110076032405280bb028605140b08103002200ec06480b7014e033c06480ab0bea091451286391a4203441c58253017d00ee0088161020600ec05f40b7819e02c41ed80d1014a) (q (ReplayFast.packedGroup 6 0xcdc16e40c3841607d205bc109015101e606081090272051403c409982a60d3a04bc09f0a8501f60c081a5159e2af40c18ab080c302e40be4021817200840d688368043042401780a700f2008424d849f012e13c40ef4021814e01e408781fd013e1aec0a98107014e01e42b7810f022a0084114803904b6031c089805b00fa104c0338061015d008635d8153014e01e4083803905b60d1c65b8099013e15bc08980b7018e12fc4ee802100be3104259817e816f08a4638409f871a14040fc409982a6104c1d484871ba5025e61183bd16b9024e10882228107381c070405780ae06940c78c2880af2bac0c08aee80370d0c00d403d807a015a015c05d02a6020c0ba823b040e04d466b815302ea078c02d84c500661b5c04080b9008e04540a981750422029c0e8808f0fc609142cb850d0055020e02e800502a6020c08384b6811f066c41f408380ba00cc05382290dae04d402d81d1096e04242c48079035a200203ec0471c3501760a88224801f01740078070807b00f40bb8be4807b05ec01e407584220cac1e4802680af2fac0d78be2809723d45cd808903fd00be084800500ea012c184855900160c24129802f037d012e002810904a607f2017c231011208b200fc09f106d0016084810f076e007c037804b061e05a403e8083011e0e7c098802f01ea1a3c64c862d037a122c0028b591732024c33c4005805e0e7c07a868f193206f424584610d1a33a431681310366001402b80c3167e024e0f4816c811f068c5994083803e012c1878169183601f400f804b061e05a41db857f01e61a346748c1302120edc24881b300ae2d5203ec01f00960c3c0b48115021e0edc6008b3102622f9a025c109003e09441fd83d104220c340ba85890a1d007e08483d1012a00940b48015803e051400a401f803e06040ad8c10803f007c60a4025804a05dc0d78c2e807b061c5f1402b81062102012cc13030e306a00fc177184500560c381af181d004607e80250021003600682010716002c11e824d002a0b4400f823f04a6126c07e832b007a374200fc38b025500561c584b7025500360828252801708440158099003e002c1c58d491c5208f408684b7066e043c0a6400b8132002c267822c8017026405c821102a605d401585f7001606340068015011e35641e8824b02120b3c67380c0802b0264108815302ea06342d282291ab20f2c1e880cd07220054195400d813202e4108815302ea00ac2fb800b031a08a401d80ad01ba3564110800b0132023c05c821102a605d401585f7031a35341328259049601140dd400b801a02642698c8b063a12fc03e80990422054c0ba800b017200ac2fb84df008e0a4404985d300960752049c03b0fc501f605c82110132054c0ba802b0bee169426f84bf008e0a4403e8469054e1f8a006c0b9042202640a98175005617dc00f800d04522b4c0ac8097012608b400ac015075204440334093801a026400f8097017208440a98175005617dc1958093031a0f42049c00d0132007c04b8ad3004202e4108815302ea00ac2fb85a500fa102c023809304960b6c5188559118e030203ec0990422009c03e409781a6036410484d3063a05ca03ec2110189009e0a9812318ed007e108809902a605d4015800d017216d42fb85a5003e333c29b86b90a5e2b4c1428391004e041407d820302ce019c01081eb027601f200fc0b9042202640a98175005616d42fb85a50716070c2ae8d0715a60d8406f8097096e121400f40998056084404c8103016e080204cc239098a02e401580ed0372129c0be883706361ff4080809909610406108884309ba040435784fc837302e40be802b001a2fe441f417d84720db441b40b78b6a13640be8211016d04ae12881090181044604c80ac820713d468f80cb02e903b605c809184521f3a015c211012208a405c80471082019426287b5141a0c9c46486c718c61b543e786f1108600ac0dc40a38716093201fc1150181003608a80c102160844006815302ea164c287402784223842006c10b022208d405c80470422003404881f70492093c01f400d8216044408a825d0206084406581750b6a08f4076812b045a131401382dd001a08440658175046e0e44051412b83e20c52081c1150216097410880cb02ea04442da823d01da040c09584b081db0b5407640b7841602da12ec11501822bec25841df83be05140c38c2483bf30ac0c08c3880ef06540d181de808301dc020407580ea0102118c231008107fe0ff804084ab327402042539c5a01020b9c1730081050e0a1804084a3116c0204085810a0102126c97d008103860708040816302c4020424b993e01020fcc1f9008107660ec804080a3014402042479ad60102122c4ff0081047e08f80408283050402040b5816a0102048c0910081075e0eb80408037006c020402d805a0102083c10700810806100804083ef07dc020424388ce010211fc531008107ee0fd8040847b3894020423b9a46010210cce490081085e10b80408423110c020420b882e0102103c445008107b62f1804083c7111c02041c58bda01020d0c5e7008105d622f804082d31174020415f88ae01020abc4550081054e20c8040807700ec020414f8082128420c81c502be044a0a3c357092601ea09ac0410832126409a40d181a208e205fc313017d03de054819d0306) (ReplayFast.packedGroup 6 0xda00ec0cb0689006e0658480802f1f3c14b8842802b046418d800507721a62009c013007e00540b481090001005607780138b26042c000400586361222000c001004a00540008013000a029c71b800103b60eec1194015800200540008013000a029c1d980d102a600ac2aa81748003004c0008017021e0084028802f010a029c0a98175040e0ef400d8233012e04ca00dcc29028a30ba00bc0130072043c08a8b1100be005c0d388f30822000a00bc219170a10ec00181e10a4a384a009c1f30026029400083bd014e12dc1e882530b1a0552009c013012a0f42009c0a719ae08ca000cb5b00262d840008149002e063c5554017802e2d940098b611c6e006a00bc01316c200040a4801c800300c459080291556005c5b2801316c2009c1848b55000204545a940318052043c5554029802e2d940098b6100d202fc00d8029168608640228253032605b404f8b4a8053005c0cf8b64804f005c5b2801d830e2d6a00bc01316c2005c18683808037006c5ad401780262d841c08aab16b6005c5b68cdf00372dbc1e883bb014d005e0098b61060e2d54075818b0ae234e45a5401380c2004c0c08b5a8027054c1928369001e076410381e3002e2d9400d8aab16b612440098b0b18ca029c1dd8b6f003a0d5c5b5802700b619ba013c49f196d00763ea891b10cd004e02980128037005c1b480690181005e00b8b55059a0c940998aab16b6013c00d814716d5006e0ec8207167a13e45b4401782b6005c161836900b9005e0308153064a005c161836903b208ec5ad8405040e078c1a58b3d0066084c5b58b0b16860d5c2498053006234940d8401789f62d92009c35900f5003e10881d8800f289c3e74003802e001c0a4822900060c3c02e80df07ee0484019846b01a61afc0e84003800e05241148047002e011421d88f5001e037400d8003018201b4090851111ea10ec14280d3042a02e410f8205098a210c3e788370f6a210426e821c8007001c0a4801711ea006c070800f08760114001830b09361274009804303ba090411586bd04ce0072009c0b9002e23d4003801b0292038401382290025009e24d849900761ff200dc0b900361ff200ec1490a16090405780d9065e127411780f101f2019a00dc01711ea06dc007843b000e052411480030172010c00d8d4319f2074c06084710025006e00b8003087623d40218213000e052411480b9054e006c060802f014e021c26d8821108606d43e7401b854e005c001843b11ea010c0038149045202e4009c153024e208442187cf106e05d426e88c7144e06d407183d1014d003e00382cd002e23d421d8045029208a40018cc7015a01540d5800f0182018c00d804b18de00740e582a701b20cbc25681f10026013200ec047039e1344127811700fe0ca432789368037001c0a48229015a005c00188f50876331c02a800f00c6030405c83a90016133c24c832f095a029c643803b03de31a40c5801317c1003e0038229002e000c66382cd017200bc6328395024e009a003c0170006003c706801b087623d41148cc7015a01540778b3b087608a406b8e0d096e03340038083022d006e063805c801f005c007801b00ba00540698e4719b2074200dc00f002e02e4022843b167623d4303801b003a050c0068023811e029a00ec43b11ea0a1459d80b90bee0d9c0108263018200743fe401b967610ec47a8153000602e40ba8201040e187405384b700f215a402187fc801f005c0018029008a10ec59d88f5067a0cd419d80d7050a05a40ab803d001e036400d81151c8e04240118e3d074a35ca00dc01b01dd008e0178e47056e12dc252400f8452336405780ef015600bc08a8e47001e029c5ce8023026e064409c403d816a070200dccd9096e024c209801b057d00a600b80d3007a00a4063403d99b205a401240299c8e074200ecba30741005e014801d093a12cc00b8029003a112c114805f109600cc0378149093a389c14f810f045a06ac1d480dd00ce074c1b5820c803b005c01480b90ffa08b40d5801d0292048418582290066074410781cd026a098c10a40338082319200eccd903a2073c1528c70802f00f400b81d9003302e40934017807a00a401980b9118e005c2688d390ffa08b401d8535099e17da00bc02900660174463803d059e036c0eb84ad07ee164c02b80d304e6005c59e814f0392071c116804712da022404e81970091005e209801900ba0234463827315e6002c0af80c5072a007400b809d0769015e0508028807b00a401984b70966127402b859300fa0612019c029029212cc24e808b029212cc24e80d4805300f401480c1067a02fa014c109005e029c08a803d006601dc02f807102920c3c1a3802909f205ba03bc0a9019e01da01ec0ed005e0454053803d016e042405480cf833a064459b8b72816f03b408a802f014e02dc0768115005e029c084807780ee03dc0c183bd178d01de5cc83bd167d00f601e814901da04540a78029019e06545d4403d81da0454079805f00e200e403b803c81e703b408a845081db03040a480ee81c3054c08983a91c75037e0a9831d18b6084c12540d98226104c0b540d58a3a05c2069c0b90ff90176188805c813f035c04f82270946045c089824f048235e203ac0d301aa084403a40d38422028c169807580ea070a066c24f096d031e0b480a4818b))) (q (ReplayFast.packedGroup 5 0x3e05c81e50006029c21c80b9001620fc29d85a1000208e441b84dd18fa005436f40078172002c41f80030b8e000411c804704521ed400b8119000e029c0c4815c800f02e411487cf0016011c1cb800f000e04ba007c0190172000c00082390016011c3da82290f9e002442080cb02ea0da441f85c704aa131441b831b09520402003c8370032000c220811b017216840008239063613746ba80070db2003630483870799002e05c800b1072000c2e380010472011c11487b50f9e005c004884102c2204469086390daa354441b400b8172000c0008239008e08a43da87cf0012210412387e4800702e40018843106e003c0538437000208e441f800d1082167c18d817d008e1ed408c827d02c604fc02c86c7058620e434b838700160932007c001047220fc00688410b3e20dc18d817d008e1ed40b1813f0d8e04f41618119000208e418d80bd014620e41cd8697045210fc3e7400d80d620e4006811f014d00360f6800d003a1f92006c7cf00d620e40a5881104361f9410b8820801702f409e40038172019442140018172002c0538001107e079c00080b9001e004400685f7059a04740014011817200040058022801b006405c800b014e000441f81d90335000600c80b9001e210c00681d9000220da006c22901720714420800f10861f3c0bc800b014e02e400788430de2289c6938d8501ce009436c400b801602e4007884304521f3c41b84dd001a000a003c0e301fe001a007c00b001e00d400580b9001e2e4c0f688410ac2011c3da8021002204b2007c00b0172000c1218d83107e029c0cd8149061e0b340f3400d80320e442ad809a801702e40488821001e210c0058149001a019441f8013035220e2009c5a500ea094a006c837087e029c02380c90f6a066441c800d108209bc0a5883f04362042006c29301d225ec324868b0c8e1b240618ba1070e14341e3819b0a7220fc0d080130b2d002e4108293001e210c0a981fb020e011c420883f0f6a002c05383db01d225ec05d88388017011c3da800f108607ec420859f02a6041c41f811b0016003441c8d15153a1b1c3688617121e020404c8837063210fc1cc8696801f006405c8821052a1bc441b843d09ba003c01381410452011c42087cf0f6a17340948d270db2039400f8124804f003c05c8821106e137421e82950de208a43e78001038a17340948d2710821b640728025803e011c09287b4800308a43e7800101c604a2007c229017220dc21e8821052a13742e385cd0dbe192c3e780b3195a029c0718047001e17dc012812f051205a4005802d0a46000a012c1690019003e0078000802b1a1c00a40218292) (q (ReplayFast.packedGroup 2 0x185400286df063602e42d0804704521ed43e7811902520f0c34c4009803202e400185a1000208e402382290f6a1f3c08c8441106e0c6c6ba81290db2038c00640078172000c0008239001620fc0038839001e011c3da82290f9e002405888410c7219ec2f587e51022006c6af84c5017a028c1618257106d) (ReplayFast.packedGroup 1 0x1c05c80011082071400240018172011c3da8003000208e40398836800b000c05c883709ba0024053883f02ca000c00480a70872137400082390dba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21535 : (runProg 6 (evenMask 217) (s21535,get4 s21535 0) p21535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h114 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4818 u8 8) u23 23) u72 72) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1353,Z6420,Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R Z7722 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩,⟨⟨Z247,(R (R Z4901 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1528 93),(R Z6628 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2525 49),Z3677⟩,⟨⟨Z558,Z5690,Z558,Z558⟩,⟨(R u44 Z1836 44),Z6989,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2921 113),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6118,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7512,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3074 u64 64),Z4615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4838 u8 8) u32 32) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1401,Z6510,Z1401,Z1401⟩,⟨(R u109 Z2361 109),(R Z7768 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z5216 u22 22),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u93 Z1591 93),(R Z6688 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2614 113),Z3758⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5842,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1917 109),(R Z7187 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2978,(R Z4148 u32 32)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6210,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u44 Z2152 44),Z7540,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u45 (R u29 Z3121 29) 45),Z4668⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4857 u8 8) u32 32) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z1442 76),Z6550,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2398 45),Z7810,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3456⟩,⟨⟨Z478,Z5300,Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6812,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5992,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1966,Z7318,Z1966,Z1966⟩,Z3018,Z4463⟩,⟨⟨(R Z1145 u88 88),Z6262,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2203,(R Z7588 u99 99),Z2203,Z2203⟩,Z3207,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1488 93),(R Z6588 u99 99),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨Z510,(R Z5488 u22 22),Z510,Z510⟩,⟨Z1786,Z6840,Z1786,Z1786⟩,Z2828,Z3886⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1996,(R Z7376 u64 64),Z1996,Z1996⟩,Z3044,(R Z4552 u32 32)⟩,⟨⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2250 44),(R Z7632 u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3291,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4823 u8 8) u23 23) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1357,Z6434,Z1357,Z1357⟩,⟨(R u109 Z2321 109),Z7728,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3321⟩,⟨⟨Z283,Z5061,Z283,Z283⟩,⟨(R u93 Z1533 93),Z6660,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2530 49),Z3689⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5730 u32 32) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1857,Z7054,Z1857,Z1857⟩,(R u113 Z2939 113),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z6136 u99 99),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u45 Z2084 45),Z7517,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3083,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4843 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1407,Z6520,Z1407,Z1407⟩,⟨(R u109 Z2365 109),(R (R Z7775 u64 64) u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3384⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5237,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1595 93),Z6753,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u56 (R u20 Z2646 20) 56),Z3763⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5956,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1937,Z7216,Z1937,Z1937⟩,Z2985,(R Z4211 u32 32)⟩,⟨⟨Z1042,(R Z6230 u64 64),Z1042,Z1042⟩,⟨Z2182,Z7553,Z2182,Z2182⟩,(R u109 (R u93 Z3151 93) 109),Z4727⟩⟩,⟨⟨⟨Z88,(R (R Z4861 u8 8) u72 72),Z88,Z88⟩,⟨(R u76 Z1449 76),Z6560,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2420 109),Z7833,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3463⟩,⟨⟨(R u76 Z489 76),(R (R Z5430 u22 22) u23 23),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1735,Z6816,Z1735,Z1735⟩,Z2768,Z3874⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z6000,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1971,Z7330,Z1971,Z1971⟩,Z3029,Z4507⟩,⟨⟨Z1193,Z6284,Z1193,Z1193⟩,⟨Z2231,(R Z7600 u99 99),Z2231,Z2231⟩,(R Z3232 u64 64),(R (R (R Z4769 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4883 u8 8) u72 72),Z141,Z141⟩,⟨(R u93 Z1492 93),(R (R Z6599 u64 64) u99 99),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2505 49),Z3635⟩,⟨⟨Z531,(R Z5526 u23 23),Z531,Z531⟩,⟨Z1818,(R Z6850 u99 99),Z1818,Z1818⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z3990 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z931 u84 84) u114 114),Z6052,(R (R Z931 u84 84) u114 114),(R (R Z931 u84 84) u114 114)⟩,⟨Z2030,(R Z7391 u64 64),Z2030,Z2030⟩,Z3048,Z4564⟩,⟨⟨Z1307,Z6390,Z1307,Z1307⟩,⟨(R u44 Z2259 44),(R Z7697 u99 99),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3297,(R (R (R Z4804 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4827 u8 8) u32 32) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1366,(R Z6446 u64 64),Z1366,Z1366⟩,⟨(R u109 Z2325 109),(R Z7735 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3327⟩,⟨⟨Z293,(R Z5108 u23 23),Z293,Z293⟩,⟨Z1552,Z6668,Z1552,Z1552⟩,(R u49 Z2578 49),Z3729⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5762 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1866 u99 99) u108 108),Z7085,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,Z2958,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨(R u20 Z998 20),Z6180,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z2121 109),(R Z7522 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3093,(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4848 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1411,(R Z6530 u64 64),Z1411,Z1411⟩,⟨(R u45 Z2384 45),(R Z7789 u99 99),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3422⟩,⟨⟨(R Z352 u103 103),(R Z5259 u32 32),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u80 Z1651 80),(R Z6797 u99 99),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R (R (R Z2676 u84 84) u114 114) u120 120),Z3829⟩,⟨⟨Z724,Z5964,Z724,Z724⟩,⟨(R Z1946 u46 46),(R Z7247 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R Z2994 u114 114),(R (R Z4314 u22 22) u23 23)⟩,⟨⟨(R u93 Z1082 93),Z6240,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2186 u108 108),(R Z7579 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3181 u46 46) u64 64),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4867 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u76 Z1458 76),(R Z6567 u64 64),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 Z2440 44),Z7844,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3498⟩,⟨⟨(R u76 Z498 76),(R Z5441 u22 22),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1753,Z6831,Z1753,Z1753⟩,(R (R Z2781 u114 114) u120 120),Z3878⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6012,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1975,Z7351,Z1975,Z1975⟩,Z3033,(R Z4528 u32 32)⟩,⟨⟨(R Z1197 u88 88),Z6350,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7604 u64 64) u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3242,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4888 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1496 93),Z6610,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2514 113),Z3644⟩,⟨⟨(R u76 Z541 76),(R Z5550 u23 23),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u44 Z1823 44),(R Z6873 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 (R u24 Z2847 24) 56),(R (R (R Z4005 u8 8) u32 32) u72 72)⟩,⟨⟨(R Z962 u23 23),Z6070,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u56 Z2036 56),Z7490,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3052,Z4583⟩,⟨⟨Z1327,(R Z6398 u64 64),Z1327,Z1327⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7702 u99 99),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3306,(R (R (R Z4808 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4833 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1382,(R Z6498 u99 99),Z1382,Z1382⟩,⟨(R u109 Z2357 109),(R Z7747 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3341⟩,⟨⟨(R Z297 u72 72),(R Z5210 u22 22),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1580 93),Z6678,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2602 113),Z3735⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5817 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1871,Z7091,Z1871,Z1871⟩,Z2970,(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6196,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u44 Z2140 44),(R Z7533 u99 99),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3102 u108 108),Z4652⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4852 u8 8) u32 32) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1422 20),Z6538,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2394 45),Z7804,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3451⟩,⟨⟨(R u65 Z452 65),(R Z5266 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6807,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49),Z3854⟩,⟨⟨Z750,Z5980,Z750,Z750⟩,⟨Z1957,Z7309,Z1957,Z1957⟩,Z2999,(R Z4364 u22 22)⟩,⟨⟨Z1140,Z6252,Z1140,Z1140⟩,⟨(R u44 Z2191 44),Z7584,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3198,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4874 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1484 93),(R Z6578 u99 99),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u80 Z2476 80),Z3575⟩,⟨⟨Z502,(R Z5466 u22 22),Z502,Z502⟩,⟨(R Z1761 u114 114),Z6836,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R Z2786 u114 114) u120 120),Z3882⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6020,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1984,(R Z7364 u99 99),Z1984,Z1984⟩,Z3038,(R Z4544 u32 32)⟩,⟨⟨Z1254,Z6364,Z1254,Z1254⟩,⟨(R u44 Z2244 44),Z7625,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3259,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4893 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1506 29),Z6618,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2518 113),Z3651⟩,⟨⟨(R u76 Z546 76),Z5592,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u44 Z1829 44),Z6887,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 (R u24 Z2856 24) 56),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R Z983 u84 84),Z6090,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u56 Z2047 56),Z7497,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u44 Z3062 44),(R Z4592 u103 103)⟩,⟨⟨Z1343,Z6410,Z1343,Z1343⟩,⟨(R u109 Z2313 109),Z7709,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3313,(R (R (R Z4813 u8 8) u23 23) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4819 u8 8) u23 23) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1354,Z6426,Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z7725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3318⟩,⟨⟨Z256,(R (R Z4902 u8 8) u72 72),Z256,Z256⟩,⟨(R u93 Z1530 93),Z6654,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2527 49),Z3680⟩,⟨⟨Z564,(R (R Z5709 u32 32) u103 103),Z564,Z564⟩,⟨Z1837,(R Z7000 u64 64),Z1837,Z1837⟩,(R u113 Z2928 113),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R u20 Z991 20),Z6120,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7513 u99 99),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3079,Z4616⟩⟩,⟨⟨⟨Z35,(R (R Z4840 u8 8) u72 72),Z35,Z35⟩,⟨Z1402,Z6512,Z1402,Z1402⟩,⟨(R u109 Z2362 109),(R Z7770 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3372⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5220 u22 22),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u93 Z1592 93),(R Z6700 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2616 113),Z3759⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5851,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1920 u103 103),Z7202,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2979,Z4152⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6212,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2156,Z7544,Z2156,Z2156⟩,(R u109 (R u93 Z3141 93) 109),Z4671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4858 u8 8) u32 32) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1443,Z6552,Z1443,Z1443⟩,⟨(R u109 Z2409 109),(R Z7811 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨(R Z483 u12 12),Z5311,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,Z6813,Z1712,Z1712⟩,Z2731,Z3866⟩,⟨⟨(R u80 Z806 80),(R Z5994 u99 99),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1967,(R Z7319 u64 64),Z1967,Z1967⟩,Z3023,Z4467⟩,⟨⟨(R Z1147 u88 88),Z6270,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2204,Z7593,Z2204,Z2204⟩,Z3208,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1489 93),(R Z6592 u99 99),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2492 49),Z3620⟩,⟨⟨Z512,(R Z5492 u22 22),Z512,Z512⟩,⟨Z1787,Z6842,Z1787,Z1787⟩,Z2831,Z3946⟩,⟨⟨Z883,Z6034,Z883,Z883⟩,⟨Z1998,Z7386,Z1998,Z1998⟩,Z3045,Z4553⟩,⟨⟨(R u93 Z1292 93),Z6382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2253 44),(R Z7688 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3293,(R (R (R (R Z4799 u8 8) u22 22) u23 23) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4824 u8 8) u23 23) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1358,Z6436,Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R Z7729 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩,⟨⟨Z290,Z5070,Z290,Z290⟩,⟨(R u93 Z1534 93),Z6662,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2532 49),Z3719⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5741 u32 32),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1860,(R Z7067 u64 64),Z1860,Z1860⟩,Z2942,(R (R Z4029 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z6140,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u109 Z2110 109),Z7519,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3085,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4844 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1408,Z6522,Z1408,Z1408⟩,⟨Z2381,(R Z7783 u99 99),Z2381,Z2381⟩,Z3385⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5238,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1604,(R Z6778 u64 64),Z1604,Z1604⟩,(R u56 (R u20 Z2647 20) 56),Z3765⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5958,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1940,Z7225,Z1940,Z1940⟩,Z2988,(R Z4212 u32 32)⟩,⟨⟨(R u93 Z1070 93),(R Z6231 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2183 u108 108),(R Z7556 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3158,Z4731⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4862 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u76 Z1451 76),Z6562,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2421 109),Z7835,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩,⟨⟨Z495,(R Z5433 u22 22),Z495,Z495⟩,⟨Z1736,(R Z6817 u64 64),Z1736,Z1736⟩,Z2769,Z3875⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z6006,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1972,(R Z7331 u64 64),Z1972,Z1972⟩,Z3030,(R Z4519 u32 32)⟩,⟨⟨Z1194,Z6286,Z1194,Z1194⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7601 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R Z3234 u64 64),(R (R (R Z4770 u8 8) u23 23) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4884 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z6600 u64 64) u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2511 113),Z3637⟩,⟨⟨(R Z534 u12 12),(R (R Z5543 u23 23) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u44 Z1820 44),(R (R Z6855 u64 64) u99 99),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2838 u103 103) u120 120),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z932 u84 84) u114 114),Z6058,(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨Z2032,(R Z7394 u64 64),Z2032,Z2032⟩,Z3049,Z4565⟩,⟨⟨Z1321,Z6392,Z1321,Z1321⟩,⟨(R u44 Z2263 44),(R Z7699 u99 99),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3300,(R (R (R (R Z4805 u8 8) u22 22) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1368,(R Z6448 u64 64),Z1368,Z1368⟩,⟨(R u109 Z2326 109),(R (R Z7740 u64 64) u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R Z294 u72 72),(R Z5114 u23 23),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1565 29),(R Z6672 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2587 49),Z3730⟩,⟨⟨(R u76 Z605 76),Z5768,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7086 u99 99),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,Z2959,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u20 Z999 20),Z6182,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z2122 109),Z7523,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3096,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4849 u8 8) u32 32) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1412,(R Z6532 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R (R Z7795 u64 64) u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3424⟩,⟨⟨(R u1 Z408 1),(R (R Z5260 u32 32) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1654 u88 88),Z6798,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R (R Z2677 u84 84) u114 114) u120 120),Z3830⟩,⟨⟨(R Z746 u16 16),Z5966,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1948 u46 46),(R Z7282 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2996 u114 114),(R (R Z4316 u22 22) u23 23)⟩,⟨⟨(R u93 Z1083 93),Z6242,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2187,Z7580,Z2187,Z2187⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1468 29),(R Z6568 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7846,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5456 u22 22) u32 32) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1756,Z6833,Z1756,Z1756⟩,(R (R Z2782 u114 114) u120 120),Z3879⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1976,(R Z7352 u64 64),Z1976,Z1976⟩,Z3034,(R Z4532 u32 32)⟩,⟨⟨(R Z1198 u88 88),Z6358,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2240 u99 99) u108 108),Z7606,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3244,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4889 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),Z6612,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2515 113),Z3645⟩,⟨⟨(R u76 Z542 76),(R (R Z5559 u23 23) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u44 Z1826 44),Z6876,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 (R u24 Z2850 24) 56),(R (R (R Z4006 u8 8) u32 32) u72 72)⟩,⟨⟨Z979,Z6072,Z979,Z979⟩,⟨(R u56 Z2038 56),(R Z7492 u99 99),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3054,Z4584⟩,⟨⟨Z1330,(R Z6400 u64 64),Z1330,Z1330⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7703 u99 99),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3309,(R (R (R Z4810 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4835 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1383,(R Z6500 u99 99),Z1383,Z1383⟩,⟨(R u109 Z2358 109),(R Z7758 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R Z299 u72 72),(R Z5213 u22 22),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1581 93),Z6680,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2603 113),Z3739⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5820 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u45 Z1873 45),Z7093,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2973,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u20 Z1003 20),(R Z6200 u99 99),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2145,(R Z7535 u99 99),Z2145,Z2145⟩,(R Z3103 u108 108),Z4656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4853 u8 8) u32 32) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1428 20),Z6540,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2395 45),Z7805,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3452⟩,⟨⟨Z455,Z5274,Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6808,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2708 113),Z3855⟩,⟨⟨(R u80 Z758 80),Z5986,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1962,(R Z7311 u99 99),Z1962,Z1962⟩,Z3005,(R (R Z4379 u23 23) u32 32)⟩,⟨⟨(R Z1142 u88 88),Z6254,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2197 44),Z7585,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3202,(R (R (R Z4760 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4875 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1485 93),(R Z6580 u99 99),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u80 Z2477 80),Z3585⟩,⟨⟨Z503,(R Z5474 u22 22),Z503,Z503⟩,⟨(R Z1762 u114 114),Z6837,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2787,Z3883⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6022,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1987,(R (R Z7369 u64 64) u99 99),Z1987,Z1987⟩,Z3041,(R Z4547 u32 32)⟩,⟨⟨(R u29 Z1255 29),(R Z6366 u99 99),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2245 44),Z7627,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3260,(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4895 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1507 29),Z6620,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2519 113),Z3671⟩,⟨⟨(R u76 Z547 76),Z5610,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u44 Z1832 44),(R Z6950 u99 99),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 (R u24 Z2859 24) 56),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨(R Z984 u84 84),(R Z6098 u64 64),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z2052 u8 8),Z7498,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u44 Z3066 44),Z4596⟩,⟨⟨Z1347,Z6412,Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z7710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3314 u120 120),(R (R (R Z4814 u8 8) u23 23) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4820 u8 8) u23 23) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1355,Z6428,Z1355,Z1355⟩,⟨(R u109 Z2319 109),(R Z7726 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4903 u8 8) u72 72),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u93 Z1531 93),Z6656,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2528 49),Z3684⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5710 u32 32),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u44 Z1838 44),Z7029,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u113 Z2933 113),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u20 Z992 20),Z6126,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7514,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3080,Z4619⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1404,Z6514,Z1404,Z1404⟩,⟨(R u109 Z2363 109),(R Z7772 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨Z340,(R Z5221 u22 22),Z340,Z340⟩,⟨(R u93 Z1593 93),(R Z6712 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2626 u99 99),Z3761⟩,⟨⟨Z671,Z5861,Z671,Z671⟩,⟨Z1924,(R Z7206 u99 99),Z1924,Z1924⟩,Z2982,(R Z4159 u103 103)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6214,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2170,(R Z7545 u64 64),Z2170,Z2170⟩,(R u109 (R u93 Z3147 93) 109),Z4687⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4859 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1445 76),Z6554,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2411 109),Z7813,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3460⟩,⟨⟨(R u76 Z486 76),(R (R (R Z5423 u22 22) u23 23) u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1723,Z6814,Z1723,Z1723⟩,Z2734,Z3868⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5996 u99 99),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1968,Z7321,Z1968,Z1968⟩,Z3026,(R Z4471 u32 32)⟩,⟨⟨Z1186,Z6272,Z1186,Z1186⟩,⟨Z2209,(R Z7597 u99 99),Z2209,Z2209⟩,Z3209,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1490 93),(R Z6596 u99 99),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2496 49),Z3632⟩,⟨⟨Z529,(R Z5496 u22 22),Z529,Z529⟩,⟨Z1788,(R Z6847 u64 64),Z1788,Z1788⟩,(R (R Z2834 u103 103) u120 120),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z908 u22 22),Z6046,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1999,(R Z7387 u64 64),Z1999,Z1999⟩,Z3046,(R Z4560 u103 103)⟩,⟨⟨(R u93 Z1293 93),Z6386,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2254 44),Z7691,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3294,(R (R (R (R Z4802 u8 8) u22 22) u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4825 u8 8) u23 23) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1359,Z6438,Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z7730,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨Z291,(R Z5093 u22 22),Z291,Z291⟩,⟨(R u93 Z1535 93),Z6664,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2575,Z3725⟩,⟨⟨(R u76 Z599 76),(R Z5751 u32 32),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1863,Z7082,Z1863,Z1863⟩,Z2946,(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6146,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u109 Z2115 109),Z7520,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3087,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4846 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1409,Z6524,Z1409,Z1409⟩,⟨Z2382,(R Z7785 u99 99),Z2382,Z2382⟩,Z3413⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5241,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u80 Z1642 80),Z6793,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2662,Z3823⟩,⟨⟨(R u80 Z708 80),Z5960,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1943,Z7238,Z1943,Z1943⟩,Z2991,Z4220⟩,⟨⟨(R u93 Z1076 93),(R Z6232 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2184 u108 108),Z7559,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3179 u46 46) u64 64),Z4732⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4863 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1452,Z6564,Z1452,Z1452⟩,⟨(R u109 Z2424 109),(R Z7839 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3467⟩,⟨⟨(R u76 Z496 76),(R Z5434 u22 22),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1749,Z6829,Z1749,Z1749⟩,Z2770,Z3876⟩,⟨⟨(R u80 Z819 80),Z6008,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1973,(R Z7344 u99 99),Z1973,Z1973⟩,Z3031,(R Z4520 u32 32)⟩,⟨⟨(R Z1195 u88 88),Z6288,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7602 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R Z3235 u64 64),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4886 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1494 93),Z6606,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2512 113),Z3639⟩,⟨⟨(R Z536 u12 12),(R Z5544 u23 23),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,Z6857,Z1821,Z1821⟩,(R u56 Z2843 56),(R (R (R Z3994 u8 8) u23 23) u72 72)⟩,⟨⟨(R (R Z933 u84 84) u114 114),Z6062,(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨(R u56 Z2033 56),(R Z7396 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3050,Z4566⟩,⟨⟨Z1322,Z6394,Z1322,Z1322⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7700 u99 99),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3302,(R (R (R Z4806 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4831 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1370,Z6494,Z1370,Z1370⟩,⟨(R u109 Z2328 109),Z7742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R Z295 u72 72),Z5135,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1566 29),Z6674,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2589 49),Z3732⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5771,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1869 u99 99) u108 108),Z7087,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2962,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6190,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z2133,Z7525,Z2133,Z2133⟩,(R Z3099 u108 108),(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4850 u8 8) u32 32) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1413,(R Z6534 u99 99),Z1413,Z1413⟩,⟨(R u45 Z2386 45),(R (R Z7796 u64 64) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3427⟩,⟨⟨(R u65 Z440 65),(R Z5261 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6800,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2678 u84 84) u114 114),Z3843⟩,⟨⟨(R Z747 u16 16),Z5974,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1951,Z7285,Z1951,Z1951⟩,(R Z2997 u114 114),(R Z4336 u22 22)⟩,⟨⟨(R u93 Z1088 93),Z6244,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2188 u108 108),Z7582,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3195,(R (R (R Z4757 u8 8) u32 32) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4870 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1471 29),(R Z6570 u99 99),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u80 Z2470 80),(R Z7850 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3566⟩,⟨⟨(R u76 Z500 76),(R (R Z5463 u22 22) u32 32),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1759 u114 114),Z6834,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R Z2783 u114 114) u120 120),Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1981,(R Z7361 u64 64),Z1981,Z1981⟩,Z3035,(R Z4536 u32 32)⟩,⟨⟨(R Z1199 u88 88),Z6360,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2241 u99 99),Z7610,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3255,(R (R (R Z4776 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4891 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1499 93),Z6614,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2516 113),Z3647⟩,⟨⟨(R u76 Z544 76),(R (R Z5560 u23 23) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u44 Z1827 44),(R Z6877 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 Z2852 56),(R (R (R Z4007 u8 8) u32 32) u72 72)⟩,⟨⟨Z980,Z6078,Z980,Z980⟩,⟨(R u56 Z2042 56),Z7493,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u44 Z3055 44),Z4587⟩,⟨⟨Z1341,Z6406,Z1341,Z1341⟩,⟨(R u45 Z2303 45),Z7706,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3311 u120 120),(R (R (R Z4811 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4836 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1394,Z6502,Z1394,Z1394⟩,⟨(R u109 Z2359 109),Z7761,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩,⟨⟨Z300,(R (R Z5214 u22 22) u103 103),Z300,Z300⟩,⟨(R u93 Z1583 93),Z6682,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2605 113),Z3741⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5840,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u109 Z1905 109),Z7125,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2975,(R Z4131 u22 22)⟩,⟨⟨(R u20 Z1004 20),Z6202,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z2150 44),(R Z7537 u99 99),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3104 u108 108),Z4664⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4854 u8 8) u32 32) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1436 u12 12) u32 32),Z6546,(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u45 Z2396 45),(R Z7807 u64 64),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3454⟩,⟨⟨Z459,Z5292,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6809 u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2713 113),Z3856⟩,⟨⟨(R u80 Z759 80),Z5988,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1963,Z7312,Z1963,Z1963⟩,Z3006,(R Z4415 u23 23)⟩,⟨⟨(R Z1143 u88 88),Z6256,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2198 44),Z7586,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3205,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1486 93),(R Z6582 u99 99),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u80 Z2481 80),Z3589⟩,⟨⟨Z504,(R Z5479 u22 22),Z504,Z504⟩,⟨(R Z1763 u114 114),(R Z6838 u64 64),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u56 Z2795 56),Z3884⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6024,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1989,Z7371,Z1989,Z1989⟩,Z3042,(R Z4548 u32 32)⟩,⟨⟨(R u93 Z1281 93),(R Z6368 u99 99),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2247 44),Z7628,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3261,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4896 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1510 29),Z6622,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R u113 Z2521 113) u114 114),Z3672⟩,⟨⟨(R u76 Z548 76),(R Z5660 u32 32),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u44 Z1833 44),(R Z6962 u99 99),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R Z985 u84 84),Z6113,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2067,Z7499,Z2067,Z2067⟩,(R u44 Z3068 44),Z4600⟩,⟨⟨Z1348,(R Z6414 u99 99),Z1348,Z1348⟩,⟨(R u109 Z2315 109),Z7718,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3315 u120 120),(R (R (R (R Z4815 u8 8) u23 23) u32 32) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4821 u8 8) u23 23) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1356,Z6430,Z1356,Z1356⟩,⟨(R u109 Z2320 109),Z7727,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨Z281,(R Z5058 u22 22),Z281,Z281⟩,⟨(R u93 Z1532 93),Z6658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2529 49),Z3686⟩,⟨⟨(R u76 Z593 76),(R Z5712 u32 32),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1856,Z7039,Z1856,Z1856⟩,(R u113 Z2934 113),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨(R u20 Z993 20),Z6128,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2083,Z7516,Z2083,Z2083⟩,Z3082,Z4620⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4842 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1406,Z6518,Z1406,Z1406⟩,⟨(R u109 Z2364 109),(R Z7774 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3375⟩,⟨⟨Z343,(R (R Z5227 u23 23) u103 103),Z343,Z343⟩,⟨(R u93 Z1594 93),Z6751,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2628,Z3762⟩,⟨⟨(R Z692 u16 16),Z5954,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1936,Z7207,Z1936,Z1936⟩,Z2984,Z4187⟩,⟨⟨(R u20 Z1009 20),Z6224,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2179,Z7552,Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109),Z4723⟩⟩,⟨⟨⟨Z87,(R (R (R Z4860 u8 8) u72 72) u103 103),Z87,Z87⟩,⟨Z1446,Z6556,Z1446,Z1446⟩,⟨(R u109 Z2412 109),(R Z7814 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨(R u76 Z488 76),(R (R Z5425 u22 22) u23 23),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1734,Z6815,Z1734,Z1734⟩,(R u56 Z2748 56),Z3873⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5998,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1969,Z7326,Z1969,Z1969⟩,Z3028,(R Z4472 u32 32)⟩,⟨⟨Z1192,Z6274,Z1192,Z1192⟩,⟨Z2215,(R Z7599 u99 99),Z2215,Z2215⟩,Z3211,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R (R Z4882 u8 8) u72 72) u103 103),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u93 Z1491 93),(R (R Z6598 u64 64) u99 99),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2498 49),Z3633⟩,⟨⟨Z530,(R (R Z5524 u23 23) u103 103),Z530,Z530⟩,⟨Z1789,(R Z6848 u99 99),Z1789,Z1789⟩,(R (R Z2836 u103 103) u120 120),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z926,Z6050,Z926,Z926⟩,⟨Z2001,Z7390,Z2001,Z2001⟩,Z3047,Z4561⟩,⟨⟨Z1304,Z6388,Z1304,Z1304⟩,⟨(R u44 Z2256 44),(R Z7696 u64 64),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3296,(R (R (R Z4803 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4826 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,Z6444,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z7733 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326⟩,⟨⟨Z292,(R Z5103 u23 23),Z292,Z292⟩,⟨(R u93 Z1536 93),Z6666,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2577 49),Z3726⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5755,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1865 u99 99) u108 108),Z7084,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2947,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u20 Z997 20),Z6150,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z2116 109),(R Z7521 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3089,(R Z4640 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4847 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1410,Z6528,Z1410,Z1410⟩,⟨(R u45 Z2383 45),(R (R Z7786 u64 64) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3417⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5255,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u80 Z1648 80),Z6795,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R (R Z2675 u114 114) u120 120),Z3826⟩,⟨⟨Z722,Z5962,Z722,Z722⟩,⟨(R Z1945 u46 46),Z7246,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2993 u114 114),(R Z4224 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z6238,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2185 u108 108),Z7578,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3180 u64 64),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4865 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u76 Z1455 76),(R Z6566 u64 64),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2435,(R Z7841 u64 64),Z2435,Z2435⟩,Z3491⟩,⟨⟨(R u76 Z497 76),(R Z5436 u22 22),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1751,(R Z6830 u99 99),Z1751,Z1751⟩,Z2780,Z3877⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6010,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1974,Z7347,Z1974,Z1974⟩,Z3032,(R (R Z4523 u32 32) u103 103)⟩,⟨⟨(R Z1196 u88 88),(R Z6292 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2238 u108 108),(R Z7603 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3237,(R (R (R Z4773 u8 8) u32 32) u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4887 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1495 93),Z6608,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2513 113),Z3642⟩,⟨⟨Z538,(R Z5545 u23 23),Z538,Z538⟩,⟨Z1822,(R Z6862 u64 64),Z1822,Z1822⟩,(R u56 (R u24 Z2844 24) 56),(R (R (R Z3996 u8 8) u23 23) u72 72)⟩,⟨⟨Z936,(R Z6068 u99 99),Z936,Z936⟩,⟨Z2035,(R Z7397 u64 64),Z2035,Z2035⟩,Z3051,Z4568⟩,⟨⟨Z1323,Z6396,Z1323,Z1323⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7701 u99 99),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3303,(R (R (R Z4807 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4832 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,Z6496,Z1380,Z1380⟩,⟨(R u109 Z2356 109),Z7745,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨(R Z296 u72 72),(R Z5146 u32 32),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1569 29),Z6676,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2591 49),Z3733⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5772,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1870 u108 108),Z7089,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2965,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6192,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2136,(R Z7531 u99 99),Z2136,Z2136⟩,(R Z3101 u108 108),Z4650⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4851 u8 8) u32 32) u72 72) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1417,(R Z6536 u99 99),Z1417,Z1417⟩,⟨(R u45 Z2393 45),Z7803,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3430⟩,⟨⟨(R u65 Z446 65),(R Z5262 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2680 u84 84) u114 114) u120 120),Z3848⟩,⟨⟨(R Z748 u16 16),Z5978,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1956,Z7307,Z1956,Z1956⟩,(R Z2998 u114 114),(R Z4342 u22 22)⟩,⟨⟨Z1127,Z6250,Z1127,Z1127⟩,⟨Z2189,Z7583,Z2189,Z2189⟩,Z3197,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4873 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1483 29),(R Z6572 u99 99),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2471 80),(R Z7851 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3572⟩,⟨⟨(R u76 Z501 76),(R Z5464 u22 22),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1760,Z6835,Z1760,Z1760⟩,(R Z2785 u114 114),Z3881⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6018,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1983,(R Z7362 u99 99),Z1983,Z1983⟩,Z3037,(R Z4543 u32 32)⟩,⟨⟨Z1200,Z6362,Z1200,Z1200⟩,⟨(R u44 Z2243 44),(R Z7622 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3258,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4892 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1500,Z6616,Z1500,Z1500⟩,(R u113 Z2517 113),Z3649⟩,⟨⟨(R u76 Z545 76),(R Z5566 u23 23),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1828,(R Z6883 u64 64),Z1828,Z1828⟩,(R u56 (R u24 Z2853 24) 56),(R (R (R Z4008 u8 8) u32 32) u72 72)⟩,⟨⟨Z981,Z6082,Z981,Z981⟩,⟨(R u56 Z2044 56),Z7495,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u44 Z3060 44),Z4588⟩,⟨⟨Z1342,Z6408,Z1342,Z1342⟩,⟨(R (R u45 Z2312 45) u46 46),Z7708,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R Z3312 u120 120),(R (R (R Z4812 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4837 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1395,Z6504,Z1395,Z1395⟩,⟨(R u109 Z2360 109),(R Z7762 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3353⟩,⟨⟨Z315,(R Z5215 u22 22),Z315,Z315⟩,⟨(R u93 Z1590 93),Z6684,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z3756⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5841,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1906 109),Z7165,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2976,(R Z4135 u23 23)⟩,⟨⟨(R u20 Z1005 20),Z6204,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z2151 44),(R (R Z7538 u64 64) u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u45 (R u29 Z3115 29) 45),Z4667⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4856 u8 8) u32 32) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1440,Z6548,Z1440,Z1440⟩,⟨(R u45 Z2397 45),Z7808,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3455⟩,⟨⟨Z476,Z5295,Z476,Z476⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6810,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2714 113),Z3860⟩,⟨⟨Z776,Z5990,Z776,Z776⟩,⟨Z1964,Z7314,Z1964,Z1964⟩,Z3009,(R Z4427 u32 32)⟩,⟨⟨(R Z1144 u88 88),(R Z6260 u99 99),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2199 44),(R Z7587 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3206,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1487 93),(R Z6584 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2482 u108 108),Z3596⟩,⟨⟨Z505,(R (R Z5487 u22 22) u103 103),Z505,Z505⟩,⟨Z1770,(R Z6839 u99 99),Z1770,Z1770⟩,Z2804,Z3885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1990,Z7375,Z1990,Z1990⟩,Z3043,(R Z4551 u32 32)⟩,⟨⟨(R u93 Z1286 93),Z6378,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2248 44),Z7630,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3263,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,(R (R Z4897 u8 8) u72 72),Z244,Z244⟩,⟨(R u93 Z1527 93),Z6624,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2524 49),Z3675⟩,⟨⟨Z557,(R Z5661 u32 32),Z557,Z557⟩,⟨(R u44 Z1835 44),(R Z6983 u99 99),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u49 Z2895 49),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨(R Z986 u84 84),Z6115,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7500 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u44 Z3072 44),Z4612⟩,⟨⟨Z1350,(R Z6416 u99 99),Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z7719,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3316 u120 120),(R (R (R Z4816 u8 8) u23 23) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21535 ok21535)
