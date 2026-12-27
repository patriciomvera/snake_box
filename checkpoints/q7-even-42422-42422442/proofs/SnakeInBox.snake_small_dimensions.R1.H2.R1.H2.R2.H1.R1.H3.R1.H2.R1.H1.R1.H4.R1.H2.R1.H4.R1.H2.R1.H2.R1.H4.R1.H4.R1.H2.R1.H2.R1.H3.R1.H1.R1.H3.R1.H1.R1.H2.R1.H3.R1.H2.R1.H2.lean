import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35292 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3440941) (lf 81373255860236) (lf 548871)) (node (lf 59926403915789) (lf 954875276826345539) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 136350985551916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751456828358694338600) (lf 9150666041026793046100) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 4899282953) (lf 3260781) (lf 828759098391986196) (lf 4899282953)) (node (lf 8929043885775664726162) (lf 1135043458626453624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429390024) (lf 7379517383576880857140) (lf 131956429390024) (lf 131956429390024)) (node (lf 132507192058031) (lf 1130493676355878932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 100066497314856) (lf 130852890460196) (lf 99516339626131)) (node (lf 31339772813353) (lf 1080958476085461032) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844770111562) (lf 116560447045686) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298276040563618513108) (lf 2056368) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15033958556) (lf 954862087988478004) (lf 127556637229126) (lf 15033958556)) (node (lf 12953559197) (lf 1117009263874179112) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 9371900862525073948744) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347548) (lf 8707529810309797806088) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8707908114877520871436) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 14362001443) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 9372080991117006307372) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 9372026976508780085344) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 8560027923010472411158) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 8265042163909842763828) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 747682760361295894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 450583) (lf 138549404860456) (lf 107763280150566) (lf 450583)) (node (lf 8120639529) (lf 963869282075574312) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 9150593966940080570422) (lf 1810525) (lf 1810525)) (node (lf 136905775538359) (lf 13154607172) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517413499013) (lf 954863187500105782) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 1144052852273938472) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 131955086458956) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388959) (lf 8707601867903835865096) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 8560027918612425900046) (lf 11074117765)) (node (lf 97318524510375) (lf 17046683715) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 9371810776238875213870) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 1130512367248523272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 918828891447050372) (lf 3506559) (lf 101165136543766) (lf 918828891447050372)) (node (lf 31339772796967) (lf 7527091322972686172188) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 8265096207105371308084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 747687708499165220) (lf 16577880275) (lf 16577880275))) (node (node (lf 188437) (lf 1116987276527599660) (lf 1062957276011003972) (lf 188437)) (node (lf 516139) (lf 900825483422728232) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 9371864829330008408128) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968232630) (lf 1130538762373087342) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223011896) (lf 7527091331768779194412) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274567) (lf 9298167931624653324364) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 11812274184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 101164599672846) (lf 9597689991)) (node (lf 106114751783085) (lf 1117010368419266646) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 138550143057966) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1130512367516958732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 149534520999944) (lf 954870333855924252) (lf 828759099465728036) (lf 149534520999944)) (node (lf 135802102669479) (lf 131951865233436) (lf 135802102669479) (lf 135802102669479)) (node (lf 712777) (lf 7379562420672666271798) (lf 712777) (lf 712777)) (node (lf 139104933028083) (lf 1130512369261789222) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1279072875734867980) (lf 954870335063883822) (lf 8781541992974418231352) (lf 1279072875734867980)) (node (lf 1400987) (lf 13690830888) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 9372081002112122585152) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 9076428662987640897544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728185999369) (lf 963880277192015939) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943860034904130) (lf 7822320301741961707564) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 131956428636256) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 129751499767816) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 6789140486433576091660) (lf 1204357)) (node (lf 11068532865973856059404) (lf 1008918479804039244) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575462789314) (lf 8855392013067104190508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 9372062998708729348180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109960357789828) (lf 3309935) (lf 9002839851673342902292) (lf 109960357789828)) (node (lf 64324987412501) (lf 1144052854756982908) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 9150404814656219037748) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 828747553519894548) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525670533) (lf 112161125400616) (lf 882802295128490022) (lf 117108525670533)) (node (lf 3825655849) (lf 864786790262095912) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 136351656640566) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 1130531062167699512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 1008913530995081268) (lf 134153707094086) (lf 417827)) (node (lf 16980091061) (lf 1080981565829988392) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 9298122893429356281928) (lf 1990851) (lf 1990851)) (node (lf 139104664527037) (lf 6124994647185017716744) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 6051198666989325418510) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 15033172035) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532526851584983048) (lf 8264952088618760306734) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906726059) (lf 1130480481410842632) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620109) (lf 3219847) (lf 6789149499130388987926) (lf 5167620109)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 112162266251316) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 828747553654112278) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838659591) (lf 139651063988264) (lf 9076843010646034153510) (lf 5838659591)) (node (lf 136902151184565) (lf 1135006070465789992) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321693) (lf 9372062982216054931510) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440087) (lf 1130537660177088582) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1026919682631049378) (lf 1008913531129298998) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7895990184446622285868) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 7896161338824648720460) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443547838) (lf 6789149491433807593480) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 8781397854696597929998) (lf 13221798021)) (node (lf 97318524477583) (lf 1008922877850550356) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 7896107279136445759534) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 1130534357481406472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 783715955829489692) (lf 108861718052886) (lf 1171471)) (node (lf 30239992635415) (lf 7379562406379015110684) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 8265105214304626065460) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1130504672546062372) (lf 2007157) (lf 2007157))) (node (node (lf 3825377289) (lf 1144021519279570988) (lf 1098987172541661254) (lf 3825377289)) (node (lf 1564861) (lf 1080969471201902632) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 136352327729216) (lf 16980353181) (lf 16980353181)) (node (lf 2039929) (lf 16375832692) (lf 2039929) (lf 2039929))) (node (node (lf 1035923583015338118) (lf 1135012670153392192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953559217) (lf 9150404810258172526636) (lf 12953559217) (lf 12953559217)) (node (lf 7449927719) (lf 9372081008709192351820) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 8707691939896383438856) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 108861181181966) (lf 10134610055)) (node (lf 105564995961004) (lf 1080987068958376032) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906480269) (lf 9150539919346505515054) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 738675560569667598) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 1134996726765027356) (lf 11812503588) (lf 1543675923)) (node (lf 135801968418967) (lf 8855392004271011168284) (lf 135801968418967) (lf 135801968418967)) (node (lf 794709) (lf 9150449851752004452406) (lf 794709) (lf 794709)) (node (lf 139104664576181) (lf 16845684774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 1116988376039227438) (lf 8707908139066776682552) (lf 14832345229)) (node (lf 4362575925) (lf 1135019264605519912) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 9371864833728054919240) (lf 843877) (lf 843877)) (node (lf 136905708437688) (lf 792711608869699592) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400875) (lf 1117002666804314179) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 9150485875051465343020) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642343) (lf 136355548954736) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 5460875833932270125068) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 882802293383659532) (lf 1204359)) (node (lf 95119232770189) (lf 1135019264605519939) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 8855401020266358947884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803273) (lf 9371954913417183887446) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3482023) (lf 129752305074196) (lf 1006739467)) (node (lf 64324987297813) (lf 819740897712603164) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 7822284277342989189172) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341934) (lf 1044920335634071572) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 954848892909928580) (lf 1597480) (lf 1107982276497424422) (lf 954848892909928580)) (node (lf 4362543157) (lf 963865983540641832) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 8855392018564662329398) (lf 2056415) (lf 2056415)) (node (lf 69827109511271) (lf 1130538758749208632) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 135255500439656) (lf 1466531)) (node (lf 1564735) (lf 1080987063388209192) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 9371954905720602493000) (lf 7315726437) (lf 7315726437)) (node (lf 1139548160517701820) (lf 7305586267904576503816) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 6124994650483552600078) (lf 2483200005)) (node (lf 1433647) (lf 16107724912) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 8264961095818015064110) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 738675560167014408) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 3441021) (lf 91269531746326) (lf 112710479093899)) (node (lf 134702322458773) (lf 95667980976156) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 9371864822732938641460) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175177905) (lf 1130531059885998102) (lf 16175177905) (lf 16175177905))) (node (node (lf 100065692762246) (lf 864785697394393132) (lf 135251071254566) (lf 100065692762246)) (node (lf 136351858475188) (lf 918834384642424872) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369933) (lf 7822320312737077985344) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 1130533264412213352) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368103) (lf 1144014371850010678) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 9298113888429124780108) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 9076545756577952743432) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 891809492772634638) (lf 2617319431)) (node (lf 131403384971407) (lf 1117009268907638868) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153092) (lf 9371846805035894243374) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091621) (lf 16845438984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95667109314694) (lf 900805692213452828) (lf 130851950936086) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 7822320292945868685340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 9371909858729212428340) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867093) (lf 11007123492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261038683465875464) (lf 864786796906020910) (lf 15570698344) (lf 1261038683465875464)) (node (lf 2056381) (lf 13422362664) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 9371900858127027437632) (lf 794719) (lf 794719)) (node (lf 66528440295481) (lf 5460866824533992112136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 136353669906516) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 8707745983091911983112) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 130851414065166) (lf 13355901063)) (node (lf 131954281685164) (lf 1144037461594194016) (lf 131954281685164) (lf 131954281685164)) (node (lf 16174915785) (lf 9371909855430677545006) (lf 16174915785) (lf 16174915785)) (node (lf 69826572574827) (lf 1130504671069667342) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 1144000075715338268) (lf 101166076067876) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794697) (lf 8265042165009354391606) (lf 794697) (lf 794697)) (node (lf 139104933028021) (lf 108863463579718) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 157236471185422) (lf 819754099167117364) (lf 129754720993336) (lf 157236471185422)) (node (lf 4094074925) (lf 15033172008) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 131954818023496) (lf 1892581) (lf 1892581)) (node (lf 1024123) (lf 78074452492296) (lf 1024123) (lf 1024123))) (node (node (lf 11611234443) (lf 1135017070347386952) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 7822338316140471222316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139051561) (lf 139654620758136) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162407) (lf 792711609138135052) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 11812306956) (lf 1335435)) (node (lf 97318390243469) (lf 1144026468625399884) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 8855446056262632734764) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 9298276023513268551766) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624254603) (lf 3277173) (lf 6125057705276382412822) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 963856087935942684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 7527172400960118521908) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 1130537656821645332) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 954862087519248516) (lf 123158389325864) (lf 8781478932684030279718) (lf 954862087519248516)) (node (lf 8120639541) (lf 819754091852234792) (lf 8120639541) (lf 8120639541)) (node (lf 1728667) (lf 9150548930943806783542) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1130533261996294212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139809902597) (lf 900819991971561526) (lf 29139809902597) (lf 29139809902597)) (node (lf 8523358271) (lf 1117024657037197352) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 9372081006510169096264) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902529086) (lf 82472499068936) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 82472901722126) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 16912769148) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13490495625) (lf 7527136368864564609070) (lf 13490495625) (lf 13490495625)) (node (lf 62129722662989) (lf 138000521560072) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552835717) (lf 3359103) (lf 7305739397988488773654) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 7822230220953321111580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667543) (lf 131953475846196) (lf 7986667543) (lf 7986667543)) (node (lf 7986913395) (lf 1107970730551590934) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959222406) (lf 13087637548) (lf 1107986675215024184) (lf 117659959222406)) (node (lf 499763) (lf 1080963973643681832) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 9298059838636526469184) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811084653856798556166) (lf 12886237248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 7896017206044386557996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 9298122895628379537484) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 891809492369981448) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 1107982274886811662) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 1144030862041055299) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285601103884) (lf 117659421818926) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057627309) (lf 698140415009931276) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11678113926) (lf 10469531676) (lf 792724804888477732) (lf 11678113926)) (node (lf 105015777091751) (lf 7896125283639350624284) (lf 105015777091751) (lf 105015777091751)) (node (lf 712789) (lf 9371954894725486215220) (lf 712789) (lf 712789)) (node (lf 68727329169461) (lf 828753601303609382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 11678277678) (lf 16510222454) (lf 1286173)) (node (lf 2056383) (lf 1080973869248479272) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 9150593972437638709312) (lf 15101321431) (lf 15101321431)) (node (lf 8121131065) (lf 6789032397843495747592) (lf 8121131065) (lf 8121131065))) (node (node (lf 57727112241161) (lf 13422362691) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 131955757547606) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 8707908112678497615880) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73733) (lf 3309929) (lf 82473304375316) (lf 73733)) (node (lf 12148170899) (lf 1135039060579942512) (lf 12148170899) (lf 12148170899)) (node (lf 15034056904) (lf 9371954891426951331886) (lf 15034056904) (lf 15034056904)) (node (lf 13503584176538450182190) (lf 16845488142) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3557007381) (lf 95668450738216) (lf 8707908128071660404772) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 918828887084204072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 112162400469046) (lf 778333) (lf 778333)) (node (lf 139104664461525) (lf 138004682637422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1573020) (lf 918833290969448500) (lf 127556503011396) (lf 1573020)) (node (lf 8389107757) (lf 17046683688) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 7896161336625625464904) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 792714907404632072) (lf 2056435) (lf 2056435))) (node (node (lf 8633859947400709554314) (lf 13691543628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 116559775957036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 9298122900026426048596) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 5534689831825006821388) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 6789077436038792790028) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 954875284275494988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023060679) (lf 138550008840236) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 9298239993616737894484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 4899282953) (lf 3211631) (lf 1062946279015677972) (lf 4899282953)) (node (lf 1482805) (lf 1144050655733727352) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7896026217641687826484) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 747682760227078164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670547) (lf 105564055535656) (lf 9076897052742051069988) (lf 117108525670547)) (node (lf 3825655861) (lf 1116987273641295912) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 117659958689846) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 1130511270958104632) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 954870335466537012) (lf 129755660517446) (lf 303139)) (node (lf 16980123837) (lf 1135023662652096552) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 8265105225299742343240) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347516) (lf 9002677715489687502856) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3408193) (lf 127552744914956) (lf 1089541)) (node (lf 130303739076749) (lf 14362632278) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 7379508373079091216430) (lf 4899512329) (lf 4899512329)) (node (lf 7449960523) (lf 9372063005305799114848) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3342711) (lf 9076536757075279380502) (lf 1155085)) (node (lf 134702322573461) (lf 7084324429206577840156) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 8855337974269622157364) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194349) (lf 1130494776001740822) (lf 16175194349) (lf 16175194349))) (node (node (lf 712727) (lf 138551552344104) (lf 8781541983078813581350) (lf 712727)) (node (lf 106115288719541) (lf 1008905279020367912) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 9298167919530025418806) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672231) (lf 13154345028) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 7379481350381815316524) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 136353133035596) (lf 6778560549) (lf 6778560549)) (node (lf 140204310388927) (lf 9076536749378697986056) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 90169483231246) (lf 13221601413)) (node (lf 97318524510351) (lf 17047249022) (lf 97318524510351) (lf 97318524510351)) (node (lf 12175328511995280900106) (lf 7527172397661583638574) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792233005) (lf 1044920334828765192) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707914) (lf 3539327) (lf 107762206408726) (lf 918828892453707914)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 8855392017465150701620) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 96768030367780) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825393673) (lf 1135001675037114412) (lf 13154779204) (lf 3825393673)) (node (lf 1007679) (lf 918839882200645672) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 116561118134336) (lf 14832803997) (lf 14832803997)) (node (lf 9150697582724241866934) (lf 15973179502) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005338427527) (lf 1080969474624847936) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575609) (lf 100067101294636) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 9371954907919625748556) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 7231952413996934955016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8781532962685419290638) (lf 10134560903)) (node (lf 132503030849709) (lf 1135024764781297750) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 139649654702126) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 1130537656284774412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18253725708) (lf 1080949679992627228) (lf 1044931881579905060) (lf 18253725708)) (node (lf 135802102669463) (lf 136349911810076) (lf 135802102669463) (lf 135802102669463)) (node (lf 991319) (lf 7527136373262611120182) (lf 991319) (lf 991319)) (node (lf 136905641320661) (lf 1044926383417786406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020038557708) (lf 963877534318641198) (lf 9002902921859335503928) (lf 10478164998020038557708)) (node (lf 2056363) (lf 963882476215304232) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 112163608428616) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905641238713) (lf 5534662808028219293704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10920940896786378440740) (lf 1080973869248479299) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 97926681079912863791333380) (lf 7896107278036934131756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 136354475212896) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 130851011411976) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 8707601870102859120652) (lf 1335429)) (node (lf 11068532865973856010252) (lf 1117004868713644108) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 963880284776317062) (lf 9150539918246993887276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 9372081013107238862932) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 109960357789828) (lf 3375473) (lf 101165002326036) (lf 109960357789828)) (node (lf 31339638464533) (lf 1144052852273938499) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 9297978767246163886132) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 1130504671472320532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 327715) (lf 1044931881714122790) (lf 117110136348821)) (node (lf 66524279136297) (lf 900815587817930792) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 138550679928886) (lf 1810587) (lf 1810587)) (node (lf 9298276040562678857908) (lf 1130533261190987832) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 135253218738246) (lf 1351843)) (node (lf 12684992669) (lf 1117010363385823272) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 9371909869724328706120) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703836) (lf 792716006916276232) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 792714907807285262) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 15033983072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512069) (lf 7527091332868290822190) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 1130481580922486792) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 3375485) (lf 7305658333195195957270) (lf 5167751181)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 7822338320538517733428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194289) (lf 1130504671606538262) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 127554489745446) (lf 5838921751)) (node (lf 105565532897460) (lf 1144013269854748712) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 9372080996614564446262) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 1130538759688732742) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1026915284114751620) (lf 1080963977066709046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 8264925065921484406828) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 8265096220299510841420) (lf 15638241445) (lf 15638241445)) (node (lf 1148555359906676926) (lf 7305658325498614562824) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 91268994875406) (lf 7231862348606289805445)) (node (lf 131403519221927) (lf 1080980471888609364) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053954476615417994) (lf 8265042160611307880494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1130537656016338952) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 122891) (lf 810737553593761820) (lf 8707908120375079010326) (lf 122891)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 8855401024664405458996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867123) (lf 1044925283906158628) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 172041) (lf 810743601377476654) (lf 13288996934) (lf 172041)) (node (lf 1548467) (lf 1116998268757737512) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 16846323828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953526449) (lf 9297978762848117375020) (lf 12953526449) (lf 12953526449)) (node (lf 7986798663) (lf 117661971955796) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 9002839845076273135624) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 8707908115977032499214) (lf 11208351879)) (node (lf 131953275027628) (lf 1117015863829921888) (lf 131953275027628) (lf 131953275027628)) (node (lf 130305886822541) (lf 8265105211006091182126) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 96767426281486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 1134992876326379548) (lf 7231952429390097743908) (lf 10134659219)) (node (lf 135802505322663) (lf 9371909845535072895004) (lf 135802505322663) (lf 135802505322663)) (node (lf 696393) (lf 9298023804341949300790) (lf 696393) (lf 696393)) (node (lf 134706483601589) (lf 101166882185272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 103914386137229) (lf 1135002774548742190) (lf 9003056044246666379320) (lf 103914386137229)) (node (lf 4362575917) (lf 1144026463994478632) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 116561655005256) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 6789041405042750504968) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154485291) (lf 1117002671837872200) (lf 3154485291) (lf 3154485291)) (node (lf 125907840344261) (lf 9298059827641410191404) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 138554572243056) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 5534662810227242549260) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 891809492638416908) (lf 1335431)) (node (lf 130303739125925) (lf 1135019269370642508) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 9150666042126304673878) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3539313) (lf 130851816718356) (lf 2885804043)) (node (lf 93089501971846011145191444) (lf 864776894657396764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433477) (lf 8855301945472603127860) (lf 7852433477) (lf 7852433477)) (node (lf 1144045712696983726) (lf 1130531059751780372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248530) (lf 116559171977256) (lf 11812519974) (lf 954862087519248530)) (node (lf 66524816023605) (lf 1008901980485435432) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 9371900852629469298742) (lf 1826971) (lf 1826971)) (node (lf 69827109511255) (lf 12349300792) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 134156257230956) (lf 1351717)) (node (lf 4362592311) (lf 1117015860944044072) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 9298239987019668127816) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 8559964864919107715080) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 792716007318929422) (lf 4630683653)) (node (lf 25841409253391) (lf 16644333688) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 9150404811357684154414) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 747682759421771784) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835723) (lf 3473789) (lf 828759098526203926) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 8264925057125391384604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 116560312827956) (lf 1761367) (lf 1761367)) (node (lf 16175145137) (lf 1130533258909286422) (lf 16175145137) (lf 16175145137))) (node (node (lf 117657878806662) (lf 900827139401121836) (lf 882806693846089784) (lf 117657878806662)) (node (lf 136352328261814) (lf 12214255656) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 7896107289032050409536) (lf 6241755165) (lf 6241755165)) (node (lf 135805995245751) (lf 15570526312) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724216359) (lf 1144021519950659638) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019871287656622) (lf 7379508371979579588652) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443547845) (lf 9371900864724097204300) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 1044931880103510030) (lf 4764803079)) (node (lf 131403384938639) (lf 1135023665269669972) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052438445024641036) (lf 112161863598126) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057823917) (lf 698139315498287116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597698182) (lf 918820090991370268) (lf 9076897045045469675542) (lf 9597698182)) (node (lf 101717107957927) (lf 8855337961075482624028) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8855446060660679245876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867061) (lf 16845668388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286299) (lf 900827139535339566) (lf 15839133804) (lf 1286299)) (node (lf 1564851) (lf 954873077803057192) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 8855401031261475225664) (lf 8523604055) (lf 8523604055)) (node (lf 8121147449) (lf 5534653800828964536328) (lf 8121147449) (lf 8121147449))) (node (node (lf 57727112241189) (lf 918844280247222339) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 105564659515436) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 138552693194836) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 9076680864566774104072) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 792716007721582612) (lf 13356032135)) (node (lf 1466419) (lf 1117024659922944112) (lf 1466419) (lf 1466419)) (node (lf 16175079629) (lf 8855446057362144362542) (lf 16175079629) (lf 16175079629)) (node (lf 69826572574823) (lf 1130537656418992142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 1144021518205829148) (lf 107763145932836) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9372080982320913285148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991329) (lf 8855337975369133785142) (lf 991329) (lf 991329)) (node (lf 136905641205973) (lf 138001998282822) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 157236471513110) (lf 864790095440904244) (lf 130854232637496) (lf 157236471513110)) (node (lf 4094074909) (lf 16107044904) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 136352864600136) (lf 1925349) (lf 1925349)) (node (lf 1040507) (lf 5534689829625983565832) (lf 1040507) (lf 1040507))) (node (node (lf 15772000427) (lf 1144024264971190307) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 7896125292435443646508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 139654889193596) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 6789041407241773760524) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 9002839847275296391180) (lf 1597579)) (node (lf 130304007577765) (lf 14228414548) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 9150593961442522431532) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 9372062999808240975958) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476787339) (lf 3309941) (lf 792723704437309462) (lf 11476787339)) (node (lf 101716973740197) (lf 1134992876326158364) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 109963242962996) (lf 134704470319301) (lf 134704470319301)) (node (lf 202317723713644) (lf 9933119508) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1237015) (lf 131952334995496) (lf 9002839861568947552294) (lf 1237015)) (node (lf 4362543145) (lf 864790088797028392) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 9298122883533751631926) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 1130534361507938372) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274378863047984037892) (lf 918834390481076278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1135039055815114792) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 116561923440716) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902398014) (lf 6125057697579801018376) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 6125057700878335901710) (lf 11074084997)) (node (lf 11142328842320922066958) (lf 16912449603) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595131529) (lf 105564793733166) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 828747552714588168) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 3383707) (lf 8560117995003019984918) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 7896017197248293535772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 136351522422836) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1130538756467507222) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 954857689941966892) (lf 12349472824) (lf 963870385950048390)) (node (lf 499755) (lf 1116992771199516712) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 112163071557696) (lf 16980386013) (lf 16980386013)) (node (lf 135805189939383) (lf 15838961772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120682653817520134) (lf 12885450816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 9371909871923351961676) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1044931879700856840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 11812323342) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1117010363385823267) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980293) (lf 123156980039726) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590605) (lf 1130494775330652172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95667109314694) (lf 13087506460) (lf 6789149506826970382372) (lf 95667109314694)) (node (lf 105015777091735) (lf 9371864809538799108124) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272585) (lf 9298276004821570879540) (lf 6510272585) (lf 6510272585)) (node (lf 112434676557187077582258228) (lf 1130504672680280102) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1279055281468375052) (lf 11677491246) (lf 9002893914660080746552) (lf 1279055281468375052)) (node (lf 1466539) (lf 1117002666804314152) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 9298167925027583557696) (lf 17114603743) (lf 17114603743)) (node (lf 8121032761) (lf 7231754255613330292744) (lf 8121032761) (lf 8121032761))) (node (node (lf 31338833158153) (lf 13423370312) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 136353804124246) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 9076842994153359736840) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134925950981) (lf 3178861) (lf 6789140490831622602772) (lf 40134925950981)) (node (lf 16308936883) (lf 1144046255204073539) (lf 16308936883) (lf 16308936883)) (node (lf 16107798728) (lf 9372062977818008420398) (lf 16107798728) (lf 16107798728)) (node (lf 140203907735787) (lf 698140415546802196) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704491029) (lf 107214061027368) (lf 9076843009546522525732) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 11543085096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 7896125297933001785398) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 138005085290612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835164) (lf 12080021539) (lf 129755526299716) (lf 1835164)) (node (lf 8389107741) (lf 963886874261880872) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 8855392028460266979400) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 6789068426640514777096) (lf 2056427) (lf 2056427))) (node (node (lf 1417261) (lf 13690830915) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 9371909876321398472788) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457321) (lf 6051198665889813790732) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1106053) (lf 3359023) (lf 82472767504396) (lf 1106053)) (node (lf 11068532865973856059428) (lf 963882483530252364) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 139649520484396) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205353373736) (lf 9372026969911710318676) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9195012228) (lf 3244399) (lf 11812372500) (lf 9195012228)) (node (lf 29140480991253) (lf 1144050653250650179) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 8264961099116549947444) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 1130494775867523092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 109962102112296) (lf 134151425392676) (lf 117110136283283)) (node (lf 35737953558569) (lf 1135001672419213352) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 123157516910646) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 1130512370469748792) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 319523) (lf 963869287243235380) (lf 9076870049835984470086) (lf 319523)) (node (lf 12685058221) (lf 1144030862041055272) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 8855401035659521736776) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 81372987424776) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3440961) (lf 129751768203276) (lf 872488965)) (node (lf 6936768500368374268044) (lf 14362001475) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 98967723868206) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 9372081019704308629600) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489029) (lf 3449251) (lf 90170020102166) (lf 5167489029)) (node (lf 103916265447589) (lf 7379472334386467536924) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 9298059832039456702516) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 96767426347030) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838921751) (lf 139648916504616) (lf 108862791794726) (lf 5838921751)) (node (lf 136901614297269) (lf 1080962874132037672) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 9371954895824997842998) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672215) (lf 16845930564) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229436549) (lf 963870381587324982) (lf 125906229436549) (lf 125906229436549)) (node (lf 1040447) (lf 7527055302971760164908) (lf 1040447) (lf 1040447)) (node (lf 15906709733) (lf 138552156323916) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443678942) (lf 90169080578056) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 792724803412082702) (lf 11074183301)) (node (lf 131403519221931) (lf 963886874261880899) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 109962840309806) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 1130531058946473992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980775231620) (lf 89620666974236) (lf 8781541974282720559126) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 7896026204447548293148) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 9150539922645040398388) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 138000521789476) (lf 16309182643) (lf 16309182643))) (node (node (lf 188425) (lf 1144008874291871788) (lf 1044943977013116998) (lf 188425)) (node (lf 417835) (lf 12885426216) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 117660629778496) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957162926262) (lf 16846274670) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 819750800901554310) (lf 1080969471201927232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575601) (lf 7896026213243641315372) (lf 12953575601) (lf 12953575601)) (node (lf 7986864231) (lf 9298276018015710412876) (lf 7986864231) (lf 7986864231)) (node (lf 3375377) (lf 7305739390291907379208) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 107761669537806) (lf 11208302727)) (node (lf 132504104607919) (lf 1144031964036055126) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906480325) (lf 7896161322331974303790) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 10403020812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 18253725704) (lf 1116982328255512604) (lf 1062946280089419812) (lf 18253725704)) (node (lf 100617327796375) (lf 138548935098396) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256201) (lf 105565330604086) (lf 6510256201) (lf 6510256201)) (node (lf 136905641320629) (lf 1130537658029604902) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312397) (lf 1008901984982138926) (lf 9076689898154307928120) (lf 10537312397)) (node (lf 2056347) (lf 1008918473160097832) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 7822338331533634011208) (lf 1843423) (lf 1843423)) (node (lf 136905708437736) (lf 6051171642093026263048) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10920940896786378440712) (lf 1080973874818842696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926681115941660810297348) (lf 8265042159511796252716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 138553498501216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 134149546344456) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 90169349013516) (lf 1597573)) (node (lf 97318390292645) (lf 1117004865827602499) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035937878814244998) (lf 9371900847131911159852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 8855446079352376918102) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13422895238) (lf 3408241) (lf 8707908119275567382548) (lf 13422895238)) (node (lf 64325255864357) (lf 1144052856904466556) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 7379562419573154644020) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 1130511268542185492) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 1335336) (lf 1062946280223637542) (lf 117110136283269)) (node (lf 8120639543) (lf 11677319208) (lf 8120639543) (lf 8120639543)) (node (lf 1827027) (lf 139650191573046) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 1130534360702631992) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1116991674574110772) (lf 8781713156148537688168) (lf 1368227)) (node (lf 16980091053) (lf 1135024762163740712) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 9150593976835685220424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548161054703804) (lf 6789077433839769534472) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 6789068429939049660430) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 16107462768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 100067235512366) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1130484879457419272) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 3391869) (lf 8560036930209727168534) (lf 42334217805837)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 7896125296833490157620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175177961) (lf 1130511268676403222) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 129753513033766) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 864791188308672552) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369941) (lf 7527172407557188288576) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 13288824902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026919682161262724) (lf 1116992774085738550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 9150368781461153497132) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 8855392030659290234956) (lf 16443613413) (lf 16443613413)) (node (lf 9408965512754617893054) (lf 8560036922513145774088) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3539277) (lf 828759097989333006) (lf 1105927)) (node (lf 131403519221903) (lf 1117009266760155220) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130538755527983112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122887) (lf 819744752848519196) (lf 127553416003606) (lf 122887)) (node (lf 93694038668630720082395158) (lf 7527172387765978988572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 9150548929844295155764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415221) (lf 1071946881670430756) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 466965) (lf 819750800632234030) (lf 1062977067220303976) (lf 466965)) (node (lf 1548459) (lf 1144019866924613672) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 139650862661696) (lf 6510338135) (lf 6510338135)) (node (lf 8121147509) (lf 16846340214) (lf 8121147509) (lf 8121147509))) (node (node (lf 8486322024707295297670) (lf 1144019869408149568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 9371765739143089799212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 123159530176596) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 9076626821371245559816) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 127552879132686) (lf 13355835527)) (node (lf 1080969475564880044) (lf 1117015865977405536) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854107422429315212) (lf 9150548926545760272430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 138000521609230) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 7305739405685070168100) (lf 12013707411)) (node (lf 135802505322647) (lf 9150593952646429409308) (lf 135802505322647) (lf 135802505322647)) (node (lf 991317) (lf 109963377180726) (lf 991317) (lf 991317)) (node (lf 139104933028069) (lf 138001058758712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414155484147122316) (lf 1135014320159031342) (lf 127555697705016) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 14227767336) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 117661166649416) (lf 942147) (lf 942147)) (node (lf 136905708339384) (lf 8559928836122088685576) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7181017131) (lf 1135017068199903304) (lf 7181017131) (lf 7181017131)) (node (lf 125908377215173) (lf 9371846803936382615596) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454227529) (lf 139654083887216) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 6051171644292049518604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1044931879969292300) (lf 1597575)) (node (lf 130303739125901) (lf 1144026466477916236) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528773) (lf 9298122878036193493036) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465828) (lf 9298239994716249522262) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597722763) (lf 3178869) (lf 134150351650836) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 918820090991149084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704818709) (lf 9150449850652492824628) (lf 5704818709) (lf 5704818709)) (node (lf 1974385) (lf 1130533258775068692) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 116561319460904) (lf 7305739406784581795878) (lf 954862087049461892)) (node (lf 3825639465) (lf 1080959575597105192) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 8265105215404137693238) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 16845832248) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078370853) (lf 1144021519816441908) (lf 135255768875116) (lf 29140078370853)) (node (lf 4362592303) (lf 1135030259721961512) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 9372026963314640552008) (lf 7047258181) (lf 7047258181)) (node (lf 2089087) (lf 8707538817509052563464) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 6789077437138304417806) (lf 4630814725)) (node (lf 61026049777679) (lf 16643981379) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 9297978763947629002798) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1130494775062216712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293049477) (lf 3506557) (lf 1107982275423682582) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 7084360458003596869660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667591) (lf 117659824472116) (lf 7986667591) (lf 7986667591)) (node (lf 1085498367919587504) (lf 1130534358420930582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117659959222418) (lf 11544059948) (lf 1044936280431722552) (lf 117659959222418)) (node (lf 136352328261812) (lf 963870381587218472) (lf 136352328261812) (lf 136352328261812)) (node (lf 8389369885) (lf 8265042170506912530496) (lf 8389369885) (lf 8389369885)) (node (lf 140204310323415) (lf 16846225512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540153895) (lf 900825483422752832) (lf 56628540153895) (lf 56628540153895)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8265105227498765598796) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 828759097586679816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1062946278613024782) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 1135023667417153620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124496039062568972) (lf 8265060175009817395246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091597) (lf 666609718919331852) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95667109314694) (lf 918841536836894748) (lf 134150485868566) (lf 95667109314694)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 9150593965840568942644) (lf 6510272597) (lf 6510272597)) (node (lf 66528305913909) (lf 96768164585510) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269907) (lf 918829992434565166) (lf 15973351534) (lf 1269907)) (node (lf 1564843) (lf 963880277192015912) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 9298122889031309770816) (lf 778327) (lf 778327)) (node (lf 8121131113) (lf 6051162634893771505672) (lf 8121131113) (lf 8121131113))) (node (node (lf 31338833174537) (lf 918844288233209928) (lf 31338833174537) (lf 31338833174537)) (node (lf 680003) (lf 7822284272944942678060) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 139652204838996) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 107761266884616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 6789077440436839301140) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 1117024657037197379) (lf 3691421747) (lf 3691421747)) (node (lf 16175079625) (lf 9150593962542034059310) (lf 16175079625) (lf 16175079625)) (node (lf 69826572574767) (lf 10403037198) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 94568939094056) (lf 9076689887159191650340) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 819749693805658152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991305) (lf 9298059833138968330294) (lf 991305) (lf 991305)) (node (lf 136905641205941) (lf 127555161251944) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 157236471513102) (lf 900818886352863267) (lf 134152767569976) (lf 157236471513102)) (node (lf 8389107765) (lf 16643981352) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 138551887888456) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 6051198663690790535176) (lf 2072827) (lf 2072827))) (node (node (lf 11745452171) (lf 1144024264971190339) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 8265105231896812109908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 8559928838321111941132) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 101164465455116) (lf 1335443)) (node (lf 130304812916909) (lf 14227767363) (lf 130304812916909) (lf 130304812916909)) (node (lf 4899528713) (lf 9371954890327439704108) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449416) (lf 9150666047623862812768) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624270987) (lf 3342709) (lf 6789140491931134230550) (lf 13624270987)) (node (lf 101716973740181) (lf 1144000075715117084) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 7822320306140008218676) (lf 117112149942421) (lf 117112149942421)) (node (lf 202317723713640) (lf 16845537300) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 188435) (lf 131954482479144) (lf 9076626837863919976486) (lf 188435)) (node (lf 66524816023593) (lf 900818886352863272) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 9371909859828724056118) (lf 1663131) (lf 1663131)) (node (lf 140204444672243) (lf 1130537660042870852) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414891845003001860) (lf 12215148598) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516151) (lf 1135043453861691432) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 117661435084876) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544365527102) (lf 792723703497785352) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 792723703900438542) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 16913031292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012041) (lf 8855301942174068244526) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 1130504670667014152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 3408255) (lf 8781478923887937257494) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 8264952078723155656732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 138550545711156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 10403102742) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 1008900885470511148) (lf 891820490170613828) (lf 1543675913)) (node (lf 1007677) (lf 1135007169977434152) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 7822338327135587500096) (lf 15101304989) (lf 15101304989)) (node (lf 9372063017957968363734) (lf 16846258284) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811120685952352403462) (lf 13087801408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028284) (lf 9371756731943835041836) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 8855446073854818779212) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 1062946278210371592) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 8781478919489890746382) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 1117010366271782998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480331) (lf 131953073193006) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590573) (lf 138000521592844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739465) (lf 954852741669879836) (lf 8707610890496253411364) (lf 1006739465)) (node (lf 135802505339063) (lf 116558702215196) (lf 135802505339063) (lf 135802505339063)) (node (lf 794711) (lf 9372062981116543303732) (lf 794711) (lf 794711)) (node (lf 112434528969722038816768052) (lf 1130511269750145062) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1279072873654419468) (lf 13087653934) (lf 107764488110136) (lf 1279072873654419468)) (node (lf 1466523) (lf 1135017065582231592) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 9372026958916594040896) (lf 17114587351) (lf 17114587351)) (node (lf 136905775554793) (lf 7305541231908302716936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999397) (lf 954873077803057219) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 138552827412566) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 127552476479496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335881) (lf 3195245) (lf 8707601874500905631764) (lf 335881)) (node (lf 12282388627) (lf 1135043456478969976) (lf 12282388627) (lf 12282388627)) (node (lf 16107962572) (lf 9372080992216517935150) (lf 16107962572) (lf 16107962572)) (node (lf 132507192090799) (lf 1130485979774369812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704687637) (lf 98966985670696) (lf 127554355527716) (lf 5704687637)) (node (lf 1515577) (lf 963864884028997672) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 8265060179407863906358) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 138005219508342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033958556) (lf 12080930868) (lf 130855037943876) (lf 15033958556)) (node (lf 12953559221) (lf 1008922871206674472) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 9150539933640156676168) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 7231790284410349322248) (lf 2072701) (lf 2072701))) (node (node (lf 24741897609229) (lf 13691805772) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736542807803314182) (lf 123156845821996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487820840) (lf 8855446078252865290324) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375405) (lf 792714907673067532) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 1138821) (lf 3408175) (lf 792723703766220812) (lf 1138821)) (node (lf 11068532857727317475340) (lf 1008918477656555596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127008023044231) (lf 8265096202707324796972) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 9298276022413756923988) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3285391) (lf 7305739396888977145876) (lf 109960357789828)) (node (lf 64324987412517) (lf 1144050657881211000) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 8855256909476329340980) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 138000521658388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 109964249595944) (lf 828759099599945766) (lf 99516339626117)) (node (lf 4362543159) (lf 1144008871808172072) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 131953610063926) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 1044936279022436408) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 352291) (lf 1008905283517022260) (lf 9076897071433748742214) (lf 352291)) (node (lf 12685058205) (lf 1008923970718318632) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 9150548940839411433544) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 6051207670890045292552) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 130851279847436) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 14362894422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 7896017207143898185774) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 698134917183275016) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136461) (lf 3187075) (lf 792724803948953622) (lf 3020136461)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364932) (lf 9371846808334429126708) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194345) (lf 138000521674774) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 139646432993320) (lf 8707908129171172032550) (lf 5838659603)) (node (lf 136902151184567) (lf 1116991671687872552) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 9298276005921082507318) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672183) (lf 1130531063107223622) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 810742502000967812) (lf 1008906383028650038) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 95669054717996) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 139651667968076) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678910) (lf 792724803009429512) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 8560036925811680657422) (lf 13221666949)) (node (lf 105015240155303) (lf 963886881576763476) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980235) (lf 7822320302841473335342) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 1130533257969762312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828892453707908) (lf 774708756574732316) (lf 9002902903167637831702) (lf 918828892453707908)) (node (lf 65424767508503) (lf 8264961085922410414108) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 9298113875234985246772) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 828752501791981604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 466967) (lf 1144008871808360492) (lf 1062958375522631750) (lf 466967)) (node (lf 11585104751533025017898) (lf 1008911876090232872) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14832738461) (lf 131954281152576) (lf 14832738461) (lf 14832738461)) (node (lf 9372058511608756486326) (lf 1130538762775740532) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1035927981531652258) (lf 1116998271643877440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559225) (lf 8264961094718503436332) (lf 12953559225) (lf 12953559225)) (node (lf 7449927751) (lf 9372062994310682837068) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 8560117987306438590472) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8781541969884674048014) (lf 13355786375)) (node (lf 132504104607917) (lf 1080987066810892384) (lf 132504104607917) (lf 132504104607917)) (node (lf 13758931085) (lf 8265096203806836424750) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 16845471756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18253709320) (lf 1116978477548462108) (lf 1098975077108449316) (lf 18253709320)) (node (lf 135801968418983) (lf 139648446742556) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967253) (lf 8855301946572114755638) (lf 8120967253) (lf 8120967253)) (node (lf 139104664576213) (lf 11141341222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861589) (lf 1008913530592428078) (lf 108863999754296) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 1080976068271767592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843421) (lf 8855355999663247949896) (lf 1843421) (lf 1843421)) (node (lf 1121531563521933496) (lf 6124958618387998687240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10920940896786378424328) (lf 1117002669690388552) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 97926681115943859833552900) (lf 8855337969871575646252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 139653010145376) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 135249057988616) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 828759097855115276) (lf 1138823)) (node (lf 130304007577771) (lf 1117004870861127756) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 8265105209906579554348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 9150593984532266614870) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13422895236) (lf 3457393) (lf 127553281785876) (lf 13422895236)) (node (lf 64325255864341) (lf 774704900767809564) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 105565196386356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788374702) (lf 1130512368053829652) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 810733704834072708) (lf 548904) (lf 1098975077242667046) (lf 810733704834072708)) (node (lf 35737953542185) (lf 954858784151683112) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 8265096208204882935862) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 1130537659237564472) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 9003074085033454960744) (lf 1400995)) (node (lf 16980091037) (lf 1144031961552699432) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 9298167929425630068808) (lf 1876069) (lf 1876069)) (node (lf 1139548161054572732) (lf 7231799291609604079624) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 8781316789903305113614) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 16107044931) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1130485978969063432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 3416479) (lf 8781397859094644441110) (lf 95118293049483)) (node (lf 103915996881045) (lf 7527055294175667142684) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 8855355988668131672116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 1044920335768289302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 134151559610406) (lf 118209782145159)) (node (lf 1116998273120780468) (lf 900819985864507432) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241820701) (lf 109964048269376) (lf 6241820701) (lf 6241820701)) (node (lf 140204310421719) (lf 16845946950) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 9371729710346070769708) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 9150539935839179931724) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 8707610875103090622472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 882802293517877262) (lf 1543577607)) (node (lf 96218744414351) (lf 1117009263874179139) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 9298059828740921819182) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 10402988040) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 385039) (lf 864780749122306076) (lf 129752439291926) (lf 385039)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 9298122882434240004148) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 64329148440629) (lf 1130537657895387172) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 466953) (lf 878301994572759086) (lf 1108013063494090856) (lf 466953)) (node (lf 1548443) (lf 918844280247222312) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 8855392024062220468288) (lf 8523620447) (lf 8523620447)) (node (lf 8121147497) (lf 5239505895649074839560) (lf 8121147497) (lf 8121147497))) (node (node (lf 31338833174565) (lf 1144019866924638272) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 131955623329876) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 101164197019656) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 9076870019049658892302) (lf 11208417415)) (node (lf 131954281685166) (lf 1135030262339436640) (lf 131954281685166) (lf 131954281685166)) (node (lf 15101173961) (lf 9298122879135705120814) (lf 15101173961) (lf 15101173961)) (node (lf 1957999) (lf 828740405016592398) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1144003926019784732) (lf 9002839860469435924516) (lf 14161191059)) (node (lf 135801968320663) (lf 9371954881531346681884) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967241) (lf 7896107283534492270646) (lf 8120967241) (lf 8120967241)) (node (lf 139104933028053) (lf 138001864065092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 157234323701774) (lf 1144009973803499566) (lf 9003074058645175894072) (lf 157234323701774)) (node (lf 8389140541) (lf 14362001448) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 123158724870216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905574121656) (lf 8781289765007005958152) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 112161729380396) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 138555109113976) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326245) (lf 6124958620587021942796) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1098975075497836556) (lf 1204363)) (node (lf 103915728511141) (lf 1144026463994478659) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 9371909854331165917228) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 9372026971011221946454) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 3195253) (lf 135249863294996) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 10469310492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 9371810779537410097204) (lf 7852433429) (lf 7852433429)) (node (lf 62129856946281) (lf 1130534358286712852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 123156241842216) (lf 8707691956389057855526) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 1116988373152940072) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056403) (lf 8855401025763917086774) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 1130512371275055172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 24741763391493) (lf 864791194952532022) (lf 24741763391493) (lf 24741763391493)) (node (lf 532543) (lf 1144037459110920232) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 9372062992111659581512) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529118) (lf 9076473698983914684424) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 8781325797102559870990) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 16644595832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638012101) (lf 7379562416274619760686) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478765) (lf 96767426232328) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479093893) (lf 3539325) (lf 11812388886) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 7379508363183486566428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 123157382692916) (lf 5839052823) (lf 5839052823)) (node (lf 1990771) (lf 1130537656955863062) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 11543273516) (lf 1062950678941237304) (lf 963870385950048390)) (node (lf 516157) (lf 1008906378532012072) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 8855337980866691924032) (lf 15101305045) (lf 15101305045)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 918839888039215168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 9150548943038434689100) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 882802293115224072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 1071953477867782158) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 1144030864524427348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153036) (lf 116559910174766) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091565) (lf 1130484879725854732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11678113930) (lf 10940022812) (lf 135249997512726) (lf 11678113930)) (node (lf 135802102669491) (lf 7822338307344378200092) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167561) (lf 9298167918430513791028) (lf 5839167561) (lf 5839167561)) (node (lf 68727329300533) (lf 138000521805862) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269899) (lf 11677319203) (lf 16376004724) (lf 1269899)) (node (lf 1564827) (lf 1008916274136809512) (lf 1564827) (lf 1564827)) (node (lf 1040479) (lf 8855446067257749012544) (lf 1040479) (lf 1040479)) (node (lf 66528306077753) (lf 6124949611188743929864) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999399) (lf 13423108168) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 123159664394326) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 108860778528776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8559964871516177481748) (lf 1122313)) (node (lf 12282405043) (lf 1135039058432458864) (lf 12282405043) (lf 12282405043)) (node (lf 131956429390024) (lf 9298167915131978907694) (lf 131956429390024) (lf 131956429390024)) (node (lf 13503521126143666995246) (lf 9530466318) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 107213926793256) (lf 108862657576996) (lf 1220629)) (node (lf 9076626847213796245654) (lf 900814488306286632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449786155080) (lf 9371846809433940754486) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905641074869) (lf 138004279984232) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15101075613) (lf 900818892459933748) (lf 108864805060676) (lf 15101075613)) (node (lf 4094009373) (lf 16912449576) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 139651399532616) (lf 1876163) (lf 1876163)) (node (lf 2089211) (lf 6124985639985762959368) (lf 2089211) (lf 2089211))) (node (node (lf 15772016811) (lf 1144024269602144328) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 9371864818334892130348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 9150548947436481200212) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 78074720927756) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 107761535320076) (lf 1597587)) (node (lf 130304007577741) (lf 14228676692) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 9372062976718496792620) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 9298240000213807661152) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3252619) (lf 7305649325995941199894) (lf 13624500363)) (node (lf 134702591025331) (lf 6420241642551826022428) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319253) (lf 7896107282434980642868) (lf 134704470319253) (lf 134704470319253)) (node (lf 202317723697256) (lf 738675561106538518) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 188423) (lf 136350381572136) (lf 101166210285606) (lf 188423)) (node (lf 8120705081) (lf 954862082686615592) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956932425629850) (lf 8855446061760190873654) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538391) (lf 1130538759554515012) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414894044026257412) (lf 12214362166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 1144050653250650152) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 123158993305676) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 6789140484234552836104) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 6789140487533087719438) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 17046986878) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044945627757707400) (lf 9298023799943902789678) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 1130511267736879112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095354028164) (lf 3441023) (lf 9076626829067826954262) (lf 918820095354028164)) (node (lf 1499191) (lf 9371756723147742019612) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 139650057355316) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 16845553686) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393685) (lf 1008913530458210348) (lf 1044942877501489220) (lf 3825393685)) (node (lf 516147) (lf 1144014369366392872) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 8855355995265201438784) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363702) (lf 1130537662861443182) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100617059360903) (lf 963875884313002048) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223028280) (lf 7084369473998944649260) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986815079) (lf 9150593979034708475980) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 1098975075229401096) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 9002839848374808018958) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1117010363385823299) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980237) (lf 136351119769646) (lf 13758980237) (lf 13758980237)) (node (lf 130307497500845) (lf 1130504670935449612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149534520999944) (lf 954848888547205148) (lf 91270471270436) (lf 149534520999944)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885321) (lf 9372080995515052818484) (lf 8120885321) (lf 8120885321)) (node (lf 112434676557187076642734132) (lf 891803996086911014) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1279072875734867988) (lf 954858789453594670) (lf 8560181064089500958776) (lf 1279072875734867988)) (node (lf 2056371) (lf 1144024264971190312) (lf 2056371) (lf 2056371)) (node (lf 139653010940118) (lf 9372062987713613070400) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905775554745) (lf 8559919828922833928200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112224777) (lf 963880282359513160) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 139652339056726) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 9003074032256896827400) (lf 3440927) (lf 3440927)))) (node (node (node (lf 598025) (lf 3244397) (lf 792724803814735892) (lf 598025)) (node (lf 16308953267) (lf 1135043453861691459) (lf 16308953267) (lf 16308953267)) (node (lf 16107962568) (lf 7084369478396991160372) (lf 16107962568) (lf 16107962568)) (node (lf 140203907735783) (lf 738675560972320788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 100059182333987) (lf 129753378816036) (lf 46732801187861)) (node (lf 35737953558581) (lf 1008900880973791272) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 9298077847537477845046) (lf 1007711) (lf 1007711)) (node (lf 134705544077493) (lf 1441947) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1835200) (lf 12080144436) (lf 134153572876356) (lf 1835200)) (node (lf 12953559213) (lf 1080980466318344232) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 9298113886230101524552) (lf 1892547) (lf 1892547)) (node (lf 68727329366109) (lf 8559955857719852957704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 59926403964941) (lf 954875282128011340) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 131952938975276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 9298167936022699835476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 6789068428839538032652) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c25a83fea61b483441c530b8e821d0c2ec84fa8fef21743fb53098b221802983c5830d254c169538874a6070f3c2cf849307c9134639f86850b19133e267850d09a148be039922ea603121426652ff8d7616cc2c652fd892a0f92435c3d710d54bd616592f485f30f2c0bc42f785ee0d4c17c52fb8b4e1d8c30c52f5830a4bd297cc009000a04c297bc00502654bd62e1805b03754bce35d875f0e8510261ec8408a5e301b420642bd8e4a1c9c09a42b9857a0d2c15c52ef8ee6153c1d2879b25db46940b9520b80e6482a975c4370b52184a974c5090a060ebc3d44139806e021400780c0826b04e40088134a5cf1c9c93452e5831601040d3470b86420c6c64a470581d6043a336c70b0aea1c12334c66d0ae619a2971c7710a6202ac9458643041222cc401c89110054b862e08600a5bf07ac11e52dd8b6e06ba96dc49d0a3d025604a80bca5b31aec2d98702a5af0b7416b8366a5ab0eb417852d381d604ca0cdc183005a08040cd52d181d60452967c09501a11d1604a80c08e831d042be874488b30ea422c481d91860d1c416881ca59b0b3c45f8815914a2052965c73f0e7a0bbc26552c982ae054c05f52c7890e1b1a44bc8391152225a93ac09501a51d4e93a8752a58b063c0f88020a5870b140dd52c1802616321fec3d107f94afe1e8805f07fd1fae3f58899910e226295ec27706cd4aee0c685dd0b194ae61a7851ea56f1a3c43a52b583de0952959cf0f05163a62958c58d0ef21b0428f52af8ba21852956c1832406067a955c39507714aa61b7878287c70f3c1f152a7914e20da952c18303351e0e3b88782a547018c04352a18ee20dd43c1529d8ef24a7294fc20f06cd4a7635e851ea53716542108600a53307bc04d80d0a52f1bf43c740c781d60442061c0c3000e031a94ac7770aba1ce43d452938f4e0b8412e5291873a04840b9528f87561ddc38e87a8a4b30e5492c528d8df21b9c2c6528b86f2190c3c3528986de149c2a692878ac60ef4432886710511e463bb83ab0ab61ea42ec83830a761e44312928089f7156c942445983de098412d445588aa13ec22c51b18a6218ec8d852858eee0eac3d552838a8a1e42940c7750f1e1e4435d85ad0b19046613286b48227044c0048118811f062c01d85b5055606b2046c08f000a023293fc063011949f602383f28f6b005c00880d28f67000c3da87b2a4f718ac225441180e2104293cc7770e3a1ea428686c6a4ef158c3ce914fa346217a3e6c8a50f9910461ec84c70bbe10423a9d1350ea6453a93ac75b0e9e44e2939c3b10f5949c62d483f0a4df16ac30b526d8b2e066a935c18d05be072a934c3af0f4d128635580d88937126c250851ea4cf06342eb81c8849f026c12780d0a4cb0e040bd526382fe14f40bc526184fe0d9a92fc6f70ed5497613b82f2a4af495c068525b808e045292cc36f0779495e00b8132a4ab229c43a47ad8eee1eb2929c4850a3d1ee63dc889aa4a3130428f524f8fd221da926c42b2475492e2db804907e9492642e8834a48f04c4922c01701a1490e359826e8fd322a43f45241886248fe2ea923a8fdf03b41b347bb8f761fba050c15701414816123824106cd214e44388528fb748143ed440b87b2102a91ed21b087d48ee1ec840ca473176c2f18256a45f0f649175227a44e1f6a91bc66f04b51f0e3e187da8f031dc43c0523581a648ce00b8130a4631894344522f8bc61032916c5e1039507360c681cca45703c4098522981d604c2913c8bb10bd489608481030041488e0ac817aa443160c381521f8a7e12a290ec5df24370f642085219a40e158a90bc3d90bc6104290ac18d0bc60732909c66f0d3521fe44f887ea42314ec1c4920f8eea1e42906c8a91061482e2f181ca8fff22bc3ff47c38f86482642f8562a40f22b44305205917622aa901c83510ba1fb2900c37f23c1214641888a910a11e9e3bb87a6a3ff20c44548876a3fb055c06951fb8da60dd43c251f98bea065487148b991721a6a8fbc811114a22c28fac5d90d1118760f782568c37186c2b8861ca3e715f42c18688a3e315c42b98688a3df467445a51ed814618c48f051eb8bb21cfa45cc8b91176222a447c69b0f7b1ef444751c786ee471a8f4d1a31155475e1b991d6a3cf0bec8f2c35b04bd478e0c7819106cd47860f7822aa3bf1fc4453882ea3bb1dd41c686610f2546de3b891b6a3b7001c06951d980d2034a8ebc7710a6a1b4c3c251b9872646e28eac8230fa322bc3e847cba37a0ee23dfc7bf0f95474e1b7836b17d5474614b8823101f22bc40751cf87b60f7428f40b98172068411651cd8536470a446c88d0d3d472e1ec85db00e210328e4c63d0411471e29a863d0f0d471613b91c383de0e141b351c18a6a057a8dfc77106261b4c1dc8783237b22b441151bb847a0d1416751b984ea0b3a8dbc5350f0921ae2d983f68d231f9c347c8a70fe10366347857b0d21035e06b800f01b120ae46183b90f831f0441547b18f6221ac2b7480991222022402c8bb100946d60758020a367121425551b18d361e1c446c88d115b22bc45651af872e0ef48d6c175235720848d4c8bb0fb5469e0ba91a591821f8e43387e2a34722ec45c51a1870a089a8cfc8b9117620828cec7bf0fad0f063e888af0f8d0efe1e08337077d466e294836d02bd46661838393077d465e31783610a3d) (ReplayFast.packedGroup 6 0x9aa9e8c3af06cd4f3e2b0817aa79b048468153cba3e61d1a9e4c53b0f154f1e2b0817ea78b206c3e7539da73a02129e1c5370951049e29b851e8007049c00153c18b261d5c30053bf8b3e0f929dec123024233ba9ddc34905f54ee601e93b78b520fd29dac27705694ece2e987610c314ec601e93af80ce021a851c4b521454eb662c812b18594eae0328088a61b09f407a52cba596438287ad30d07fd181603292968c0712dc25c90f48ad318142b48602a7531294435528b80ce4a2a9d3c4470141479e1d691e6a74b16943508616a73b00240995385a35205ca9bec5950bfd4c463fb9314a5ff1dbc35d876ca5fb16bc1fa52e3a3e61cf2965d0e303ae436294bc24b0bba0722949c5e3081d4a2e2ea840e8f1316b43c4526da39e4e12268c5d909a1495e2f092caa3631dc48d85247875e4a4a91ac03f27391d462e18750a3f7171c98851c986f24b8a8e3c069248d46e60349256a32f01a491a48bb8ef6465a457c3792391229e1eb93a4914b018404248a188364df2448c5d126e5221e1eb92fe90e7060c93648718ee24a2a437c775252d1e463c884fa833f060c0cf419d830606721f0c3cf07c10f9e1e783e690cf0bfc8dc41bd830a06f20dbc185036d0ffe1e883fe837306140dc47998ee61e623cfc7730f3d1e6e3b9879a8f2f1dcc3cb48658ee2471a42ec77123f51e163b8878488030f4420047878ee21e1a3cec7730f3920b621092fc8fcb20b43f247d9905a1f6242dc86710c9212e433884a8887217422147b790ba1eda41ec85d1079212644888489083224442047fb91221fea3e4c8910f9120464528810903322bc40c47af915e1eba423c8af108d206e45d881a902722ec4094859910e2282001c8a7000515be439856e90af21c42b7485590de15ba280c85b0a01210e42c850090372154280481990ae1402221c84308850d1e40d83468f5f20641a340038f5e000a3dbc7b700054d962ed840880b301649b2533b80c64d4298ac05f26294bc620e933aa5bb0f6497852c783164b722cec779258d066e2ce819aa4f70f6c93d52838eea4a0a93ec3d724f949c61eb9270a4d701bc935424f80d6093a07ac15501e91b1e3bc86c683f3063c0fc47a58eee1e923d4c7770f511eae3bb87aa839306340e441c7831a071a225c3db089505b60a9816c835f062c0d741ad831606b20d4c18b035106ae0c581aa838b06340e243f387ae0fca1fcc3d707f118be3bd862e8f1f1dd43c7478d8eea1e323c5c7750f15103e1ec840e85030644140448f87ba123a0d3c18b034d1e4e3ba8792a36f0dec8db43f587ae0fd21f8c3d707e10bbe03782ee898f177c263531380de4c4a04dc18f01354d160359344a52b0ebc94a521580e64852925c3d7249547762a291dca74b119c1fa53a386b60d5417952c3804215fc0e4522d890a1322117c421258506ee2e18185245a06ea114c229069a08ba9d0c6970bf54e7e033923aa5fb00cc97e539d82ca043c00b80bca737019c9ccc5db24754e5e3128662a72b0194042525585da04c23f8c5c10fe2495497053418b5e4d02991c063010947161d691c48faf1f5c1a38867103520de1418114903f019499547f9903e1fe23f8c18507a21fc441b81bb26460ffa9c9c03925454e461698366a71f02149c6c00701a94e2e95b85fea58700cc94d91ff25f91d460eb8751258648b695b860085df0634177922ca3b7476c0425389831a0b842f081c6839706340e581c905a64812995c18d26554cce3af9332a5fb0f3c2ca92fca70f47541db537b87a24dea979c5e105c24bca9c2d29d0a3e03cc24752db843e09c2251c4a325b54e0e0c2823503710f961e783e4a70306140dd409b8c52026a9bfc38906cd4c460c29365046a4c429bec5930eaa4b829bcc18d26f14dee25b83fea4170634170920aa6f30b7c905537780da486a999c6bb0b664cca995c5e126554dd6313851ea67f08541b3521780e6485a454c4c5267d131e1ec8071098e103a436c6770ade220c454886ca4ef153c93b53738d52185a9b8d3570c2d4dbe0ac889f876a05e243ec8a910f9221644f8884a6db00f404348179176205c1a3536b879609c29b4c38505754d9e2d286250d42199a9b2c5c707f94d8e2c1868ca6c300e4043440d87b2175421a840ca6bf063490548a38e36228c3fc44b18e5a0bda256c4ad0a0a12c29a5c05f26954d761bf8224a6b71cb426743f787ae0fda9acc03901094d5e2b9868ca6ab174c30a53538a2a143c2645351806e02129a7c037010d4cd621d9334a69b0b8c09b534187ae010c9a0429d854e0a741b3534ba61e1fdc961c18525854d263108644a68f05940bc53458492499a9a1c57f0b0200823fbc7f710794d0623583f4a67f12fc28f483182ca00fc05f4243915220c4981409b8486083c04d81f8a67b1c742c6533b80a64c3a175c2e705d60d9a216c42d0c2d228e40f88a2a6730f2c1375337915221b42b747898cc6199c3c4929e906b06340e547b98f7220d299ac5a90c314cce25282ad0e0d4cc600b80c4a65f061402892c38b9a4b0a996c6250ccd4cae17081caa6530f3c01483e4a64f189434653258d421744346532389664c8615f8136a63f1f443ee531d83ee0d9a98dc16b022d4c660149302a62f06142e682cb03754c560c285cf03754c4e2eb926a81b708c406d5311907a1fdc0dc530f87a2)) (q (ReplayFast.packedGroup 6 0x1b1aac4c15302f9561e370878eab0b054c0bd5221a4421992ac1c7630c29560619282b6aa5b0114a96491589262452abfc0470e0955f602983feaaf7053c72755798c4a4aeaabbc3d707b210faabac5af2ae155ce2df874f0c0155c623283f4aadf1bbc3c7534382aa055c9a1556d864e05e2ab5d2ad07c52a9655280a917b955a6353847aaacf113c21283e2aacb0b7c97c5563872e0eeaab0c12302e121be2a0838910dd557e15581a8aabb02b40b0555b87ba0f6426555598b5e16b42535557871e1524a97920f0dc2551aaaac77b2aa718ac28f5551831e063412a554f8a52529aaa6c10d0dee12b2aa5c54f0ee614a440c5549890a12a2a96c2b12a59551e32886470b19551637486fb0b19550e03e80e6aa8315f42b88706aa7f1954236553d8a5254daa49c39f292554ee2d993a907ee54e605b816c8417145428784cc840f082c19d8206aa6f0ddc0538160aa6b44cc2118fb4aa67150c377952eaa63189c225552f871e1e3aa74d4630a3d43e62a494e8a1bb3e8487c81d921b954b62da81aeaa570ec4a94c72504bb15743d4425984ba0d5412c552783d60822a92c6832a3d548e3e08500aa43156ca8fc3b10f5553c636983790c7a1e0c45888b31022200ca78551d8772467e8cf879aaa371b4c36a8d7eaa3314ec90755178bc2071aa8ac48d01e9544e0559024aa230e0c907550f80d60712a86c3a50aae1e72a85c5f522a154262ae9284aa0f0dc40ca8317053154162d881aaa96303dca5854718b5a51c433355038a621e1aa80c7730e2a09d440e879aa9ff06fc19854fd8d86491291bc0c9246d53ee40b87fd040953e6405823ca9ef43a48a994f58b6206a2a79c7270f51202e3f1880aa3ef47dc14a54f1832a0814a77c345052953b60d494eb8b6a16c43c954938a9e524aa74c38f241d21c6298887090030daca72882307720d0419f8209052e204440054e58ffe203ca7254a58db25292a73c68325cd53961048345052d538e378878ea65b16b499654e1837e4b52324c6530c921632a5ec5532979537e1cc879aa93722dca4d54dd86ea1b643c254c38a760e342ad83af241e1ea43d5864d298553261c694c8a9b70c3c1dc54d98cea1e72a6bc5af07ed53563e58784a9a7155ca4a54d1a37a1e1aa67c38d299b14ec3c7484b90961142a52c375294a1e12a65c8150fbd532629d94aca98f17740e354c5a66e20e2a61c5d9250153060e8910aa97f22b43c254bd8e261e6aa5dc225297316c40d654b78bea1a7aa5ac88d0f0152ce24284caa9631b2415b54af8da21b4c64e54ad8cae483aa55c071245122e645c879ca79717649e551a7874a469c3cd54a98bbe1022a53c0f902bd52968fb8296a947121425354a186aa089aa4fc52d0da21e12a4ec4fd08ad526e36891b6a6c74c2c2ec9362a9330ea412d54978e321e6aa4ac39f29271c543cd5491850e205aa45d48b08a5058e1b8852b015a03fc0b1548fa3e252362e88616a91721243ea484b909622d2a44c5b50351521e225851ea8ef0114a3b5485808a069aa41c11b0e1a0bd2a40c5ab035151fe038840aa8fb02ac06781751f57038c02ec7c90fc1013e0278fab00be01747c44fab809e3eac02d8f90809f013c028805321554a2e21a928a885b16a421651b580d246d2a3dc0ef00414dfe383870104ee4dfa922c0ed050104ee0349245027551e60348132a8ef03bc08754758ab61ea2a39c06d27314efe24c93bea8e3160c383546f8afa4d8aa36c041035551662db9458a5d71a9c9755449808a512241bc5a3106d51ae35f8280a63700fc98d5469808a16d415881aca8cf010c1f954658b6e01241fc5463813249eaa30c0ef091d517e2c185730e0d517607582a90229516e15581aca8b301241fb5457a3fe0f8aa2ac249259d514e1e58180a8a308d4990544f8856229aa26c5a9086e229a9d4c0472751229e02188a6a897115c4248842a89316aca23c2a9035951061469440a88b01c491f54438b460f8aa19c5d5286551062d0819ca87f1acc21b8616a87b1114317543b8baa185aa1cc27705e950de2099416a86b01a493a543388624b720e5d433039615c40d681ab05360834902836705b20712a19c217054a069aa18c5e3039150be1068366a71b4e34043542d80ca4d3aa15c5b50359493e01a8417033a493c9705407a80e21daa14c277075a0bd2a13c503099950962b8923aa84700ec0455421870a4782a0fc5ab0355507624a83e4a83700ec9915419807608a2a0bc5a3254a480c1f254158b6e06b2a09c355045550463598616a81f16dc0d5540d843206aa206c0670819502e01d81a6a813019c91f54078fd20672a02c03b0109500e0fd8270a803005c08a53ff8866021a41bc03507ca06742488836a643170c0ec81b881b71a3c06d9315002e4c8206dc5cf00be1a3c06d81b8a14712dc851537b80ba4dea9fec6e10b194fee35c93030e36216441953f9896e42729fbc3cb02fd18a610a80978c52025a9fac3a707994fce40c8860a7e309dc15953ef8bc207229f6c1f70b194fae2d6876ea7d312e438d53e7894a0fe284fc57b0cc5025e04b81f88c07180c84f53e5905a4f8e8ff85faa7bf13cc9ef52e38bb24b8a9f0c6f7094d4f7e26e8e12a7bb47c495753db8ba216943508614a7b3169430a53d78d524aba9eac5a70ba61d7430a539d80c64e729e9c23103f6) (q (ReplayFast.packedGroup 6 0x1632b1bc3852c6d591e0678c5aac8b068c114564380fa2e4ab20d5a5252158fe02183f8ac7b11a423e563b8366444ab1cc065038947360f783851dfe47341125637844e58d614d8366ac672df457f96318a5a18f43c3562f821605b2b16c6870b1958ae398858cac53121c25355ff8c8657fab13c1f3287958968db80f70d9212b2b11c55502e958861cb8174ac3f1f44ae3561d871602ec115561b819e5866090816eac2f0dbc43891c9116e0d043e083bcac2b07cc317540d80825032b09c12b0aaa05ca446c63b111a540ab08c385021602ec0b655038c76540ab07c5352a6d0fae1f585b8ac1b219429a91ef2a6d582e18d83beac131634b0081c105e5581e150822cac0b18f48a95603845208b40f7826eac031c84395858cabff02ac10455fd82ca0acaafdc38504c6068c0f78226abf302acaa155f78cfa1a042c6547d874251f293bc77324ed4ae62a292b8a1eb105c87a53e3884e4f8aad4c5c32b51493e2d1924eab031bdcac0553b8b6654eaa6cc3a329b14e862de93a0a71716849c555838bae560aad8c0532b6155862aa9560aa7f1514a9f54f1862e53c28d3c557234d529e1b994a6a87f16a4a1f545180a25142a0bc035282d5076019941c88870f4c22155f586ee5572af4c5572bd1525e1cf9496aba30e24ae855cd86f65732a2ac06b28a956fe03395bea88700d4a21555f8b6a557aa6ec52d29b910b62ea842cabe7108c98c53bf80664efa8dfc36f237d4b862d892e0ab830a8cae053e78b664f9aa07c049281d54661c19518aa5f1524a9753b988764ee2949c07325254b1e02492c6a5731dd4232845b2572483aaf8c3a52352468c2ab95e902e61c3408d84cca9df14942b14203a9de080aaaec5332ab957be29993872ab957b69259341044957ae084816cab0309dc0859580abd30e943cd54b186f614d43e888ad02be52c48db55e782364e12af2c52d01f60dec0af54978aa6525aaf1c55307321c4c8cf95d6abc3156c1d787a8abbf0dac1db553b87e2151ca9d55dd8a5e54daae3c5332b8d576e37b84aaabb314240b655d7863e0efa8ddc39d061a04840b787e10fbe202440a91baabab05d402e80e4aba715540918172aba31bc43c655cf86de527aae6c53502c1572e29980a9293b038c3e287c72352211ca4e8174ab93198494155c781520582ae1c3b10d061e9a99ec72326794cc61a28393076e0b061608236a5c3010411181aea1eb1704014859526624b8427684e321ea0f92998c02910ee21d490692a707ca4c6e26c957c90870ec406b433d867a210a0b5c03f02d64cc498d55c181da51aa990c05126414f8e2ca93190eaa4f8aadfc433269d20de90687e9106d4f9e02393e6a74316449d055979ed2414c0ec9044aaeb40f482281d11ed1360e27a84f309c6360a9d6c5db0d114e2e148819ca583001491d52a5a71606e276cc5a3006a3b628fdc05f23f53c1e01a85a325493bd60aa815711f223ec0104ef180da47f2775c06b24e93b8e00a92c09dbf175c30b4ed987c6480c9524ed58a260d5c3d54ecd81fa0672765c59507c53b1e39c84d29d8710acaba4eaf88563aba760d2190f0d3abe232924a9cd701047354ea19daa3b0c0e88e3681133cec03e80889d3f0114a8240898112393a741c6a51d5d390e7218e831d99390e71d8e9f1c8538ce7508e431c66075c71d4e319d8238c471981cf1c753a967658ea51c853abe2ee824b264d3a867508eae9d833b1c0ed81d51d813b1e76c81d11d8d3b3678381df1d8d3a0e0f08e829d973b3477181d11d953b360ec81df1d813abe78381d91db13a9671981d31c613a860f081d51dc53a7e0ee81e11c613a0e72181db1d9539fe35785d72b3939ae2d8822303550226734808900c60be40aa8eff026656fcae082ef2b8d022617c808900723bd4734c43d011902260448e7e9123174c99a4089887a0be4acb8eaf069e144c1ae851927560224030806709963a7c4488e831dbe12dc76a95bf05663b041458cb491233a7c289851909960be41ae835705e20d840e7889104aa3bc473584b71dd522462d2836106ae56fc4488e6904be4eb47664e9f9d42073c75295bf1d3d565e17c95c32b2e3abaae1ceff0d5e16942eb843d0c2d565e01d9597028e3a7aacbc1cf2b2e3a8273fc2f91cfe570aae3ce912b8b3c1c76581cf1dc53a4674881dd03ae3b02748cec703a63b6273fce911cfe3abe75481411d1139fe01d81dd1d3e04fc73f4e919d5e3a4409f8f06ab870be477ad5c31e0e3bd4adf8ecb039e4e5477155c39dfe0be4adf95c303ba074c9ca8ed8ab873b1c0eb93951d814eb611a93acab83144c28c808d086613229aac76126a956fe01d9504ab7b1abc2d28666ab771abc2d2943aab7305540ab85850b0e008217cceff02a60be2adbc5d90d19541610d9504aacb559499155b580d247f2a2dc5b528b556ce2d594108d231a4495255b188320ff2ad7c24d01ad56b603680d2ab57155c0ba55a98b2207642ff55a78a6a0dec3c34eb982561c6475c55a5a3560eeaa18c0732861568e0a98178ab433b540ec8ef4ab3f155ca6991a5252156762d28616ab371c942645599824230baacbc1411d05565621c808c9dd73b54752835706ba3bac17882c3019e30ba72cc121014e3962ab8c5af007a10e4ab85593876a0cd2ac8c0a915f1563e3129324ab1b0a444be558b8dc2) (ReplayFast.packedGroup 6 0x4847e08063216d06867e09085027a42da011d71b064601ac1c2817b02a609e40d08b7100fa008c61880cf13525c8448c8f6893530e149a882252532416a011c06b2e362dc41c2832302f6054c13c807d065206840fd8283004626a47288367253241feb238f68935331d41c293512c5e13b46334967a3525bca48cd29906cd06860d080852e022dc213cc38503f60a0c0c8835b04f20a6c11280af016a00844b389a9123201f4011c1b32e4e43649ac808d010a41fc2098023007a44242d1819f0fda4924a0e572783663e9ab92c1411f095c8e1098366ae4301f471c56cfad9e3f02b8dc17f00d65bbe1c283cc9def38e477681e11ded5a36b238f692d1a078482956df80c604c2b39ceed1dae075471c56119726471e090830d209a471c85955d9864605fa9fbd6ef1f6501ae9fb806a98e70aa4aec47318a865842035c17f04ce1cc40c6967304ee2dc4b6f82f50bc2072400a806b00ca31caafecf651ed607747b64c7384ee0e1463995fd0c2a068c2d382b4abfb31cc13b83852e461d74b5282b50432390eb908e7498e709dc1c28e432d4a5c8cb8d95fd06ce31ccb25820d0bea3f748b681db21f95c8e13b97229c87390c10c95fd2e43393c06e8e64adbf1cc4b398b7104ee0e140379267039215fcb92817b02a65c84b8d8367041a5b7c962571b9e2a3cd40f08e50ace71cc40bf8267038e531ca8b96392a1e175cb3996472bf959ce3d39734abfb3dc483681e120c11cc6b9f827705e22dc4b9796e70e625c9c63a4731870a5cfc13b817f16e25cbc133817b02a60bc4b7382f30e1a5d343bb873106ce57f410696732c5e1c042d397312e365b26b64901cae9b5d04b9b8c73234d5d06711972780fa5c9ab97c27705e60bc4390872d0e5609dcb5183852dce05ec0a996a51dc604ccb97801f2c015cfeba08b712e7e30c469080cf00fa0c84ba5d061271e3f3aba4c615255e174c3d357478ba61cfaba2c37b2382526e3ec949aae832dc4ba09529026a5d146188d1501ae033c0919038ae8b0c24ba1c12121815d060bf826716e25ce4b9fc07d2e7b0c2409090c12dfa3f3ab9cd73918615cee2aa83a5292e04ac97657399a3e3494b9bc3a12e115cd65898b91166e2e5c1cd9708ae6745b4b98d72903ae07547ee572fa3c601f4728572d8aea1852b95c2a106cd5b9e1c280632dce0212b94d11f1f66076c86f572786423f3ab92c385272a5b9e0d096e6ae475a8cb005721870a068408382b2a71f01849c7571f84ee1c9c179571d8cde1eaab4fc0cf2c9e19d4b4f87e0ae373c4c830836700d24a62b8cc3a907995c1e0f782550c3a032433797072b555c5ea6395170f4d4fbe03293eeae2b096c12a85dd2e27019441a5711abf619f434095f70ef2470ab87c00f017d5c362098600ae170ed40bf57098cea593cb83d1a52a195c16249915cae0701f45b8570180fa3f02b7fc3852d3a02ec1548224adfb4be499155fb8ca657eab7dc4211f6d5be63f080cf101208dab7bc121059d5bd6337823cac5f150cb1756f38aae4a4290ad517242a071403784ceade301f403f8b56addf3e940e98fdcaddb01f47e756cd84ee5a8c8e287792d995bae1c9830707755ba611b834505995b9e01c82b2adcb048469156e38fd61b72b70cc772c36348ab6fc27901d60acab58d6b11a455b761b78784adb71bc4a9756d990061f82b6bc11b02e553e633a94f8adab593c5d556d390420efaafec1532bfa0d9ab68c6572ba15b3e80c80dd20b55b3613b91c5075a1decb0456cb86760edab64c0dd1f9d49ce3439272ad8f028c055816d0a8e3702b62c65904515276295949cad87035c82d56c1819e416ab5fd1a9019e0b2427f8174ad7b59fcae356bba39e4a02b5ccc670366343ab5bc35504595ad632a9282ad670db4ae356b1972a06cc63b54d3a9a62f1ab57d35f099d5ab620284cead574bb4af45483abd2520c0b956a98a0a145423656a79722540c5b25237aa1a48dcad556a58ef607cc1b356a3870a068c37a82b4859346a440282c9102d534ea698c1aac9f155cb2756a18f7e0392b4fc809047d31ce0678c72ad3b02ecb30569b90460ef2b4cc6a3044d5a5eb118dd6ad2b5a041db5693874205d2b48c8ad0f0d5a2e29a837b2d16057a168c237068a0b42a9cc1072a715a3e18481b32d1b4134a879106ac47033c1d09622ad1747bc8db568990061f523a2d2cf000a1d12b43c3e92a9157f61c282112bf953a60b480bb29d15a1603781c8ad0704040838020ad0346ac0b7567fa3aa0ef2b3ed1ab077959ee1cb831f2b4a574ab3cc0cf02dd58c6136905aa6af15c49ab4dabaa062fd4b188daaacef1b2437b87850a5a37f21f5c65f07d559d61ad834d06c24fb2b39c35b069a0ad2b38c1231a2959b636486f72cd959be29687868d8f09ec363566d8f061e1431e852d180d59ae15a82b7008a06aab34c63d17e9599e6de96171831599613c8020acc71bd43b351c3870a470c8f1827b0b190b2611b82c902dd59862a3816cacbf042caa44e6b9cd60aeab15c7372c5520a61b381e904111efe3df88289b5736ac4388c06acbb095cb29825aacb70e1c0a9827707621ddc39b873127db478c9f68366acb30104a0f565781ae591c82d565580da10fab29c06b1069594613d8366ac9f033c0ba564d825605ba1f6c3ed0dfe16e2b25c0cf18e959261b391e303e6)))) (q (q (ReplayFast.packedGroup 6 0x5b2687c547070e54e248cd35926a205b213cc17b012e008c0bf832307860f2c13c971712323fdc0f5809702fe0f0c1918329070e41fc6908b37019e01f440287c501be028cb1784ed1a1d41fe04b817f07860c8cb8b8b7102fe0f2cb1d4ff782fe0f2c191967692332c4c03e8c310242035cb23907f2dfa40ca13cc023012e05ec0bf83cb06460ca41c382791fee5b9c0f583a100fa5b841bc80cf2d7e47247e0891901465de49ac96609fef3fdc5d55677978e58ec57f566d891a147ab08c36b07792826b369676940f281c5048020abfb1bdca79c5432d1d51b6639946d0565520e4558786a6ff31e4b798c30a34b155c1d291a4a38f22aca4f51a5a352468ca414ff7874246927d4c3af29e531ce15985b5056d2d96bbf964e812f05fc0bd83870046025c1d583cd16ca09aa635c66f25092d960bd8387012e0eac1e6815318e61dd48f1952f21f216b4b5a86470d4a591c94287a70aba1bc40118b652d2e0e843f087df0f92202440a8bfd18d62824b1596e898d702acb7c4b6598ea138c63540978046316c04b8c7302f654bc37883872eae07acbc180cf07420e9cbbd87e110125d7cb9c83c5238d025e0bd838718b631cca9786e90de2152487c886f0eea008cb5a864717fa3ea41e686af02a62ff41d085ad0c62033cb08937f012e026c0fc816d001e54b49ac95fd16ca02ac7fb55fd80fa57f2b08c0cf03d65dec3ee87e10fbe1ffc3e48809102a5ba4055820901be0ce403e8b9717262cdc38a8121061a0b3a7d4c3a707425dec3f087c9078a033cbbb80ab01be01f4b088b3698e73ea40bd8387004631cc1d5978384d60f32bc0c74b059d5cd60f594f98742033ca7c4c73804605ec1c38fa918e55a3e08591b2a9f353e4b274c7384d60f341d3968f162631cc618568f819e5cd4b479738aeff1f8c1a3577d856a16c4b3556f18156190c10356d58fbe1f340a84fa99f52316cb6a83ab2efa02ac0f59647100a1f14b78577d80462ff2b6acfa92daa02ac62d80cf07425dfc3f087c92de3039403e96f108e22d92b74cb652dd233f2bbdd64f2c363492b6acc5b0742008c60e80232daa1f843e480cf15fe01f407256e9824206cc18496e89f53316c0118fa90756591c5fe81eb100a1f14b7cd70301bd3ea6bbd8c5b00465df4b7c837903d60e8406796bf074e3ea406f87c523525dfa7d4c0cf00fa3ea45cb56bf819e0e84b5f57598fc25a344049758aef7316cbc0802318b60eaca9496472ef607ac40287c501c55dee57f977b2d2d5e061d080cf1f565dfeb278de6adf30e847128b952c9e033cbbd56e1adc25ac4b7c577d8742307457f80cf2daa5dee03e9770ad7f5afc3e280df00fa09e2bbccdc319fa567c6df577799fa2d94067968eaeeb01f457f5773812e0d9abb8c05d01bd5276067949caedf23043f195d2aedb468caf4576bad120822bb4c1b105e55d9e1cc83bcaecb01a4098576380fa0542bb0d1bd07795d7e7118e1d074619d411e575d80fa2c4aba2c0fb2e895c761cd83a31a4920161d091a9100a05d411e854b2e395afe8d496bf2c9e3492badc5e10e7d5d660d88236aeaf3074b9b8c189f535a34b2781b11f51534e1d583cca34b3074b6a91a529a50b063ee87e10f5e20241604fad83ba442a7d4c80b046d3e6e7d48f9b03ba3eb2baac5170a1212a2a2bc44f28ad5d4e3e783a32352593aba8ce1d09da37f2b9fc65721f15c3e1e080e6a9834d4401b970ea1c75cfc87194c11f755cfeb9f81d903be43626e6c4ed1b995d3e030806504a9008e011817eae5b03747da54a1844605b299fc657054752841e64023ae5a0a8c0119585267e05eaba6c07d2e4d4cfe3ba83850a9254bc87c82ad053e4cfc0b657239f82444c0e890e885370e1414d9722ae7f3e740e98fa6ae5f43e40bd572d87860a8ab90c3f928ca010c11242a3870a0a8c185c3a904c20f32151c30b070a0eac15183cc86170c2c5b84789a6b200e4008811086170c2c151c26700461dd41c295c9078a05ec0a985492a5e43e4326821f0f120a8c0b6550f8bba1a2a185c385079a0e9c011817b2a5e43e437886572e720c2c0d983092a1e441a185cc79061630c2b8dc3850df619743c656ab8bae1852b46c557074a09dc1798f8b0e1a046cb55550f8362071ca8796390bae5a32b88c5d32e5a1cfa185d711061644eab88c39d1c3a31d494cc1b32d3d0576054815c8047008c94c83a902fd5bfe1bd95c6a533008c94c83ab02fd47061bd91c0a53305fc01183c325315b9e63c8c312b3e31d294cc023074e4a646188d25019e155c59b839125db01f4aea46c789161c7c37286c6a5332dc40118353061201f409090c12dce3f3a639c3092275008e011817e911f0e942ab92ed2a1901ae318888e8047008c0f7838504c24a64035817b02a65bfcb8885dd0386116493a822518e64732b88c323031a09840f788352cba0054b88847cae0f1894b1b5299804609840f7861d04aa01ac0bd81532e0e57ec340867d25323b8c069801900365c42b83c02303de05ecb7f847c84f309e45cb56ef874a5c1a94cc5890b165c427c5c27705e101ae01182612ddd008e035971b004605fc19483232c724e24a6381c500de4a643d38b971a4a01f40908f8aa5335c0413c49a9824240ca13ccb932b3e2cda011c17f2e3601ac13c802292333f04030905a84f30c8c5b88d0500fa) (ReplayFast.packedGroup 6 0x5f761d397dcb07f0e0cab7581f8c7a607ac1ec235222560ee1b48296b07301141124293871602ecb4e822501ee064c1495837859605cac1ac21f04d960ce1b78786b02f1f7407b9816b0631c7c24584c8b05f1b243b2582d8e3e1ca432452b18bbe4ac2c15d6f30e2a60a63ef9827902a5bdac12c39d074a3492c11c1eb06e21ebac10c53110b9607e3698782b03b1964b0e56f784ea0c0cb7b537fae3a593c9bf581b81ee0a5abb7c3a52ede52f2c0ccc311756319c9bf837101fa0c0c3ee9817901e0a5ac0ac0fd30270c0c14b5401800e5002c08c34504ea53e4618580f891e60362af851eb01702d40b65809a2e248848ba42058ffe1ebc1438204b00f048c86058058e5a1da2bb4c7dd0fc21ebc40482732ed208dabcad29d0e1159a6bca863b2cd15e56bca8c18b0070e34ae45587871a561aaa8c01900265542c00c38d06cd5fe629f97f908d95ffe11286250b62198abfec01900260342bfdc72526015fe61f4847eafef0c0c16757f58a7e147c23084ae9bff1b546ff577786f65ddabf9c03f021d1b16362848d050108fe13083a906fe08fabf8c7150db506961d281a4afdf09fc179577b87325deabf6c5810b0e1a22bf5c017001202fabf4c017017d48de8d491a3246d348e67e8d1f2a06348abebc3692fad5f9e33a964701ae036482b56bd86da5af2bf2c3752a055f8ebce91ef29b95f861889387294d5f7e396876cafbb0c9c1e6556f8a8255babedcc5b0cea3782becc49f02254b3609292ccaf5f5ebc41057d787325f5618983baaa7f46a48d18dab2a1a0324bea4e2187ae0f6c710953eaf971514be557d58cde097abe9c6bb0e7d5f460e091e6af9f18c4a8857cd87061e3abe5c65b2f931bb43c553fd8a8a4a0c3c7864b0cb64ff2be3c5d50b195576377878a81ab001406a47d784ea1f5caae571dae3a30c41cf8c78ad2349648d7882309f25a42be2d7a92f414b361cf8719259a525a910c5ad24415f0e11297ad8b625eb2be0c2e504a95efe0f791e12f7b089cbddc0412f7316ac0d657b784fe5ed6371859c848309049d157b3a0324b9487457b18ed2169c3b657afa35236aabd6c03b03595eae0ca8bfca34b46a48d191a506b648da11fc1ef23da22f43ee9236847708fc1a0823aaf531f6445b91d6af4f0c541908cd4af4b1bcc3718dccaf47169c38457a18a6a529abcfc6f30edd5e761b9852f01fe057aa52c53501fe5292bccc4852f315e6e1c983baa3db0dec29a87d1115a47b291bc3a5246d5e6638684ccaf2f00e40875777adfe47bca815613873a584a8f6d5cd23da1e1abb9cb2306062cdabb6d01d25ca43c2bafc0f105015d460249414a99704ac2aa82cf299605cab8cc2652e315d0640887deae7b0c2418a8c84ad63002400880849c4b1bcc2c64c7798ee38941d18c772d623894b4f8e1eae5b08ac113971f808250aab46c019001602fab16c3dd07ae129a36fc041007e0aca36dd76d104115ae36f856b0db5403e807972d20993736342962c804705ec01196db1bc621bc6e65633800a0442aecc2b7008a0ad2ad5c16528d9471e00780050181388600d800d0179370e2ab83a502e536ae1d295aa94d314fc2368515095d299eb74803b0565282697c92a2927f15f430a41a5877646acb7940238046379204bc1d71f65008e0bf80972e7a0eb413b95d900460df4191826502f6054cb9c931d127e28243bb920506ce3e2c0f48a6723925d4431e81a522e229a46879323029e3f820d2c1a52ef929a63348dbf16e20c848b84a67aebe306a504c02304ee5ce40a98097075a5dcc1bc91c71412025c1d6827700465ce4bb98379238e01f40a98a691a1e5e5c04b83ad1f165a34991974094130eb413b8e1d1c420c84b468f15240924fe0bd81532e7a0c8c1be8097075a09dcaec971f2e7a0c8c0bd8097075a09dc01195d92e7209941be893f06f2299c6d5807d0c7a28245344dabaeee22acb194a0980465cf413b8d0f012e0eb40a995d914125df479e8fe1240a4c8c7c54a09812e5cf41d682770046282445591a51bcd29a61bc8dab115622cc8d297770f9257e46e14a67812e09dc1d68153263a008c5348a672f1e5e64710493f812e09dc1d68153263a008c49f893d2eea3074bccc6e52d1a59ac0839797a40a4e54728571f8eee4814b8f57958c8636f2b9ed73d02fd5e4e0fa80b1274d5e2e051978aaf231f24aa1573dae065cf2bc7c07d17215cf6aec8d0507965cf45b8578d8f7a1f82ba4c5a52e9159de2d585a705715766b3b95d92f19581633496051b795e36b818fc12dfa42dc0908d04af1703dc0b657898cde032412c405d80ba05babc3c4852f0b0fa490f41a58b5a1992083c107034a0ae2bc1d51f0f4e15742f08742aeff01bc12c577b90561e72b3bd67702fd471e5c98b7d2eee471abbcc25703ea034abbbd1a5172d5dce13b802318365ce4bafc4ed180d5d5e2ae87acae730e1cb17810b28d95be6a6582cc9dd7096c7758256aaa3034caa856e9856631cc0d556e780c249d2b70c5572ba95afe2d886648dcb09dc37a86e52c114c763bd931cad2f121429f83e9094d5a3e1d4837d079959de1be9719012d59463bc9650acc349d4b1dc25b04aa177441a55398712538a83fc53f24a53fde03e8b36812f025c0bf427989da37d204bc27907121dd404b8023078656140bd854921f254bc156829f2ee6)) (q (ReplayFast.packedGroup 6 0xeac8dd80f10eee054c8f1873705ce1a143d09667038a05ec1c083ab079a098465b93a317f90b9e0e28737252a05ec1c083ab237637841e680f104c24a14281937f05ce370423e42e7838a0eac8dd817b07020f340788261252a378439b928526fe5d24281877702a60b9c8f1825f06b607dc96a96a702660054b4e56a7838a05ec3bb83ab02a60e048f1801f2d3b4a04a78d6431bc537060e283ab2e9205ec1c096711bc21ddc0a991e30f6a51e4b4e801500c253c46e09642ad3b05ec1c081c507561ed4a3c97492ce237843bb815323c6034c93a8007003605b4042811529e2590ca97864b2519590eb388e0d0bea45b2a78d6431c1e048c7c6537f82f643e47068de3264b32dc5fe94f11bc938365918e0d15fd3a0e3da850f0a06034c93a80071d0605b2173c2e7240946ee0bd8381038a0eac1e680f1252a1ddc0a9872725ce0904342868704960d9c17b97ef04fa04cc8dd8ee28ecf16942d68766a37707149bf87270ed903c606b964701e259c48304e83aff20452078c1c51f52143c39392e925ce05ec1c083ab079a09ac94a847d01765a7474182f705e64b4c0788005022a5fe431293250ed93a0e94b8e8300225fe492d846c9fef5d2c7fb91bb2eb95a7eb9e9772accf054cb335671af4e2c8c18c8b92acd30484b3856678a925aeab27c39d305137fe1b791ae99af16d43814c7798ee37fc66b4c778da631da446c36f1119592e836875b20c1532ebfe94cb0b194e36030938cac0b150c2544d5b85d2356aaf5d6c920c1572e36c80ff1f05476e03091da81ab001c06a55c9800e001406954f9835a00442ba8280a9ef0e8406795caa9973b8c00d80d0a913064400e801302660bea9bfc60f08fd4b1e3da8280a34b19746fec6ed0f19370632592809ab703c46ac4cc1998213646644d598d860a02691c27518330e74a6542938a82483a111c5ad0e1107160e28de6842b0e2cb4e41c5804632dc0e2817e841f150c1c580b52bd507f6054970f2b8d07160fe82930eea0dfc011817b02a6071410781ef075209841b38c190799083e0e28de10046356411197a700fa17d410783cb1f8239a48a8420f8bea01f47e78e6922d907160fe829302f654bc2a481530eea0dfc01181c503de0ea4130836730822f5c10a946a838b07f41bf82932ade37840bd90f90a92054c3ba8023038a083c10f83cb078a0d9c0b680ed022a00e46ac807d062a3f3a149c1fd06fe05ec0a98d5b075209841e6829300460cc40f78f0106ce0b4cb77429386fe0ea413083cd05fa5f74149807d1a4536f6037922a852707bc5ca8b3706ea48dc13a880d11560a4cb534d2385fa3f04b7e90b72dca07bc0a98f0106ce09cc1ba9237101a22ac14981211a45356e06c97db2c8e035c8384d59ae6e2c4a60cd6ef05a60cc25ebc16d28d20892111cc750746590cb2596e0842b0044b3041c583fa0dfcbee98112e3a54bc364956f038a3fdcbae937f29f25a7c3ee833b0366203cc0a8b7c838b07f487c952f0dda15241bf956f2b921dd4bee802316e25cf45eb87630786054c0fe837f004630640b6821504460d9ca358011038a4d448714c1980465cf407b97e72e6a30c25ebc37f079a3ed41aa808d2c725c8488391332d7210f489a849503a64204a3490e0968f033caea42898746593a0fec023196e2d1c1da8271004607f40bd838f303243a4bd58b7083fb0da41cc83bd104622b41da82710ee6008c0fe817a840b0eb48d241ff9722065460c41fd97ae2ff40fe8b95032a43a4a7b97b3291252140ff9157210a0a243d741fd915a18f4a7b87830522081484281fd02ca40625ebc3b504e2008c5c88c191c3e0654b3394dd21d237f4a4494f525ca4b1ca428a68968f2d1c5eb4c778da233025ebc023196d2d1e0118c7702f6356c5a382711aae2f5c6ac81952a1652048744d5b97fa0e040118dbd3032356c5b8819526d643a26adc023070236f4c0c8b71032a356a6dec0232c0a48840ca976d014602acc218dbd1b7e53c46e0522197222e4c5ca86d30c7a4dac8ab922122a558161c08023274738340ca97a72cd138365c88b93172a1b4c31e83193011356ebd390f098ef008c0bd8c77168e09c46ab8bd7032a53dc318863d21f2356a63bc02307022dc4b0290f9303218c463b97ab29ee0f2cb9e90f098ef5814a9786e10dda008c1c098192ade1dd43be8b7102a60e9c1938e0d308231dc9d1827d2d8e301cbba80fd062a422c7e7803902295b1e0ca831521e158165b8984517fa008c0ca96c72eda028c0559843079658146e058438702151c0b683cb290a43a2bb6c3cb2f655b1e0ca838100465cf4b34d76d21e2610c05194852d8e05b42a39668b08b2ff41938b710702008c0ca9845062a5db487894852d8d61165b88195064e008c706863d062a610e8b894f521e16066a4494f50f195e3e9ac803900220452b9ac39f0aae0484a7d56d5814620a2a7dd6d502e54e8e8f1931d06ce4814b0493a325aa005400f92998e5a04ca63bc38104d65f74b8e8c772a5e43e4ab786c90c6253ec57f8bab25322f1aa7dd8112e3a1dcc1b89735032a53ec0f59818ae6b5cd45894e0d972230640ca8381074e0c9c1e6826b2f1e0c54c2180a3015636f42a3816d290a3e7c9ac81bf00c63832c21d84325ca069c01d8f58b0873e7c8048037272a4cec706d09d0962048c70658418706) (q (ReplayFast.packedGroup 6 0x34442728d1eae071cb470f97031f86332c26d8cd29f8706540ff84e51811387e1a4834b098e4a4c1784d938b52182c307875d1b25380e7e184931f95364e6c984f109c213ac70f8e153036380a9dac537094d421e20a9163210e124c9da5703a1d6105487642a3a24a105489040f18ec2183c2d585a930961d742d280f130920a8a9dac291198d0a8ec0a93b505465c0c5f5879f19494ed61e493b4a29f15442b1914f2bd14ed6c0a807d011a3f3c18a8309194a4ed467a585b86125cd2078c75d0ec2183c2d585a9309603c404683e1a55a124c7f2910503b645d2078c3e10b52182c30787610eba615407852ada55a3f52078c0f130b561766ca87251b096116c228fa5039e3f3ac22d7291faa4a4c20a8fd681e36174c2284ad01ee361426e80f102ee2b4c2aa8123263e0e941ce8d950e4e33cac2ec485094e14dc29f8480b0b761146bd58598a2a141c25358578ab252cac1bd83723256156307808cae070df4b8183cca25f076c87247ed806a073cc2a912f0fda124c92483e6b0ab067c0e7828d225d614e87b9125039e459ac28c53f094d613e01a8493051a6142956d0f303b645721f0d84b0b5216ac307858f0ec21d74c27808d309218f431d807d1faa3e947e78fe5006a124c1f083152559614695683e6b09f612c2d285ab0c1e1d84c27512da2e243fc0e7912cb09f613c0468fe0b09f43fc0ed9170b09b1cb49af584b8b52183c3b0984aac670044b1942a386fe0a8ac25cb5130930234c22d845308f053c211915cb08b3f547e784153087051c7eb84c71f31480e90183e6b06f124c8bd582996fe138429b84a7090a2e22c0dc53729452c1631f8b04b0331fac2b550f7a1ee1054879581587061e32c08c53d02d9602629b91b2a6eb5564331877b26e94c7e8e0931f02e55f9ea53931f2ba54b3613a92ccaf5f5ebc1df57db86de18f4a689610af9f0e0cb5a564d87621e9aa6cc5d5081150f6325943ca9430e94a5e513d86d25f5240ec77303d62074a6c44198832109420f913c8537054c14d850929410576299815ca1eb014c87a51a5871a4692ac1c39d2c9956061c39580a71700c49c5554f8b4e560aa80c3732a9d1fc602f87f081b701a406d420386e2080aa72c37129c90e7e1cf9500a7f71d349fd4ec18a4e3b029c3c36d270d5ece39684c8af574e8c42f547b8dee58b4aa693e128f612b2bd3cb4d2e762cb2bbac4e91af15dce27884e916a55db627984dd18255d9e1bc878491db149c29488ecaec30ddc0b052c3831a4b0a9c3d38702c15d763e895e4ae9316cc1fc51efa3de21c2b9ec3972ba55cce03792d2ad27033cb4951ada35a158ab98c5e30b195c862788beca8470e9493b446b88d6508a89fc2ef0991106689f8419228952861c282a929415c767dd8fb7082e3ee2992d32511815c0e1a9834905695ba600b800901815b960778110ad93062cb6456e18a921e4ab6ec1d91dad1b7e1cc9276812b1b7c04a562f870e58bab69cb9f09de2d7ab64c18f044d5b1e293852314a95ae61b79766ad4f169c2d582b4ad4316a41fb55ef86ee57bab4fc3892a8a1e4ab4ec1112dd159c62a887c302e1599e1fa800b0b195996b0989beacaf15e42c3866aac930e5c1de5647a81e12a415884a6ac870e14b24563f8fa257d2b1ac5af07e1508e2d7963ea7a3113c5ee52198aa24862913c067284546b69138172a2170e5c8d650dbac561eb2152c2a52c693ed63bb827727a13e6eb9997311f6a074c0ef8f9a9f6b3e7c0ec90da96b713cc2788b5a9f4f3ed4883910b03c23e9a7dad6431f76075c7da564383b2075489a555da3525b4aa78c36b06de250a9d1d1a925214dfe1c38153265b478cb328366a64b216c2b152e986de5d84b6e47cbab9e0dbc3e552698ac6489c0ba52218a4e14942918db0a3f3137427984e91bed46ee7da814b2101426eb5083be84670e841194e258dc638927fbd5f523aa5842741c5890aee1c1a706c5412ab93786a97932d21f137062d6866698ef142cbe780888f3f065487447378a824a343c74233a352204c40b816f04660b3211cc6750aae09d41cf8773304607ac45e87dd04710b9e24295f08473201c3cf98370471094e364981a84a309d4c114245832a426a0e2c17f01e3008c078824504a207141d583312a5259a409a90b684a30f2c122c0f1038a0eac0bd969f04a254a42ae92850f5219bc3868de3048a591c7fb424587560e041e6815304a215743d492852d3e1ddc12283671ab25ac4b818fce84a35a7c09a9669218103c60e283ab02f60e040a9877701e20b9c39b825104a607bc3d0c36705a60952129c1c501e20c9c6f083ab0e6e378c129974929ea32dc5fe91f916e1094e0bd90f9264a1e82128c1c507561cdc07883271bc20944ba48de32a162dc2128c17b0e6e0b9c12881ef2c3a11f2128c17b21f20e040e283ab0e6e03c419382e702a61ddc23e8dc104a609441b382d718ee1ea26e0c17b0e6e43e40e280f1064e11f41c09269250a0b8463bce83000a01840d397230f432c8c9108afe8e6f0f2c07842e781e20f2cb2b40f1838a4a541d5817b0702054c3bb83cd01e209848dd8de105ce49a497482410f521a14343824b06ce143417b97ef04fa04cc0028ee3034e1cdc9ed85ad2a5e53c239bd67102f643e46f18e0d2c8616a42d384a7196e2ff463b819521dd0b9e0e2817b0702) (ReplayFast.packedGroup 6 0x13846aa872d19d504a63ae87610c1e16ac2d48003012604a41f08287077205ac1878305039e065c01c93ab0545065e00187612cee322c39684d7199d04a63ae87610b5616a400181290b1e1d240cb875d0ec2183c0018093050e16a42d590f708ee00e49d59853054610540e7915c88ef16ac2d490f72cee12b4663830f210e4572143c60f281106d601a819e832f4ab42118fa51f9e3f9401a830f0ad61fac0cf412981e2182c2d581fb025206d4138800303fe16a42d285ab0c1e163c3b0875d0e92065c8a09137225e10540e78fbd228e4434c26928a832f065c0ca863f04020a1ca9a81db1f6e3efc1f387b90ad50a1e14391332022073c01b93ab22110a1e20a83e7106622642b591492b7e405a0dac27121d105ae8798493220904a607885a90c161d74a0191570926450a049c5a50c16183c3ae97cb0f1614ec23b400383fe03c42d285ab0c1e1d7400180931a722d0487c95d11c1a46943c697cb159232346988bcf1a5a03fc0ca80ad0c7e41f40b5900a8127000c0ff85a90b4a183c3ae809316ba38348d297cb16a62bdc0948b4e81271d743b0860f0b5616942d481ff0006024c187860f0ec2066604696ec8127163c3a481992ba20a1c5ae8305036a024a143d17522ba43c41dc80350ad61ee41f241b5aba21c34396872704ee36246cc96a30aa60c6c1cc91d32a3906666528e0d234a5f2c64e8bb3193204a631f9836812733d4ae88c80800707fc07885a90b4a16ac307858f0ec21d745698d2f0006024c58e8867060a3202049c0030eba1d8430785ab0b4a16a407881ff1a5e0dbc2c7870d02520c3c049915d22ea45c48788399079e1b3431d86330306536ca218821105e468c3d886730f3104a659782ff22ba45c4878863b0c7a3b62049c00303fe174c3ae87610c1e16ac2d285a901e234bc2c7830f227645748ba917121e20f3c366863b0c66060ca21882f254e1ec4094911f036a024c25984e48253594c9af951720c2459c125805922e5024e0e885cf1f9e4a2c8b340038e4e1cb40ff875d0ec2183c2d585a50b5203c45698d2f0e1a000c65384db193d000e30787270e5a0afc3ae87610b5616942d480f103fe34bc1b787710e1a20ac5af84e513ea27cc18783970aaa0efc8ae917522e243c441088230c76066414391a928861ebc0b98175105e024c094800290570dbc1cc84db16aa0c6c41595e895a7163c5698ae919c22d04141830910cd2ba65a0872d04ee34ccb5182b5179e387c31e9183225a12dc17790ce95a70a0c2c78867060e0c6c3868b2f0e5a1c9c5aa84db16bd219e8ae917121e218ec31e80352ad51dfeb3f919a89cb139439687271b151396677872519ed136e1cc8553233e5ae20ffc0f10c16183c0ff84db16b20c6c69b44db83fe1d7430585a901e2136c18d84e489b72d2426d8b890e5a0c1c59c44db89ae136cc148b9089cb2d241848ce70e5a13846a941ff85721d743b085a90c1e182c0788d3703fe35ec1dcd70522e90ae63b0860f0b52355a0ffc5a9077255343ae87610b560ae408585a50c1e182c07881ff1b2645741b782b901ee1dfc56984e52f3647548e044e589ca33cc3968d848eff10542119167275e3f3a272c4e50efe1c9c2708cf28eff13846ca44e58e1a34421dcc60b01e20ee46498b2506361d742d484e530b2182c30783b919461d842d2915d082a108c8b8916718123f3cadf8caf0a7e11b2272c60b07722c940788c930ec2183c2d48cc309ca5c14661877f1945214e01c93aa89cb182c30783b919462c940788c9309ca1dfe1828c870e5a135c66544e58c16183c1dc8b7f19450ee63ae87610c1e16ac30585a50b5203c40ff8d9309ca2d6469b830f077235ec36c917487730c3c8ba8491061e0dd43868d3f15d21dfc8788199260620cc4298867077233cc3938d951a230e642a9951c90cf1c343a4985d09ee153c99294de87730e4c187837507722084409812510cd2ba6187917089cb1d743b0860b0b4a16a407884e51a22359c57487610b5616a43078d3f0ba6334c30580f106020a34673872d1a3d34fe8ae828d21e52ba618a985915d2456c69f8415084614fc8b18fcb2b7e11b26b3c7610c1e16a4688830f1aaf174c6ab4d118b521d84307860b01e2174c5a48d111ace2ce417f8d569acf1d8430785a90ba61cb468f828d1aaf334c8ae4d1f8b5216ac87990f708464a2c7d24d118c1603c45a4831116ff16a43b0875d1a2113963ae87610c1e16ac30585a50b5203c40ff8d9309ca2d245bf86d91a3e2ce417f8d11a2b610542118d109a3f1cb426b8b8889cb1d743b0860f0b56182c2d285a901e207fc6c985d309ca347c6a786d91aae0c04673872d09ae354a6abc4150846458c9cf8e029a3f1d743b0860b0b4a16a4078860f0b5607fc6c984e50ba60c3c669c4150846334a688c75d0ec2183c2e99163273e3f2a669cfcf273e459a272c4e51a9e0c3c8ae4c09889e3f3c8b395bf20392ba68b7915b082a108c22791631f9656fc80d44e58db2456c26b830f0602354c3968ce683ff43e4ae88e0d234a1e34be5878b0a7607fc6ab8d3709ca353a0ffc1ff16b22b4c6518d7b17ce359c18780ff032a02b483d816b201107fe0ff8b7f09ca2e420ffc1ff061e302466941ff9a220e4c5748fc303fe30262728cc295d343bc875849315d23024af78dac83ff07fc6694d11ae06))))) (q (q (q (ReplayFast.packedGroup 6 0x17b659c8f3c8b371d2c7a5428783b23b9209dc13b0b3617b42f885ab0c8a145c28484a70a220fec38684c91dde0a1c77d45f18a220fec28b870d099216ac3bd87790a12062c304858d1dc6006c00697b928f63bbc25a8a47092a124c74394691df517b62cd813b0bda16ac3bd87790a12062c2f886090b1a3b8c00d800d2f7251ec77780771dfa1d743b0875905de3becb3989148eb3053c59245f18b363bbc28b85090b561914253859b0ef61de4288877703163d342e9873f0e7a1634aad82e31df6124c52887592275166e2d58b390d6617c430a85d30c8a166c28b8509094e14441fd84c91e723c6414391948b3716ac32285ed16721acc95786150ba6166c2dd96ab07a2188443f8f1d1dba3c7c2cc818525e21ae4a62487f8b561acc30a85bb0e023d2a43dc1d5265d1c06af9882f254e56c2322c7790eea51a4baa87008b37000478d8f371e8200a42cd92f110724834981941d1e7e51a474b45f1827617b42d5877b0ef2062c30485f10b1917f679293191e9517c603e891082773c04359813b08f517be6bb86751ae117b67348e50850f124c3a684b51bed000620982870002492c2fe413b8a36142459c813b08d900061438001082617b4a2c8ae88bdb0a1c0008ae90be217b4a24946908262b242e984670bde1da430d45f18bda104c2f8861b0bde513414385fd80022ba22f7c51b0a1217bca0786ad08d917c614380010be25d4457445f18a12145caed45ef86c60d4432c86b3045517b62f682870002391420e8f268bdb00041438427083639022b6c6ad0c2d0006209856d244e00022b6c42719c10d9631086970c8900066738cd70826391471f940f2ea2492ca2c80010be216442c985ed0bde391c72586590dee2e62000c87f0ada339c71f8ac90bb6392428883d9031614243bd851b06ca16dc9588e4d199638d42099459092216ecba88283281e335c722836306a21ddc75788a719d608ac43d888110fa2d24347889910ee00042fc81d70dba38f41558e4a800300049c085fd0e2a249a43fc18b19ce38fc2db8ccb1c6a061456485db1c9214441ec85090ef6146c1b292b11c9a16ec20980491d5e33ac723887f0c42215435c8e4b28d2516c20f8e3c99d72b242ed8e4924961134a0781fb0b6e335c722836306a23abc453822b1c8e2d249a44ce78842338679a8cd7831616ac5ae45698d561a22121ceed1df61d5c2b4824310ed334e3bd87770d2a1a5c3448ef899971dec3bc83d92e6132be022945c9947105c9df4c098ef21dd46044c938eaa4a6a645c7551e39321e2ca842526513206794874b1e5530261558cd697231de43bb873d0e7e12cc15f8b7e97131ed4a3c4b7fa62203c25aec77b0ef20f64be34b398d622ce2250c0690fe1107e0a68e2c81b7107c028877710ea1a3c95381b907fe08c425984a11e1a47ec06d8e7096b300942c8956687c7113c1f14b398ef61dd459c4b498ef61dd434a86971c8e2ce610d96be965f164434b85fc964b05147554ae995d238fc20e8f1695d310542118e4095a71d3c3ad8f1095931dec3bc818b07ae16dc2c649f38b2a164c78e4867a8b211bca32483388e6030c3559018905716ccc0447ed909a1f64afa47eb86525c622cfc4930b3e1b722e5c4b50b961c6a150c2a124891f9e2e186008f730aa497247998b864a92119c39706d209d41db823310411b361ad97c08d6f19d493b458f819e154a2b5c3790c7a3b022a9c5510a4e49a2272c5511d81136e1d690da89af0e2429d94e2898b0eac3d443b985565c7a15cc2b907723f5a23bc4c529510f9e0a7814d1f090f86b9481d5039e3e921dcc42322ed0c1620985d301260a1c182814f3086024a187c1471f310c1615c841d287e3f0215cc415083a3f52151c1cf22250a1e209808c832f1cb4098409381261d842e9819683ff0864a074197a87e44ea0b5c2bf2451024e3b08093227504ee10c9658812701542e986b30c2e1d848ae875d22ea05ac7e795f3105e4a9c04983b900aa1d242189167027603c488f814505de430209dcfcf00a61accaf98833113220bc953868f0b3e3c4c78a85d3096612dc86082ef223e173c0cb90f1033e01140d681ab05060abc150820d0dba0d9c35b82ed0e8e0ec43d1917302760164830419f9f9e052c845419783a2505c9e981b882d71d8402a85d3227604a621e941081e3173c95f40938ec245742e9841319a50156c2a800380aa000c0ff85a90b4a16ac2c787610eba1d24049984701e23f947d28fcf006a124c1469819288103c63b085a90006611c7ea409381263f84211917a8127611c31e863b1f4a3f947ea84931e0e00d49014055800616a42d5860f0ec2174c0788055255a108c20a98451f4a1cb40e797291fae01cc41a405581e2024c0ff85a90b56183c2c787610eba174c094863d02d645fc8798d3f039e450c8909345285a1814177971320ca407c8be90c30e5a0154016928b033e45dc3f384b70b8e4a9c200416b812607fc094863d0c7603c400185a90b56183c2c787610eba174c20a81970e5a5c4cc2987ed21be131c03395bf28664e640b5900d2086429402d9101005e0b0c11a85c907ce477c0de4197882a163c9458d1f309e4622094c0030b5216942d587610ba645ec896841500ca20d48c1872d251503c615c80028127000c3b09855012602047e740938252024c00180f10612) (ReplayFast.packedGroup 6 0x4ec3a984370872191409d97510ea610dc92f83e9085610e42488ad3029e144428b84c902762b242dd975105061dd44938e4b1c9a39042c886b907a212d436e8db714b6386430288948ea73c54046814f1ca11c067848645829e39122fec08d1ca117ee5a18307166117b602f85698d724c3c44b86dc850f1bdc3b74243817605ea09dc75919c23c94121813b1e5e191472842438eb20a1c2f6859104863d143bd87770bb61a4c34483b904621a5441d96dd00023b5c028879884870a1c12183b9029e3c321dcc77b0eee176c2b4424387b217b4000877b0ef2062c1dc85bb0b1a16d4121459b8eaa1d6c78742438bce01dc77b802919a6090a1dcc5e700ee3bdc2f6859100020ee490688770bfe4c2466985df0ea50ee6af985fc850f0a1c1dc89150bda39442cd920d0bf617f60a78f031e1e20b4a348e8a8bf717b41dc8287122a39442cd80010bf9166e2de86970b2200040c588770bfe17ecad481e11db6332c2da87551e1d0a1e1dc89150b7a17b434b85910002166c43b8875241a1a3c7808701107627cc71f8e4b050e4efc71487b91c5927ce380920d0bda164400089f328a23b747728287277e396c74287b984321ee24f9c5ed241a1c0400085fd0b223b944f9823126411c063bc87750e0127ce78e8e73050e01b49678e628bfb483436485fc8b3717b42c880010bf61d2460485ed0002166c3aa8e4b1e8e56a466b8ee48b371d24604859a877324542de85ed0d2e164409d80011e2e3bcc72089f30772483443b95a90bf63b843a48cd7181232021dcc001050e398410c83b925ca3ca415493bf1d1d27ce01485bd0d2e1644000835106be3c140f0937d10ee48341438ecb1cc2113410c80c32b564b9248ac13b0c8a3cba43fc06727fd20ee28885170bc64d7c039937905c2133490d47b1829e3c523acc13b1e5d17b62f68f008ea34c0c8ff8c928c8b10cc91346058c6a1ec22e5c03b11490f8e5bc871316dd0a1e01783e28277000414387590b8204eca3486050e92172c87a929b045e21d471692a70076170441d45cb827651a474685cb02823ab22e5c13b28d23a34a0d814b1c7d04ee3ac85c1050e04ec1fd800113e6172c645860110ea4a9c9bd8ead0c8a506c98d8e3e8c8b145c28484a700022e645a945cb8a2e142425387590b820a1c09d83fb000243d42e5864516a610fc01d8ca30ea222843aa8875045e4a9c41dd37b264639f23a8c5c11d3220b441792a71075191624984951c96328c74c45cb8eb20a1c87a85c10002172c2498f0f1c961d6ca0d929b1d6e21d4953937a8b971d6428b8509094e0a1c09d83fb00022d4c21f941b07f6144428b84cb16f612dc755875b0ede2e02143c13b1e6a172c1fd87790a221ddc28b82870e921d543a786051c963d1c0ec92571dc918162da8644850f17042e58001050e38fc0ec8edd1dde339c59c8f1b1e324e8443a92a725e24dec78f82ef1d590a1e30285c102760fec2e5843f0ef21dd43a882870e0316d4a3482ab2eaa1c22143c13b0b960fec21f85c10c0a1d4414386310b622ce4440892702963a1a143cf010b82172c1438f390e02391a143c5170a12129c09d85cb07f610fc2e0887f122a0a1c72549158002146c2848775092635fc48a863d0c762f845928d64922b4f8c728487f99ce3944000887f1e7e4e8443b8875241a4a9c5ac80591cc65154739487f8b824f8c34a869715d23d123a8cef71c7a2ce40ec887f1db61d4478793e30d2a1a5c5748f0c8ea3000428d85090b6a51a4a0697551d1611b43a88e5e8c0b04ec1fd85cb087e000428d850905fa07840eb875b1dee38fc71a8927167218142da9469281a5d54716846d1c521d4624a844f1ac9181671f82fd07f610fc2848517094e392c24981471afa38bc177876a8b9704ec000803b0b9616d4a348645011e06ac3a48751195e165448a8e8b03ae3a147438b390c0a086474a8e971cae4e840179456995f04ec01d85cb011e1d4478181d7272a3b7248ac5cb011e053478a47519e124c8c0a38eb08b9704ec2848517094e172c3a8891528363ac248ac1471e111d466518e932836050475845cb8a2e1424253803b000217044f985cb1e3a1d4441dd37b26463ada3a8c001107220f49068879283a3a646518f0f03ae1d6c7728efb1672181479c93a11e7d172e67985cb0ea220ec00085c126f620e490685170a12129c6518914907700042e0937b107a21e428b83fb0a22046c26587550ef20d643bb835f05e21d1c2ec883b03ae3c3477693a116723c2a41dc1471db51d462e58cf30eaa27cc28b8509094e00ec3a893231d46075c75547518b8200ec000877b0eee33d4a0d8ceb194639f4416920d10ee17ec9d0869523ea3ad22e5ccf313e6145c28484a70002172c41d8493092e3c7c7568e8d195e1d4241dccf30b96145c28484a7027620ea67ad3231d5920ee3aa94050a220fec28b84c900c63aec25a8cf48b9714441fd851709921d542e08509094e04ec00084b726f620ec42c85cb092633d63b28df68b973c7c76e86b90596172a679c065280933ae7538b391d65339e3558ae899af1de43bb85e105c21cfa651c03b05525ac408a4b99a83610fa3a8cedd1e06017c3a84b25843211b2574c77b0eee092ca8749279c8e2ce471c49159e963c946518e9c91030114a23487f9e160784723475982763cd22f8c8351dd1)) (q (ReplayFast.packedGroup 6 0x166e46d859b147902069e3855119a62444132826712ba24e406783a128fa57544fe808108e2276a669c551003600540698cd312ba244406783a12baa01dc03e8f6899a70eac34195c318120964995834d29a5284e29385251425332e4a9817a96b3054c2a391ce944f13745134b4786520f324f9c32313e52356294852511a907264a981c913d524a61d08b4691f746a4b4941c980361614c0181f90afe15dc00a800d035609ac0e480d1010a24a45ac8ccb3082185487196c111f52d66a97838f02a61dd414f8b5899970e3c0a98775003e16241408b5987860d9a494c01521f200342a4980304d615fc0e4857703560e3c00f83cd075624a4c1f96db022a11a40b649298afe15dc00a800d010a18547cd892911f65cdc48e49eb88fa254e87c8657071e15245ac816d2f9e28ac00a89eb2e32254c9ac8cca949305d44eac0cf12b9254e524854b0fee24cc4ea947d12a527aea9790f9071e15245ac816d003e005400682ad0fee0454ab78085199613cc4f54ccb8d5a55da657c65521f11e361c686570f19328e1c694ac99270c441dd491587b60f5c32c891499170f2c7ce4c818cae5442604c68304b52e668de956296b3003400d97cf2e7e03025a4c3d707ba58125a1c38f02d92ce619193f4964b0dbcb3d42b786fa0ada574c5452a7129461b794d494931dd40a98549239d0ade13b8323056d291e1b796ea8bff0e9c1784171819205c22f8c5f1239e0d3c3c783d71e42054c1ee84a7092629542cd88e08be30f5c79280011da600d41ec8f2f0afe00541ee87f71076129c9818493105e292495384f309ba294452380f10bfe17c2518c3db07ba3d247a5851e922b151c05d846c907729a423a883b15d210f45188ae908de0054592891523fa390a48ac77512292c963ba800d25922452574c83b0afe15dc30b4ad386d659ea564d51902f129b6130920094972864438894894631fdc2c2857714622b243314a3194da245479d8ac9149628c2536ca6d159311bc4ed4a6d93fa28c451e863b1e7920ee1eb83d914d220ec21f4a698fee276a530c5590991296e384876e949727f431d8a3c941f15642654a0787524ad2502c3d7140a105420d9178940b0f641eb917708424602425c0150036034a3fbc84b0fed280e2ae851e93e70df4a6947f787ae0f6415c44018fee1002493c551073a46b22ffc3d907ba5eca2cdc5ff2446166c1ec8927122a105479649278b360f6420a8f2e922b0f6c1ee8567112f159428f484b88261d5a3dcd1ef2be91d664c496fe8eaf005400680868b1f0e842c7470184c65082322c37d0fd5181629a884b2b4d17fe38085ff0c8a2924bf187b88bff18142ff89db08de191450184752eee292a322c6450eae1c043dc828302b2007c00a800d07ae006c29f8a072dfe1f6445b91b70d92043c256475787ae0f743ab47018a6a1e6444b87590c0a0f5c43087d1115a1c048e095cd236e569c07b80a30d9218c45348a1e912f181444b88610fa222b4ae6844f2b4d225e29a87998ac61e642a589268eb314d43ac89150ac6152c44b47598c0a0f5c43087010eb2280a44bc3d907ba158c2a6854f140a566c50c46a589fa158a302c8970b3614d41eb86a50c0a1d644308a0f14552626054948a8c0b27cc4c486a5112e166c1bd85351492280c49386050ac527ce4c486a5112e166c4ed853507ba27cc8db88b5233a216c8e080f72f0a2924507c9270ac527ce4c486c9143e14fcb1649898d4a225c2cd85352fc61ee449385632eba2182352c5350a06152c352856310c21f44af283db07ae152c29a85030d4a158c43088ad2b4e18c43e895cd014611b43ac80a914051a962cd83d707ba1ee4bf18a490d4a58b2493c3d907ba15342a78a272b36290a48ac4f3141d225e51b859b09e6225a2cdc5670b35225e53685350efa15dc2c483d70f72008cbf1885d0e06292445a84ad233a225607b91c090fb0e641dd483b802a003404247b9804626223d8c4f309ba29823ccc4f3146d1d663e888ad2c4a47023abc6a5094d1c063e888ad238212648db464587ae0f7429b86450d4b12a436480f72d1519161eb83dd27691816b0f88608bff124c24a968a8b370f5c7908f250aca473a2c8c5d90d4a4c9a2b4c43d0d66186a26ac5bf084216543a793e485b30b649c844a18ae215ec333441f8b2e17fa20cc4192e390d9623593e702d904ee90790f90a7605f206dc03507c9014e29d97cc8003036c029800128d2053c20f4105896e3afa029c13b2ea2000415594691d16014c06dd5950275014e0a58e3c800304eca0780010b6e220428485170956219ca32821508ce11941b1835128a608aa000c13b00a6516421c84370e0204eca07805328ca119c1b1835108ca08aca2c8471089a10ac21b843910ce07ec56485b707ae00043bd87790a22145c3d88e4b1c7a3904493875701b6075c71a92bb0bc239243b584c91c9a2d2425a8e1281b7392c2c98e3d0eae16ec28885172782036c43b85d910fa0d9472440db8ed613245c08b8b09aa2e4a029c13b159216ecba88283000212443a98439086e10ac0828e3d1e123c3c78287550b26014c2b48f110bc23b6c0ec88a110ea3bb495380db26f63aaa082c13b0ea610ac21b843906a25d441af82b7020a2b2400085910bb21784322859b029e392c7208e491c6a164c0a381d723f638bc2508e2a8b23) (q (ReplayFast.packedGroup 6 0x1dec3bc841b082a3cd479285d70b5216320cdc0011da6106c20a8f351e4a5134ab88e6703363cf2182c5d90ef21ddc8f5874709660ffc20d83051e69214e0008ed311da3c540ed81cf10a523b600680011da61dec3bc85110a12145c780808d1ca2077c0e88f351dd2063498985d71d7e163497d85a91e963c9435984a70006124c2118f4d099a12e46bc48539ca2214c77448db9e4a3cf40008ed306c6146c1a885091cce08b4236820127a12356a8d94af194921f61888b4688c305b425484ab008616cc23083f4907749648d582888fd71dd463b83668f330eacbab46b78092503ca1094148007186c2e980030c2d19ae0ca82068be317c418c8311169517c658d831f164d16262c48b7d09ba2dea2c4c4e909b22e1a1eec00d0b6255e21edc00925ed0f6635d97ee87af0c741df400d8f321584006817e85270da464941c989763d32040c55b0f49006e1b6887c802b0ebc3d5400d907628ac1ed800d0b1200544de98031502149c1ec4015801a0a4c00a801b07ae20ec0bd883b145602040e483d90a4e0f722c4c83b010211f21eeca8d14f25cdc4b641c9907607221edc83b09e628aa1ecc00d107628ac14980150036034c2a8856308b2217c8d483db13aa158c42f91a907b20f74524967107420e7408d894f2ac2258c2ae8ec6803f0e9c00f4585864649722bfc3a30d6d15de82d983d22a9152e1d482610c390f5e069845882330484493408182320f5c41d8a2b010215442b1885f23520f6e0068293002a006c069845914860a244ae43d7801a20ec5158a13122a23b20e6c54f0ac5046641d8cca801b20ec006817a803f0c8ca1c400d823220ec4a9847d023220ec4a9847f02321524a888469023200342c4801f070215240b681152db620ec4a989488233073408c88b510b620ec51585892d8e15442b141cd91e6248c2c483810afe007c00a800d0a8e11c404383d708d21ab4358816d2fba04543f58329039a3e9c2bb43d78a8e0f6c1eb846d0146152a2bbc8db120d152e2f88b590a9620ec51585892d8e158c43187c92a86244208cc5850aee19ac4798923107628ac04085892d8e0a4c2a8856310be21848d487d111aa0e9423c861102322922491c83b145616244e58a1e91e720ec2c48a2b124617c45ac83db07ae151c2c285770cca11b4051854b2d8e158c43187c9107628acaa188f2924720ec23e4589924624e40a985f10a86473c006801b018258bc41d8a2b08fa02042c285770cd6284c2a582930b120f5c1ee856310be21848d487d1115a11e425387030c22235408c83a5149125861d295d29273248c41d89ea924720ec491847f127260fc49189498afe15dc1ec8015001a0f5c0428615087d24e649185430b0a15dc1ed83d70cca11b40b28b489267149cbb3492388e229a248ed3f703a2077c89546dfa5961b7c0e78fac91ef18443b648f391ee24742a8856b124520761d1881c90971dcc1d28b648fef0eac3d345f18fee1dd43bb883b145623cc499847d07b60f5c3ba85850aee23cc332850908da028c41d85f114560f74abb8d1f00ee212c0b2855109522584291856310c61f24073484b90960d8c1ac8293001a4e5412f4933926627c449c89f691e71fdc4ed87750b0a15dc238866b11e63cf22f8c7f706c60d64149801f002a003400d8949087a212c2f886b304b64b0c4c145f19096252421e8001132a17c4aa78e511da63c540ed89108be3144428485f0932b1fdc4c1c00105260f6473c8e511da63cbc7a28ee903a247ea4a4c7f70eea1ddc49989f113ee25243598f00929320ec51589398a9e15ac4f248f3947a27f4321893891c30d8c51b4869a3d221c22f8c5f114611ec61e58f9a85270a4c3ccc83b14551b7e88381d32269166e04283e0852715443d880810b3621a450c829313a21a8c3cc866f0ac621843e8839713a2238487c86df06de4a1a470d6b311e5235650c8a4b12922a34afa90f911e50a4e149859b0f621a8c3cc86ab010219bca1185510f2e26ccbd585628f2f0df459c42938b361ec435187990d5602043cb8869150e26541498a8d24322172434c59b0f621a8c3cc866f28450a4e50c800d003643e414980c511e6252405690188f33284c87c88d48f2f1e643d886a7140a21a42cd8a130f621a9c040866f002a00343cb89f7010a55da3cbc54f24ee158c19b879690d3166c50987b1010219bca118a8c8f2f217c43091a3115a1e5c3c2870d305d1e663d886a321f238343cc84e911c11e663d886a31c1a1e6427489828f33166c3d886a321f22354a8087d910d21e623abc195200d166e2cd87b10d4e11c43d886a321f2020433785510eae355429388db13e135562b1885f2346236ca8689f691b70f641eb8d2c8b371ec446d859a9a5b01fc7ea8d2d1fad354e06790329a7f0e5cb084d2d882e3f7268fc00d07b60f5c00d80bd08d934461ca83bc99eb58dc1e64a378002089a4e5c4e7146d1ec62c2857f0f621a2236fc9cb0dbe2a3252ac00106c60d44130822692c325842c78a54940f098450347b1907628ac4de83d907ba1ec42ae84c9107628ac4de83d9003e00541ee87b109961ce40984cf3872e0db41de4ceb86d20c44bcd4b47ae7a46acab14a2786fa2d1a4deccd3137a0eaca948a2699cf01f47cc4ce19092218a669c3b5278d30261d88c0885270e343c6865705263a0a46dd8031c41) (ReplayFast.packedGroup 6 0x43e4a9789e51b81281618f95628d23156c29d87a913be1eaa110c02703a2014434893808427084c1108366858f0b1c161911093fb42d416290a693ef17442bc812893e308741c1827093d715ec19282770afa15c43dd49e5871a561c8d2920f0c9a12624efc5d9241e189425749db8e4e57824eac5d12749036e2d1849501b52746036840a939718942ed8498937b037c1e081608aa7154c19b8ec0936718443b24995aade38341a5834924f21e9c33f85fc93070dbca4f91bd148d25b62ac922c8adb16942b649638e863ed439e495d808611ac1fc85b30f25026631380990895003600691b489b7003426d4953801a599a4a7c00d2c852526006969e927300349964915801a4dfa39bc00d0e6d24460069682920f003471248f3801a60b2476c00d27f91b9600686e491b700346e6489d801a5e92448c00d238521e600693ec90a70034b3a483d801a5b3241cc00d2c5520de006965a8fe3003499e47e7801a55e2324c00d0c911eee00696088f230034afb4753801a5802300c00d2aad17f600695468bdf0034aa2459f801a48922c6c00d2985134600684d08a2300349624509801a4a3226fc00d0f2112be0069280893300342c64021801a00820edc5c300a2165c0ed802709324e041868303280e1f9a24cc5c30b2e076c01387f30d1e1fa443a819d0632180220fd23b0af6112a182c6af25b50a3e2ae87250f490a36192925c83931dec3ba85a50cc506ee18381a4837300040dc8ec91d9e0a3c74041b9a5660a341488e8a836b021c01c816c833700d49fd416b80023b5c76281d11c7104166ef8c590cea3762078c5ef188901660008ed30ea605ac79780591e6a066c4298e9d03723c942d18415283a20bc95381051dd2017c078930f096606d41828f4c820b1d4c0b58f2f00b23cd40cd88531d3a000476981b91e4a168c20a941d105e4a9c0dd8e51092a145c28484a92626041440f8ebf039235e20ddc2fd00023b4c0e892f11dd23d340498cd6837300340b58f2f00b23cd40cd87530b524ecc7a688531d3a0004769877b0ef2144428b84c9096a06e44ef858d0bae3ba40e88e51007a4a8c0a08ebe8373016479a85a90336214c0b58f2f0ea6142428b841d1ca200f41fb8f0109561d8c2b4419b80b23cd40b58f2f0ea6144428b8b5103361d840da84c90372107420a84991ca1066e5a880591e6a05ac79785110eee145c0cd81bb083a39449dc88910c362e7cb6984730992137c70841bb882a3c920cdc0591e6a05ac3a985110a2e066c479830505c6132a0cdc16b0a22145c264816b1e5e2d440dd8f4d033606e675f8f4d06b20d7c47681b8833706ec5a880591e6a05ac797875326263ba45c58715262a1fcc3f4841d033639420ddc0591e6a12cc18281bb1e990c163bc87770ba61cf20ddc71316e906d63b084b51e99041628885172626132a02cc16b1e5e144428b841b00b23d3426484b5036a2d5202cc75300023b4c02c81d303be3ba440f8e5080b306ec7a2816b1e5e106c3a9877700b2335c7748b910ae20c143a082bf05c604145bf430582d63cbc0dd8f450836000476985c10a22145c25984cb01e249fc20f80271ca1016620d85c100023b4c2cb87490ebe18047a5887710ea1fa4953938b26f6016474e8ebf1cf203ac17180690fe204dc77484b3103e55f472841bb82d63cbc20d85c10ea6000476987790a221ddc28b81bb1dd21774182925705c2207c3af87471ca23d2c25981df2afa4c144504305801a1de43bd816b1e5e06ec77492bb0bba063420d85e70a22145c7a684c9096a1d3c6c387651c4a16cc6bc8f25092a3a744298b548377106c0008ed30b2e074c02f81bb1e9a55cc982930e8377017c0008ed303a6106c2e085970bb22e443a487e7037621d415f92a70609107e0008ed30ef61dd441c883d0fd221e4439841f03f61a5434b86651e7912664918f2483733ba417d82cb166906d60008ed303be17f20b5c0011da605ac0da8f3503a624420dac16b10a63a7448a8f4d0ea6000476983510a121dd41af85170baa4bec7a582bb052206e479284af0932331c4c08b5d0b4a3cf435c85a10e9a167c662889d0c161eec661863d036906e60068e9d00023b4c7a5829106be0d4415d877b0ef2142428b85a90b1a12ac24b898082d724547a6851106b20d7c28b816b1e4a06e475f84cd09724a4c77482fb059633bc21084231e6a4a2c72841b982d624547a681b9288a3cd20dcc0011da63c942d180350ea61de43ba85bf0e9e10843a8822f25363d2c74e8877055a03ac906883701b600fc248822311b505ae48a81b90bc6175479a890702d6109c7288923807a4a8a0b5c9150372178c2ea890700e23ba40b589391ca1241e7a68f350e9e3ba4288835906be145c75f84cd05f612e41658d190282241c3b241b9922a3d340008ed30a22145c4918f350b2e06e4ab988750d1e252475f84cd25ea4a4c7744949922a248c0dc875300e224e4728816b24d63ba20b5c0011da63d3479a85972ae621d434785bf00a2052c9c0816b1d3924e6038936c837324547a689231e6a1d3c2df87530a22145c2138e5100ce4e64ab892dd081e3d1479e8e79099a2cbc9bc88751dd21a3c11a80570371248e3bd87790b523b8c91d49158bbe24549cf8e50922b131c0a28ebe922348bc7744907a7523a72479c7790eee5d1a476c00d031a)))) (q (q (ReplayFast.packedGroup 6 0x26fe36986d9149926662c385810af2002c00991530cca595c356846508e248ec0438905831a062c87184191209262e0c7819106fe261677f836692fb262c53986d314ed244e53589870da629ba474c661071a5b220dcc32703710b9e410855905cd235e0c6818f00260064bf680d304be0eb44ce41b9831a004c00e8191074e332c2ff419791ae15e4005818f003a162c0c8898502ee043c0cb870911d20f2c1e483c519ae0d9c3bb81b9132226044c788cb074a155c4eb931f023604842ff897091d3065c00e800b130a05dc087818d0026062c474898113ae244c47e808500fa3dec7ba81cf1eed244e005801307860f1c47e8085133123a60cb800b130a05dc46b801312fa0bf41e183c7064e021447489991242244c7168900933306340c7819103163a840b5836691d3002c00980850af2162c384801d021e237447488c513ae1b6471a497d8af2162c46b8709003a002c087899911ba23144eb897c933303e44be8921122603e40058013010a1b64ae5814f211125f618a9080832f0074005898502ee043c46b897d003a004c0cb813302ee30644df83cb079217fc6be8998937f004c60c801d032e04cc0bb8a632fba359c77f89be9acf0e441e18d7d119a26bc4d185352fcd26fe009801d032e04ccaa889be94c7002c0098087078e17fc5318999934613844cc49bfafba359c8f184730eee26fc0908ea69acf161c2c085790b16254c77f975523c5306600e8013032e04cc60c83c3078e0f2c19395511ace11d44df81211dfe3a9c8f14d678b0e160427d84750d1930660058013003a04cc0428c190bff06340c885fe98332674531c1210606286e83a814b1f1926fe4d8894d2e6e26aa0cbc537090a065c4df84a8930b235c6b3898514c6260429b8a1a94c726e41888369130a359c46b8579002600742c58a6314a61c2460c8a5713b61c9409887652482133a60cc18d031e20ec0d2956312be2684710882094c7261493188d7143705e40cb848502a615642c385810af206340c78013031600644df89f9095205940b380d3247611bc2198663089608b428f877706b25fb412f826d1c72397406e8e6c93f3160400984752475065e2ac8013003a52cc0cb896c937f1604009924c930b0074009813311ae298c4df8973130a048cb9e91a90fc6208446089f9143657a44c84a1b92e6276c523897093f325cc1b7870d13f226442ad89db0f5225c41d88d93143527e61b7818d032220ec38c9563129625c417e92d4937f00740098133031a002c4fc89bf024630644e683a51b861f7c3f18815118238944cb95e90e1a52241d6808512065ff44a8807d019e3d8a712c719198930664fc89bf0246235c5318375003a004c099855b13b6265c7128d9304ea1f743f08c19101e1f2438687a907625ff44a880cf01ca40cc921814b0eca331e364829693f3235c531837513f1298e4c78cc71392298c1b48b469c5b09d4a524d679ace002c00e8491022a15e42c588d70e12004c4be8e2d13921b6404289031c6b01f47c14e2d9b8228e2710c3ad2a7d37061cb8dc129b9359e07e897c94370e5c6b3969493af03ec07e88ca91af235c4f3953321f254bc1c7897d0a76002c00e811502ee05b450d89b90d92275a4fcc87d1445275e18880fd06d2028c318839108d23884c1d89d713f138864078823076d275e1c88275133a0eb4a4e89588183002c00c94c92d6a030246bc97d001600740878e2d11ae275c07c8775031e06447178e211ca605e41c18367074e0f0c6be89a09c43029c054893b300627fa4ebce2f0eea13ac0bc83832a32275c0bc85870af2063c0c5846f08ea199c1128e21078a335c8f14e2d9c6a15e400586ef1c5a12b423a83f49c6b38343778465095938be0058019017a600cb464e2d8b0e15e4ab78e0d071a199a301d0a30c0538ae08d8dc29c4b59944cb4e218016063c0c5801902f202fc1e582249c3f1bbc8d94d7d9afa007400981312e85380e78a91e29bef0dccbf04dcd831a062c7cd88c49b8322dc3e082929b5b1574bfd4d7d803a004c0988d7c9b270c0c18389729afb007400589ed021e335c0c6818f032205346be836706060c1c4b98121078a41ca6bece85058639f266bc00b002600740a989ed021e335c0988d7d02423aa40a68e7a9afb00740098cd70262002c0a989ed021e23344b880f91d12051c73d4cd786ae0634009801d0322335a4f6c00b003a06440c582b505661bdc08849e782a61dd41c791e292ef279c4bb86d313d9359e067894a9aaf208427c93849aab250449686d31285348e2a885571bcd347ea9f882099c3442c1df4cd785e2332e94c82f2998f263c18889c8998b09d4bfb4cc38e461c742fe8e0c8c5f0bfc69145078c8e141c3d585030a1e483c1a6862e8a0f0d241aa920f0a0e18ba649c735143d2e461d681ef04b6054c1c5836704fa09fc1ee80af016a00825bfc6830f592dee2ea937696cb02ac0548aaa8fcf096c3f3825496b31b7c47a4b49801e001405f4b39ab4a05ca597c27729c12a363b8852d10312a1e1cb967d2d252a060fb943c94f353943ee4a6993be1ea2525c7350e5e1262524c5512d25290e1b794d1077928f61b680a72cfe5d8251bc3670d7e1e3a1eec1ef04aa47841ee8224898b156c2624a31895655fc25347bf8f7e039a515cce108a1287e2ae87a4943319bc22c4a138a92) (ReplayFast.packedGroup 6 0x24f4ac9893092e354bc4674965855a0cba498c8cf02ee26e2467c89f12e2233c4988e2f12ca4062498c0a7015224c4c0189b692e70e844a84965913e24f44b889c7119e25944e18e2f0b0215e430a890304e217d4c0189b70152408a4b8ce2f12cf1dd40c78191070624ec1e2836718ee24324b2ce2f12ca5464358893a92cb227c4dc495587320e544b749538666403a4a5c3ad05f5250e35186b104b124f626b81969277063c0c58383044a0312496c95113865c244e6492b9492247e0678faa9227033c67048fd913e25ca477c18d06fe0f147748ee723c51ec60c6818b0f6123960c8818b070a0aca463c31f118d23760c681910e5a0bca36dc6c90db523362978a3c9197033c4aa48c98322062c9b448c7860e26b245fc55b2a4920761b78313173221723ebc55125211ebe6d597892a191b6e07b9808873f029c0ad4301870e6042142c28530450b1e06795e912dd0a8e2a48b4281ff1b6c00d40d19b2625c41888996818b26641d380c501a20d240c8818b06520ad415982c70de203fc1d483ab07220634151875d0dbe294c49288f9124207ac2ab877306f2048494890b3019e0b02163c0132451034607f899907520e9c1d58013003a03442c5899907560e9c2c0873f01fe0ea4009801d0262063418082c70e2a25a40d98121214d0c0648f8715058f048485a42a385460b1c4fe90b2858f0b2c1639106854744e416390b481ff03144cc83a7120203fc1948117831a062c87482a3227503fe1a481910316293407f83c3056903fe1d389ad0b160eac2c0873f13620634009801d031622fc0e981cf2e4644ec8ac91510e264bec09889a3086a133a062c999074e15e42c5818b018a03fc3be81170e060c04497897112020654873430193320ea41d5839f13220c044a2439f8af2162c07f877d022e1c0c4cc83ab074e160439f80c50752062c1cf892b129625a447c81950e2a440a1cfc5790b161df438187af11ea247c47e855706f20e7a3d7c18d0366443a08bc9990752207408b87af1255045e40e899907520eac08b8991060325bc3eb8924822f03fc1bc881d032e03144cc83a9022e252c47c896504ea065418091f71265045e40e8117036622fe0c69112822f207408b88fc903b26641d3818b125e25c43cf8900822f26641c888e481ff03fc08b47d7831a062c0d9819521b1045e4cc83ab07520e9c4d88013003a0346098812112de004c00c80d11aa503fe4cc80ff003a26641d3801302620ea400c80d1022e033c4d447af8016004c042818d2e9a23d208bc11713320ea4009801901a20e9c005801d031624bc4d7897103d660fc1b880cf109640f408a82852055045e00e8999074e004c09883a9003203441d585810b161cfc08b89ad12e2033c18c83c32099045e0c680cf208a4164165903281ff0e9c1d4894d1296004c00e813102420e9c1d4894d06060f0c85940c593320ea41d383ab0722031407f89431512263c4d788e512d503fe07f899907520e9c1d583910ee2154408b8991128a26c44b7837503d609d43d787dd2521045e4cc83a9022e058e4a583a707522534009801d0262048418183c32181045e08b950d0cde058a11cc66f0aed058e4cc83a9031a004c00c80d10aed045e46087e3051103fe11c819713320ea41d383ab072224f453889a712ca23944c340c58d9208e4a97800b003226641a4878f0a8a0314290801d307e045c1d483a707560e4445f87d7132226c44b78a1511de295c1b8827503d6058c05680ff0f9e395440b47d7803a002c08b87d712e225e446580ad103a5d823ebc3710ee6231c46e895f134227fc0f587d6918f0dc43b9818b118e25344cd88cd03d6058c05680ff0f9e52447fd48c791ca23244aa80ff015a3ff245fc999074e0eac4a2892d125e24ec463979d103b259c3e742398d9226641d383ab072208e4029881d128a24b44a0892f127a1c54a499827117d207611c899907560e9c1d48391103a263454189ad12d223963b9827530461f74144481d8d92014c1d483a707560d2440e878f0a8223942a7891309ce2602489c3710daa257c1cf89a091cb264436a8a56903b29c44d3896514de261a11cc99907520e9c1d58d5514ee08e431883ab074e0de44df881d0da626442ab9495117a22b43c395a70a4e232c0bb8912903b29ac4c642398b160eac1d385810e7e0ea4472897d04720de44df863d232a2d644c68a8312d209d42ab881c84732a244c789af047225aa472c3ab074e0ea41c88a6312ee239453b847312a6244a4dfc9ad0da625c24a9ca6b09de2632472c8e514c626fc36485870b0215e42c58953294628e42c585810e7e282c321919516b22a0c4d6871914b923964df853f0a6e150c48988e5151229f44c789af12d6153c1b8839e91cb162c2c0873f1416190c4389195116a2d648ce95f511c9298e238858b0b021cfc53b877106f2282c2988643232a2d644c689ad12d209d40f58a6296b31b4c4c8871512e1282e505897894ef2a2453e898f135e25ac537c3710aae0e7e0f5839e94d71b4c51949999e022662531c817290526660c7819113320e0c4c24999933224d2529c18d03162d624ccc99914a5282e3698a0a93330e044cc8a632032062c10090e894c7002c00c80bc94a7063c0c88984937f26fc53e898f0daa294a4dfc9bf13021b444c64a4d831643a24ebc30121e1)) (q (ReplayFast.packedGroup 6 0x27b430a87b111f22494b9b891a81830b240dc83b505da04fc06088ef0aee149c2ff82c312de24940d989b0858715fc16282c325dd17fe1e58f1314dd15fe4a6857f135506e6176826e827f04fc06082ed059202f40dc85ff0182063400580130316265c1e583c9118e298c48045ff817a0b2417680c1027e06e44dc8013003a0f2c1e488c711de04c478982c31d7915de06082c9017a27244b589af11de06cc49041b9872e06e44b589af019e076e8cc81212d0106e644f8397076a0dbc1de8821104646a445681b909f214c429681db0aee1cc4543895e8aef232c6ff41db8b1615e42c385812996065c0688703065e076c82f8783119618c405d8a5c83b74a444df41b986de0ef441188ad113e290c97486310d9229740b280bb1192065c4be9503141504fe0bf82ed017a06340c583cb078a0f2446381c50a261eac09f8e311d2227dcae2413f9242163c47c40c1827e03040bd413f85da0b242c0857902a604fc3f58577079606e430a88ef14de076c4bc4577818205fa09fc57701830bb499c818d002600740c880c1075e29da060c5ff05da23740bb813f0b1615e42c38581299625540608969063e418246ec5870b020bb42c585792996227c53e813e8bff0bb41648197064a23941378197064a004c1e285ff11ba4b4a176c2c904ce0bb44dc47eb82a60e2c8f142ed8592254444f838b0eee054c8f183af0b1615e42c385812996002c009801d010a04c417689590fd624024acc07d031a062c9fb8fb31ee21aa411a8fe285db004c00e813111f20bb467349518592099c05e8951139a25bc544895524b2208c456889f1686285429892e914861b243188a5d02ca05a4464899129ba217452b8a832366065c532928914e12546164826712b2240c4a885870b0215e400580130b16532c067808500fa3dc24acc0bd12b224844b580cf06365eba4acc36f12b12d0e05d865914b927b64f681968593162c2bc85870b02532c1648a7d878a0f240608e751cf2478a164c9b9017a53c41648959818229f2164c0bd29e2162c2bc85870b02532c3ca8397077a208406089591cee0b2253ec397077a20848d48dab147d288e0428e50859346a4b1180cf147e24d451181eb05924a544ce4a7785e60bc439c813294e71e540dd88d694df0f141e48e0294d7347cb5c41db80b2104c00580131e6a02140ed8e5094d30e147da4a63810a38c252ec18f03160e2c1164a538ab25e62526c36f037528ce9af913e93ff0e0c47649fda98e545c3d249f9ac3a18c476049e785564b824e1c27d2a2926de2db8880935b10ac96e49a98ba24baa4d3c72104fe0bd22cec5410dde383432886470f1e1d941a586070b3a12624d1c0552f3d268613191e093370e3cb7041378012001409b40f585be0b4c07a49998ba216ac9b94995872e58446ab97da931f330c37789948dcb0c9437242138002084a43ec36910f91b361a986cc931b150470f498b80724c8a185c37f061516161d88b7e88c70e9c2c2436386aa0d8a04cc463013123861a888e0930f193cb13498188664e6a4bcc0011da525de153816702250b061cd82c085930e6c16449738eea5aea3d0c3ad0f410b461cd82d092e3054ca74496786724cc23ddc3ad0f75254e1c58bd6928b0ec4bc146e5875a1b924a0c371303d24f61ce982a92770de4aff483d864a20f20e5c00103950a9600082a490a70e74b7b436386c6214a498c55d14961ea2496c561125a05fa497c55d07060eac495492d8a462db4482983f09e62dd2495ca692509245e1c791dd0cc202ec10a94692c0524261d59528920b149c5bb48e983de6072463c18f03221ddc1d58366918b1dd4c0047eb8242033c81c4239847249da345c3b106cd0ece34b8a42834b14cc9c34163831a293488981d322a104fe4b9892c8183033c4ac40bd81821dd40058013017a0e3409f89e723c656244c587eb04c2600c63b8ef512122314054892a827f231c05e838d0b0e16040c68013003a062c00c81a507860f141d483a7267e24ec47497fd0d1620c4472813102c608e41d990d1027e424a0b1c3a902c5231e06081a50756231a467c18d0026062c9a89722817b002c00c88cf017a279c0d283c50189233e4b381a4918f279c0bd47eb8182063c0c88383078a1fac48b4577878a05fa163c3732b8d06960bf80c1802614ec46789e7071e24c416394c901825ad40b6952f21f24f9c0d283ad0aee4d644fc84750d5a24122bbc3b504d10696467838f058e5ad429d94c9018205b449883b5127a231c0d288bf2ffa09a4009935912a5069600e80130262231c1da81a51362251450a812101560ccc80141a5918e069446383b5133624bc055833320390696acf81a506d62502163c8cf13ce24f416383b1147e235cacf8a32858f233c16390f9126224f44f383af12e20e3c29d85870b021a3400e80130262231cbfe83b5031a0ecc19782ad02da60d485b857705d90ece0c6911f22e64184860823505db04844a642c792620ed446789e7072224f41d98969063e0efc41091a312ee1c3416e82ed21820514163909a92ef24c449e83b5119e279c1c88969063e0ecc0c6897705ee046c1df8821235225e4b3c896e92f30efc41091a91c5525a65398a832e1225a24bbc8cf12620ed42c385810d165ff44b8838f0a76004c4bb826f055a05b49a8818d031615dcb9188f892ef) (q (ReplayFast.packedGroup 6 0x33c4ad82e78aae1dcc28082e713765464318852b0fcb05dc46c452b87aa0f4c29980a928950b9e1d296bd11b21f942958a1d2a6628d427195d705ce28923f2c557074a1dcc1ea83d3103620644888821117a046c0908293077e57a44cf897f05fa1c34a14450187aa0f4c51d877108de11d428088fd14820e944fd853111ea206c1b788210779140623789fb08ea11bc51d83cf07a614c42808555145e240431d8451109a1f043ec96ff11b205dc52389ba8a0314c43b883d507a623d428083970fca574c948890092230f541e985010fca05ca486c10b3011241e1b7956292070c7c3e54901944a4a544cf48f58ee20f3c1ea83d30a62206c42284510c7627140bb88f491fb155c52048f591ea23e629a853111a523d63b883d507a614043ec89fb2dfe2362302c63b0c0923ce364969691df0ebc2cd48ed819e3172472c1653072045246ec2110549236eb17810b070e5ce410882b291af45b47ee81d52255233e0f7834b04fa089c4d080410039232e054891f2d25232629881cc918f192c010489d86060c1c64a47938a761e4a088c03f2fd20442100c7bd0ff61f242fa807d2a860c84a5b820103cd1a4629281cc8a8b0eac1c185450d21226e194983f0225224625c84b52171221e0118ca0907b05347bc4839808a5ee23f8c1ef04bd1fae1a991e4818318ec06047bba17212d485f47b18f6203e407e8ad08f632adc07d8c9c8253174c09480550ad10a4614887528f231ae43a693e88ea75b8c0ce47378b5a189c010400b801627fa2cec00b0b391b96005898e8d23002c4954649801624ba300c00b126117fe00589ca8bfb002c52545ef8016277a2f6c00b13c9167e0058a128b37002c348458d80162e422c5c00b13d50036005800c89b7002c26d458780162d722c0c00b129115fe00587368af3002c48845778016241a284c00b11e5137e00588ec89a3002c37244af8016236a24cc00b113910ee005883c886b002c41c43e1801625ca1e4c00b0fe10b6e00586488593002c3dd42c580161e42153c00b0ea50a7600586008337002c2fe418f801617ba0c6c00b0b3d062e005858c82c7002c26841178016221a062c00b0a11022e00584de80b7002c25740218016126200ec00b0041006602d931680270124a2d400b8032002c06288cf1219002e48680190b0215e40c6818f0316022c009811700160cd419982a71dfe3c040b1972325ae0a7430c843505b6133a005c1170026022c48680190b0215e40c6800b003a062c0cd81632e460b143b186170876043c08a85432945066e48680190792058a009c08b121a00642c08579031a063c009801d0b16062c90d811705920cd41998133055a0a9c15f8eff21d2444c0b197232296455c85b89630b9e186499a91590826450c25d819a8593045c2c080132436243400c81630116243400c85810af206340c587630ec20f2430b90e922265c8c164914b22ae456420985cf08760afc25a819b22850f26045890d00320634009818b0c224d84b914117921a006408b42ed896a452a164c32b058b0ab4141874905fa243400c818d0026062c874911302c65c8c04991570b424d8421d843522b2104c8a1914b092617b206dc141029a42ca045c90d003206340058013031642148748163022e5c8c01880db0e921d8c3b0915722b20a4424b85a10d721b7444d92490116104c21d93032285036e486818d0032062cb91811702c6444c87485810af2004c00e8619266a104c21a91432296036c02f85cf105e4a9c9bd83ff261e42dc259934d22b1031600c818f03164d7406242c3a1ba0b0c89381d11fb10b0e0ef81d31f5d06e694891ab2331065e1f0911f21e207447e74191839e44aa068d16d223e074c87840c18a62290a05ec91d27ee437c0ec90fc803302f40c8836f003203040c6818f072e0ef44108a3f2a7e0eb40dd899c80330304068818f031a1a0c1d8825f0026006406940bd817a28e2068c0d1032326e42ff83cb031a002c009818b0b36243209fc5510ad5034666980c1017a161c2bc818d0016004c0c581c501a204fc1e583c9118e098404286651c623cec49088f50c7a246a09fc0c107621ddc06080bd1372161c2c085790016063c009858b0322006444f81530fd6245443c8665032e059c49a8a2d147215e42c58703031618f48c990ff2b1a4242068ca3f017a071409f80c103720b0c16280d10592062c76885870b0215e42c587eb1122227c0cb870311fa27244e386d322090b2606083ad0316002c009801d010a04c47d2814521490b1606080bd027e2484481836f14e503460e2813f018206e40c6800b002606440c582c50592447c1f0932326b24b5447280d0859307142c08579031a002c009818b010a24747d986150ec6065c19288c92452051485842c5818206e42c08579031a002c009818b039e07440e982c5075a0b24042891d0c2a1d8c9aa819711923f9c9148f990596235a164c5810af2004c8b68fcf0c2a4d644728196858b074409f80c103720b0c0058013010a161c2c08579031a062c48e8e4f0c2a22440cb42c3818202f40c6800b00260d644bc8ee90586074451142c3831a063c4908a6b120506e6138813f818202f42c085790016004c1e583c904c205dc04289ed0c2a1ec46e6892111ea583448d40c18b0215e4005801305da04fc0dc83cb079203040e28177010a) (ReplayFast.packedGroup 6 0x1524640478b8e4602022cdc38d0b351dfeb2792908eb30ca4b47452983de0ec434182632b86187477586c30bc20b6c4d044ef86fa09dca58833c894b0c9c10243d5832a078c3a595072f16080a1e7c1032f090cf63ee88bd2bd2370c386811b003d05f613397dc82bf05f43b8815f147505f63f2833d0a5215443ac415f922205f4242854102be15741a19559079e1e3c37383d3143e324c46c43d38bde17fc26443cf8aba0d241a787ab2aaa18021a1c55d090a15043ba878b241e1be41a4834f0c02554c3d5415f82fa21bc2a08911067a154447e87e513261dfc54284ef13ea057c07b9687142e0d0ca88920f139e0e3418988df128d0d0e19e86311089057e3f288fd10de264c1b98541067a14a41e783d507a6057c3e787d11036208c1a18f231d365f5425297cd139d1dfe3f288fd02fa21bc4c9837312220cf4c1f898d139e03dc1cb877e85cf16cc1f8417d8fca0564173817d11fa0cf43f6881892230cf426e8a24921f0f7422c48fd867a153c3f2852907aa0f4caa588610ac523e61c1857e91eb1504062878a91e31bdc15b48eb9c1a1674328864711cf1ca438f802091c70c8cb4748df8a6602b41cb938691b31ddc3d58ed506920f861f0851f0c4e483a468c67b0a0d161639c8584909f0e54b5e47e5867a23643f284e9143921362e9868d90821852312c46705f1167e14790f90bb60e3c14784df053a18942cf40b78bfa180450f83b10bb61a32058c0b1016e0072420c5a70b4a266a3f2c8410fca54cc51d4845879e0f4c2928a2b29dd21062798a34903313a42798a4e8fdb13a426e8a59121229123f2c7e505ce05fc2798a41146a13744848a248fcb153c29387710eb30f541e993f30ac51c0e04c90f88c0b43e4a978647018a19fc649452b8a92121437e810b095512f633f828e8853259c167433d85ce28a217cc38f0a922574151804727ce0fe42d7899a85cf254421489bb05ce05dc520808b14760be419e8a2487a309843cb433d898a1c342aa877107aa0f441e98123097a213c40c853511b10b9e17c842905ce0cf44da84e113810cf63f2833d0a560be417387030c0a247c4ee470385f20b9c4af89e88c0b60fc3028535147518163b982f907aa0f4c2ab88190fba0e94ae98a248a57138c17c82e713c21d244af4451819e038a02ec39b0242017219ec42913750be621489bb02ee0be4228870311b214cc3ac8533079e0f541e980a908a6213442487d92b8e0cf42958557151514ae04587ec88a30be417384510c0a21044f7808b2a3227d431887730aae14aa420c533079e0f541e980a908a6213442487d92b8e0cf4420855709ea29fc0458a8490830f541e98533079e02a42298849109a1f64ae3833d058e24242ab89211515114617c82e711a2210422888eb09ea13ac473983f11bd11461e783d507a61dc42988451108a206c2ab88f109ea242447347edaa3218c43f687730aae14ac46c47ed879e0f4c4788a7b0a66532422887ed128d1c0e045844d0e0628ec46c8759879e0f4c3ac48d38706192c02d42f98ab20b9c0bb88d305ce24ac2b3855905ce016424288e301ee053490f845b0a3e0be478948e3926a13d40bb8559146a12141ea83d3121260fc4718a8b11e21dc447e91c10a6a4f12471d5f114761f3c8e088d891a7274c46984f509d628345008909090a60fc50b8a110e061dcc2ab83a52be224443e7814123812106318863b2a3223aa381c8f911d614cc50846db915a1f448e086db236d10a617389d909ea10a2230c559260110a6214846108e627ea214ca2f076a28d40bc81530852267c17389d900fe13842fb8a41072628940909529076201744ad45f78aae06e2214c2e713b2276c520839900fe5cdc4ad84291a7e0a4c49b843b12fd10a61e783d1104e210421485f7121d1186173844d08c211ea372c409081615c400283f488c3238c37292950ab61ddc22682e711ea054c29e892f090a147c49884610cfe49ec007801712c511863bb81530a7a156c242851f252a020464987ab051e1cbc1a484610216042408187030ae6112c0078963826248ec26547038e0625261fa981a926354bc87c86f90c8e1a8c2fe80808dcb0b9c37289d9123f13ac2708a4491eb247c46c46e5944a1b9451d87710a620e5c2aa812312211b9647186e511e9238e520896312622524497891f11c654cc53a82e709ea278a4b1c949125e532448f89370156236443783cf2a6643e43188a3508aa21343e097d712fd25261da82e702f227644978a41147613d42708a3506de2524afe9581037626924a4c77112fe155c188894892bf138427a8a5e92b3177c96e495587e60fc4002942492a30b9c27589d8929b14f40a985592a5e43e42d686470bfa020433f819b031e4a7404c844b28020a8a4a4c3d507a614c4a91890692631134498405d819e0174072493585ce2762302c3cf07a61812498c69505ce11ea497c2e7125727642758a1c9243135c4c945018762166a173c50112420b9c04589ba92431404173846f1242033c4fd895b123e0ec446c8925871e166a490c39713f6247c46c838f11de076c4cf491f879e0f4cb59853313110b9e1738a40923b05640bc42e785ce11bc4fd491baf9e2456b5a838f02f1240618f801a85cf11d417348f589c628d2173c8f50f2a0f3c1e88a2f05ce03644ad80d70cea419c215906291eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ac6ef405d8a72156c27d84c51f5211bc15e85d92b6e52a4993862d0c560174ae687cf127346a44ae405d81ae3ea405180a7014211b449c8ba9178a01745f149399f520eac3bb837f045a27f40469751009201d4adc8938894b2b7c0e68947094a256c13288bf12c6259c6db4963928e073456f895b117e0994b7f87cf0faa46a440184e50f2e258c1d481ef246e377a4adc95b1b39259e6dd959f2f8a33ec3cb8cac92b702a41bd8535121e2dbc03e89bc894b36744a381cd15be129432296ff0f9e1f548d4880312b6258e5fd86372de1256e45f817d09cb377cb798d02894b3674b7f87cf0faa46a4401895f094a05f44ad893509ca31c20bec37f02f912962528d1d18e20e74b0d495f8ab63ea44aec90f18b2340c1d0961892b72ea41448c1692a318ec22b494795be3674bbb8dd8927702aca93493784ce534a49ac1eb127524c60bc892f839a05dc6a2492b80fa5cd2487c0cf18b123f6bb88daa91c73eac6d5405d80fe017246fc26311d122d61c98c2e90b70e5463846a58c8602ac45988b51092216c3528456919f02ecb62445387be114a11ed6cb047923264368ade8eb309843ac486d9bb258345fd463796de065465a45cb84ce289a0e6c1cd02fd154e0f78263246d13be1839640868f057c1bc83a50a4e158c93b885f10c2468c45695e92ece1e1c35c85c50b3218dc4364337a352468c91b87af03ea53fc00e42c184ee52c2109c32309dd07366eb81cd2b0a05ec1a382c11bba084c19b82611bb215442b58bfa866f154429388c902324f7c2b18861115a0cdc2e585510a4e158c43187c910c222b42b5877707520e04bb681ef238a0d9c13f855300fa039c07280a30192243a2a9cb8b10ba2c8219bc7771a061544293856310c222b442f91a90ad60e0419188cf03de1e84064855302ea18c431d83372c3a1e146db86d3195923262a8852707520e0451397dd1bb215ac2b1885f10c246a4456929119062f141ba81ef13f2540c67d45cb9a322174b478c828427154429383a90702385c2b58563182e217c43181ef04c246a43e492911a3a2e3c03e80e501ce0324051845923c208941ee827f04250b06160858f18b10b06637855105810d1e0bd8381039a172cac28ddd04ca0d1ca6988c912425494281850d2b861a0c1d482650e461c743b0965d06c61ad4aac84e91b952326ae1826529a61a0c3bb97dd13e6491c96b81ef03ea034c0028061034e1dc62798b8b18263334379c07d032a3e721a3c5510ee20ea41328b8f119234741ce812125220c243ef87e3102a13cc27484f11c3637ec6c586450c2233441ba827510a60d1c166870d03d206c43b282570de61b8c16248c984ca0e04bee84f31c351c9e4718cd08b9707340bd8ddd0b960f2c1e284f318b2172c13388c90e4e376a464c135019e29243b880d71bbe340cb8b8121206240d40d98afd06f224aa393cddf25ce1c9c354876c8b9713cc1c08c591bb65f7409a80cf01ae4f3481942c1971a081606783a125d907366eb82050582172c13081ef0752377491b885f0399172e2e581cd10be46a4272c28918b1073629381cc858308140bd8267058207bc1d488e909ca48dc42f88c91b39139613388e9075207bc6dc923710be1a42160c20502f63774293854f05821f0c252c2892de630ba160c26707025f7449042059bae0b0446f820507963774252854f11f912961d285270a9e304457e807d229e158c93b870d10be218c8d487fb1b865bcc08d8bc528520bdc5dc81b106ea0c540f2869709c908162a782c11bba149c46f84a50ad608142798e12840b153c2b582051a2e04d409090b6840b153c2938327040a4822252c54f0ac6217c8d496f3178a129446748df8a9e172c46f88fd8ad6376246fcba92e6e30422e5cc6f2e6e3852160c17b0b960f2c1e2826511fa237c498893506f224bc1608b11061230ba160c7730512033c0f591a705821c3427888f719dd24be4978b11062a309cac084e918c924d61d2854f17522bf406792ec92632e3418a8309199e346cac084e91bf123f613283c5079624c447e976d06f23164497813509e64304499c1211a3124c613283c5079623f449883791266033c49791a7026a1c3427890c111ee4ef2499cb1100fa3f3c04686110eda1dbc38686c92bd247a4499493197522bf4067807d234e41847e7870d11ee4e3247ecc6f171a033c03e974a8b9705ec2e588fd05fa0e04b8c492189e6376a47ec38111fa237ebb688df12420de4279877318da346414480cf125707ac16048df85fa0e9c495837911be24be1d287730512033c0f591a70e1a5da2495c3a505fa386460a8c6f063207ac14480cf2eb2333a47ed7dd026a051c85b484ba2ae557c87445cb82f60e042e5884b11fa233c2798b8b00fa2e2c3cb8fc1199a502c3cf49219c32567c68d484bafba191409a90b7109604846418b35123f065403e90e91223502c7e0484b978a30540908527124d172e0bd85cb11be05ec2e5884b11fb04d485b812109e63462425c17b0b965db41d381eb07461dcc3cb8289019e1f743f091a720b6202438691b9046e06c417d82731096608c1bc8cce91bf13cc63648cf89e6304a2e5c3812fba04d489d90b70652566409a90b702422f1459a8c83019e01f40ca905b1f82172c87448458d663d7a40dc19513ad206600f973308c51fb616d88ce8fcb) (ReplayFast.packedGroup 6 0x5fc19f8079076e377c1cb838f0a7615bc6ed88af063e208441188272352468c4ae84db0ffe203c3fd8bfb0cde0414bd78dc32bd22a04064811b0e1a5e4c8f381b1037e07041f1850707aa32d22b7d80303c90ede23795331ada13ac6e5433f83ca0e3c03c817f0a02600c066c0d7121e58c203ccdd902f2367419f80cd1a8a377c6ed8397144201e219fc1e5071e3514066817f0a0254bc47790f901ae243c82d9835054625943619060819b37640f2817f1a8a15bc0668d9d09ae1f0c3388341067e0e645758cd12d6603e418887d50fa6200c40882093076305c36494ce819b07940bf8d450ade276c1db8cfb072603321dbc17f03ca35142b785810a761fdc4ed84d70f8619cc4ed87c30af20edc41187d12d662b7a339c34107262b145e296b32d1208222c0c5811b3a1c6c338d6bd15bd16064ed84d70dae1f0c2bc85808adf35140f2817f071e15bc28090f90c6254cca9786e10dda1b240a984d70eea0e5c6ef8dcb196a155c07e836906220a4c49788b9235e2ce44108823075a19bc064811b2346203caf4983b0e1a09cc8f381c110f115be48780d70add16061db8939104115e61838311190515be137905a8a5f06fc8f340cd89ae32b456c836d1bee03e4188852f076e36a441186ef0fa2533c1d9815a814b033c0ed40798aae0c7caeb97af1042209c06680cb2352468c3e487bd1b861e74af485eb023a19cc338870f0ade1c9c03c80a501cd141e1c782770af2063c2c08e6b05450f2634185072a4a140cae187230e3a0f240cd97c887930f24b2648afac220efc18f8c1291330c7c48948858d2213cc6db486d81fa0c44400485b816a00723e1c36d06d22aea26fc7f707620e3c0a987752db6137ca9790f90dc21bb425084af10f24b9cae082812dd20a8a26fc38f2a5e5f2c26f86e10f851fde8d285ed2b0e1f0e25787232c99122638e84ae879f12241e74209815618fc10446398cba193401045eb8bd618e434f41298ed21dbc09480028f6f2d2493a471b8732216a36bc395116918de31b8bfa8c831c9c2b746358a4e158c903887085a35d44236423b836608ec168866f0e1a1fda2fcd04b20c217e40ea843d1ee1025e0f080968bf3418482581d720d9085e106821706cd10a6ba996fe87670ecc05580a915510ece5f980a715b10af62a887c3149108f607c8373073d07a60f4816f0e1a1f848d4808110122084337823c83d30e5c183812102de1f843ef91a910122054410842883b70e5c0ed41e583ca37720afc557072e0304298836f14864ba41de86410c6a20848d194df2a1a171435c815e83cb1edc1d982bd00ba073444c839717f6584441088272352468c3fd8ddf09b619bc36b8ddb063e07a46ec855702e636ac27295e90236032438691e716de06c403e81e50bf211c46b641e9872e584441088230fa2583c56f88ad0ffe0ed434a888512ba22bc1d681e904e23c0236bc6d708e6376236bc749072e584441084db10461f44b078adf1bbe22b48d1863d110a19c4339895d0aae06e4af48a212552560435c8cb50e361b5c436489986de2fecb2488230fa22264b078ade913322fc6ec836f17f6592441188ad11321ffc1d88777126222140f488af9bb6250465a41e982a60e1cb17827706ce028c0f488ae92630dbc5fd9649104622b431e89313065226645f89db1bb218f44a348858c7a372c42ac52d30651ede1d987b700b9057e33b888502bd1d0e18f83111999136e8d1950d1bbd0ece0e6805d057a215426d83b3113d1b7636e88990e8523263bc926087670e5c1b788df077a209c3fd88212346257c1d6821503de37644648ddf16de54fca86807d036209240df9793031a0c6c0f28dcb0a5a0eca4afc39706de0ef4410895da352139226dc3b502f20ec42ad877703de054c1c580bb042a0d9c076895d14d209fc4af84af09b5257e29c865f045a16d402285b7022a5aa425344db930e136a4aec95b0c62251a4adc3b10eee07bc1504947872e290c498c4f9125f06e468142a1842a02ec1c58153054208b42ba965110af01140d642a182a60e2c05d821506ce0a84116485580ba073415e885504c6215c1cb81ef06de0ef441088c9a35213946ef83ad246d21b642c874290af22fc42ac39706de0ef441188ad1bb2540c6ce42bd857a01740e68c5910aa20ec6ef485588de21546b684f51bb5215692c88212352257a15ec1cd00ba0af43dbcd9d2c2e2fea0afc15f10a915be0af856e8f67057c99b474382be215a393c15f0f6d12960af87b2857b0ed448e84a501ae316492c882123522b7c067895d057a0ebca3a83af0eee496441081530716376c0678805063e41840f492d68d870c7c1838d188c5b0c1cad244a598b2496441091a912ba276c48782bc89330dbc067969080bb07344978931094a11cc02e42b981ae243c82d405d839a129456f805d08de0ae424c84fb098a1a1c464805907520dfc185826103de18b477f92d68c5b01643a186c313091266464837f04c247b43ee84e5047e386cbe28726857311bc15c88c9047e377a15cc55b251e13ec25784c500aa52a4316849907de1dbc1e5808d05725c045aa462d90da372c3ac97e31969184e046970080bb129456f81cd00ba035c316846f098a13ecadb85730bb2035ca548613121e41a4836905b0796592c20d8d8680bb017406b862d81b204144879070857b)) (q (ReplayFast.packedGroup 6 0x216e9e3921506fe158412092290b12259c42d45898b121db421884ce92df5d3c9a845b1845616c4112496b8ac211f21ecc7690eda169c384857d07b25a144d34969832e5eec7d34967af1e53f40cb8001285d259694e97a292c706fc09784b08d8b145c36283668143007426f80a092bf15442b1885f23524a44616495d89161b144a5d6a50041216e274885a928f23442fe80210cfe287a49cc27501f2604a469c57711a524c61209228925f12149f0492b8aba549205cc38501712486097812d0165183637a860b0edd0fb697c80c68347068c30683ec922f17f450f4915890a13240389300921f13cc6e348d38e4a1d9430888d287d7068c37a860f07d523d639c82f68b0b15742c248d3890a15743928dad143e472c26448cd819e30ea2c0c7290b0122e6a2c82288a0b0e34282848b0f1e136c90748b59ab21a2a117c1d3045d14460aa966c81671444059801c915f5164a6b822c8d171ddc0f7868a913b0e5c89e48858aa249a242dcb0f0b1e2e0a3e1c0cf18ad1d0e326945f13351c763e1871d0e8633a2425c4e918d12006adb87aa8f871c743e147f7825e04b400e47c3863e0c446444771860e34223a1c31918fd1cfe5a5830d16591c9e2a487290bd9157e2af932285030a042be88348d270e2c0a983672d4a07bc34947238a0a509a38ec30d11391c6e1ad96068e1f09dc17d458984161da49d4858908d91bf632f864f00411bce08b843e8a23144400e42d1a9720b4236bd7b92ea210fa04bc09711ad012e046804a8d871d94156876c8d7f5a94331468780025caa240c56109011a1692d8039087d19ce304860f004119c627884e91b01196686081451f9d18de24584cc8c2b5d44a1584a68b13196423f45838a4e148c6e94581890a15dc47383ef30a1144628893a68af348bca39861c8adf168c110455f816a154e01c82a28a0f045400e80af0545005e00b848d290d139646f891689bf02bc42d44db8cba1c1a1eac52307a911ae27984e91ba110d61d68552883309f446244178896160c2bd873e87c707bc131822487ab14946d943b783660b3215cc2d9038209e616d8a54848b10e4253417580da0072082c561013605ea066c2d911920b1412b409b83ca01ac04d952f0a92544464097cf02ee0e0c08291c72dd204cc0ba82652e32279c09c8245019a008c6648b870de6303a066d51107065c644f38265190203343cb8770819b0cc443780cc848b54bc2a4951107065c644f38265190260fcb6d98410ec611ac13c8cc9170e303cb348244820b079404d806b0a92544432386512a5e3204be7817707060a8ca96817504ca5c6415682b906620edc0828cc9170e303c19b8db4820b09941d4855102090cde0ca80ab200d04168fc810509e6040c084885f066e386a1dbc4352b850ae60f2806b013654bc151838302ea5c6415682fd04ca1524640952d2f9e4f9c07b8177307e0f24c2087632f1e09e47088b871256345213cc58921c64d7c20c843f2ee909060088005022905d615c806b03ca026c2a486b12a21026e0f2806b0a92544404d82a302ee58f2076c13d2115026e035817703ca15240a9877502ca05d413c80ed038a5444a9785ad01360cfc8fc901927be5db424f80ab048212845b18db70c2a542a04dc06b02ee05940ba827901da0f2c0f285492a220f54a97809b093e054c3ba855f076e147a120c45d3019026e03581e50a92544474f82612a5e16b41d4815307061dd4aa0978f28e21c1c46986bf146e090404d43d5ac5e03321dbc45d08f903b613c806b02ea0ea40b2817703ca15240a98383307e5b6ca9786c9067e5e3c07683cd0ec645444258fc103be1622076c6e12a2216b41c19469307e0ea43ba83cb076e192c00580ed2b820d9c04dd2050136065caf58b3506062c82076c2a70592070407682f707b604521dbc5ad09421cdc43c80ed301d0cfe13081ef12a509e6035817503ca09e40bb8921038909e62a484de82eb05d406b890f03ca600c135905a82eb01ac0bb847c820b22142b185251b7503368fc82791c1d01ae0f2806b122a05e40f2817f00d653241c790f92a5e18c43238d45020a05d4066431d86262002066c6c9063a1d0c066857f072e377c5fd95df104246a48d184db0cde13946d58dc32bd20324487811b0e1a5f4218ec6fd1b9613b46ed41e38382252a0bac1e502fe01ac45f890f01ae0e3c47781051a8a43e40ba8743065e1ac4826417583ca05fc03588bf121e035c1c788ef0ab643e4323952f0dfa063c17c867f0f4a177c2e9817f026a11d43589033209e414c8288417277904166a2817f00d60794a9984d72a5e1b2487c8631299203361cb8bfb196a0c44aef8d9d1b96208c055807981fa5392035cdd91a8a01e40bf81e5067e01ac1cb9803020a0edc56f836d1bb62fec05380cd1bbe0ef451e8dcb1042208c41384f92352468c26d87d10ff605d40b994df0cde056c064811b0e1a1c5454080f71a060eb48f381c103620f8c13880c50bea0c7491b81e306b60d340c982bb0c6d0ede0f284d70f862b7c0f28bfb019a372cab7834d069238341cb8ddf077a20844f89236819b0e5c466406b867e351403c817f03ca156cc018adf019a0edca8f86870cde1a1467988f500d6209a1dbcd45067e01e40f2980315be33cc41187d117f657746e54105820a036406b890f04da415a19fcd4503ca) (q (ReplayFast.packedGroup 6 0x53e4b1d429ba8624e2416f84ce848b077c87442398806182411c424389be0594a8a42398e5217920b4d24b2bda089a036d3c702d2098477f837f07520c2c11c81ef048a1584121817b05360cc415c8245278e05a4185823906fe09841d48eff03de090c2b0817b05360cc4150854b0d020b1416d85b114aa49d496b806d00d2133a14dc30b075209840f7837f2bf6097414d82c51dd60f8a150c30b08b21a041d4826103de0dfc12183dd05b60cc452a963684872324b28833084734f1c0b4830b04c207bc1bf856112d608360bd81a3842a02ec287416981ae05a41068561278e091411c824330060dfc0bd85470176246403282a1079a0d541d583a712a61424b4b85f90b06068a150c239278e0dfc2b08169041a05ec2a3891900ca085401c8243087a600c150978f2d2e1424a2d88e885430aa447485088487023411c41a3834626c211cc0d7041a05a42b082432d9d08362b0817b278e05a4c01824504720a841e5850906fe054c2a38215078a2464032820d0ad20342106c20d0d0e51a4b4b978e854305a49e382670ac2091411c80d707960a8406c8987300614241bf83c52b0a05ec10a8591286211acb4b820f0de6248490a4591812e216c0cb42a184ce1ddc2ae83ab252a1ea43d585912b6e05ec0f982a081db03b48604239a78e099c2b0847e8347257c2a782390ac6217c8d19493185905a69e381a30ac205ec1228169011a25ac3f28439135e150cb2f4169848a4f1c4cf81a30f2e035c2b0817b1dfe5b3c23e816502d21f944c78693242a1802349d6cf289a55244d74601812e237405e41a38dc615840bd899f1dfe4f1c0d1824506fe25ac3f28601087a10cc4c786b50ca65eb434983a7079a1774267812f26462464107852110951a4e198963901a118062b0817b278e267c371896b0fca035c122837f2d9e18041d3897d12fe0f3420280752712133a300c98f066248544b445dd8e661cec4a542d780ca499a169c0cf18bd068e06b81a284bb23841bf8cf48347267c9e3837f0ac2068c94a83a702f603641e6825d13021a8c4708991099e1cec16b869284bb068c94a80d9278e15841bf899f02f60e9c1e684790d462384b67897d12fe101403a85dd05a61a4a0d1c245034626d412e89812dfa133a12ec56102f609149e3899f1dfe09743f29701131d068e9e38245133e3bfc12e837f0ac215741d594d30f5219fc33d860106621cbc16d971b08f2068c4d7425d86fe03643bb83ab079a097419881f32e0d26e61d58600936b47ac2ec930693630af462f49afa442212a46ec3c311b926ae1d388c8934f3ee406e9012934b414c7dd80dd2029267e9e3826712d5097606c95b704b91fb60df87ed13090f761d4826106fe116450383dd037e25f22c6c261140e06fc2c6498d838226324cec4f31b89265e9488cf68fdb09fc0e087ec909713cc425498f920a263a4a5c2d712951bce26785e127aa1bca4c9c7771405212e15e884a931f13cc4c74991a6765064991498f857a2c5a4c6c73b05ed021e242898d1312021a4c6c03d007212a24c4c06300ce52ca4bfc12f12f924c649882a292fb05ec4b9c4df02ca25be09689c291ef4be45a488f692cf033c630495f819e318a4aec83d099908aebde822a8d8b0d9c3628d59099923debf4813091d3444c8a881d321d10fae3b683eb0edd091612293ce91af1ca402a8616919f14644ae4191807a5d22068c0d10322075c0ee90de812f235c04b8fcf03b2447a42dc839041a1a1a0cfc3e7033d06460c890fc907b511426447ef84c207bc1bf94bb14d91c9e8dd814f1079198e2b8909e8b97146436245818aea15f430b455fa876133a284c905057a2c32240c1550fdd0f6628f86270cc50cfe5a4934e848b4f1c122983f300654bc2a482f921f21c9c37085ed0c9a0cfc3398403087e157c267433f848a600cb9f8480848b4f1c1ec826702fa160430882450c8a172c8cb885b0a121d942678723067e101493a485b875207bc1bf8a6d044e02d44b7927500da1b5a2e5c3a903de099c1bf963b08b20014ba784050dae5a62122d3c707b21604238817d048a57f442d4245a78e0f642c0861104ce0dfc12283cd11ee1dbc1aa85092e5909169e383d901ae1604238861104ce05f490a885b0a86083c12288cf0dae438c48285ca919f083c2a18485080a100c21584a7095215dc08180a0848b1214991808500ce133c3af824490b748842e5c2bd12bd08e61d182388b034f1c1ec82670ac216042e58355303a11e22c0d3c707b2099c1bf8581079a0d54c0e86e38ac211e22c0d3c707b2099c2b0858108f2083c2a180bb042a233c1689469136e61622c0d3c707b2099c2b0858111d211e22dad2ff14b5160627484f12ee615441028c4687d716d447340a183e6007422480a087b34f1c1ec83290d8e1d64484856112d603644c3847f07d616022c4c8e70ed9160647386730ed90f669e3837f12d602ec10a83d903de0984185850f844a16c444043d9a78e0dfc1ec97dd12d6035c10a8547017615842c4820f020602cc48480d9130e160448a850f2ff2197c1bf921505a208941ad847f2f6a101477186730bc9162606b978f2d9d0f669e3896b01ae08542a380bb0ac20f2c1e286e30e5a16241ec820f12411b8e9e3896b078a0f2c48480d9130e08542a380bb02a6158442d85810ed21db4371867308fd) (ReplayFast.packedGroup 6 0x3182076c3e701d91b7e36f940b1f4d272e0cb9481012d2726208876c938f300ca9e8ae48e431c84bdb49c589d2373a4e1c1fb22a653d43cf46b5a9ea520435a49c183b240ea4dfc3970a6a5f6a4ddc34b277526d64da89bb03ae07847d749bba24e07547ec49b5a2d23f240ec9116936313ac2708df4935f011c1fa49ab80e204ca4cfd46f26ae1c2240ec531103925f64be8d831c1d04de09b87049337001408746f98cba1be44cd499d80b6178412c496992d248ea473c6470ca2066c4738524908321049574997890a264a4c8cc5b03662dc24c7cc791a4a06cc5cb47fb890a28c20f3c7fb03cd260600880052d3925fe0fb91f492fb13842718d8c9017202c96f48d182e646a4410961089ff208427f93a28a070c448e8829280830e3c2a494eb0081016e46895c32a4a140c02d4869899e1c8c2ff920e8f5f12143d74817895e547a0c4c38d068619342bf4187830e062440b47b790d252f23d0c6d5063909e61338eff03de0ea41bf83e313561edc77587a10d0209e24a6c53709551e364be84088f1719fc3c546058c0a2532317c7190c5d0cce22c8eeb06650ede1bf83b684bb07bc1d4826706fe320432b878d0a160974b96493585125b6449a47e7afe25f5a14fc0532a3216b41c1853b0eea0ea413081ef06163bfc4628a3702ee0a7c3f387b7066757243f74171866a05c4199497d93a225a24b5c7b50a0d10660f783ad083125a62ed922f04b125462d582ba921b1b24486494b82a60e2c34549398e4a020249bc11b08c1073626e81cc85231684148491f89ba079247cc0f901f632aa378d6d10de12376318952691a7029c5e0486383ea00723d5d83f03c90b0619282c08e170dfc49b439b84ea0e6a378c3890de2574419282772ef91a9619193f08b3b137406681048a531f940bd43b78a521a2a1cdc39b076d148e2408114876f0c241db42ff89ba026a157ce0d0b3a194432382a6825b1db417a82f30c0e5a12083c72d075a054c1c3832505fe09dc363870b12c64c74010812d09a231cc083801d056a07d415744ef872e13ba066c561019a05fa1eac36b140903364b583d50d4a09940368645125603342918cb117ee247c5b545238ac21a941ea826509ce033443185230a4e1eaa431c54f0ac6217c8d4929119f11a9606686a48f5f1504aac8342874718fc1b58ff706820e8a324c5af0b666052292c48b2b150a561b88cc504ea0654386982f0529139e93297dc819b15840bf85510a4a158c43187bd019a15741ea84e70c9218fc635869a8c9301b406692950c911a4623e817a8c931544292856310be46a49488bc289cf1574a9285250aa2139c2b14635921205fa273d29511a503364b585250aa2158c06693cf07aa15840bf855110be46a494888630f9201b413283812fba139c14e87290c6a2f34afc8b3e8c6b468c8d48dc30f5e046cb5744e7a34646a42a886351b8657a43d7811b0e1a5aba066c6490ac203340bf4171875a4af2066d3cf10be46a42a8929107aa1a4446e8d0d0a925444323865107025c643ba82650752154442f91a902a603341ad81711be2139c6ea417184ca0ea447c894b0d021cec17d8259023605c246ec5492a22191c1c0971904ca217c8d491a30f5e252c235469187aa099442f91a90aa24a4443187c910c222b49e7806d0a4a1a4431a879711ba2544610469187aa099442f91a90aa24a4443088ad234601b46e18dab0f5e57a408d870d12721c8c34880c902360e043cb81bf12325b3c91a81a092730f5442f8265075248dc0fa91a32bd21c348d487af1b86046cb5781bf1271254e9ac8a6692a357e45d046359a5618d45e6469189e61a424a5c86f11f2070419849398702150c0c6896f02da00740219548921f02ac55048eb8386096215cc00105711a4634888711a4d1c2e19294288be317c418a870a91bb21c460f885d1779234e42f91a92522341a324c55129dd14862798de887c707bc1f18eff0b62000406643a3abea02b4bb5425187461dcc128447d8a9219221eac47d18a60af4293847d278e234c46e83d50a4223ac324890e91d7149c4ce47ab8f56369246ed7371b41234e9e3847d057a149c2918d9b1b4a23ac43780d71b4632a4067831920b60f2c83043d592120f54c1f8dc88f5760fc6cd46a589e6368a348c4f309d2302a23ec06d08fa14949e387ab11ba24243488c7d11a61a945d7469188fa01b43d5869110c222b45d3887118c123763d588db89e6317a46bc4f11b31234e63e8871175d216e2a884f1132d212e329964481db03b47e747ed80de04c2399c63b0c7e2f2a23ec7330a4a01b49e790f908fa153c2b188630f921eac5d395f916191eae29282bc88fb035c2b0895f08fa1ac482d4751815202ac54f4733a78e19242a493ce83470e2c0d14505890a141238dc53112a10a6e14d92148de7235c30d468786e624e2157c2af0d0d1b8e1c2871a80bb1df402e469386b6236a172c2e51b7918060368104885f10bc9d8458b84c25a3a17fc3ad0b1508ce17f82328bf30e5c59c459191c258da2b4c4210ea10e4e1ca83931855154e2a9828e831f0e240c7878e8aa712f433d88d280370c1c00d450f974e31843dc8ab08a130dac95543dd8cea351a1e6c393072a30d20d7c6c70dea0082020c1af008a01041514037806e154a106c26106fe0ea41e681ef04190ae60f787ec8543)))) (q (q (ReplayFast.packedGroup 6 0x342c6018d750fba0c0c13a8371101e04fa199c4f109e616746848c0109ca35ca17fd741027d0af615c859d278e137404d860109e20e0402e80cd05fe60fc0588c031aea0af45bb42ffa78e167426e809b0c0213c4279805d019a0e040588c011ae62dd415ec80d2f0e5a5c07b88e68163468c8d485471b56370ca8695e90192046c337870d2f2614bc0c6896f01610ae69e3859d09ba180427480970572374c2a380412a2218c46808bf916da206c1e589c28573137404d860109e213a423580cd278e0c9c4b183810b3a151c04b89190d8e0c9c00586770382272c5a9425389d22fe209fd78704a65a5a02ec06d0b3a033415c877d00ba4f1c1c0826507ce5f742a884710666217c8d4885a80bb4f1c15c837509d2149c03682bd00ba180409f85510ac6218445687850d920fa4036859d2d2e5c8209fc06d1c0a04fc60642bd812e01b42ce80cd0a9a0bfc15e83e98ad637b215ec06d18090ae69e3806d057a0ae46958275060601b42ce85470fae13a43ee8e0b101e13c46cc84dd07d2180404d954918425a5c07b8371198d0ae62ce80cd04521484c1f8097008201b42748b851a260ae4606452189ba026c066806d0b3a08a427484f109e6365c60f8e091a521396b4b978706e20c0c13a87d70d92605a15ec2bd00da167426e809b07ce60fc19386770ce10f9e03684f31be10bfe1c581ef042a02ec13082250b62215a15cc81b07961e7a114c0bb09ca1984536420d83de0eb446482c504c607bc1d688c90c3a070415c82db044d03369e782ff041a1a54066880b045231845d38957068d08a611480cd85fe083426e809b019a11c42c784f11ae90cce03685630a4e235a15ec06d1be508361068c5d057a0e9410684dd0c020bfc1f3888512ce04fc5d342ff85fe08349e3983f11b50bfe10689ce857b0834114c06d18c5083615e8551040a24b20f8c12300d501b603693c6820b04fc5da406d820a16740368561041a27340f8822909e604fc600422989e637ba0f8c1f10a4107360f78261066504162b081050b3901b62ce806d0ac204160bd85450aba0bfa036c9cd00da0734082858f09e6336a036c22900da247a114c9cd0c4507c60f88909045216720f8c1f110174f3c03682fe83e34f3c0f8892b05fd07c69e780970c46073417f95090cde07c45da4623a79e0eac17f92952a12157433787a90e1a13cc2a886230efe30ca311c55103e21dfc5e4412b825608ea2dcc4b91f0e42840ec909884535f3c48f41f19492033c1d0880a817f089c11485b903e2010c23380be8347068c311461d84c61872473c6c906e2065418a82988cfb54a41a9852506921c9414788690e461bb43c743eb8cfa0faa25ec4bd2a520d4c1a4852511ce37f44a3490595462ad40ca8a928d271a4c55548e587ba353246cd7e51ac11816657860491a713c44d842178002085a1b1c39706c522261c197188833055420c45258e3e14921e9c1cd185104161418104868f155c1a3435b87a6483a150c35b05411a1647281128bbb1a1408a42dd85ba177200bc155002d205e46c87a48ea716843a942918ef228da018c031052119de1c1800b2f964a0c32586090b111926be7864907e1188e4878ac084070c5c0ca82028887188c33b844311110d8e1d283a11881096e12d81c106c51a4e55f819515390d36604834d0d251e665e8863b17b11c3e2ef9376831f0a8c34991c724e905b62a490f90c8e063a058c0b102d91a4e341899d2c99191635890f884974d7c12588348b0701a4bbf453fab92097a0d1c0a911a5025e2b0817f012e0a0c082859d0ac2162c13081a302f514368e382a2812f025c2ce447f83821c3a04bd3c7012e0a0c0828645279e137427984f1013611ac08597871ae5025e9e782ff279e11fc04b8283020a57f408389c50a1a149c08c813f178514362c181191a15121e3eb8d0a88ff16745748097812e167213dd35f2e26092e2f084ce848b009c0ce409788d60a0c082856102fe05ecac2837d2c5e042c687886f048a0f2ca36835f04ee09ec23f87990136092c4828097090e0232125c24b128911fe2b0817b08d658bc687810b02fe0df41418105048a0f2ca3682770d2621bc23f81350ac205ec04d817f07960ea448280ed272a229412f91f127ba5034068447f8ac211fa243c3e92f0a12b428684870dfe205a122c56108d605ec08582ff0a7e1214bc39647011a186c1228b5a8f3314fc242855d13265fd422286ff0dd617f42578798920b2414091892716652786091809a93bf1c4c59f49dda63a13420d1c1ef034527668c8918109764332122d151048a3f02431c8632c75275e0fb825a91d71a044754097812e507c0cb42ed85da45623b8c31f0ee1274e2ba85710e8d041626e8104938f60740bd412da16e0f2c8604105825a0412306d5dd180904b69e381cd13a6073409680cd2f9e01b42a896930fba1f4415e852709e2271c6ba810b2f0d04b60e680cd01ae01b42b080cf08d60ca4830860d02f6343c09692150356412c82181cf09d22db24e9c9d30ac205ec4eb95fd0b060af24ebc0cd0ac211ac085847faf0e11fa4e9c56102f614ac0668ae908d51b1e2748dd28c170c94bef41af8d8e1c9425e828f0cf606bc010860b0ec9073661288db0ac2167457481cd0ac205ecafe89cf89d2315a096c329074e09dc396812c939b242448f43e78a4e) (ReplayFast.packedGroup 6 0x48467584ff0465144e1bc966e8977163c13281c488db0ea41be827713ba0ad21e0c0e70782056a1a7c751014e2aba17fca1b029e05347b941b3a24a42c425d9130812b2d940538ada81133bfc130826526d647f4124826104ca0bfc1d4824d0a92022404a834f02a60d740348981165e17b427d89d30e821bdcb354095869e0d740d980052bb2254c9ea8e328113025428e834f02a6144c285835d24ba1eb42a680890c6206cc00289531c62503c236807d1c76389c18481a2836722940d9454d82aa5d942a68095869e054c1ae80948a9b15347328563014e054c5488eb91531158e57a8eb915f915360a98b07153a396459f4549ab6a144c28c8ef109950bfe132826104920d740ab83a905fe4dac8ec82f0866f55ec78942ff84ca09849b5815502a647f4ae4919700c2043c0764295ab4238da0d9ce31283e38ca062c03700465ac409c82a3022a01041c08549123222940d981c5241e1e3c32380c511d61cd449683d3066e16c20d9c54907020714358920e8363348c4c792910fbe20543ee880f060604841ce8549036260fc0e2813f053a1e9430382950c4906c613a8121073a0c0c94887df102a0b343ee880f0ffe1dfc17f833100fa06cca7d80f7036215ac44481c483630a8c05182ff036224f43a6894704060ea4444854504c2153449e80968a9b15342b196ef2e6e15aa4c7c27502420e7418192910fba203c07e94fb00fa0dc62a48381027e1e3c364829706e21b524bec4f9297d25ee331959c92f310f4359847a88ff0eb439d847e92df09dc3cb83a706461cec17981c104d5017602e897c92c701744c8494780ba263a443c05d110d251602e966892770174660493780ba6092496c05d1755249e02e8d9e923f01746df44f780ba13da487c05d1861241602e8ac691cf017464248db80ba33f246bc05d19e1223602e8d20910b0174692486180ba319a42fc05d1a69216e02e8bba9037017466a480d80ba3362405c05d178d1f9e02e8bfc8faf01745fa47a580ba301a3cfc05d18351e1602e8b228e6b017458946d580ba2bfa363c05d17291a6602e8aee8cef017455e467180ba2bb2330c05d172d189602e8b7c8c4701745ab460180ba2e4a2f6c05d16e116c602e8c548b3b0174559458f80ba316a2b5c05d18e9158e02e8e1c8ac3017465b455180ba378a2a7c05d1b1d153602e8e228a8f017463c454580ba3072297c05d1add14b602e8d8c8a4f0174650452180ba312a279c05d17c90e7e1bb839e83d30c1c0908397019e07a2274c3a50aae1b6c45e87dd2bd205cc386893689cb139427481d3217612dc8af44f19dd23cd40e9897889d3445425b90a889cb4fe4876448980c25952106c6531dfe08321e6c1ef2ffe47820eac6fd12b5071e39a9272835316949cb412b8ef21dec01040a593b6182430783e9038e11bc30880a50256135c243808b079a09c406181a9087a233406b903d1fe255d42448904825704ac27280a513b6182430783e9038e11bc2ad86110bce075427d8177121219bc0f28c5318c213a4476863b15625bfc3ea87bd0d3113a6ac187dd0fa25bfc55841d581ae18441378b09119a30e461e8c3f208a18ec82a843d2b1e3da43d281d50ec24132095c4e909ca02944ed86090c1e0fa40e3846f0c22033c06b84f1121207942aa95830fc21f7c404881502562d844658a9689e3033c137904503662d12274c0a50c1e0fa4308817704de10f406b88cd1ed201f45a244e5814a276c272817719c91396307861109d20fa44ed84e5185913a64ed8d0689cb11bc4ed8cf91586342c31d94f689bb122454780ab152912260539590879b156c243952f1bc21d743d240a5814a183c1f48611076a09bc1e688ed20b50f3630783e901ad0e4e0a290b6814b183c1f48611076a09bc05283cd087a035cb6740a58c1e0fa430883b504de0e4c80c848901490e4e30783e90c220ed41378393091310f4b80439388de18242f38393152a02ac2448a8e814b1844237860f07d20e4c05283b504de18242f383cd152a030c244c487111a2a6a1e6c165210a10f40a58fc0814b276c68380a516290e4e30783e90c220ed413789db08de1824244839316ce213c58a439382b24064061848707265af4bbb83cc87270db45b483932cfe5732244c46f01522d821f4c3e908d5121e29d85ec88d70ec4a3a43e9891254821f3c34928250f76312843e868f01746508d8d19e21f9c6c8433386662e0c3698b1e86671b4436a8b2885ff01745c98b970e2a2cda115c6a104550af602e8de4827f017409f41c580ba071215cc52d2fb5094e055863f040d04fe65181c480470174011411980ba3412082c3952b4a588a066c3711275025e02e8de680db0f7461d405da79e03342ce810511be1a5402e8097046201b408c8bb512f60d1a036c05d012e01b465f41058232017404b84dd0c02041465c41198232017404b8cbd278e60fc02e809709e632ea08cc09700ba13a4659405d99a64f1c066805d04ca1674238808d09e202c6b808b5080bb1374300859d013613c409f837500ba153c05882530232341c6b8830304ea0ae208cc5270ad604645e1425380ba04fc26e860104a502c69e384dd0c02167404d813f0a4e0e0402e854f019a094c058920884a713a46e7854f0ad6094a15cc2ff0fad04fe15c93c709ba026c30084f1057a0cccc1f859d090e)) (q (ReplayFast.packedGroup 6 0x2fc2157c113055e0d944e78f7f08423df21b2c07f02823e4c7c784d51f2d0abe06181130ad6277214ec17903f303143be804100b6135c0bb832a818b1df4020805b2992135c2398475055e031487c829d05f21914356878b02ee1db42f087290bbe1b7c035808d1a5a07e2062c179055e1df4020805b08ea11cca6484d72a32014c32486510c8e1ab4370808d00421db439494a91a5a0312157c6ef1c1a1ab43b741f999da2d045af862f1639031608980c3026a4ef43d8856b1ff1026618a830918fd010634186710cae1bc42c781770a96163c14e859d0c0e19c43288647054e1dd40a9838f0d061bc432b804105461db40fc85e50a760264062891902ee09a423a81a10aca494420541f9838218a416c40418ce2163c3288647053a181c153876d0d061bc4338858f0cae05dc2a586f10ce2195c2c786470d060a7430380c5055e500429d952f01a60e3c48c81650caa0d94020817702a61dd40fc826905b211d48718b51134a01fcb7d458f8ce21944323858f054e55b43b6458f8ce2191c32b86552b7a163a341c67102fe0c9c3288647054e6104357876c8d031a0490746718ce21a0629d972e8ce3544487c81788ba7033c622459d8d4643e43be859d1592016a2cec6a321f21aac2c7d84102f115ae4f28aa4830343e4c0a93c90301152e1d681790c8a43e4062829d0d460704bbc82588a8f1a5423d4529924a35d2286cd73038a0c7c62284bd876a11f648983710aaa01aa1f9cba32992313a1eec78b0ab654944ed8ced076a0a7414783dd03d2313a147c725051e06bc35383e986561db21eec09b13b60dbc6768307168d0f4e23d80ef0736276c6768307188a54ac1f4809b07ba256c1e943dd860e197c1e9d1d3168d03be29e815313b6156c3bb84d72a5e54cc87c86e108f61174234851f054603bc120848f026219f21e4cd751ae226fc5ef4371a52a0dc21cdc9db06e307a4676434d92da24549cc42bd82a609dc1c396d52c5d09d61da806b072e0dbcb3e973c84bb112c31589d684a30fd441583f2849721ac2d98117093611141fa423b84c20dfcbdf93db0b4a152a0d8c37d0d49063e44a88f0823317b42b081950fcd03361f38254818b0e3cab78caf0482143202dc1c502fe0af402d97cf018a008c08c80cd0ac214a42ab818f25221f743e8983f0b3a263c430418f8aae0c0c13a92910fbe20543ee880f0fa20484c1f97cf04a20e6c3eb87a5058e03f41b88aa6819b236c48788e705121f743e887ff058e2414b9f90f9101618c4066411980b6031401185572f9e046494887dd0fa2063c2b5891f10360944163879f0fca19c20c7c93d0ac10316011817b2a5e222417e958504ca0ea412e823100b65f3c1c18775031e60fc14e876305f2031434081b105465ba48e3813128d60d9c0fa80d304b24d7c12583dd1a5a026c46b92cd110d06c60bd81650482500449880d304b24d7c12588d3087e026c49d92cd11ad063e198888880b708ec0bd805b110a008c0d8880c80b705ec87c86512a5e222413283a904ba5f3c1c183c912561a0cae1834d00b6063c35d92f30ba64ccc15682570e0e07d423c8489031908ee11d869107a6008c2a343d38e92046418680d700460b34198903502f611f409a423b847604844a28885097a223211dc0230a8e0b3411d8118859b033c2c7423b873a008c0b787e10fbe202440a82cd07a608ec3c242cd873a09d418189630599151e49b88850a8e20344a3816f04ea0c0cb7c46918242251434888848a8f033c2a3454bad56152a199c3330db22e7243cc25512fe09623c3c12b10f10dd61ba92a10f0e1b4c298891e8c0327a418a83190c0127a64f487848db31df41998b810db22c9a4f4c3211035279e4f389e9160a2da24f4c63d0c762be24f3cda11602190c5cd409583f602524f2c1fb118e029c56649dd93ba052c0a08f5293bb3fe40a28f50929327744a449e38b924e0a4efcd9709da360206dc0db20e6051c84048d591aa42524eed81b008e60224e7c145084e052c83b49cda16e050484249cb939642740a28f9e9397051c0a78f86938b271485c81451f8927160a3814f1f21171e4e285c70b9242ac0a39114938b27142e790af028e44624e2d0c5028e458226dc5bd0b82170c89142918f1e483c14884da938725b46ad94b28a5b0e2cc0545278a4e14b4369854e93830f2c7bd404ba9ea012a463c0a901562a9a2cec3d30b3a5e74430465b8cb6231a4d8d375045926768668fdd027a423a17fc135277a0bfa4bec97d01b126464c88f6d208e0744820499193223d9c0e98f649323077c4e049818cea2de235fc6bf1b4125f69ab93d712a70294a464771aaaa02da39fc7710e7d2246448916492830d24b5b47178e2e277a472c31b06420c2467445fb8bf60c6c1848ce28f2716cc3c946bf9b4e19d4629406d80da2394620421d843a1afa496d6df087d2006242813125f248a400b84a90ae60fd20f9c55b06aa07bc0f9880128e923ae1cc951c9173121424681148f5b10c473f477f80a61b9c24285590a7654443ba851f08ba1cdc39d896d080611ea3a8c3a704ee0df43ba853b2a221e5c63b929f04d51d361b789070bf225f441147358dee6022316c6751a1918965ef8d751282326a20bc4c3082e147a2d8d6351171158e27d93630989153626b953302291526316961289ff2fb44b08be28467) (q (ReplayFast.packedGroup 6 0x35cc07f8d632d661f44411884f062d05b644f80cb01fe061c0b68c4c830f032c1cd970a82db0f74b85411f81fe006c6288d991b020e5448140ffae16032c45f80ff03f6047c3be816d07922b3a0b6c11f01fe0e5c1b583b502da01ac0c3854919d9061e065970b13b62c946b9416d823e032c1cb952b1ae6240c6b5839701fe047c065970b2a5635ccb088823115a1ffc3be88bf03f60ec43bb836b1ae2265431e862502420af4676411f81960ec4b858529113d03fe5ef970b019622fc07f8acf1ae25c2c1d8859b1aea0e5c1b780c1077a208441191a9101e358c4a5838b02a65c2c1d8855b03de0ed410a80bb023e5944371973d0dfa071c035411f81ee09ccb85855b023e35cc4ed94fd0f51047e18f811f0da6326a08fd83b193503feb8580cb0762166c07f82751ae903feb858cf31046047c36d80fe823f5c2ca958d73104622b407f95cf1ad503fe1d8859b1ae9032e00d8d768057006cb859803299203fa00dc02b003657a446187c11a7e2f7a015d70b0e1a00ac0b6801b23a6047c1cc85571076061cb0b96b91042208c62291a9234604fc0dd8dab1b861e742ac8ced0192032c08d866f0b8a479c2218461245e35ac26984831519061e00d8bde805705b46ba401b82da35d41b7970b00362b3c015815300b2066c0fd811f0aae2a1c2778ced08e60c4a015c36f033600ac4ba8c990aae2a1c0af402b86de0f84b5c882100362b3c0a98059238a0dbc1cc87730aae2a1c0c3815f1885006e0cd8c9b005633b400d836f023e208c3e888ad2b9a5accad380a30c6206946d08557150e1c0462141a590465c2c1da802b19da20848d1949700d61b6c3e8811f08e657946bd402b86de0e643b981a5070a09dc1018d7312022084411818729620bf40154203834a0e141b7839905825a6a0d2cc9b033705b46ba8dc106d25c2c6b58399052620848d18311076a155c43e95e9040617e20b6c3b502da01acaf181a506d61df408f8d730336600c157416d834a0db4567970b02a60da41b58775023e155c26a82af086a35cc44c8ced062653245d98ba302da11fc57b811b07ae46ac6e1431397ce32e48e28c4c834b047c6b8970b29921134157853b0eea06941c4920f0c620e645ef8d630aae10d45438d3f01563fdc6768c4510462b3c13b83ad0ffe054c41441a5ae16532422682af1ae60694a9790f90d9218c464d8bdf1ac60dd40558d6b01fa0c720d2c56b19362b3c1cc8313034a358a226c91b08991356657844d9ae2047e2268b510aae5cdc6228d7506de29346ff831b023e5dec67680c90bf223ac337811b0e1a479c91784ce889b151cc01869516a20ed41388612886b567c6b943e1837633b21eac31f00550dd6157811c83f31da44b2876c83335dbc64f413f92c235b208ec11d033204fc056844d0aae07e42ac84852be21f3c1ba411d833204fc056844d1aea07e4274811c86eb11344378177159e14cca538bb3053e232c61141f99ae65dbc0f281f929920a7c6c29737189106666b981992b3e33b20cccd73027e02b41a388ab104206641ba97d7179e5cdc69b94c9304234e21bac557019e469c386871300d6156448a8899191a2f3c0bc89732c5d06666b9813f068e20840cc8c37062f0f5c58541999ae604fc056834710421f3c02c8199062e32345e795a323890c5e02c83d72d662c745678153238a2bda0ccc13f015a35cc1a388212fae2f3c09f8d73068e1f3c1638acf02a6016441097d703de2d041c5831702e206621a3c557074a46a48d18dc30f365284101c11b0e1a1184035413f815a155c3ca8d7309e6221c141813f10be071444e8369068e2a1c41084350a4104fe4438557027e153c298885d115646a48d18dab2d2654340648a190a4104fe2a0813e815b11342ab8d7309aa1f7441180ad110e5f5cb4980ab10be12ec10185410706221c14181fb0c4653b40ca83170eae43848e3935100fa322a101c0ab110e0a0c6b983750a4e22c445988111006080c31140ad87aa2b3cafa87d5100602b426a87dd1b86046c45e8557074a35cca50879b0e1a1c542308ced03ca01ac19e9519193e18c43358b5487ab13543ee8dc30236208c45e8557074a35cc2a183e11ae605dc1ea8d388a871edc3cd8a530135135629787d12bea2b3c0bb8d7309aa46a441083d51a5d135626a88ad10e235d21bac44d0a9e221c321837489ab1f44afa8acf0a5e0f861c787751b86046c2a1815312c25bcc04d8ced0ab21214230873b07c10eee31f869a855f010423d429d89ae047c1d2855700fa0a746998c8d02460c54a7d84d901f234c4a998ace853b01f404684d7307e093c14e809b193e044c18a89c11ef10a7609194fb062a136464e424f82ee1ec208fc31b076a047c03541f997c65dbc5f4419b97ce2fa40208bea823f0e94aae95d2823b05dc56740ff8a8e3652015c36f07320eec41091a32a1a155c8d496210bf2208c45687d12382569c8db95cd0b321b2c01580ff023e047404887110c421902062cfb109723e22025cf6109723d4a020c77d0082016c23a877d0d2a010402d853b018a0a7402995190dc2066c0fc94c92f9e030c3af87630c8e226cc1f838309ae16743ba8649011a012c26a8559002e0f0ca3582af0796093c4c242af8bca0abc2038130849f0a6c12781c310c513560468135055d102e061856b20010d964638ad7014e) (ReplayFast.packedGroup 6 0x10c44b641278c12183c09597ef24ba0bcc33981132fb20d743f5862b024d05b61ed816c82eb1824b42876928d2262c052861101ee05dc218811b0826035c0cb80d902fa05d435f8a9702ba1f3c8d48dc316f105f60678b0c82eb41bc8249067269641720b6c0eb026a05dc40c810e80ff01fc0054163869e231c5d24155a17605147e34095812a2fda09fc5d126ce0e3431c86bd0f1d047e1549476823b19d457341058a32145445484c105f503c662f86751be102c63739628815b4bf43c983f4813f0004925945908b641fa043c4312b65020e472873e8057020c005401b9a5a002a00ac09d02e9002e00a852f010e002ca64980308f5002e0158acf001614bc04395190c62027c058808b003602b45d997cf058e2f72058c377014e54dca9384f911f61ff2056cbe72e6e2fb204fc52f010e006c005802b159e027c127839f015a600c5f0979d1765027e29780870116006c0158acf307e027c05680f9194e047464c40ad801614bc0158acf02ba0e7c621829f17b9027e043983f1ae614bc045801b001600ac5679803013e35dc05680f9033102b60158acf073e138c5f1409f8a5e600ca8c853b0eea002c0158acf0ab2121495c845d095241fc07b8c77073e2bda043c01b1936002c0158acf2f4235d200dc01b001614bc0158acf010e022c04f8d8101f657740ae8bed300635a204fc52f0a7654e46b984ed0a5e002c0158acf013e3594afa8be129920a7c6bd9737188d027e297853b2a7235cc02986e92a325f3cc01865b2b3e5dbc676896f1af1021e00d802b159e002c6ba95e51ad5006e043801b0f2e0c8c13b837d001600ac56791c1031e03dc6b982b7036231cc37582130a5e35dc27d84af133256bc2e9964a803700ac567800b003603dc8e0808790de35d200dcced073a14bc043809f10de0794b0987e31182006c6bb94bd1ae5027e043852f30121bac37b8537090a12a4c048559013e02b4be9975b0bbe52cc97c825108e6116c8cb805920fe0d5c1b08f4304be03c2056c537090a12a42ac8461122a4be4098825102aa116c02c907e813f15648f5834c810f14bc29b855b098a13ec00d809f3012121439780870dfe12a42fe8163114e035c7219554813f131429b930b0dd61b04255401b8a6e1bdc19488f12366023417f400b8016326c297801b0a76022c3e791a30fa254e44378d7313be57a419e871519d9006e6ba87d9116e00ac56791b70036027c6b984e31ad9006e364852f003613ec2ad81050a6e027c6b99295303633b404389a9061a1d548b683cb0161006e6bb80ad020a027c6b9800b0f9e46a43e8852f00562b3c4b084e90036327a056c0ad1b3104166b5802b159e041404f949b1ae5041604f8d7309da35fa056c09f1ae6002c3e8801b1949027e29787cf2352047c3e791a903ca242404f810519d9027e193872d0eda1da42d3809f0f2e118c00f85d72d0a099430b409f8e5a2424297800b0f9e46a46538dc3023611840d2400b8f9e46a4297800b013e02b40f2811fac26258467689db1aed02b604f800b0f9e46a4297808b1aee258414e8b54813f002c2978d73015a027c0458d770f9e46a409f40ad8fb222dc01591d7159d027e2718d88801700ac56787d31022002c676809f1ae61a1c29786c90da6014c6ba409f9212002c08f8cec801714bc2ac809f00562b3c1b982830fa6204405683270e5a1da43b686c90b4e11ec29c81bb0a2a1464242848b2f2a093ca8c800b3082600c4ea864b0bae09ac16482730fd60a5c06487d50f9200ac567831501c6029c57b40ad850602b494a87cf13be00ac089852f049e35cc0b6866d11a905b62ac951900a616b438386bd2be102b624292950a5e15643e795f11aed027e0158acf0fb222dc297816d013e05f40c38559090a02b40ddc3270e5a25743b64187813e1df40f2816d0a5e1f3c8d481871ae6276c4b08d76830f00ac56797a9013d05f6141802b022614bc127816d030e05f419384730ad6030c7ff808d029e3d420c3c02b159e027c3ec88b7015b475c6b9409f82da14bc14187cf2352027c0568d7f030e362494a8d991b86046c0d284ed1ae506962ac83270e5a133410587230a3207e20c3c09f015a13646bf40ad850600ac089852f049e5324be7840a813f05b41d3852f00562b3c1b987d310221f3c8d485371aea1dd4a8c808b00a60e0ca6480412f9e191c3648d73063203e414b829904e602b42ac84850d623bfc1b3851f013e112a056cd77015a065427f40ad95ee02b45a7416d99da14bc3e78813023e13143868852823f1f3c8d48105ade635da07fd7eb2fe5006eacf801a8197035c7b5402b802a05dc297401b867a33b200acd2f003635dc44f80150d2a5c2c1e98d73063e00ac25e970a805703fc622401581fe5c2c00a802b08e63132015c3b52e1605b40658d73063e11f200ac16d1ae60ed4b858187159e0c7c07f801b072e06ec0158d7700d62c94b9e91a91042577c1f9973d0fc22024b85855b072e033c0f4810519da0cecb7a801480570e5c6b9831f01fe006c0d2820318a235a408f8d9900562fb41b580ab0a12209c40188dd21f1047e6b9970b0efa14c408f890d14a1080e18f80ff2e16181494a837119da313c09089830e9a243462341bb82da03fc00d850d1b29069600d8d7701fe5c2c30283711886313c40e8c2283374a54035418782da))))) (q (q (q (ReplayFast.packedGroup 6 0x139c1ba818f02330dc4488811921d1063e0e686a3031d0dd616696c2839b0ea40e6427588ea05ea0c7ca6d070223840f780b5031e089c0d682750aea4b1a04bc3310b1a032404b837180fa17b204bc8fd012d0da623a817e86c30eb40f7974e86bb1564bd9435582ca03b2190d4330d4e096218cc0bb02f10c5615e806a81330264596830316350b5e2bb980885133f541598fd6850b3f741648fd4819b250c0f780cc84cf3d6c1598f5c84cb3f7415b8fd6802b14dc24294b3002a147a11ecfd7096a3f9a11bc71716761c645cf41eb83d651141c98fc083d7452c15d8fc0839f4c4418641a78ab241fa01ec03d07ea15c49cf40ff82ca03fa0cbc0190596228a0cac7bb096e22420a4d1db2e29037e18c819681972bcc11e8c20803f007c239801f08e201fc04680df097609941e580cb062a17b2065c0cf0195037e0118560803f007c0d3826706aa052413286ab09f6037a00fc1a704ce0d540a488c7018601f400f940f032a3d6c359847505923d7a0cac195034d007e00f826706aa052446380c3034e01f40ca8f54834f05240bd401f803e069c35584fb0bd9069e00f826706aa052413280de832b11d404640df918e2c3454b8b7915f614ccba99760803f037c35584fb01be069c0f5807d04ce0d540a488c7018609945588c63174e14ccbb08195074a155c3e78c2507960f148d481cf2de605cc616811b003e4fbc7c541eb84ce0d540a482650d5e546428741cf9eb207747af41a780fa099c1aa8149118e030c1e581a7011a3d640ee8844834f09941aa814904ce030c463807d0796069c7ac81dd039e0c847af8f570c224d141698f4e834f231c9c780cf1fe607740e78ff505ae3fba06fc26706aa052425d80230742033c06f81d10fce07ac0ca82370cee58fc40340df8976099c067814906aa231c06f87c50f8e46a43e88289078a069c40281eb0fcd069e34c95f50a8905261aa826702ee12ec01180cf0292180402081a70fc21f242f6807d062a037c055885a834f0e8401182892ba6026c07781a7062a20320d3c3690da905260bb8267029209941aa84bb0796069c06b80cf0742008c7f98e6f246a04e48168f6b027a01f40b786d50f0a0a143ee41a784ce02ac3f3414984ce05dc3f381770976099c01183cb019e0d5413280ab06ba4b940d3940b290a03547a78fe902923fca1aec355015605dc25d826700460f2c067826506ba0d8406b8fec86d3198449a86c686c31d1491a8139205205247b2435da07e1d148044357864241821aac35704ce249c5b08bef00fa05dc56a8377014e0d521abc26518a50d5606780df137a1f1427c88fa869f0dec1bc8aa6822f4f0c4a685d9022d0d361aa97c307cd0d2612c97150f464f2a19ec7bf077d0cee1c2960286470e3431c9602863b18eca5b41bb8ab206eca594319896e12d4869431788260f92189c41309ed0c3620983fe85ff104c1fe400b8846002a179c42500150b26210800a80f701ec00542c189ea002a15ec4e100150aee20e800a856f106c00542b3882a002a157c42700150aae2f9800a812b2d9404a413f827e06a2150c31b2ec50a76354897c841b098c106426b84c609aa125c5cf04950a662ac89c2852f519c2d840b18a8202c2043c5d5010d015e02b89e283531a840d441c78aba071a149c4d700450a3e1b4850284eb0d4c150426b875a0f8a0afc83b02bd093e095894e8497017c20081bc845f0c6c18883071631086e2d489ae842f00444cd421387b61c12101c7ab00d506ee29b855908c21214c0485df095248ec002824a832301ac04581e481df1c9448481910c6a276c49c952b0406084c239846f037651bc9ab80ef0e120cac3b442138c6a080c29e952906920d4ca95893913b6157410b82132ade54bc87c867d01de167c29286ed06b60be4ac7848d1259085e31a89db12120a3a109c6352a5624e40c887250426002c05287650376267a109c41308f5080e4848178837718d4a9483572a5624e42ae87250aa614dc4b6848526ae1dc20c8c191004506be980848510790686b53966283231c940c886c3014a24e42e881af2a564dc20c8c1910aba14e4237800b0e4a2424a9581af2a520d4c1a4826f0e6a0d5c49c877703761d940bc808d060254ec22f8d2d0a3e13040d04191921254ac0d7826f032106ee05285d10c2e1bd44a841918e6a54a41aa834906a606bca95893909ae276c2ae87250e9206ec15d82b30dea1d8c9cb89fd2342080c0c8821311d2279a109d083232a44348a690e5228217341174203a1c6279c841814b1f7906eea94834906a606bc49c8725037631cc4a9876c83770aac3b280a50ba249ba0d8c4eb00150696035951103c9066638f8636832f461c86384cf097201ac02981e4831f07bc1bf83a906cd061e31f951282db262c4e481750edd04de07581310e5a4b4a093c127131604dc0b68175887e11bc9f3416d81d61044038876d064e04c209bc76f064e0ca40b64127824e183c30893550eba02940bb81370e5a0ba415383db074e03ac087837d0f2e0ad4b35821b0616085c06c851d2c2904de0bb8137026a0fb429b8437125d049e093832706521d8c0b6c177026f044c09b85370ff5049e0bb816d030e031c2378175061618441d4817702da061c08984d70cd2289c3b4855928d20014ae492f9024e134423692970a32142c28e88ba830f) (ReplayFast.packedGroup 6 0x78e0698163071607bcba881e304f20fe20f1c00d2ea2034c1d68163071607bc0f1877b058a0a9c13cc5af04f10b160a9838b11921dec16293e70ec90b16339821a83c7017424e800d2ea2034c0a981ef075a0e2c46481630a7a4b5c0f182c505b615949ba42cd8b9217342e79184858b07bc1c5975102c609e69a3822c83c74f9c1c5857107ea26cc33193472c05034e006815303de0eb41c588c902c602ec069822d0dfa1cac13c82a525a20d7c0f1427980ba07bc1d6827900ba054c1c588c9017608b437e872b06ce0b542308296856b017429e815308ba225a069c05d01760e2c29e81530002516cba882d130b20a92006c05d02a607bc1d6838b11920afc0b181fb001a001c0028109016a011401c8047049e08b415a865f01a6097c2ff846f05110ad633683350cc617c49ec8f9b0666446c877915b1f9645ac2e1856e853b07bc37e80d3050b176412f41c5854a4b441af82f0801b058c19a81c502a60e2c46f80bb001a00541268285052f01ac13382bc850b017446f853d02a6156445c95551242263447a8688802b07bca5d91e0801b017419a83ad03de097c452801501d64b440069479088e069c13cc46f00b100561d682f705e20d7c13e82a5002a1c3c133861b031d099e237805c802b01742ac8014838b058c19a815303de0eb41c588c9268e093c0e282f106be0a940f485f1066a601c035425da18212dc8b3424f8c3a0b1432989a0838b0eb40e2861b00b2017496880eb1316058c9a381ef02a607a496989ab28f2003c00d825f24f6159425141c5a5a203ac4c58163268e0eb40f781e928f2071412f41e980ba0e2c29e81530ab222e430a89b0838b01741c581ef13561b5c1168663272e07141e99230838b0ba44a592e282ff4fac2c4405d80ba05fa0c8c2af228905de03f80e682c705dc02ec05d0389045e03f95d4821f1234507410d871a533490786390d7618da078c0f11bd1038614282af001645e2065c721064e0e9c1be86f704ee1e5c4788371021a20643b782b50e56268ca82941f049e0a9c185851d053a5852056c39711a1025e86484b9231502564638bef014e2b5200fc023011a045c02e8473012e030c02d8095015a032c1d480c9004601fc00f8eff0aca159c15e81b101c2003c002825d021e20cc71482590b06147c91789dd2dca1274133410f9dfe0ecc1b28e3924a5038602e84730046045c04b80c3012a032400f81b1057a159c2b2805b015a032c03f8969134e0adc07083b306ca38e440094b281c311cc061801f004620cc1338f5f293209642d483f1135e175c0fb861905ae080a04bc05b00ba11cc08b8095015a032c0648023012e2d2419f810e8197033c4af8ab118a630b4b7980a90fba1f44afa95cd174e53244b340ad812a033c08b802300ba11cc03f801f0f2e02b45588c53184a03e41b980a9078102b600f805d012a032408b802308e60644061808d2d9d025608b802300ba11cc03f805b02c6025447e80e10f8a46a40b48d0d0322030c06583832a3202343568f4f1ebe572416480ad1eb5064613c830a8197007c02e805b08e6008c03f8117012a23f407087c5235205a468687970f8e1f440618833011a1ad47aa86932b9a032c66f4169873a586204ac163022e0174239805b0146025c04a83a50aae4bb426e4163803e035c011807f011a3da208cc95f019e5cd4616411782ee0172087c37f003e008c0f7949912d205a4353801a812f0dfcb8c89a10d4609d202ec01f0046017427382c10aa1017602d80971a46007c011893700fe04644e381ef059a575202dc10f117e017402d877d004624ac15e81e480bb043c45f80230b0a539c02e410f86d2043c0bb8023022e03bc94a8163058235220b1c2c118be07a4684410f82f20da408784fb0cf6008c08b80ef252a26e40c8808d004601fc00f84fb06621c2c0b14191804611cc03f84fb0d4e19fc00f808d02c60a5c425801b169248ea0b1c47302c620ca08bc11706d1043e1b484fb0cf6007c23980231dfe043c08bc3fd0321043e29b84c509f6156c3bb84851372005c4cb811708960e6400386ff021d0ff601182bc86d30b3406b817f06d2416a1f9c1ef0af209520dad34f0369093eb51824e87df127ca30421d845a16b410e43ed854e0bea117c22f01310f9e22d804709465a821f2c03310ee068e90687e91d9a0c5a099cb492fd604ca0b1c4dd02c6068ca63972687c7174430d8617291e01541e943e185820b4a1eecfe5001645fa144c2890576002c8bb41978b9a065a1ebc8a929510f4e040846b26ad0f261c08da50c7e300a1e2c9af094615c41dbc375001e48ea1cfc003035d0e6e6a484ed1a850e6624285591292606c2b88375001e48ec26584c90e7248a21cad0a11f26074485643938ab24d7c5198a0e8713341c3998cff0c7a2f021c0c63d0c762fba1bccda11bd6190c5ff43758ae60fbc225436d86da0dac553428d8e5a0a321b8c3250dee6012196c0ef06590da600f81c4831f099415d818e854b07bc1d691c50a4509d613083a903de0dfc22c8eeb011257248f08225054a52e20e6c45b0945063e7eb82af230105eea3c825e812f11e4011c47502f6063c23a802306d2007c77f838104ea0dc41db81cd0d4629b452a97190146025a1b8c36908ea007c1ba427588ea0da408cc023003e04620c7c47500460da400f8eff04ea)) (q (ReplayFast.packedGroup 6 0x24b7e8077001a058c1c581ef30220854051803704c64d440338a0f0b960e44267870d0656013c025802d805a422a027cd071972039c3e2881310a5012e04c85fb06360c440608b28806f01741c598110a7a5b9c10a855900125bf4006816303de054c12c825528c60d4c1ac83b10486147c03389890916133c8f5832b011a017421e847523e216d2006c009001a012c027805d006e5bf404280670a0a283a027c05d006e058c197871d07161404042806700d1012e02e804b0012058c006832f0e3a08a41c58501009e01a203ac05d0ab2043c07694b3022901a603581350e820652027c05d2992156402797110a0a1322027c05d0ab21dd429e815300360be44b69857082e003c919404b809610ac02e804b0012058c006832f0e3a0e2c28081fb009e16ec2b885d50bbe100c035813501da215c0aa8f9b139608dc2cb90bf1f9a44740928220809f0174025800902c6003419782290eea14f40278559080a01a43a1801702620432034c05d0ab21dd429e81530df2121405895490a3e0084224818c809f0174a648135243603b400282410df202c40d693470645012e02e8229299211ea006c009001a017424385df0baa058c1f4400d80ba121c2bd82292a660be429e95872992003400d867308f5003602e84870af643e4a9994c90012058c1c581ef001a0cac046978f0c1205fcc08876d043e0d22006c0372a6601844b5400980ba07bc1d6800904520034a99848705f2012c01b95c904be17442ed801a809701740068009090e08a4a9982f921f210641d6838b03de15342839811043e095c91c83610ba2006a006c05d001210641d6815303de23140b1838b001a012cc0884df00d21b3410f813a809701741d6815303de0024462800d05d21064a64838b0a7a012c34688410baa097ca3c896d0521012e00680090452058c20c815303de0eb41c588c90096083c37c81ad00ba262ca6493470646017423d94cd02ea100c4d5404b80ba0e2c29e81530521003602e8009075a0e2c0f7853d02a6003429681090521003602e80092992058c19a82f7109a17c41c5877502a607bc1d688c9057e07ec00682a50df206b402583230b7617644c6825f00d6229409190a921763e3484e85970441012e0f1800d80ba00240b1833505ee07bc1d6838b0a7a003445285ef04bd003602e838b06aa6042004c05d0012058c00685f1066a0e2cc0880af0a7a14b40a9804b009e1fdc47a404f80ba0e2c004981102a6058c29e852d015e003419a85f100961a2c035980700ba0ba4af0404b83de0eb4464908b0096013c991814b1f9d013e1d682f701da1cf445282848097422c3fb802d82824302006c05d001208541c59811015e14f429683ad001a25cc3fb872d099e10141f9826308f5003602e89db0716002410a9811014607bc1d6816300d6003401697bf04c6012c03e80e70f8a1f1c3e488ad104e582ca9f8d5d192e23646a0404b8bce013c07180c904be19bc5b9869d0096222a016c3050352095a006c05d02c601ac1c5853d00126044051852d03de003403b9323010a0d84033821900ba276c1d6815301ce00b4027c7c5009746a4b9e953f169900b606884f125ae276430181d3036500360b1802d001a10ac18a400d805a5d4405e805d02a607bc1c58163075a002410a853d13b600b4ba89811015e0034113826300d6063c2b287490a5a0afc118804b06ce09f405a84df06aa013c4ce807525ae093430181b309b6034a05ac05d13b60eb45c4825f24f647c41fc849b05aa1dba025ce9d02963942016c16300d60ff402e89db001214f4296838b30220eb40b1804b005a006e21f801a805b01741c581ef3022085405789db001a089c0a983ad119200b4ad6825e805b01741c5856500d60854c0881fb0bb60ee413c847b12e20044038848f01da1244256875f017a00b425c8141212d00b606f90a4801b0eb40f7820d043e198c91882568013054c0f783ad07162324006802d0012001408480b5008a00e4023824f045a088c09b81c5027e123c10e825d8eca1cac13c421d80ba14f40a987610b4a0bec1af8565056a0f6209fc3ad0e5a133c3b285d5027d071602e83db05c60b541b3851706ba1d940dbc5a50b0d04de0238039000a06dc09b8768827f07bc37e813e836f001400383ad03de0bdc258872b053a001413c813f835214fa016c3ad0716054c01681c5001a00b40a981ef075a0e2c4648163020605ec0db81e3049e08b409f86fd035207a412f806b114a51e45bd89c5096e09740a78f9881bf037c86141e382c64d1a0dbc00d005a05ec0b1876d0ede1cac24f8577268e01740a981ef075a0e2c464853d049e08b42b2864f26e905ee41c94690edd04fe02e83ad0e560bdc3b4876d093e17442ea835d02f5037e01a943681a706dc2cb92b72e19012e0f78219035a47c412b402d80ba07bc1c583ad02a608741b382d5001a0a9496b81e301a6232415f816304624d1c135804b0aca00b2025d45b10721d92016c05d08c201ac248838b03f614f40a9822d26ea127c3b2897b087a10c409f8673009e180c06f81b30c3e0b342d08183037a08843f9920d0f66012c35c802d062e3f4a10ec05d03c6034c00683ad02c60e2c0f7853d02a6145c1af8001054e129c9a3826b043a0052153c77b06be5e3c12092d107da0bec2b880550e5a09e691e840f0035) (q (ReplayFast.packedGroup 6 0x162a048c2710fe209ba00cc0191fc20aec8c1407b80ce00c61f3821a8033004c0058fe08027093c018825704a248bc8bd820b224e0614028801900f60b0c4da914d28b2004c4db81ff01be4234810840928fe27449b294a90b76432c835822f232a0b2c0748091037900669179127006e3cec22d8197232a0064a3f81a50972432a00cc5cd1e76026428f84c121960b2c00c87f510b204f43c8908d2752463a105d17b049e00c412b8f3b29b248fc00282192d41015604c8199088a082c02a8020849f00c412b8f3b22f606b63728099049e06dc00380052476107c2b883f1093606b212bcf311e3216a42c3425180623f447ec85a90baa094496083f484a316a47238f3b29b248fc00283f70433116c0d340319e7601fc7e88e4700623f7c9d48f81043200dc22d8197232a094404c851f098205047ca42198b660b9c1fa8007000a1b9420f82188063391c79d8031232a095623b81970bbe52a4127923b000a06da0cbc03708b60f5a018ce470bce3cec35c8031006e116c9178faf04a212cc04c809f0a3e0b0c26081971f2909460d2947f09723e52018c7551c8e179c79d924b1f422554248922f058600c47c086e50132093a0cbc74b032d093e1e2927c849b1214b7241978d72065a124c3db00ad091e8a98241a2a21a5c8aa4237a4e2063a0c8c2370576064211bcfb9056e3eea11ac98116e508be893906b046a4632116cb31167e2cb40af8b3c8453186c379820f0abd06f625287f30379089e164918084470adc8bc4221819e314a10ecda31bde37a4bbb8ae2838b12140e242198132126a107c5a700aa1da2087c44f1b410176087805c821b043402e40cb81960172106c3e300b907ce1c9805c83d3484402e41e3b0ae01720e4ca0f00b907169e1805c834f069c02e41c386ba0172093c12700b906ee0dd805c83830d1c02e416d82da01720dfd4cd00b906de128805c83670a6402e41ad929201720d4c54d00b906563bf805c831b07cc02e418b924a01720bfc75100b905ee2b1805c814b029402e417589d201720aac48700b904fe14f805c8103020402e413b91de017209bc50100b90496230805c822b0c0402e410993b6017207ac4c500b903b64b6805c81d7606c02e40dfb0120172029c05300b9036e433805c81a7604402e40cdabc2017205ad51900b902cea64805c8163062c02e408b81160172050c4fb00b902662ac805c80eb14dc02e406f88e60172034c56700b9019e2b2805c80cb14f402e404b8a76017201bc53900b90056530805c801b1d9c332400980ba14f40a981ef0716058c004804b00c22464006981109be00541d688c9038209f43c383670a2e4c3407a82ef1e2a5ec42f84015865604d41aa400d82c6003419a804b00c24b4c03585f1300d003602e853d0716018448c804b0012058c006832b071607bc0a982d903824d1c095800102a607bc1d6838b119209ac11686fd039216bc2d6825c801b0174025806125a614f41c589190012058c0f7815300ca08bc1d688c903820034175848109be0054124803702f608b201bc05d090e1d9c01080a10212088c3b4400d86be000409582f500aa00341c585af006e08b2032c04b00c24b4c1c5816300d600240f78153242e06542f0883505d63c1425b8eaa80c301840b18009037e08bc19581c300ca01bc0398011009601ac1c5815300d200dc0ca80150e8e53f43bc920480c30024032806f02c606fc19580ec809701740048163071614f402598110a5a4e5403081bf00de0cac01b406180ba137c4b9848d0725012e02e800900960014039806f1172283a025c05d009600240b1838b03de14f40a9891909be00541318249048e019c0308115016615340f4406180ba054c1c581630012012c29e891909be0054123855900c2019c0f78109008a08b403a9205118a145c3bc8393099a132411182df036e1daa03ac1ef045a0184131835f050209fc17282d903824d6c19182230f5a1daa033c33500ce0b940574015871607bc00a81090d09019e19a81ef06ce17c478a406185de4cac057404b80120044b58848d01d6012c41a806105c202ba030c05d0ab21332025c05d0ab217842f184d2806f4d1c076400da42e006a004c05d0012058c025832f0e3a00dc00681ef033e02bc7e7922929564be409a824122ce0aec237934708ea07a2025c03700c2067c030800902c601d402e800901624be496880670ab248a448a8061006e00340b1838b03de4d1c025809903d102c60308037015f19640a7830e80eb08bc78a404b80ba098c23a80af232e5724076804b00e902be02e847504c611cc0f7894304b2089cab483ea8133019c0308009071607bc0a987290e3e53f437e836702f62502033c009026a058c0358061006e0e2c0a980ed00d2278403380992e7601f4596887d1631026603e8b2b10fa5e9a034c05d08d653f43454067845e3e32030c00902c60caa02bc04f2e4a3e62027c14b028a41e2025c05d0aca4d1c066878d232e256445c84cc806f01740048163071614f40a996fd006e01ac027826306565ac448c8005009a0184033822f032a22d4195804b011a01ac0ca93cb13a606b409190b90b8e065485490bd206a0bfc41f87f900ae024c272404f82c60024b7e838b03de0cac0a4834d268e036a025c71d00d100de02e80092dfa156401b8039117221fc265403780ba) (ReplayFast.packedGroup 6 0xa42b490d5008b02bc15680fe807f10c4866842b218616542198f990052099c2df874f00ae0114802803f009e5c3443b920d062e1244037404f9d7a077c0f081d9214a430485890b700e6072a022c433085610c486680571f323af4027805103be07840ec90a5218242c485b80450395014621890cd00ce10cc21590c300ae16fc3868f99005215a486a80512162485c39184cd015e001c15688b880a33e6401485950b7e1d3cb8688750d1e15a486a805700a24e0443d82bf015e04b4156832a809f1224018c0dd2071001e0188431219a10ac861859508663e640148267015e013c00f8ebd1d7e001c002803f008a401485281df0122029428f90d70b7e1d3c2b4970d21aa21dc156849f0fd2044c4398163280642da052c8a92439024600f927b2a6243448678697021d00c6018842f21860b2420690cc80633af475f8f9900160abc86190cd0062015a037c165022100ae04d81e5042e21bcb19401180d6014c0f2400382f20e2c0b8400184ce000400181788003007c001801d0002004400d846508ce00ac06d806f04de09c419d800880df00740008011032100ae00e80010022007c001802b0321004600f8003003a00440f5802b84de09c439880088023007c001801d00020044137827103de002405d83851a1e22bc1444011803a07aa001c26700560244008806f003a03a410681b10006029422c87c31ee1000e0088091003a01bc074861b0362000400184cf023603bc0b18add1baa2fe46e180a72f221f82048c01f0022186c15e81b10406372a008c01d00020042043c01f04e1012624681f2804309641d6825a803b099c0464013899e01aa008c267031d0006133808d00020384000922f29b210342ea80110b56007c30d9723003e021a008c06f0c2d00060c38011000206849cc800526ca0264217922f0026036c04f8e3328b626dc06f401388ce0ee422d801f273201c40029365085e48bc7528f9b032e069c9b583cb07ee580c8f8838513760cb2000c011085e48bc01b84650002004ca54947f034a070c15780c503a616e47d14013a45e10bc7528f9b08ce119422d801f006e02649b5894107960244b01834b135a15c41a881a70a3e0fdc0828f9b06563e6c05c838503de580c06a832907c22642000c45b0002036c2db80490356261c01085df002602640d389152685004e2328037057a0692008c4650022007421783df002648bc7d3801f289e05ac06d804928b626dc35b80df13a2565c12088ec82d710bc91790e2803b48bc217801c802348bc2178011003b16dc8714011a73200140089365013248bc217816b07ee007414a907e834316bc2ff418780de10b20b0c37d06520e9c13b872d0c160a340d08ede82b7007c0ad866902b2030c46381b32049056e0ac80c3118e056c03a801f0eea02d41c1805310de3994250857f00ce189c28f849f200203e45da415b80ea007c1bb815b0eea02d41c180531cca12842bf80670c4e147c24f9001029607f20adc7b9003e19a40c38dea827b04f4061836502b62fc41bb9019079640740a7814d0781056e5fc837703fa01f45b6413d9a860d941b6822d077e208c41387d10f92571c0b0815b01ce2fc427c813d015908b61b68365046e571c0ad822f19560a2c11642378faa1f240a780e6845f571cae68db105260c7c6d7422d86ca007c1168373045e0b1c47c815a845f007c3ea88030622353c69e825317a908b665c8c9119562ae41d18bb683eb165c12241c9917207220e8c33b04e1070e1ca84b91fb644a40e890fa82bb02a4b87815c837723fc11641b78aea24fa0d9c3c906f106b62158014823b2b8408e8ab0822f13b456e410389da3752072cc611206315a02dc05b1442377c6a28ddd07aa2b7a02dc05b01675dbc6a6405baede2c946f9404188f6007e00f80408087048468040418086095c020802300b60384011922f0d660c8202dc0230511010e021804700b5010e037802300861b9412b93b7031d016e02182570491010e037802300b606dc021806f0046016c0db817902a6095c069811505460d440d68237090a037c0dd80ed25f2070c96c405b80ce05e40328153004601bc0208167275249f44d794f3090a040c02d851f0046016202dc5710a360dd41db9353001e07d4a5981b324aa0d9a020c02300fe007c02d804112be02cc0728d4d18c630143e4836b022d02ce02d804112be007c011807f016603946a68c631be61f241b78117904e3442020c05b003e0d8c03780230aae010408b80b3019e23344b3895702be314a020c55700b6007c1b1806f004601fc494811712ae23345d38c5302be02ac4b380e700821f2411788272bbd095e011808c825353641444087811a098c12b820d02520a249b583cb248648bca1980872b7607bc12f83191281098e070876304520976a22828884af023407042519a92567c672424f8226067a117c2d3063e2332115c1231265089e3e180fb01fa033c55642258626214418b42238446089c8bb42238566088a10dc5350a66369210cc4ed1ba5082e045817883ff13b46cd41bd8246048468b41859a8e352c31e8bd2803b11142238021080e0072074c099073d029606b80e906fe0ea4044826103de3bac2e881852f7e08ac918959d014a4f6a0c2c1ef04c20ea43ac858b27b61642074c0d72b921fbc1bf826103de089400083a9239a)))) (q (q (ReplayFast.packedGroup 6 0x5402487ed00ad0056033804d078e0f2c04b805d07520244077800b04ce008c1948327013a60c404f84cf002a00ac97c975f0a32096498e91f10ce6026204fc04d0796025c02e83a902c60ca4048811301de002c011832710f2465c02b409d809a0f1c1e5809700ba0ea40b183290122044c077800b00460c9c202840300ae465c91582591dfe4c74344409780ba0ea4077804d0016008c19383cb2dfa476c0a4827b03ee21e412c93ad099d017604880ef009a0ca419382fd02c60174113817d00fa046202ec0d7009a002c01180ef01b2058c19480910226099c193805d2dfa23dc04b811d0d7e02a47a7814b1fd1025e7b7814b205d0176033804d0016099c0b183290122044c01180ef01b2027c08e86bf01520274061829b04720c9c04b84cf099601743af87610a2e14641e583c707861b1431488cf042202fa04fd037028240ba04ecfeb02823fa204bc04d0016058c1948091022610cc02b409180ce013400580912602078c3af842b01d502462428075009a0ca40058163024e28c40e2875f035901360b18097009a024409a92f9013a099c504806704ce01d402c8337033e07344978704813b013400f8097012204d423d8127038a10e40cf409987f2006a026c04d012e0264b7e819e8133003c026c099024e058c026409982c60264b1980972452001204cc097000a28240cf4097812e1cb43b6820f02c6007c04c8161011a185c2ea80ed049d026604b872d0eda0264093843d033d026600f84cf086208a204bc0970123003c0b180af01221e2204bd39d033e0f6c0b182130196031a048c08d2d6210f41439796811f099c0024085803e37b203cc001168901ceaae973c80df007c9aa4061800e12dc04b405583520a8a028c01f1b41013e09a8006809b1e24057403f807e01aa022c26920b500fe0918006806f4dac004826e80230744195400b8022002c01b803d8446248c0024037801600440c7400b801651fc002400b811a004400f847b013200dc02c800501c2130422d800b0a3d00463b18761011a007c01e80e90022536403f823c807b007c2c0847b000202343b18005288a0a24b50804700fe3f947c2849716d900ee6e18dec80730974002403580961dd404c81fb003e00d41338ae702a654bc87c85ad0cce189c28f84851baa43e4318952f0d9213b401c80ab1b4d00e66f88d3f0526208c65f831100f100d600f83b502f200c61c7952f21f200c49a093a901a500c687c838f0eea11ec00282b508d213040699393051100be00f8b72805b2e7c18d8d5e805704d4bb280f3002900a62e781ce804b168c0d1401d803e351a007c007028e00b2002c08d0009002e72782af1e65001600280e1003e016400380572752011c15e81b1058205140088fdd04ca393c7f28099013e095476185931f4a3f9c3b284cd260200640c081830b7e1ae47008e07117218cc14186dc800b00141fd828900ae4ea402396a103c60af40084005800e009400580052481002e00f8007003a0a2400785d50c36002c3a481290132066402b80af036251243b087631f4a3f9c266930107ba25dc01a86b9049a22e40df816302ca0a0c19287530ada580c09080010712006200ec01f0c36001c00e8025828a3f5a00ed3b72d42116c02c94d9013206bc0d380930286393a007c007028a3f52003cebf1d7a007c0018267000e433400790c90baa490430d840d29b200147cc809900aa41fc00596a12185003e0018267001e0aec7cc400f803a000a003c00304ce0b2415b82af218643242178f988007000c8668025000e3e6421c8433218643242ca85c1001e429401a802921aa1d542498569044a07740e984b5218242c440f90d6805300940038f990872430c00790a5006a000c8668433219217042ca802920f21254416814d241a430443b802b253608940e984b3096a42c497990d68057001c7cc8003219a009421c90c3029a4304416882f254e10cc86485c109c61d3c18690d700be207c8584029801e429401280071f3210cc86484392186000c8668039010a4e5485881d30052138c3ad802b21820ab40e44029806a17042ca929b249e21dc141920d03920c5c24884d90136044a007c0071f32003c86a808f21820534a349078801f001c7cc803b0006433401284332192170421c90c3001e41e4416882f254e021402682fe801f000c8668755004a001c7cc84392186124c364803b08665ac49ca90b1001e177415490c10ede075c5c0400f800643340038f9900764e5485880250872430c85b8085001e1b2421990c90b82007c03a84a710624014017856903ae430409682a9023e4dac030826e800f01dc02b8003219a01dc00390c90036007c9f390d50052429401381df029e228443b87e910e607ec85b812d04e100a600190cd00ee001c00d85b7029e220486040258006433416482b7055e430c864803d1f31000e00f8003087a11ea001cf99003e3af475f847b086242dc057814f025a09c4137802503de1d840014025a192435c26784b500d5001e7cc814b20f23e64157803f21ae10ac8618267005240140128ebd1d7e02bc0338069000e013c02290b10b8615a486a86bb006222a41f7851e8063024404e8030808b00fc90590d6805300a485892171f320abc133842b007e435c25f804500d20594253811080533e641578f9903b2170c133842b2186) (q (ReplayFast.packedGroup 6 0x10a008c3b5000a001c21b842b087202bc02b81650052011c01f935b03c651941fc85af0192004412340138146034a007c003001a04bc0058013001e006c01b876d273a1cb4b7e403780c601dc00c811b05fa55941df8827104a1f243e680e702a2028c07b811505460ed4a02801f11d2010a00dc0190082004c1da801b08221d943b68037064a007cb808039008650d4ae487b500a900de038813529564be4098840328b649ac05e803700872de45bb890b02be2d8201bc0650eea0a8c3818110803303bc0848134801f04bc00580030082003c2198057015e001c1da81451ca23f0400f813f02160a4c00c8042805705147f1400f80060034097800b000e004c1da800f005303bc0f8400f803601dc00383b5007e4d6c26781e304f61ca4021800f2286051c249913b0ebe455a007c00700ca0ed4043802b00ce002400c876f001e0ac40688121037500661da80870056002417e83bf1046209c45687c901ce028c08a82a9002218c442a81211a15004e02083b50c1e00dc21e8019015e01bc0308012803318241da8029072e04d48cb80fd0ce600e40438155003233e40608d0a8033179c18391990126209c9a987bd0d3e006434e40399f825b3c0a59347210900a6307860902560afc09f8fc122965c040a7913b01260b7c1768029222500de2188040801704bc0478267001601640a98037011a00e403d819e827f00ac06f8086825f227c001403d82ae47647214037801600f4263876c803f007c01b412d803e3762086c01f0469019e033810c8253007c35f4127803e065208fc01f031901b600f806c823b007c0bf4023803e008a078c01f01e1046600f83cc8227007ca37411180ce144200bc067002d041e0338816816f007c05b4105803e23b207fc01f094103f6033983081db019caf840e1803e56da06cc0672aa9032e00f91f28193007c8f840bb803e199a02ec01f0cd100ee033851e8063007c136402f803e036200cc66f0c625852006c00300ba00340338031072e0ed400c809f010a34fc2ab882123525cf40b9806b02360664000802e8063007c6d08031003e027c07680ab071e0a4ca99952f0d0232e405286c90c6221b2018c397013e3fdc04b4021876a021c80c400d876a00340bc4019803e03bc0848135037a001a006c01f076a003441091a92e7a01ac077803b010a04846d58d07004223b2006d60b005d000e00680190006017200cc01902f100860a980e0803300340b1801c801b03fc0b18105001a03240b197371875003607f810501fa003401080ff02c60a5a006c067017600840b1800d033201e2006c03102c6046c6e187dd0fc622b446095e90e1a041c97c8113001a0f3c088400d80ce007c018816300ca016400592a30a221114065800d0031044e0338131122a04465e98d4b0196144c6a141078236370c3f188c12bd21c34097826702c600c40658107023103f607f810501760084018816301fa04245ed8d610c7a044c083872d0222099c097811980b2002c08c8167010e02343934119803e019c005815300ca06d400c800d0c4e41fc0fc411180ce04240cc81108227058c035810909b23544390811180022d32018c01f00ce054c03287752a6654bc13390f9011e00c422e926c8043058c01080c9819203f60888d4c819304246a64021817603f40b180211a76007c3348101010e454a010c01f2a5e378437086ed17a634ec05588e3019209c401040fd82c6047408c95332a5e43e4364863117a6044c6728d3b191e350c0558dc301fa0c0c53c41199a76352c08c8bbf17625bcc3ed97e4823b0a4c69d8d4b17a6046643888ab23525bcc67241018c7e1e6205dc16300120a4c08080bb1a7618ec6a540bb803e18c4004815308760e2c05d895b2c06064c0898d4d111e370c5a28ce50d2e1f8403e830903cd040600481530876058c08081190226001a08cd33b168a01f4b80821f1fc10406004815308760e2c11880d30202058c0888b45022601f407b8163021e12cc00396df0fda52ac7eb8fb30496616c6a6411382423392088c0ef021f04d401f410581fe058c6a440ff82f2041407f800315c637c4b9b8c5f009208fc6f7410581fe000c5718c011be20ddc05381051b4607f403e8b74820b023c08d8dc30fc21f24133817681ff000c04580ff1bde2b8cb068c008103007c133861b010200f207fc01f00ce4a1400180ff011251bc0008b748113019c07a92850bb20c2c0448a0724d6023a044c01f061606341bf80f50eee1ed404492d72eca023a07fc01f0116000c10e40f3a5ae2d24b3040df82a6037a076c0912c2e027a075c06500965af40608af081d35acc3e8882319e5038621d800881bf471400440dd80ce0e34242804b03121ebc2be835b1925036eb6f801a8103023c20880712732020201ec03d031d035609796ac8023007c00840b9817221a2019c5a307c9009601980248197007c0c2405f803e08ea014c05f0051031e00f81b2818b077c0fa40bf80ea265a05cc04b0bdd026e04d8ade814b007c6e7409f803e2ffa04ec01f1a0d026600f8c5c812f007c5704091803e37aa02ec01f1bd1013600f81b68093600c09f402b803e09ba011c00302f5005603e815c80070054026800b04ce0c9c09a80230406048c001402382c601341938329002a044c09a83cb1399005604b8163009a0ca40488113064e) (ReplayFast.packedGroup 6 0xb0200ac003000e026c00a8acb01660e3c010c13b021d005656980028003099c0078001000e2b2c0a98775009607ec00a802100750056a9790f90b5a0052010c485073500060018d3f1042209c8d487c9005600046e18267004202ac0ff4021828a039a000c001071e00ac1338d3f104e1f2401280ab0042038c0428137020900960ff80028043000c69f882704021ef43e48823108e1ffc1b5863f0156094c104845508a20eec2f5869f01ce009c0f685e90cf2220c90687e9004a0c5c3d0819c800307ec003800115ce00640618095004100060018007012e34fc41387bd104203b42458a97296e000431f8ad48057000c69f8821000e07040bc8267090a1dd402581fb02a600ec01a87af0686005631380ba8027000c00281fb000e352c572836b1a7e01940a988211046211cb3d806b002607042428df31326110400c9295018e369468580ab08ae13e40dc40138432000a002c007002200540098003000e058c05a8ae7012e001431882ab02361a7cbc68dc2802b000c003801502c6045a011c007002500561338003000e00440fd801302c62b9c06180952ede567c732809b024e2b0a009c16315c900460b1808b15c9001e0ac80070022005460180a70046099c061801280470b0400140158006001c011809f0f72005402840238006001cb069777002a2fba008c011123a001c00180530dce02d43ba807502b2006c061809501fe399439b815b0076138c2428d9c8037000c00ac26705810046001800702b20044276813c8027031c02e90248023001c00880150036577413380128037000cba28c02802b02945fc960d1ba5004e00187d50fb21f2445b801306f6527c052886517f1004e0098c02802324740458267000a046c00887cf2352370c0d88dd48023001c0088dc30fc21f240d88bf9002701fc05380e6802318346ea4007a6de0564003820b000e00440098da71a9a02d402486310035004e001800702b2155cacf8013005e05e40118015013a18b46164015802204a400a8205021900565868015023a03e4612402381ae00440ac9071111e0884054802b2982409a009c0030022001c0248d3b01522d1403e801501ce03ec6a181c10f89001e00180110436008c0038013075207bc130802d047e567c91b8d0b0f9e0f44a538cbc805b02146f997771b4d004e0168091002637ca016c02d00a202642148084805b5ddc0098da6800f004401181590052001a011c01d1a765ddc6a5400781ae00440ac817901ea0284070802d004600dc090800711ee00ca01bccf9013a5ddc685403389865bf4721806901b100b694a81e50246001c09980cd05d20ebc94a811f0eee0dfc1b3939d007900a608f80a101ea0eac3bb837f0616098408c8eff01e5007e04c81052c4605a40f292950139006ea7b8c6280275cdc00940118022006600780808023000c0078011010a2de42fa807d00020134133808d1fb90046c0180110032352c6798821235238ac0474019b0060044001837b0aae0564ba2805b02ea023c6a1811b063e17e2008d80300220c2c13a80cb000208fc5bb4011b0060044009c00318c25dbcba28c5902ea315a008c0030aae5a4cb9b87e311820044ba294a1025a05d40524011ae6e600c048400f8e92000a006c0db0171002e02e81012049000e00183b502f200341c7800f0016000c1da80113006062c09b884305a60112008c00d001e600c00980110236023a009c00b1be1004600580030aae02b4600400d801e002c001800d072e37bc1b796491be2023c41085572bcd003600183b5002201ac005800d072e37bc0098c01132a0ae408d81211ba2342439c81248027000c0058def06de592441287cd0022003c10a80f70026342409082a116e9004e00183b503350046001839700165cf403991a9063620841de836f1739003e0058da30006002c0748ae300060e5c00680c1001637bc00183970022003c005838f00262f240ed85f7019e307c09b8bac8027003c00580030032006c00988930f824664684401b801e002c684800b000617dc6f840198006002c1cb800d01d6003c1da871d00120efc0398019104e01ac3de801b18f634a41198cdc803754bc06e90f90a0a55043189213020d004e005800d2a5e1bec0f486310c9a1a6c33789170456013a007c003072e006c00680c100260ed40bc800f001637ba00dc00b1b45004e0058da300060e5c005800d018237bc00183972d7a002c57180130162002c0048df10033002c006973718bd004e0058da300060e5c008800b18010046006800306d6584431f80ab1046209c3ff88470f921ef4103820908aa039c1dd869f03060d140f6859505e6077c2de970d10ee00cc90687e90f66321c06286cf051d003e00183b5001e01ac1c7813b0eea05640058011077e208441391a90f9204fc89d80190236004c6e180df006a307a00cc0192a5e0ab4151813900ad0066a978277071e054c15686fb05460b74051824301aa05da009c00b1be2002c078888e8023000c18d800b16e9003e1c7813b0eea002c001800d076a048c0398555063602b40168b032e6e037c58b400b801a000c097800b001e004400984391245004e00c8011008210dc009816d033d0066a9982f88027006408d83b50036465c01c82fd077e20943e683b50086007c03e82a1067a0e1c07b801280370b7c1929751017a))) (q (ReplayFast.packedGroup 5 0x468c8d4976f1b8657a40f2811b0e1a0492004c0050002002404f801d2c2e006c0284009800605e40a980050002006c1c08009072e0dbc0608499237e59ec18f8903001a36746cd8c53195202fc1d8962f29e61bfc0099463106e1e9a004c17900360014000877d17a634ec43880ab2392002c45588b3068205948d487c91092039c38d807709fa5b5c02b4005800a05e40018007000a002406b8ab1019e416c1e58357152d002600280010efa001c0048ae7011200a2004c00f000609840038005012e567c56183d1152e017ca85400582c6000c0028153000200741cb836f063e2c94481956300d6029441088230382211c0428777017e1104008800901be042c398962f00260714051853108a50046001801d072e000448180a5063e0dbcab18821038202148d4877d003d0016002800d0022035c0178163119a01b4838401182c6003c00181ef000a00341c581531a9a09441d680df11922d1403c85f500fa3cd478089791ca100360018001076a0e5c18f89070f960304410801b1b4e07046cd4005801e0e2c0a980010eee058c00281ef01be00241d880832ca200441cb800d018201ac0e381d50027000c1cb87cb1b3633e4a7981210d921d32008c15303de0e2c004965100f234ec00180010a6218ec6728b450bea0c74a5a888b0d921b448d48d432c2653cc03540058006003c0b18001000a00440418013119a339409081690fba1f843ef88ad0f7a20541608267000634ec31d95030a621a7c3c083392f01004e0078083000a000448380c1104246a400d822102d233e2008c003000e4a54271809a800b0e5c1d08c3a8003000c00280111a960c7c00683bf00d620848d480131be600044b38169252a342a000c003000a004c6f987770022352c048800715ca0c7c1df88270f7a208440983970002300c06f894b1a1609cc09082cf0e1a2ddcb2685f50cde1a72009c003002200140038ae50122352c006806b063e0efc41083970002300cacf9737038203b468580e50a2e037a008c023000b00040038013000a00440b18ae7012e2a9cb9b80491561004e1c7838d154d00160028003000e026c006802101650036001831f00e500160018179071e001409b800d17a6301418f83bf104207042768bf8801b000c1c781370eea037c004852b0206000cacf84ed1a01001600180050aae003400e8105063e3382006c0032e6e30ec18f83bf104207042768c56800b035c0bc800500625b045d34005800600141b18d4d12be0c7c1df8821235205bc001831f028a426a002c38f0eea012cc01929501ba0be487c864d0cba005c05b89170226563c0064001800a004c00180150002) (q (ReplayFast.packedGroup 1 0x58c000834f00162b9c050866f2362006456a400b8006000400380050012058c553863d069e1df4bb7800b03ca22ac16088710f0623cc56a400b8006) (ReplayFast.packedGroup 0 0x7001200040b180968003000c004800702c6045c00380050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35292 : (runProg 6 (evenMask 217) (s35292,get4 s35292 0) p35292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h24 h39 h44 h64 h72 h76 h79 h80 h84 h103 h104 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35292 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3530,(R (R Z6916 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1114,Z4595,Z1114,Z1114⟩,⟨(R Z1791 u39 39),(R (R Z5485 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2652,Z5847,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z160 8),Z3814,(R Z7227 u24 24),(R u8 Z160 8)⟩,⟨Z1304,Z4724,Z1304,Z1304⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5588,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2820,Z6180,Z2820,Z2820⟩⟩,⟨⟨Z491,(R Z4266 u84 84),(R (R Z7563 u64 64) u128 128),Z491⟩,⟨Z1415,(R Z5323 u84 84),Z1415,Z1415⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5680 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2993,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4442,(R (R Z7786 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),(R Z5400 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z5773,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3179 u64 64),Z6759,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7022,(R u65 Z34 65)⟩,⟨Z1139,(R (R Z4625 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u44 Z1832 44),Z5508,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2682 49),Z5865,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3855,Z7314,Z244⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨Z2179,Z5612,Z2179,Z2179⟩,⟨Z2867,Z6242,Z2867,Z2867⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4306 u84 84),(R (R Z7596 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1433 12),(R Z5346 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2329,Z5699,Z2329,Z2329⟩,⟨Z3029,(R (R Z6566 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z926,Z4486,Z926,Z926⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5417 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2531 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3254,Z6801,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7089,(R u65 Z67 65)⟩,⟨Z1175,(R (R Z4647 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨Z2751,Z5996,Z2751,Z2751⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R (R Z7352 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1362,Z5129,Z1362,Z1362⟩,⟨Z2230,Z5633,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6350,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4358,(R Z7647 u24 24),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1474 29),(R Z5363 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z5724,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3048,Z6696,Z3048,Z3048⟩⟩,⟨⟨Z980,Z4531,Z980,Z980⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5445,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z5809,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3339,(R (R (R Z6828 u24 24) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R Z7127 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1229,Z4684,Z1229,Z1229⟩,⟨Z1957,(R (R Z5564 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2780,Z6068,Z2780,Z2780⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4164,(R Z7501 u24 24),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1395,(R (R Z5168 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5653,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2973,Z6416,Z2973,Z2973⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4396,Z7701,(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z5752,Z2435,Z2435⟩,⟨Z3087,Z6729,Z3087,Z3087⟩⟩,⟨⟨Z1009,Z4567,Z1009,Z1009⟩,⟨Z1733,Z5466,Z1733,Z1733⟩,⟨(R u113 Z2616 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R (R Z6877 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z6948,(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),Z4604,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1812 u103 103),Z5490,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,Z5851,Z2662,Z2662⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3824,Z7245,(R (R Z190 u72 72) u84 84)⟩,⟨Z1317,Z4730,Z1317,Z1317⟩,⟨(R u109 Z2116 109),Z5595,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2834 u103 103),Z6190,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z503,(R Z4278 u84 84),(R Z7568 u24 24),Z503⟩,⟨(R u12 Z1421 12),(R Z5329 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2316 109),(R (R Z5684 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,Z6512,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4452,(R (R Z7795 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5404 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),Z5777,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3202,Z6766,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7039,(R u1 Z39 1)⟩,⟨Z1144,(R (R Z4631 u39 39) u103 103),Z1144,Z1144⟩,⟨(R Z1841 u40 40),Z5516,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2714 113),Z5956,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3868,Z7321,(R u8 Z262 8)⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨(R Z2184 u108 108),(R (R Z5617 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2873,Z6250,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z530 15),(R Z4312 u84 84),Z7621,(R u15 Z530 15)⟩,⟨Z1452,(R Z5350 u84 84),Z1452,Z1452⟩,⟨(R u45 Z2333 45),Z5706,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3033,Z6592,Z3033,Z3033⟩⟩,⟨⟨(R Z931 u84 84),Z4496,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5425,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z5796,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3260 u128 128),Z6807,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7103,(R u65 Z71 65)⟩,⟨Z1180,Z4656,Z1180,Z1180⟩,⟨(R u109 Z1917 109),Z5545,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,Z6016,Z2764,Z2764⟩⟩,⟨⟨Z300,Z4134,(R (R Z7369 u64 64) u128 128),Z300⟩,⟨Z1374,Z5138,Z1374,Z1374⟩,⟨(R Z2236 u108 108),Z5638,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2946,Z6360,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z579 12),Z4368,(R Z7657 u24 24),(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),(R Z5369 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R (R Z5729 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3052,(R (R Z6706 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z985 u84 84),Z4546,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u80 Z1646 80),Z5451,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2588 49),Z5816,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3395,Z6834,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R (R Z7144 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4696,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u104 Z1966 104),Z5569,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2784,Z6114,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),Z4182,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1402,Z5174,Z1402,Z1402⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5660,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2979,(R (R Z6448 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z712 80),Z4410,Z7718,(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),(R Z5388 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z5760,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6736 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1042,Z4579,Z1042,Z1042⟩,⟨Z1749,Z5470,Z1749,Z1749⟩,⟨Z2633,(R (R Z5832 u39 39) u103 103),Z2633,Z2633⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z6972 u24 24),(R u65 Z25 65)⟩,⟨Z1127,Z4615,Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z5495,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,Z5856,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R Z7286 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1327,(R Z5076 u84 84),Z1327,Z1327⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R Z2838 u103 103),Z6210,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z7576 u24 24),(R Z507 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5334 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2320 109),Z5689,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3004,Z6528,Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R (R Z7842 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5408 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z5782,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3208 u128 128),Z6770,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7055,(R u1 Z43 1)⟩,⟨Z1148,(R (R Z4636 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u104 Z1850 104),Z5527,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2734,Z5974,Z2734,Z2734⟩⟩,⟨⟨Z282,Z3876,(R (R Z7331 u64 64) u128 128),Z282⟩,⟨Z1353,(R (R Z5107 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2188 u108 108),Z5624,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u104 Z2882 104),Z6272,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4326,(R (R Z7632 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5354 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2337 45),Z5710,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,Z6656,Z3038,Z3038⟩⟩,⟨⟨Z936,Z4510,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z5800,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,Z6816,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R Z7109 u24 24),(R u1 Z91 1)⟩,⟨Z1190,Z4664,Z1190,Z1190⟩,⟨(R Z1945 u40 40),Z5550,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2771,(R (R Z6028 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4151,(R (R Z7394 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1386,Z5150,Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z5642,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2958,(R (R Z6398 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4378,(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5737,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3061,Z6714,Z3061,Z3061⟩⟩,⟨⟨Z992,Z4552,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z5820 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,Z6843,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R (R Z7169 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4706,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u104 Z2068 104),Z5576,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2789,Z6128,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),Z4187,(R (R Z7521 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1407,Z5190,Z1407,Z1407⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5667,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2985,(R Z6458 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4422,(R (R Z7726 u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6747 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1076 93),Z4584,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,Z5474,Z1759,Z1759⟩,⟨Z2644,(R (R Z5836 u39 39) u103 103),Z2644,Z2644⟩,⟨Z3498,(R Z6889 u24 24),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1133,Z4620,Z1133,Z1133⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨(R Z2678 u84 84),Z5860,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,Z7307,(R u65 Z227 65)⟩,⟨Z1333,(R Z5082 u84 84),Z1333,Z1333⟩,⟨Z2156,Z5608,Z2156,Z2156⟩,⟨(R (R Z2863 u24 24) u40 40),Z6224,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4296 u84 84),Z7584,(R Z511 u76 76)⟩,⟨(R u12 Z1429 12),(R Z5340 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2324 109),Z5695,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,Z6552,Z3018,Z3018⟩⟩,⟨⟨Z897,Z4474,Z897,Z897⟩,⟨(R u29 Z1557 29),(R Z5412 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z5788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3233 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R (R Z7067 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1170 u24 24),(R (R Z4642 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 Z1857 104),Z5533,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2746,(R Z5984 u24 24),Z2746,Z2746⟩⟩,⟨⟨Z292,Z3880,Z7344,Z292⟩,⟨Z1357,Z5120,Z1357,Z1357⟩,⟨(R u44 Z2199 44),(R (R Z5628 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2895 49),Z6286,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4340 u39 39) u103 103),(R Z7641 u24 24),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1469 29),(R Z5359 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z5715,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨Z959,(R (R Z4522 u39 39) u103 103),Z959,Z959⟩,⟨(R (R Z1628 u24 24) u64 64),Z5437,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2574,Z5805,Z2574,Z2574⟩,⟨Z3326,(R Z6820 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R Z7116 u24 24),(R u1 Z101 1)⟩,⟨Z1197,Z4671,Z1197,Z1197⟩,⟨(R Z1950 u40 40),(R (R Z5560 u39 39) u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2776,Z6038,Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4159 u39 39) u103 103),(R Z7489 u24 24),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1391,Z5159,Z1391,Z1391⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5646,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2965,Z6406,Z2965,Z2965⟩⟩,⟨⟨Z671,(R (R Z4390 u39 39) u103 103),(R (R (R Z7687 u24 24) u64 64) u128 128),Z671⟩,⟨(R u93 Z1492 93),(R Z5378 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z5744,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u44 Z3068 44),Z6720,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z999,(R (R Z4559 u39 39) u103 103),Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,Z6869,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3799,(R (R Z7187 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1286 93),Z4716,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5580,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R Z2813 u39 39),(R (R Z6168 u64 64) u128 128),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4258 u84 84),Z7552,(R u12 Z471 12)⟩,⟨Z1411,(R Z5318 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2989,(R Z6480 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4434,(R (R Z7758 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z5768,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6752 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1091,(R (R Z4590 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1763,(R (R Z5481 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2648,Z5841,Z2648,Z2648⟩,⟨Z3506,Z6901,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z6921,(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),Z4596,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1799,(R (R Z5486 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2653,Z5848,Z2653,Z2653⟩⟩,⟨⟨(R u12 Z161 12),Z3820,(R Z7233 u24 24),(R u12 Z161 12)⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨Z2822,Z6182,Z2822,Z2822⟩⟩,⟨⟨Z492,(R Z4270 u84 84),Z7564,Z492⟩,⟨(R u12 Z1416 12),(R Z5324 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z6496,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4444,(R (R Z7790 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5401 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z5774,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3180 u64 64),Z6761,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R (R Z7026 u64 64) u128 128),Z35⟩,⟨Z1140,(R (R Z4626 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u44 Z1833 44),Z5511,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2693 49),Z5867,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z247,Z3857,Z7318,Z247⟩,⟨Z1343,Z5091,Z1343,Z1343⟩,⟨Z2180,Z5613,Z2180,Z2180⟩,⟨(R u104 Z2869 104),Z6244,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4308 u84 84),Z7601,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1440,(R Z5347 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z5700,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3030,(R (R Z6567 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z927,Z4490,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5421,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R (R Z5793 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3255,Z6804,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R (R Z7094 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1177,(R (R Z4648 u39 39) u103 103),Z1177,Z1177⟩,⟨(R Z1894 u39 39),Z5542,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2754,Z6006,Z2754,Z2754⟩⟩,⟨⟨(R Z297 u72 72),Z3886,(R (R Z7361 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1368,(R (R Z5130 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2231,Z5634,Z2231,Z2231⟩,⟨(R u113 Z2934 113),(R Z6354 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4362,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1476 29),(R Z5364 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3049,(R (R Z6698 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z981,Z4538,Z981,Z981⟩,⟨(R u80 Z1638 80),(R (R Z5446 u39 39) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2579 49),Z5810,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3341,Z6829,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7133,(R u65 Z116 65)⟩,⟨Z1231,Z4686,Z1231,Z1231⟩,⟨Z1960,(R (R Z5565 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2781,Z6092,Z2781,Z2781⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4175,(R Z7506 u24 24),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1396,(R (R Z5169 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5654,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2975,Z6426,Z2975,Z2975⟩⟩,⟨⟨(R Z696 u13 13),Z4400,Z7702,(R Z696 u13 13)⟩,⟨(R u93 Z1497 93),(R Z5384 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5753 u39 39) u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3093,Z6732,Z3093,Z3093⟩⟩,⟨⟨(R Z1011 u24 24),Z4575,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1735,Z5467,Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R (R Z6880 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z6954,(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),Z4610,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1813 u103 103),Z5491,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,Z5852,Z2665,Z2665⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3826,(R (R Z7247 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1321,Z4731,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z6192,Z2835,Z2835⟩⟩,⟨⟨Z504,(R (R (R Z4281 u39 39) u84 84) u103 103),(R Z7572 u24 24),Z504⟩,⟨Z1422,(R Z5330 u84 84),Z1422,Z1422⟩,⟨(R u109 Z2317 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2998,Z6516,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4454,(R (R Z7796 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5405 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z5778,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3205 u128 128),(R Z6767 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7041 u24 24),(R u1 Z40 1)⟩,⟨Z1145,(R (R Z4632 u39 39) u103 103),Z1145,Z1145⟩,⟨(R u104 Z1845 104),Z5523,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2719 113),Z5960,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3873,Z7323,(R u8 Z263 8)⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨(R Z2185 u108 108),Z5618,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u104 Z2876 104),Z6252,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u15 Z531 15),Z4314,(R (R Z7622 u64 64) u128 128),(R u15 Z531 15)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5351 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),Z5707,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,Z6596,Z3034,Z3034⟩⟩,⟨⟨(R Z932 u84 84),Z4498,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1583 93),Z5426,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z5797,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3261 u128 128),Z6809,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3677,(R (R Z7106 u64 64) u128 128),Z87⟩,⟨Z1181,Z4660,Z1181,Z1181⟩,⟨(R Z1920 u103 103),Z5546,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z6020,Z2768,Z2768⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4138,Z7383,(R u15 (R u8 Z302 8) 15)⟩,⟨Z1380,(R (R Z5140 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z5639,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2947,Z6378,Z2947,Z2947⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4370,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1485 93),(R Z5370 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R (R Z5730 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3054,(R (R Z6708 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z986 u84 84),Z4548,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1649 80),Z5452,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2589 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3397,Z6836,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7158,(R u65 Z126 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4698,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1969,Z5572,Z1969,Z1969⟩,⟨Z2785,(R Z6122 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4183,Z7512,(R u65 Z434 65)⟩,⟨Z1404,Z5182,Z1404,Z1404⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5661,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2982,(R Z6450 u24 24),Z2982,Z2982⟩⟩,⟨⟨Z714,Z4414,Z7720,Z714⟩,⟨(R u29 Z1502 29),(R Z5389 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R (R Z5761 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3102 u108 108),Z6737,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u29 Z1044 29),Z4580,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1750,Z5471,Z1750,Z1750⟩,⟨Z2639,(R (R Z5833 u39 39) u103 103),Z2639,Z2639⟩,⟨Z3493,Z6885,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z6973 u24 24),(R u65 Z26 65)⟩,⟨Z1128,Z4616,Z1128,Z1128⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨Z2675,Z5857,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R (R Z7289 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1328,(R Z5077 u84 84),Z1328,Z1328⟩,⟨(R u44 Z2150 44),Z5604,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2839 u103 103),Z6212,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4286 u84 84),(R (R (R Z7577 u24 24) u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1426,(R Z5335 u84 84),Z1426,Z1426⟩,⟨(R u109 Z2321 109),Z5692,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3005,(R (R Z6530 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z883,Z4467,(R (R Z7847 u64 64) u128 128),Z883⟩,⟨(R u29 Z1554 29),(R Z5409 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z5784,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,Z6773,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7056 u24 24),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z4638 u39 39) u103 103),Z1160,Z1160⟩,⟨(R u104 Z1851 104),Z5529,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2736,Z5978,Z2736,Z2736⟩⟩,⟨⟨Z283,Z3877,(R Z7332 u24 24),Z283⟩,⟨Z1354,Z5110,Z1354,Z1354⟩,⟨Z2189,(R (R Z5625 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u104 Z2885 104),Z6276,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4332,(R Z7633 u24 24),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2338 45),Z5711,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3041,(R (R Z6670 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z941,Z4512,Z941,Z941⟩,⟨(R Z1604 u79 79),Z5433,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2556 113),Z5801,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3319,(R (R Z6817 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R Z7112 u24 24),(R u1 Z92 1)⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨(R Z1946 u40 40),(R (R Z5551 u39 39) u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2773,Z6034,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4155,Z7395,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1388,Z5153,Z1388,Z1388⟩,⟨Z2241,Z5643,Z2241,Z2241⟩,⟨Z2959,(R (R Z6400 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4384,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5375 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z5739,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u44 Z3062 44),Z6715,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z993,Z4555,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5456 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,Z6846,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z7176 u24 24),(R u65 Z130 65)⟩,⟨Z1254,Z4710,Z1254,Z1254⟩,⟨(R u104 Z2070 104),Z5577,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2792,Z6160,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R (R Z7530 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1408,Z5192,Z1408,Z1408⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5668,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2986,(R Z6460 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4426,(R (R Z7729 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6748,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1077 93),Z4585,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,Z5475,Z1760,Z1760⟩,⟨Z2645,(R (R Z5837 u39 39) u103 103),Z2645,Z2645⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,Z6989,(R u65 Z30 65)⟩,⟨Z1134,(R (R Z4622 u39 39) u103 103),Z1134,Z1134⟩,⟨(R u44 Z1826 44),Z5500,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2679 u84 84),Z5861,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R Z7308 u24 24),(R u65 Z232 65)⟩,⟨Z1335,(R Z5086 u84 84),Z1335,Z1335⟩,⟨Z2170,(R (R Z5609 u39 39) u103 103),Z2170,Z2170⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z6231 u64 64) u128 128),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z512,(R Z4298 u84 84),Z7585,Z512⟩,⟨(R u12 Z1430 12),(R Z5341 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2325 109),Z5696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z6556,Z3023,Z3023⟩⟩,⟨⟨Z906,Z4478,Z906,Z906⟩,⟨(R u29 Z1564 29),(R Z5413 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3234 u64 64),Z6793,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,Z7082,(R u65 Z64 65)⟩,⟨(R Z1171 u24 24),(R (R Z4643 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1860,(R (R Z5534 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2748,Z5986,Z2748,Z2748⟩⟩,⟨⟨Z293,Z3881,Z7347,Z293⟩,⟨Z1358,Z5121,Z1358,Z1358⟩,⟨Z2209,(R (R Z5629 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6288,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4342,(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z564 u79 79)⟩,⟨(R u29 Z1470 29),(R Z5360 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3045,(R (R Z6686 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z960,(R (R Z4523 u39 39) u103 103),Z960,Z960⟩,⟨(R (R Z1629 u16 16) u64 64),Z5438,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,Z5806,Z2575,Z2575⟩,⟨Z3328,(R Z6823 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1198,Z4681,Z1198,Z1198⟩,⟨(R u104 Z1951 104),(R (R Z5561 u39 39) u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2777,Z6052,Z2777,Z2777⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4160 u39 39) u103 103),Z7490,(R (R Z352 u79 79) u103 103)⟩,⟨Z1392,Z5164,Z1392,Z1392⟩,⟨(R u44 Z2247 44),Z5650,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2969,Z6408,Z2969,Z2969⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4391 u39 39) u103 103),Z7694,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5379 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z5745,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u44 Z3072 44),Z6721,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z1003,(R (R Z4560 u39 39) u103 103),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z5825 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,Z6872,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z157,Z3810,Z7204,Z157⟩,⟨(R u93 Z1287 93),Z4719,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z5585,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨Z2815,Z6170,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z472 12),(R Z4260 u84 84),Z7555,(R u12 Z472 12)⟩,⟨Z1412,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z5674,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R Z6484 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4437 u39 39) u103 103),(R (R Z7762 u64 64) u128 128),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1510 29),(R Z5397 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2511 113),Z5770,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6753,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1095,(R (R Z4591 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1765,(R (R Z5482 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2649,Z5842,Z2649,Z2649⟩,⟨Z3512,Z6903,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R (R Z6931 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),Z4600,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,(R (R Z5487 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2654,Z5849,Z2654,Z2654⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3821,(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1315,Z4727,Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z5593,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6184,Z2828,Z2828⟩⟩,⟨⟨Z495,(R Z4274 u84 84),(R (R Z7565 u64 64) u128 128),Z495⟩,⟨Z1418,(R Z5325 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z6500,Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,Z7792,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5402 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z5775,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R (R Z7030 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1142,(R (R Z4627 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1834,(R (R Z5513 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z5868,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3861,(R (R Z7319 u64 64) u128 128),(R u8 Z260 8)⟩,⟨Z1344,Z5092,Z1344,Z1344⟩,⟨Z2182,Z5615,Z2182,Z2182⟩,⟨Z2870,(R Z6246 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z522 12),(R Z4310 u84 84),(R (R Z7604 u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1443,(R Z5348 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2331 45),Z5701,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3031,(R (R Z6568 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z929,Z4491,Z929,Z929⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5422,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2549 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3258 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R Z7095 u24 24),(R u65 Z69 65)⟩,⟨Z1178,Z4651,Z1178,Z1178⟩,⟨(R u109 Z1905 109),(R (R Z5543 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6008,Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4126 u84 84),Z7366,Z298⟩,⟨Z1369,Z5132,Z1369,Z1369⟩,⟨Z2232,Z5635,Z2232,Z2232⟩,⟨(R u113 Z2939 113),(R Z6356 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4366,(R Z7654 u24 24),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1477 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3050,(R (R Z6700 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R Z983 u84 84),Z4539,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u80 Z1640 80),Z5448,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2586 49),Z5814,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3392,Z6830,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R (R Z7136 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1236,Z4690,Z1236,Z1236⟩,⟨(R u104 Z1962 104),Z5566,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2782,(R (R Z6098 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4178,(R Z7507 u24 24),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1400,(R (R Z5170 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u44 Z2253 44),(R (R Z5655 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2976,Z6440,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z708 80),Z4402,Z7703,(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),(R Z5385 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5754,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6734,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z1014 u24 24),Z4576,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1736,Z5468,Z1736,Z1736⟩,⟨Z2626,(R (R Z5830 u39 39) u103 103),Z2626,Z2626⟩,⟨Z3467,(R (R Z6882 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R (R Z6958 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1122,Z4611,Z1122,Z1122⟩,⟨(R Z1814 u103 103),Z5493,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,Z5853,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3827,Z7278,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1322,Z4732,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5598,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6196,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z505,(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7573 u24 24),Z505⟩,⟨(R u12 Z1423 12),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2318 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z6520,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4458,Z7833,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5406 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z5780,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3206 u128 128),Z6768,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7042,(R u1 Z41 1)⟩,⟨Z1146,(R (R Z4634 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1847,(R (R Z5524 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z5964,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,Z3874,Z7326,Z267⟩,⟨Z1349,Z5102,Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z5619,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u104 Z2878 104),Z6256,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z554,Z4318,(R (R Z7626 u64 64) u128 128),Z554⟩,⟨(R Z1461 u84 84),(R Z5352 u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2335 45),Z5708,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,(R (R Z6598 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R Z933 u84 84),Z4502,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z5428,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z5798,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3263,Z6812,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3679,(R Z7107 u24 24),Z88⟩,⟨Z1184,Z4662,Z1184,Z1184⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,⟨Z2769,Z6024,Z2769,Z2769⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4142,(R (R Z7387 u64 64) u128 128),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1381,Z5148,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z5640,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2953,Z6386,Z2953,Z2953⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4374,(R Z7673 u24 24),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1486 93),(R Z5372 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u44 Z3055 44),(R (R Z6712 u64 64) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z988,Z4550,Z988,Z988⟩,⟨(R Z1654 u128 128),Z5453,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2590 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3434,Z6837,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R Z7162 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1251 u72 72),Z4700,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1975,Z5574,Z1975,Z1975⟩,⟨Z2786,(R Z6124 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z4184,Z7513,(R u65 Z440 65)⟩,⟨Z1405,Z5184,Z1405,Z1405⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5664 u39 39) u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2983,(R Z6452 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z722,Z4416,(R (R Z7722 u64 64) u128 128),Z722⟩,⟨(R u29 Z1503 29),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6742,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u29 Z1051 29),Z4582,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1752,Z5472,Z1752,Z1752⟩,⟨Z2640,(R (R Z5834 u39 39) u103 103),Z2640,Z2640⟩,⟨Z3495,Z6887,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z6976 u24 24),(R u65 Z27 65)⟩,⟨Z1131,Z4618,Z1131,Z1131⟩,⟨(R u44 Z1820 44),Z5497,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2676 u84 84),Z5858,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R (R Z7291 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1329,(R Z5079 u84 84),Z1329,Z1329⟩,⟨(R u44 Z2151 44),Z5605,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2840,Z6216,Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),(R Z4288 u84 84),Z7579,(R Z509 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5336 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2322 109),Z5693,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R (R Z6532 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z894,Z4468,(R (R Z7848 u64 64) u128 128),Z894⟩,⟨(R u29 Z1555 29),(R Z5410 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z5785,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3211,Z6774,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7057,(R u1 Z45 1)⟩,⟨Z1167,(R (R Z4639 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨Z2742,Z5980,Z2742,Z2742⟩⟩,⟨⟨Z290,Z3878,(R Z7341 u24 24),Z290⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨(R u44 Z2197 44),(R (R Z5626 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2888 u128 128),Z6280,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4338 u39 39) u103 103),(R Z7637 u24 24),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5357 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),Z5712,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3042,(R (R Z6672 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z945,Z4515,Z945,Z945⟩,⟨Z1606,(R (R Z5435 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z5802,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3320,(R Z6818 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R Z7113 u24 24),(R u1 Z99 1)⟩,⟨Z1195,Z4668,Z1195,Z1195⟩,⟨(R Z1947 u40 40),Z5554,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2774,Z6035,Z2774,Z2774⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4156,(R (R Z7396 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R (R Z5157 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u44 Z2243 44),Z5644,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2962,(R Z6402 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5376 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5741,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u44 Z3066 44),Z6717,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z997,Z4556,Z997,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R (R Z6847 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7177,Z139⟩,⟨(R u29 Z1255 29),Z4711,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2073 104),Z5578,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2796,(R (R Z6166 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z455,(R Z4254 u84 84),Z7537,Z455⟩,⟨Z1409,(R Z5315 u84 84),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5670,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2987,(R Z6470 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4429,(R (R Z7731 u64 64) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z5394 u39 39) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6750,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4587,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨Z2646,Z5838,Z2646,Z2646⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z6991 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1136,(R (R Z4623 u39 39) u103 103),Z1136,Z1136⟩,⟨(R u44 Z1827 44),Z5502,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2680 u84 84),Z5863,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7309,(R u65 Z233 65)⟩,⟨Z1336,(R Z5087 u84 84),Z1336,Z1336⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6232 u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4300 u84 84),Z7586,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1431,(R Z5342 u84 84),Z1431,Z1431⟩,⟨(R u109 Z2326 109),Z5697,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3026,Z6560,Z3026,Z3026⟩⟩,⟨⟨Z907,(R (R Z4482 u39 39) u103 103),Z907,Z907⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5415 u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2529 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3235 u64 64),(R Z6794 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7083 u24 24),(R u65 Z65 65)⟩,⟨(R Z1172 u24 24),(R (R Z4644 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z1863 104),Z5538,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2749,Z5988,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),Z3882,Z7349,(R Z294 u72 72)⟩,⟨Z1359,Z5122,Z1359,Z1359⟩,⟨Z2215,(R (R Z5630 u39 39) u103 103),Z2215,Z2215⟩,⟨(R u113 Z2927 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4350,(R Z7643 u24 24),(R u12 Z567 12)⟩,⟨(R u29 Z1472 29),(R Z5361 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z5718,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3046,(R (R Z6688 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z962,(R (R Z4524 u39 39) u103 103),Z962,Z962⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5442,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),Z5807,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3335,(R Z6824 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7124,(R u1 Z103 1)⟩,⟨Z1199,Z4682,Z1199,Z1199⟩,⟨(R u104 Z1953 104),(R (R Z5562 u39 39) u103 103),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2778,(R Z6056 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z354 8),Z4162,Z7496,(R u8 Z354 8)⟩,⟨Z1393,(R (R Z5165 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5651,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2970,Z6412,Z2970,Z2970⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4392 u39 39) u103 103),(R (R Z7696 u64 64) u128 128),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),(R Z5380 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z5749,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3080,Z6722,Z3080,Z3080⟩⟩,⟨⟨Z1004,Z4563,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R (R Z6873 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3811,Z7210,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1292 93),Z4722,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z5586,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨Z2817,Z6172,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z475 12),(R Z4262 u84 84),(R (R Z7556 u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1413,(R Z5321 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z5675,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,(R Z6488 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4438 u39 39) u103 103),(R (R Z7765 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R Z5398 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z5771,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,Z6754,Z3158,Z3158⟩⟩,⟨⟨Z1101,(R (R Z4592 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1788 u39 39),(R (R Z5483 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2650,Z5843,Z2650,Z2650⟩,⟨Z3527,(R Z6905 u24 24),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R Z6947 u24 24),(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),Z4602,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1811,Z5489,Z1811,Z1811⟩,⟨Z2659,Z5850,Z2659,Z2659⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3823,Z7239,(R (R Z189 u72 72) u76 76)⟩,⟨Z1316,Z4728,Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z5594,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,(R Z6188 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z502,(R Z4276 u84 84),(R Z7567 u24 24),Z502⟩,⟨(R u12 Z1419 12),(R Z5326 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2315 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,Z6510,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,Z7794,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5403 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z5776,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),Z6765,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7033 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1143,(R (R Z4628 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u44 Z1838 44),Z5515,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z5954,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3866,(R Z7320 u24 24),(R u8 Z261 8)⟩,⟨Z1345,(R (R Z5094 u39 39) u103 103),Z1345,Z1345⟩,⟨(R Z2183 u108 108),Z5616,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u104 Z2872 104),(R Z6248 u24 24),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4311 u84 84),Z7618,(R u15 Z525 15)⟩,⟨Z1446,(R Z5349 u84 84),Z1446,Z1446⟩,⟨(R u45 Z2332 45),Z5705,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3032,Z6580,Z3032,Z3032⟩⟩,⟨⟨(R Z930 u84 84),Z4494,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3259 u128 128),(R Z6806 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7101,(R u65 Z70 65)⟩,⟨Z1179,Z4652,Z1179,Z1179⟩,⟨(R u109 Z1906 109),Z5544,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6012,Z2762,Z2762⟩⟩,⟨⟨(R Z299 u72 72),Z4130,Z7367,(R Z299 u72 72)⟩,⟨Z1370,Z5133,Z1370,Z1370⟩,⟨Z2235,Z5636,Z2235,Z2235⟩,⟨Z2942,Z6358,Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4367,(R Z7655 u24 24),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5368 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2364 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3051,Z6704,Z3051,Z3051⟩⟩,⟨⟨(R Z984 u84 84),Z4542,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1644 80),Z5449,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2587 49),Z5815,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3393,Z6833,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7141,(R u65 Z118 65)⟩,⟨Z1242,Z4694,Z1242,Z1242⟩,⟨(R u104 Z1963 104),Z5567,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2783,(R (R Z6100 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4179,(R Z7509 u24 24),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1401,(R (R Z5171 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u44 Z2254 44),Z5659,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2978,(R (R Z6446 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z709 80),Z4404,(R (R Z7704 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),(R Z5386 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5757,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3100 u128 128),Z6735,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z1015 u24 24),Z4578,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1737,Z5469,Z1737,Z1737⟩,⟨Z2628,(R (R Z5831 u39 39) u103 103),Z2628,Z2628⟩,⟨Z3488,(R (R Z6883 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z6971 u24 24),(R u65 Z24 65)⟩,⟨Z1125,Z4612,Z1125,Z1125⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨Z2668,Z5854,Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3829,(R (R Z7282 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R Z5073 u84 84),Z1323,Z1323⟩,⟨Z2133,(R (R Z5600 u39 39) u103 103),Z2133,Z2133⟩,⟨(R Z2837 u103 103),Z6200,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4283 u39 39) u84 84) u103 103),(R Z7575 u24 24),(R Z506 u76 76)⟩,⟨Z1424,(R Z5333 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2319 109),Z5688,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,Z6524,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,Z7834,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5407 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,Z5781,Z2522,Z2522⟩,⟨(R Z3207 u128 128),Z6769,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7049,(R u1 Z42 1)⟩,⟨Z1147,(R (R Z4635 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨Z2731,Z5968,Z2731,Z2731⟩⟩,⟨⟨Z281,Z3875,Z7328,Z281⟩,⟨Z1350,Z5106,Z1350,Z1350⟩,⟨Z2187,Z5621,Z2187,Z2187⟩,⟨Z2879,Z6270,Z2879,Z2879⟩⟩,⟨⟨Z558,Z4322,(R (R Z7631 u64 64) u128 128),Z558⟩,⟨(R Z1462 u76 76),(R Z5353 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2336 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3037,(R (R Z6600 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z934,Z4506,Z934,Z934⟩,⟨(R u93 Z1592 93),Z5430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),Z5799,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3317,Z6813,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R Z7108 u24 24),(R u1 Z90 1)⟩,⟨Z1186,Z4663,Z1186,Z1186⟩,⟨Z1943,Z5549,Z1943,Z1943⟩,⟨Z2770,(R (R Z6026 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4146,(R (R Z7391 u64 64) u128 128),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1383,(R (R Z5149 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2239 u108 108),Z5641,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2956,Z6392,Z2956,Z2956⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4376,(R Z7676 u24 24),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1487 93),(R Z5373 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z5734,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u44 Z3060 44),Z6713,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z991,Z4551,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z5819 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3451,(R (R Z6838 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,Z7168,(R u65 Z128 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4702,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 Z2067 104),Z5575,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2787,Z6127,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4186,Z7519,(R u65 Z441 65)⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨(R u44 Z2259 44),Z5666,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2984,(R Z6456 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4418,Z7724,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6744,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1755,(R (R Z5473 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2642,(R (R Z5835 u39 39) u103 103),Z2642,Z2642⟩,⟨Z3496,Z6888,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z6979 u24 24),(R u65 Z28 65)⟩,⟨Z1132,Z4619,Z1132,Z1132⟩,⟨Z1821,Z5498,Z1821,Z1821⟩,⟨(R Z2677 u84 84),Z5859,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R (R Z7292 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1330,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1330,Z1330⟩,⟨(R u44 Z2152 44),Z5607,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2841,Z6220,Z2841,Z2841⟩⟩,⟨⟨Z510,(R Z4294 u84 84),Z7583,Z510⟩,⟨Z1428,(R Z5337 u84 84),Z1428,Z1428⟩,⟨(R u109 Z2323 109),Z5694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,Z6536,Z3009,Z3009⟩⟩,⟨⟨Z895,Z4470,Z895,Z895⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5411 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2526 49),Z5787,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3232 u64 64),Z6777,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7064,(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),(R (R Z4640 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1856 104),Z5532,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2743,(R Z5982 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z291,Z3879,(R (R (R Z7342 u24 24) u64 64) u128 128),Z291⟩,⟨Z1356,Z5117,Z1356,Z1356⟩,⟨(R u44 Z2198 44),(R (R Z5627 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2893,Z6284,Z2893,Z2893⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4339 u39 39) u103 103),(R Z7638 u24 24),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5358 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z5713,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨Z957,Z4518,Z957,Z957⟩,⟨(R (R Z1627 u16 16) u24 24),Z5436,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2558 113),Z5804,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R Z6819 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7114 u24 24),(R u1 Z100 1)⟩,⟨Z1196,Z4670,Z1196,Z1196⟩,⟨(R Z1948 u40 40),(R (R Z5559 u39 39) u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2775,Z6036,Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4158 u39 39) u103 103),(R (R Z7397 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1390,Z5158,Z1390,Z1390⟩,⟨(R u44 Z2244 44),Z5645,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2964,(R Z6404 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4389 u39 39) u103 103),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5377 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5743,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3067,Z6718,Z3067,Z3067⟩⟩,⟨⟨Z998,(R (R Z4558 u39 39) u103 103),Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R (R Z6855 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7182,Z141⟩,⟨(R u93 Z1281 93),Z4714,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5579,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R Z2810 u39 39),(R (R Z6167 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,(R Z4256 u84 84),(R (R Z7538 u64 64) u128 128),Z459⟩,⟨Z1410,(R Z5317 u84 84),Z1410,Z1410⟩,⟨(R u44 Z2263 44),Z5671,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2988,(R Z6472 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z819 80),Z4430,(R (R Z7740 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6751,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),Z4588,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,Z5480,Z1762,Z1762⟩,⟨Z2647,Z5840,Z2647,Z2647⟩,⟨Z3505,(R (R Z6900 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7000 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1137,(R (R Z4624 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1828,Z5507,Z1828,Z1828⟩,⟨Z2681,Z5864,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7311,(R u65 Z239 65)⟩,⟨Z1337,Z5088,Z1337,Z1337⟩,⟨Z2172,Z5611,Z2172,Z2172⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6238,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4302 u84 84),(R (R Z7587 u64 64) u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1432 12),(R Z5345 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2328 109),Z5698,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3028,Z6564,Z3028,Z3028⟩⟩,⟨⟨Z908,(R (R Z4483 u39 39) u103 103),Z908,Z908⟩,⟨(R u29 Z1566 29),(R Z5416 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,Z6795,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7084,(R u65 Z66 65)⟩,⟨(R Z1173 u24 24),(R (R Z4646 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1868 u108 108),Z5540,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2750,Z5992,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u72 72),Z3883,Z7351,(R Z295 u72 72)⟩,⟨Z1360,Z5126,Z1360,Z1360⟩,⟨Z2229,(R (R Z5631 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u113 Z2928 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4352,(R Z7646 u24 24),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),(R Z5362 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z5721,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3047,Z6692,Z3047,Z3047⟩⟩,⟨⟨Z979,Z4530,Z979,Z979⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5443,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),Z5808,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3337,(R Z6826 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7125,(R u1 Z104 1)⟩,⟨Z1200,Z4683,Z1200,Z1200⟩,⟨(R u104 Z1954 104),(R (R Z5563 u39 39) u103 103),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2779,Z6060,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4163,(R (R Z7500 u64 64) u128 128),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1394,(R (R Z5166 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u44 Z2250 44),Z5652,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2972,Z6414,Z2972,Z2972⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4394,Z7699,(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5381 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5751,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3082,Z6725,Z3082,Z3082⟩⟩,⟨⟨Z1005,Z4566,Z1005,Z1005⟩,⟨Z1712,(R (R Z5465 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,Z6875,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3813,(R Z7215 u24 24),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1293 93),Z4723,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),Z5587,(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,⟨Z2818,Z6178,Z2818,Z2818⟩⟩,⟨⟨Z478,(R Z4265 u84 84),(R (R Z7560 u64 64) u128 128),Z478⟩,⟨Z1414,(R Z5322 u84 84),Z1414,Z1414⟩,⟨(R u45 Z2304 45),Z5678,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2992,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4439 u39 39) u103 103),(R (R Z7767 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R Z5399 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z5772,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3175,Z6758,Z3175,Z3175⟩⟩,⟨⟨Z1105,Z4594,Z1105,Z1105⟩,⟨Z1789,(R (R Z5484 u39 39) u103 103),Z1789,Z1789⟩,⟨Z2651,Z5845,Z2651,Z2651⟩,⟨Z3528,Z6906,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35292 ok35292)
