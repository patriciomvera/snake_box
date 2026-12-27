import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s42044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 25636487262) (lf 6125057700878335901710) (lf 57349)) (node (lf 119309428007061) (lf 711654507528044572) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 8855446045267516456984) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 1130533258372415502) (lf 1827027) (lf 1827027))) (node (node (lf 11208417415) (lf 3309861) (lf 17181229094) (lf 11208417415)) (node (lf 1026919682161262724) (lf 1080958479508570156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 7895990176750040891422) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 15570526312) (lf 1990891) (lf 1990891))) (node (node (lf 9961376916589078724614) (lf 3211601) (lf 1153055656032239652) (lf 9961376916589078724614)) (node (lf 1433647) (lf 1080981571400237142) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 8264961095818015064110) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 140754334285892) (lf 7315742763) (lf 7315742763))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 123154966773776) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 131955757547606) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986896947) (lf 8560027915313891016712) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1335431) (lf 3326211) (lf 91269397528596) (lf 1335431)) (node (lf 1269899) (lf 10469269532) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 7895981168451274506268) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1044920335634071572) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187435657) (lf 3359023) (lf 114362497499206) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 963877534721294388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 7379562407478526738462) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 3375457) (lf 1153035866164822072) (lf 10671480967)) (node (lf 16040452239) (lf 5829873768000938803216) (lf 16040452239) (lf 16040452239)) (node (lf 14832771213) (lf 7379517383576880857140) (lf 14832771213) (lf 14832771213)) (node (lf 132507057823917) (lf 1130534362850115672) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517546404981246148614) (lf 131954482479139) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 7084261376612771282968) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1130493675550572552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 7674737322161552801800) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 129752439291926) (lf 2483200005)) (node (lf 1288046537603203086) (lf 878307491057238046) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 499741) (lf 7379517370382741323804) (lf 499741) (lf 499741)) (node (lf 1585320401323098192) (lf 1130522263792844822) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 15944059559947) (lf 3473723) (lf 17181769832) (lf 15944059559947)) (node (lf 1333122668064718856) (lf 12885426211) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 40136939708425) (lf 95669054717996) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 14026940559) (lf 3309929) (lf 1153052359644790852) (lf 14026940559)) (node (lf 131953073684624) (lf 8264852992934283558928) (lf 131953073684624) (lf 131953073684624)) (node (lf 14966907023) (lf 8855401024664405458996) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 1108016360619688046) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782210711) (lf 13087408144) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7084333434206809341976) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1130534357481406472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798361) (lf 6051207673089068548108) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 127554355527716) (lf 1543577607)) (node (lf 1368227) (lf 810742501865848876) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 8265105201110486532124) (lf 175926223011896) (lf 175926223011896)) (node (lf 827459) (lf 16845684774) (lf 827459) (lf 827459))) (node (node (lf 95117487743109) (lf 3342661) (lf 7969876235535350530084) (lf 95117487743109)) (node (lf 24741897609229) (lf 1080973874818842696) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 109962706092076) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1130537659237564472) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 1153056760509939822) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 7084360451406527102992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843409) (lf 7896107289032050409536) (lf 1843409) (lf 1843409)) (node (lf 132507192074449) (lf 90169080578056) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945329673) (lf 878307490654584856) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543159) (lf 8264961083723387158552) (lf 4362543159) (lf 4362543159)) (node (lf 14564384969) (lf 1044920335097200652) (lf 14564384969) (lf 14564384969)) (node (lf 1108019664322756792) (lf 1153012773467504652) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 548871) (lf 17248821441) (lf 7969732108252646506510) (lf 548871)) (node (lf 972878684850667668) (lf 783712101566103580) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499739) (lf 6715326497336932417564) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 698140415546802196) (lf 1728667) (lf 1728667))) (node (node (lf 1122313) (lf 3326247) (lf 118759604551736) (lf 1122313)) (node (lf 3154436103) (lf 11677319203) (lf 3154436103) (lf 3154436103)) (node (lf 1459221259681833026) (lf 7084360459103108497438) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1990819) (lf 15973179502) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 3424599) (lf 1153030367398641702) (lf 87420906365067)) (node (lf 1360112928808026126) (lf 1080987068958376032) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 128107132035209) (lf 8265006131814288850990) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946538) (lf 1044943975603830854) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 810733704834072708) (lf 3391869) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 6346382606463792283672) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 138004279394331) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 8560036922513145774088) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597579) (lf 3482023) (lf 135249863294996) (lf 1597579)) (node (lf 10478164998020038606868) (lf 963856087935901724) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 6715398554930970476572) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1098963531162615828) (lf 15101321431) (lf 15101321431))) (node (node (lf 900803497552822404) (lf 3277107) (lf 17181491270) (lf 900803497552822404)) (node (lf 2617548809) (lf 1080962877555081268) (lf 2617548809) (lf 2617548809)) (node (lf 14430052551) (lf 109961766567966) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3490145) (lf 1153052358839484472) (lf 1187857)) (node (lf 12953444525) (lf 6715317483540607893520) (lf 12953444525) (lf 12953444525)) (node (lf 15906414733) (lf 7379562419573154644020) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 140754334449752) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 702640711203520528) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258007) (lf 8264852997332330070040) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1130504670667014152) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 7969930263337716285448) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 7231862349700968775702) (lf 10000343173)) (node (lf 105014031999119) (lf 10603487262) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 7379562406379015110684) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 1071941933532561430) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 24740152582149) (lf 3375425) (lf 17181818990) (lf 24740152582149)) (node (lf 3020251147) (lf 963877535526600768) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745223) (lf 98967589650476) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 140754334040102) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026940553) (lf 3244397) (lf 1153035867104346182) (lf 14026940553)) (node (lf 1466419) (lf 7379472327789397770256) (lf 1466419) (lf 1466419)) (node (lf 130855843971214) (lf 8265006136212335362102) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129856946281) (lf 76974940848136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900690) (lf 1080971122617221136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 8264925054926368129048) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130538755527983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985305) (lf 107761535320076) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 135250937036836) (lf 2617368583)) (node (lf 3557138469) (lf 878307491996762156) (lf 3557138469) (lf 3557138469)) (node (lf 21475369016) (lf 6641602572536254922782) (lf 21475369016) (lf 21475369016)) (node (lf 942187) (lf 13153894427) (lf 942187) (lf 942187))) (node (node (lf 11611021453) (lf 3260743) (lf 9076680879959936892964) (lf 11611021453)) (node (lf 11068316684945203691532) (lf 14362894422) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125765) (lf 131952938975276) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496389) (lf 3195253) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325255864371) (lf 8855247882485865283600) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948553) (lf 123158187999296) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 108860778528776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573011789929414664) (lf 10200834072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542169) (lf 7896071238244798824472) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 140754333827084) (lf 15101272217) (lf 15101272217)) (node (lf 2056427) (lf 82472901722126) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1153011674090078222) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 810733699330375708) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 7895918118056491204636) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 738675560972320788) (lf 6510321693) (lf 6510321693))) (node (node (lf 4899086345) (lf 3162411) (lf 135252279214136) (lf 4899086345)) (node (lf 30239724199943) (lf 1008913530592428078) (lf 30239724199943) (lf 30239724199943)) (node (lf 1459221259480481796) (lf 8264952079822667284510) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315726437) (lf 16510050422) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3277145) (lf 1153049059096592422) (lf 9731956871)) (node (lf 11745452199) (lf 6641512492847125954576) (lf 11745452199) (lf 11745452199)) (node (lf 8560226109437932765320) (lf 8855337970971087274030) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194661) (lf 140754334302278) (lf 7584194661) (lf 7584194661))) (node (node (lf 47830433718291) (lf 3539325) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424759972) (lf 7379400274593406222360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254355) (lf 698139315229851656) (lf 65426915254355) (lf 65426915254355)) (node (lf 7852564533) (lf 7674674271766769500168) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1153022669609173012) (lf 1089541)) (node (lf 121506572181645) (lf 1008892084880957468) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 8855220867485170778140) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 10066550806) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3473717) (lf 17181573200) (lf 1006739467)) (node (lf 7046750217) (lf 13087719478) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 117658348077086) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 1130504672680280102) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3195235) (lf 8560181070686570725444) (lf 44531361882121)) (node (lf 16174817455) (lf 8264843985735028801552) (lf 16174817455) (lf 16174817455)) (node (lf 129756332327052) (lf 8855301945472603127860) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449960495) (lf 1130537662458789992) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615582834823) (lf 878296495001272336) (lf 100615582834823) (lf 100615582834823)) (node (lf 11437512781245968695318) (lf 6715389545532692463640) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311441649815) (lf 1130512367248523272) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1153040260990173192) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 1153022669743390742) (lf 11074117765)) (node (lf 999903581552459918) (lf 963859941058854942) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 8855301932278463594524) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 1107970730551590934) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9887652990688889487364) (lf 3506497) (lf 6789149506826970382372) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 1080971125838446656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 7084369473998944649260) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118569510) (lf 1130517868027969592) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3422724115) (lf 3162479) (lf 1153051260267364422) (lf 3422724115)) (node (lf 3691405331) (lf 6641611572038928285712) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192777) (lf 8855337975369133785142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 6124958618387998687240) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1253401) (lf 711652308504789016) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 98966247473176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 1130484879725854732) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443449529) (lf 129751768203276) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 108862791794726) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 11543273516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 94568603549726) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 13288824902) (lf 1925349) (lf 1925349))) (node (node (lf 11611119757) (lf 3424585) (lf 1153030367264423972) (lf 11611119757)) (node (lf 11068532865973856010252) (lf 16107044899) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 6715425586424339398702) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 1130522266879852612) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182836929063844724740) (lf 3342709) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 8264961079325340647440) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948497) (lf 8855446067257749012544) (lf 16174948497) (lf 16174948497)) (node (lf 16175177937) (lf 129751499767816) (lf 16175177937) (lf 16175177937))) (node (node (lf 84122774184073) (lf 963853888912646168) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 7896107267041817853976) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 16845488142) (lf 761939) (lf 761939)) (node (lf 208914994790460) (lf 90169483231246) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1153029266276384782) (lf 1335429)) (node (lf 221195) (lf 864776894858919964) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 6641602571436743295004) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 1130504671472320532) (lf 1810589) (lf 1810589))) (node (node (lf 110511187370119) (lf 3375405) (lf 118760409858116) (lf 110511187370119)) (node (lf 100617059360903) (lf 900827139937992756) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369543813) (lf 100066161770526) (lf 15369543813) (lf 15369543813)) (node (lf 7852630117) (lf 2097403) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3391835) (lf 8560172056890246201400) (lf 96217938911371)) (node (lf 11745419407) (lf 83572547584016) (lf 11745419407) (lf 11745419407)) (node (lf 1486246156182241290) (lf 8265105211006091182126) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177963) (lf 1044953871208480856) (lf 16175177963) (lf 16175177963))) (node (node (lf 30238650327059) (lf 3441023) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 8855139800492854706200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 9127026696) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615604) (lf 7674728314962298044424) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 108861718052886) (lf 4630585349)) (node (lf 990895282651873420) (lf 1080971123422527516) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 7896017197248293535772) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3277113) (lf 17181638744) (lf 11476770955)) (node (lf 7046897673) (lf 1008906383028650038) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 8855401012569777553438) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1130517866820010022) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080250834952) (lf 3342691) (lf 1153035866970128452) (lf 1225023080250834952)) (node (lf 16174653585) (lf 6641539514444890226704) (lf 16174653585) (lf 16174653585)) (node (lf 16040730823) (lf 117659824472116) (lf 16040730823) (lf 16040730823)) (node (lf 132507192090799) (lf 1130534364192292972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 900827137522073616) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 7895981166252251250712) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 1044920334828765192) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896633) (lf 78074720927756) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 107763145932836) (lf 13221798021)) (node (lf 319523) (lf 1008893184392585246) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8855337961075482624028) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 11007123492) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293049483) (lf 3195205) (lf 1153012775078117412) (lf 95118293049483)) (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 105564659515436) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1130531062167699512) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3285391) (lf 1153049061915164752) (lf 12013707411)) (node (lf 12148170899) (lf 7895990169053459496976) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756680) (lf 8265105215404137693238) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107241) (lf 81372987424776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 783709901133471768) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1130494775330652172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 7969732107153134878732) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 129753513033766) (lf 13355786375)) (node (lf 125906229436549) (lf 1008900880973791267) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 6715398556030482104350) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 14496235547) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 3195211) (lf 9076843009546522525732) (lf 17043571204103)) (node (lf 15906218149) (lf 1008923970718318627) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013061) (lf 8264952088618760306734) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145161) (lf 1130534361507938372) (lf 16175145161) (lf 16175145161))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 109960827043856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 8265105225299742343240) (lf 16175079633) (lf 16175079633)) (node (lf 17248952529) (lf 17180983304) (lf 17248952529) (lf 17248952529))) (node (node (lf 119307280507017) (lf 1008895936929988632) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 123155503644696) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 972862741193359374) (lf 1827037) (lf 1827037)) (node (lf 7986864223) (lf 118756785979406) (lf 7986864223) (lf 7986864223)))))) (node (node (node (node (node (lf 90117) (lf 210014640652382) (lf 6789140487533087719438) (lf 90117)) (node (lf 119309428007049) (lf 878288799225069596) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 6346391615862070296604) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1071941932995690510) (lf 2056415) (lf 2056415))) (node (node (lf 13355901063) (lf 3326245) (lf 107764488110136) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 878307492130979886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 8264925058224903012382) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 16846225512) (lf 1925315) (lf 1925315))) (node (node (lf 9961448974183116652550) (lf 3244369) (lf 8560118003799113007142) (lf 9961448974183116652550)) (node (lf 61026049810471) (lf 1080987063388209187) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 8855256906177794457646) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 1130517868967493702) (lf 7449960523) (lf 7449960523))) (node (node (lf 702645114753925252) (lf 3187075) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916265447589) (lf 131951059927056) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178546321) (lf 131956428636256) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896691) (lf 1153011673687425032) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597575) (lf 3350935) (lf 101165002326036) (lf 1597575)) (node (lf 1286173) (lf 10940022812) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 8264916049926136627228) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 1130531059751780372) (lf 778327) (lf 778327))) (node (node (lf 684626317392527492) (lf 3408175) (lf 118760544075846) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 1008905279020367907) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 105563719991326) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 972867689868099620) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 3408225) (lf 1153040264211398712) (lf 11745222791)) (node (lf 96218744414351) (lf 6346382602065745772560) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513037) (lf 100067638165556) (lf 15906513037) (lf 15906513037)) (node (lf 16175177901) (lf 1098997066737025112) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546408279781031942) (lf 131952334995523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424767508503) (lf 7379409281792660979736) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 747682759421771784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7969885227341442498568) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 130851950936086) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 900806791724818462) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 100066027552796) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179345) (lf 1044920335768289302) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 24740152582155) (lf 3506491) (lf 135255768875116) (lf 24740152582155)) (node (lf 1333122668064702472) (lf 12886237248) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 48933703852103) (lf 7895990184446622285868) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940489) (lf 3342697) (lf 1153055658179723332) (lf 9731940489)) (node (lf 1080969475363537040) (lf 8855148803294062952464) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 16040648847) (lf 8855446060660679245876) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1130538762373087342) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 963859940119330832) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 7379481339386699038744) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1098963530357309448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798329) (lf 90169349013516) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 129753378816036) (lf 2617319431)) (node (lf 1400995) (lf 878300894926897196) (lf 1400995) (lf 1400995)) (node (lf 175926223011896) (lf 8855401011470265925660) (lf 175926223011896) (lf 175926223011896)) (node (lf 942183) (lf 12348489755) (lf 942183) (lf 942183))) (node (node (lf 9731940485) (lf 3162439) (lf 8560172045895129923620) (lf 9731940485)) (node (lf 59926403964965) (lf 14362001443) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 7896107278036934131756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1130538758749208632) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7379508356586416799760) (lf 1482805) (lf 1482805)) (node (lf 1974481) (lf 8265042170506912530496) (lf 1974481) (lf 1974481)) (node (lf 16175194345) (lf 91268592222216) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846101) (lf 900809545872900120) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 8855256894083166552088) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 1071941932861472780) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153056760108089528) (lf 1153022669072302092) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 155659) (lf 141303419248833) (lf 8560027918612425900046) (lf 155659)) (node (lf 7969822186296669536392) (lf 878297595318222876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417835) (lf 7084261378811794538524) (lf 417835) (lf 417835)) (node (lf 1126021967398977690) (lf 1130485979774369812) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 13745036271621) (lf 3375401) (lf 127555697705016) (lf 13745036271621)) (node (lf 6912598055) (lf 11678277678) (lf 6912598055) (lf 6912598055)) (node (lf 1459205866317692932) (lf 7379508364282998194206) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1597603) (lf 16846274670) (lf 1597603) (lf 1597603))) (node (node (lf 96216999387275) (lf 3490135) (lf 1153035864956862502) (lf 96216999387275)) (node (lf 1360147563759878182) (lf 5829855753602429288464) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 128107668906121) (lf 109962840309806) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1130531063107223622) (lf 1941613) (lf 1941613))) (node (node (lf 810733705035423876) (lf 3416479) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103915996881045) (lf 6420169582758764707864) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 698134917183275016) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1153012773199069192) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 3514795) (lf 17181081620) (lf 1335443)) (node (lf 10478164998020038606860) (lf 963856087936163868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 95667980976156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423))) (node (node (lf 900803498022609030) (lf 3326259) (lf 118761215164496) (lf 900803498022609030)) (node (lf 7046750245) (lf 1080971125033140276) (lf 7046750245) (lf 7046750245)) (node (lf 15503794375) (lf 7896107270340352737310) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1130537657895387172) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3514795) (lf 1153055657374416952) (lf 9346855575561)) (node (lf 11745468561) (lf 7084252365015470014480) (lf 11745468561) (lf 11745468561)) (node (lf 15906611341) (lf 105565196386356) (lf 15906611341) (lf 15906611341)) (node (lf 7584211051) (lf 1130533264412213352) (lf 7584211051) (lf 7584211051))) (node (node (lf 87421443301511) (lf 878287698908119056) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 8855148807692109463576) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 882790748243132424) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880247) (lf 8560226073697495678984) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 8560027923010472411158) (lf 11074084997)) (node (lf 855771350710796430) (lf 10603749406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 105563585773596) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 1130534358420930582) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957921293) (lf 3408193) (lf 135256305746036) (lf 24740957921293)) (node (lf 7181017131) (lf 1008911880586788928) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964745) (lf 7896017206044386557996) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 882806692436803640) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 3260781) (lf 8560262136579375169606) (lf 936828446616682632)) (node (lf 3691421747) (lf 94567664025616) (lf 3691421747) (lf 3691421747)) (node (lf 130856783577230) (lf 109963377180726) (lf 130856783577230) (lf 130856783577230)) (node (lf 62129856946257) (lf 5534662808028219293704) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026202252887867526) (lf 734172511369134104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8855220865286147522584) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 140747891343368) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 108861046964236) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 17181212708) (lf 4764852231)) (node (lf 3020201989) (lf 900827139401121836) (lf 3020201989) (lf 3020201989)) (node (lf 12953575609) (lf 6715389548831227346974) (lf 12953575609) (lf 12953575609)) (node (lf 942147) (lf 13154607172) (lf 942147) (lf 942147))) (node (node (lf 95118293049477) (lf 3293511) (lf 1153029267752779812) (lf 95118293049477)) (node (lf 11068532865973856059428) (lf 15033720928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 8265105209906579554348) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 1130512371275055172) (lf 7047274569) (lf 7047274569))) (node (node (lf 29139004497941) (lf 3228021) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 7379517363785671557136) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 131954281152576) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856721) (lf 114358336749576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028832560988180) (lf 10939990040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 8265006119719660945432) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 698139315632504846) (lf 14564270233) (lf 14564270233)) (node (lf 7852630109) (lf 6051207674188580175886) (lf 7852630109) (lf 7852630109))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 8560036925811680657422) (lf 1106053)) (node (lf 237595) (lf 878300893853155356) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 8264852999531353325596) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 747682760227078164) (lf 761885) (lf 761885))) (node (node (lf 4899151881) (lf 3244331) (lf 17181376568) (lf 4899151881)) (node (lf 56628540203047) (lf 1080959579020197934) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369576645) (lf 8855247890182446678046) (lf 15369576645) (lf 15369576645)) (node (lf 7852597349) (lf 16846340214) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3293529) (lf 1153051258119880742) (lf 96217938927759)) (node (lf 11745452175) (lf 6715299469142098378768) (lf 11745452175) (lf 11745452175)) (node (lf 8560262138234951729288) (lf 117659421818926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194605) (lf 1130522267685158992) (lf 7584194605) (lf 7584194605))) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 85772107743256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1130484879457419272) (lf 48934106587159) (lf 48934106587159)) (node (lf 1675403390463279156) (lf 8560117987306438590472) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 872488965) (lf 3260681) (lf 90170020102166) (lf 872488965)) (node (lf 846763051944411276) (lf 1008913529384468508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 7084360458003596869660) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 10403102742) (lf 1826975) (lf 1826975))) (node (node (lf 2885787659) (lf 3359031) (lf 127557845188696) (lf 2885787659)) (node (lf 3825508361) (lf 963870386754863158) (lf 3825508361) (lf 3825508361)) (node (lf 15503909063) (lf 123155906297886) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 1130511269750145062) (lf 16443547845) (lf 16443547845))) (node (node (lf 1224988445433233416) (lf 3228003) (lf 1153030369411907652) (lf 1224988445433233416)) (node (lf 16174669969) (lf 8855139796094808195088) (lf 16174669969) (lf 16174669969)) (node (lf 129757137731724) (lf 109963242962996) (lf 129757137731724) (lf 129757137731724)) (node (lf 7449927727) (lf 1108013062084804712) (lf 7449927727) (lf 7449927727))) (node (node (lf 118207768879239) (lf 810737552788455440) (lf 118207768879239) (lf 118207768879239)) (node (lf 11437512781245968597014) (lf 7084324427007554584600) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135804116164807) (lf 1130517864806744072) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 1153049057083326472) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 1153029266813255702) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 963857187447791646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 109961632350236) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 1130538756467507222) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321394720907) (lf 3522881) (lf 7231871364596804927524) (lf 86321394720907)) (node (lf 11745468587) (lf 13423108168) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 100067101294636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 972878684984377400) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422740499) (lf 3211631) (lf 1153055658313941062) (lf 3422740499)) (node (lf 7717969971) (lf 6715398548333900709904) (lf 7717969971) (lf 7717969971)) (node (lf 53331750363153) (lf 117659958689846) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171728) (lf 6789041405042750504968) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13745439023113) (lf 878288798956634136) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7896017195049270280216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 10403020812) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248887001) (lf 135249326424076) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 114360350015526) (lf 9597689991)) (node (lf 99517413499013) (lf 13087637548) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 7895981169550786134046) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 16845946950) (lf 1990885) (lf 1990885))) (node (node (lf 6346382602072256233604) (lf 3457353) (lf 8560262117887677497380) (lf 6346382602072256233604)) (node (lf 11611234469) (lf 16107462768) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906183) (lf 7084360467899201519662) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257865) (lf 1044942876092203076) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 3162487) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 7379562399781945344016) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 117661166649416) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314385) (lf 130851011411976) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462613) (lf 963859940656201752) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 8265042148516679974936) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 738675560569667598) (lf 761883) (lf 761883)) (node (lf 208914994659388) (lf 91268994875406) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1153049057485979662) (lf 1597573)) (node (lf 1286299) (lf 878307490923020316) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 7084324429206577840156) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 882790749048438804) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3391789) (lf 127556503011396) (lf 84122371432581)) (node (lf 127005875364007) (lf 12080021539) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 7896026205547059920926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480971) (lf 3490139) (lf 1153029269094957112) (lf 10671480971)) (node (lf 16040452263) (lf 7895891089861657165840) (lf 16040452263) (lf 16040452263)) (node (lf 14832771269) (lf 8855401021365870575662) (lf 14832771269) (lf 14832771269)) (node (lf 132507057873069) (lf 1130531064315183192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47830836371463) (lf 3473791) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 6346391613663047041048) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 10402988040) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 7969876220142187741192) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 114359276273686) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 774708756708950046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499765) (lf 8264952078723155656732) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 882790749182656534) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3359035) (lf 129757942218856) (lf 11476787339)) (node (lf 1333096278577676296) (lf 1008906378532118582) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535120453701) (lf 8855446048566051340318) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 972868789379727398) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3424615) (lf 8560262135479863541828) (lf 9731956877)) (node (lf 16174817425) (lf 6715326490739862650896) (lf 16174817425) (lf 16174817425)) (node (lf 14027382927) (lf 123157382692916) (lf 14027382927) (lf 14027382927)) (node (lf 16175194343) (lf 1130537662727225452) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 9663963152) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8264916047727113371672) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1130531058946473992) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249001705) (lf 6051171644292049518604) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 108862657576996) (lf 7231862348606289805445)) (node (lf 352291) (lf 1008913529518686238) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 117658213859356) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 16845668388) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10537246859) (lf 3227973) (lf 8560118002699601379364) (lf 10537246859)) (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 7896071249239915102252) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1130533261190987832) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3342703) (lf 1153055658985029712) (lf 14161191059)) (node (lf 16308936883) (lf 8264925050528321617936) (lf 16308936883) (lf 16308936883)) (node (lf 1513271052884049936) (lf 8855401025763917086774) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419363565) (lf 1153002877594271752) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346057) (lf 810731499300347928) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558581) (lf 7379517368183718068248) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346862616) (lf 828747552983023628) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1153056760913527000) (lf 8560027917512914272268) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 130853024677926) (lf 10134610055)) (node (lf 810742502000967812) (lf 1008900885470511148) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 7084333437505344225310) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 14496784472) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3244363) (lf 1153049058962374692) (lf 25840603766799)) (node (lf 15906218125) (lf 1008923977362178134) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035269) (lf 8855247898978539700270) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 1130537660042870852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339658901) (lf 3277175) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 7896107262643771342864) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206673) (lf 8855401035659521736776) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014928) (lf 6125057697579801018376) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119309428007063) (lf 1008889885857701912) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639129) (lf 131951596797976) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 1130522263255973902) (lf 1810643) (lf 1810643)) (node (lf 210014640652382) (lf 127552879132686) (lf 210014640652382) (lf 210014640652382)))))) (node (node (node (node (node (lf 155655) (lf 17248952545) (lf 7231862345302922264590) (lf 155655)) (node (lf 828746454143238280) (lf 774704900767768604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 6420178592157042720796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 1130534357884059662) (lf 1826971) (lf 1826971))) (node (node (lf 13356032135) (lf 3162407) (lf 108863999754296) (lf 13356032135)) (node (lf 1368103) (lf 900815587817930787) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8855220868584682405918) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 15838961772) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879765196806) (lf 3293521) (lf 1153022670817132582) (lf 9961448981879765196806)) (node (lf 61026049810447) (lf 1080987066810892384) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668971721) (lf 105564793733166) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 972886381565771846) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733705035423890) (lf 3219847) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973625493) (lf 8855446040869469945872) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 8855446079352376918102) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 6789149491433807593480) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1204363) (lf 3416479) (lf 118757188632596) (lf 1204363)) (node (lf 10478020865789331144716) (lf 10469531676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 8855211860285916020764) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1130533258775068692) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379382255801213173892) (lf 3457327) (lf 127556637229126) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 8265006123018195828766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1044925283906158628) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 3440993) (lf 1153049060304551992) (lf 11745353871)) (node (lf 131403384938639) (lf 6420169578360718196752) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611397) (lf 8264961099116549947444) (lf 15906611397) (lf 15906611397)) (node (lf 15906676909) (lf 1130537661385048152) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301523) (lf 734170311808974864) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 86871619387416) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 1130494775062216712) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8560181037701221892104) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 135249997512726) (lf 4630814725)) (node (lf 1288081172555055126) (lf 900806791725080606) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12953559213) (lf 7896026204447548293148) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 1130531059885998102) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740957888523) (lf 3522875) (lf 17181802604) (lf 24740957888523)) (node (lf 1400875) (lf 12885450816) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 1130537658029604902) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697043081) (lf 3178861) (lf 7969930297422576746566) (lf 114908697043081)) (node (lf 131954281660560) (lf 6641602564839673528336) (lf 131954281660560) (lf 131954281660560)) (node (lf 130856783577286) (lf 7379562420672666271798) (lf 130856783577286) (lf 130856783577286)) (node (lf 1080995317913796782) (lf 140754334629998) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6715326495144419672198) (lf 1008913528579162128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 95667712540696) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1130537656016338952) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 91268860657676) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 130852890460196) (lf 4764803079)) (node (lf 1466531) (lf 819749701120606252) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 8855446047466539712540) (lf 175926223011896) (lf 175926223011896)) (node (lf 843843) (lf 12349300792) (lf 843843) (lf 843843))) (node (node (lf 95118293082253) (lf 3211591) (lf 8707745998485074772004) (lf 95118293082253)) (node (lf 59926403964941) (lf 14362632278) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 117659287601196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 140754334187576) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 3539313) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579237) (lf 98965710602256) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712273) (lf 8855337980866691924032) (lf 1712273) (lf 1712273)) (node (lf 17248952559) (lf 101164197019656) (lf 17248952559) (lf 17248952559))) (node (node (lf 48932092846089) (lf 900803493190197272) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655833) (lf 7379562404179991855128) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 1098963530625744908) (lf 14564384921) (lf 14564384921)) (node (lf 1153055660596461752) (lf 1153029266142167052) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 286739) (lf 141303352131776) (lf 8707601871202370748430) (lf 286739)) (node (lf 972878684850667656) (lf 810733698323603484) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1414163271698956314) (lf 7379409283991684235292) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1810525) (lf 10403086356) (lf 1810525) (lf 1810525))) (node (node (lf 1677860873) (lf 3424553) (lf 129754720993336) (lf 1677860873)) (node (lf 3691307015) (lf 963865983540641827) (lf 3691307015) (lf 3691307015)) (node (lf 11953940559313576148996) (lf 98966650126366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 16375832692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956875) (lf 3178841) (lf 8560262118987189125158) (lf 9731956875)) (node (lf 1360147563759878158) (lf 6346364587667236257808) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8560262142083443769540) (lf 7896107279136445759534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194667) (lf 1071965573368102982) (lf 7584194667) (lf 7584194667))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 6641530511643681980440) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771729391762) (lf 1130480481410842632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 7231952413996934955016) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7231862348601457147924) (lf 1597587)) (node (lf 85837127663780156267462668) (lf 1008892084880695324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 7895990175650529263644) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 1107970730417373204) (lf 15101321375) (lf 15101321375))) (node (node (lf 900803498022609028) (lf 3391797) (lf 127557308317776) (lf 900803498022609028)) (node (lf 3825524745) (lf 12215148598) (lf 3825524745) (lf 3825524745)) (node (lf 13490512007) (lf 8265042151815214858270) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 140754334023716) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 3539297) (lf 7674737355146901635140) (lf 44531361898509)) (node (lf 16174669997) (lf 7379400270195359711248) (lf 16174669997) (lf 16174669997)) (node (lf 129757137731780) (lf 7896071253637961613364) (lf 129757137731780) (lf 129757137731780)) (node (lf 7584211047) (lf 1071984265065775208) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985504407) (lf 734173610343907344) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437233557518980268054) (lf 6420241640352802766872) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122610110881943) (lf 1130511267736879112) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 1153035862943596552) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 8781388851895389683734) (lf 13221568645)) (node (lf 999886538786652302) (lf 13087522846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 7896071240443822080028) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 1098963531296833558) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888517) (lf 3440961) (lf 17181868148) (lf 24740957888517)) (node (lf 3154468875) (lf 1008913531800387648) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1130511270958104632) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3309933) (lf 1153040265150922822) (lf 1204243)) (node (lf 3557187603) (lf 8264916043329066860560) (lf 3557187603) (lf 3557187603)) (node (lf 130856783495310) (lf 7896107283534492270646) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856913489) (lf 78074452492296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551489900678) (lf 702645109250031640) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 6715425574329711493144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 140754333794312) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580633) (lf 114358605185036) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 101166210285606) (lf 2617434119)) (node (lf 6778363941) (lf 11543085091) (lf 6778363941) (lf 6778363941)) (node (lf 17248559295) (lf 7084324430306089467934) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 16845930564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537246853) (lf 3342663) (lf 7969885242734605287460) (lf 10537246853)) (node (lf 11068532857727317475340) (lf 15033172035) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 8855401020266358947884) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 1130517868833275972) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004465157) (lf 3277173) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987412517) (lf 100065222246416) (lf 64324987412517) (lf 64324987412517)) (node (lf 16175079633) (lf 8265105220901695832128) (lf 16175079633) (lf 16175079633)) (node (lf 16175177961) (lf 118756383326216) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573028832560988168) (lf 10201096216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 8855301930079440338968) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 1130485979371716622) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852630077) (lf 6789077437138304417806) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8560117990604973473806) (lf 1138821)) (node (lf 253979) (lf 819740898585133084) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 8855148809891132719132) (lf 1548443) (lf 1548443)) (node (lf 1843421) (lf 1130494775867523092) (lf 1843421) (lf 1843421))) (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 108864805060676) (lf 79791760533807327459983364)) (node (lf 56628003266567) (lf 878307492533633076) (lf 56628003266567) (lf 56628003266567)) (node (lf 13490495621) (lf 7084369466302363254814) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 2097179) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671497359) (lf 3342681) (lf 1153055656166457382) (lf 10671497359)) (node (lf 16040452267) (lf 7084234350616960499728) (lf 16040452267) (lf 16040452267)) (node (lf 8560262142083443769480) (lf 123156980039726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693613) (lf 1044949473161969744) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 7895909108658213191704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 698140414741495816) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 1153022668803866632) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 91269531746326) (lf 1409359877)) (node (lf 990878240020267148) (lf 1080953531236483100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532541) (lf 7379508363183486566428) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 16845553686) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3424567) (lf 134154915053656) (lf 5033287691)) (node (lf 7046897701) (lf 963877534855512118) (lf 7046897701) (lf 7046897701)) (node (lf 14430036103) (lf 131951999451166) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 891803996086911014) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851340) (lf 3260771) (lf 7969930296323065118788) (lf 1225023080250851340)) (node (lf 12953428113) (lf 6346391609265000529936) (lf 12953428113) (lf 12953428113)) (node (lf 129757137633420) (lf 7896107282434980642868) (lf 129757137633420) (lf 129757137633420)) (node (lf 13503521126143666995246) (lf 1130538761970434152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782161559) (lf 819744752043212816) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 7379472332187444281368) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 972862740790706184) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001717) (lf 1153051256106614792) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 91270471270436) (lf 11074183301)) (node (lf 1335331) (lf 1008893184392323102) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 7896107269240841109532) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 140754333909014) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95117487743115) (lf 3547567) (lf 7969741127546529169444) (lf 95117487743115)) (node (lf 11611234443) (lf 13422362691) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 7896026213243641315372) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 1130522266074546232) (lf 16577798375) (lf 16577798375))) (node (node (lf 5570224147) (lf 3244399) (lf 8560262142076933308496) (lf 5570224147)) (node (lf 92487031301390908245950482) (lf 7084333429808762830864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 123157516910646) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138960) (lf 8559928836122088685576) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 31337759301653) (lf 774702701744513048) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 8264952076524132401176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977352) (lf 16845471756) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17248886969) (lf 17181016076) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 118758396592166) (lf 10134560903)) (node (lf 125906229502117) (lf 963864884028997667) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8264916051025648255006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 13959913552) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3539273) (lf 1153040262869221412) (lf 1171471)) (node (lf 12684992677) (lf 16107044931) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125705) (lf 98967723868206) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145189) (lf 1130531062973005892) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516071190675) (lf 3211639) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 105562780467216) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948553) (lf 123158724870216) (lf 16174948553) (lf 16174948553)) (node (lf 17248952553) (lf 134149546344456) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280507029) (lf 963853888912908312) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639157) (lf 8855337958876459368472) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 828747553117241358) (lf 778267) (lf 778267)) (node (lf 208914457788476) (lf 101164599672846) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 82473304375316) (lf 1138823)) (node (lf 1302683) (lf 900805692213452828) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 7379472334386467536924) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 972862741596012564) (lf 6510338135) (lf 6510338135))) (node (node (lf 110510650499205) (lf 3440941) (lf 135253084520516) (lf 110510650499205)) (node (lf 819750800901554310) (lf 12080930868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 828752501791981604) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3539291) (lf 1153030368606601272) (lf 11745222795)) (node (lf 12819226767) (lf 8264825971336519286800) (lf 12819226767) (lf 12819226767)) (node (lf 15906513093) (lf 8855446057362144362542) (lf 15906513093) (lf 15906513093)) (node (lf 15906726061) (lf 1130533263338471512) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796967) (lf 6420178589958019465240) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 16845438984) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 8560172030501967134728) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 118757322850326) (lf 2483134469)) (node (lf 1302559) (lf 819744752982736926) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 8855247889082935050268) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 1130511268676403222) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 765696608578928779) (lf 3391803) (lf 130857453863016) (lf 765696608578928779)) (node (lf 1333122668064718884) (lf 1008913531129298998) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 48933166964805) (lf 6641611587432091074604) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 1130522264866586662) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956873) (lf 3178857) (lf 1153040265016705092) (lf 9731956873)) (node (lf 105564794618000) (lf 7084261372214724771856) (lf 105564794618000) (lf 105564794618000)) (node (lf 16040845521) (lf 131953475846196) (lf 16040845521) (lf 16040845521)) (node (lf 132507192058031) (lf 140754334613612) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488007) (lf 10939924496) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 8855211858086892765208) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 81373255860236) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1105927) (lf 3277079) (lf 114360215797796) (lf 1105927)) (node (lf 417827) (lf 1080953531370700830) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 123155772080156) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843877) (lf 11140382747) (lf 843877) (lf 843877))) (node (node (lf 11610988683) (lf 3260741) (lf 1153022670682914852) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 1008916280780783688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 8265006130714777223212) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1071957876786708536) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 3375473) (lf 1153051261475323992) (lf 12013723795)) (node (lf 12282388627) (lf 8855220860888101011472) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756624) (lf 8855446061760190873654) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194349) (lf 82472499068936) (lf 16175194349) (lf 16175194349))) (node (node (lf 48932092846103) (lf 810737553325326360) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 100065759117336) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 882790748511567884) (lf 15101272279) (lf 15101272279)) (node (lf 1153056760913526968) (lf 9076536751577721241612) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 134151559610406) (lf 11208351879)) (node (lf 1026919682631049378) (lf 1008900880973979692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 7379481342685233922078) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 16846094424) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3293515) (lf 1153051257985663012) (lf 25840603750411)) (node (lf 130303739076749) (lf 1080981565829988387) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 100067235512366) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1107993270875504708) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3309943) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 8265042144118633463824) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 8855446071655795523656) (lf 16174948497) (lf 16174948497)) (node (lf 7986913395) (lf 6789140484234552836104) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 8265105198911463276568) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 1044920335231418382) (lf 2056413) (lf 2056413)) (node (lf 25636552814) (lf 135249460641806) (lf 25636552814) (lf 25636552814)))))) (node (node (node (node (node (lf 286727) (lf 17248952513) (lf 7305649321597894688782) (lf 286727)) (node (lf 972861642219094152) (lf 878296495806578716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 6641539521041959993372) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1098963530759962638) (lf 2056403) (lf 2056403))) (node (node (lf 7305658333200028598407) (lf 3227943) (lf 114361557975096) (lf 7305658333200028598407)) (node (lf 3691372583) (lf 900827139535339566) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 6715425577628246376478) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 16846258284) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879698046982) (lf 3408215) (lf 1153029267886997542) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 1080987063388209219) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 7896071250339426730030) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 1130522267014070342) (lf 16040943787) (lf 16040943787))) (node (node (lf 810731505810817156) (lf 3375485) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 5829873772398985314328) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 2056219) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 7969741112153366380552) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335435) (lf 3449251) (lf 127553281785876) (lf 1335435)) (node (lf 10478164980977407000588) (lf 13087506460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 6641611578635998052380) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 1130534358286712852) (lf 778271) (lf 778271))) (node (node (lf 900799099506311300) (lf 3506479) (lf 135253218738246) (lf 900799099506311300)) (node (lf 3825524773) (lf 1008913530995081268) (lf 3825524773) (lf 3825524773)) (node (lf 12027736550504384708614) (lf 8855301933377975222302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3473761) (lf 1153051259327840312) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 6641530507245635469328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672909) (lf 8855256909476329340980) (lf 14832672909) (lf 14832672909)) (node (lf 1080994218402152620) (lf 1130538760896692312) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615582834835) (lf 734172510832263184) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 7895918115857467949080) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 828747552714588168) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798700558169410289718) (lf 1153030365385375752) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 17181098006) (lf 9463472261)) (node (lf 1288081172555055118) (lf 900827138461597726) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12953559197) (lf 8264961085922410414108) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 1130533258909286422) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 15944059559941) (lf 3350935) (lf 135255903092846) (lf 15944059559941)) (node (lf 3154485291) (lf 13087801408) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 7084360466799689891884) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1130538757541249062) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026940557) (lf 3195245) (lf 8560226107782356140102) (lf 14026940557)) (node (lf 131954281644176) (lf 7084324422609508073488) (lf 131954281644176) (lf 131954281644176)) (node (lf 122059750949006) (lf 105565330604086) (lf 122059750949006) (lf 122059750949006)) (node (lf 1974385) (lf 140754334679156) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 1080953530431176720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 7895990173451506008088) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1107970729612066824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985321) (lf 101164465455116) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 134151425392676) (lf 1543626759)) (node (lf 1351717) (lf 864785697394393132) (lf 1351717) (lf 1351717)) (node (lf 21475369020) (lf 6420241643651337650206) (lf 21475369020) (lf 21475369020)) (node (lf 843811) (lf 16845832248) (lf 843811) (lf 843811))) (node (node (lf 10537279629) (lf 3227975) (lf 8781532974780047196196) (lf 10537279629)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485861384) (lf 123156845821996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 891820483057057819) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 3178869) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 8264952072126085890064) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206729) (lf 117660629778496) (lf 15101206729) (lf 15101206729)) (node (lf 16175194321) (lf 107761266884616) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 105563317338136) (lf 4362543157) (lf 4362543157)) (node (lf 15101272265) (lf 1107970729880502284) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 1153040261258608652) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 9076536752677232869390) (lf 548883)) (node (lf 972878684850651272) (lf 810737553593761820) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564861) (lf 86871887822876) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 16845537300) (lf 794717) (lf 794717))) (node (node (lf 40133852274697) (lf 3457321) (lf 130854232637496) (lf 40133852274697)) (node (lf 6912663591) (lf 1008901984982138926) (lf 6912663591) (lf 6912663591)) (node (lf 11953940559313576148996) (lf 7896017198347805163550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 16846323828) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 3211609) (lf 1153040263003439142) (lf 87420906365063)) (node (lf 1360147563759845390) (lf 6420151563962208682000) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 7969930299079227113608) (lf 8265042160611307880494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742765) (lf 1130534361642156102) (lf 7315742765) (lf 7315742765))) (node (node (lf 17044108140563) (lf 3506557) (lf 17044108140563) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 7084252369413516525592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 698136016694919176) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 7305739390291907379208) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 8560027921910960783380) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 1008895937198424092) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 8264925057125391384604) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 140754333892628) (lf 1827031) (lf 1827031))) (node (node (lf 1138699) (lf 3424565) (lf 135253889826896) (lf 1138699)) (node (lf 7046897703) (lf 12214362166) (lf 7046897703) (lf 7046897703)) (node (lf 127008023060679) (lf 8855337962174994251806) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 828753601303609382) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3162467) (lf 7969885260326791331908) (lf 44531361898505)) (node (lf 12953444497) (lf 85771570872336) (lf 12953444497) (lf 12953444497)) (node (lf 120960239304844) (lf 8265006135112823734324) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584210991) (lf 1130534363923857512) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171548823) (lf 878288798419763216) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512781245968695334) (lf 6641602569237720039448) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804250415303) (lf 891797947497889800) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 8560262102494514708488) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 1153011674626949142) (lf 10000375941)) (node (lf 999903581552459926) (lf 963857187447529502) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 8265006121918684200988) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345441489) (lf 1130537656955863062) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9887580933094851559428) (lf 3473729) (lf 17181884534) (lf 9887580933094851559428)) (node (lf 7181033515) (lf 1080969474624847936) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 8855247897879028072492) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 1130512370469748792) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3342701) (lf 1153049061244076102) (lf 1543675923)) (node (lf 7717953587) (lf 8855211853688846254096) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 6051171642093026263048) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551422750854) (lf 734173610880778264) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 7084360455804573614104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 698139315498287116) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443580601) (lf 127552744914956) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 107763280150566) (lf 4764917767)) (node (lf 55528894341157) (lf 11544059948) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559225) (lf 7379472335485979164702) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 13288128539) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3375433) (lf 8560181053094384680996) (lf 11610988677)) (node (lf 11068532865973856059404) (lf 15033983072) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 8855446056262632734764) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 972885282054144068) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182728842672787832836) (lf 3309941) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64324987412501) (lf 7896026197850478526480) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206673) (lf 8855401031261475225664) (lf 15101206673) (lf 15101206673)) (node (lf 17248952557) (lf 127552476479496) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330573028832560971784) (lf 13087473688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511056563710617616408) (lf 109961363914776) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778333) (lf 10403037198) (lf 778333) (lf 778333)) (node (lf 208914994790492) (lf 8559964868217642598414) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1153022669206519822) (lf 1204357)) (node (lf 221203) (lf 864780749122306076) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 6420241642551826022428) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 828747553519894548) (lf 15101304989) (lf 15101304989))) (node (node (lf 84122371432583) (lf 3326251) (lf 114362363281476) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 900818886352986164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 7379517371482252951582) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 2097307) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745239183) (lf 3359067) (lf 7674728341350577111096) (lf 11745239183)) (node (lf 12819226791) (lf 7379382255796850196496) (lf 12819226791) (lf 12819226791)) (node (lf 8560262142083443753096) (lf 131953073193006) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749317144620) (lf 1130531063778312272) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1130485978969063432) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 7305793433487435923464) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 101165136543766) (lf 2483101701)) (node (lf 990895282651873428) (lf 1080949679992627228) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 738675561106538518) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9597722763) (lf 3473719) (lf 135254426697816) (lf 9597722763)) (node (lf 7046733833) (lf 1008906378532012067) (lf 7046733833) (lf 7046733833)) (node (lf 8486466154191170060422) (lf 8265105202209998159902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250851336) (lf 3309923) (lf 8560226106682844512324) (lf 1225023080250851336)) (node (lf 16174817453) (lf 6420178585559972954128) (lf 16174817453) (lf 16174817453)) (node (lf 14966988999) (lf 8265042163909842763828) (lf 14966988999) (lf 14966988999)) (node (lf 16175194347) (lf 140754334580840) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488019) (lf 878307490117713936) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 94568200896536) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1130522262853320712) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896681) (lf 1153055654153191432) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 101166076067876) (lf 13221666949)) (node (lf 303139) (lf 1008895937332641822) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8265042150715703230492) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 11006148635) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9731940491) (lf 3178821) (lf 8560036937906308562980) (lf 9731940491)) (node (lf 15772000427) (lf 13423370312) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 8264961094718503436332) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1044936279022436408) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3260783) (lf 1153040265822011472) (lf 10134659219)) (node (lf 12282405043) (lf 95667175669776) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 131953610063926) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527921232) (lf 1152999579059339272) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 48929945346069) (lf 774708756306296856) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 8855247886883911794712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854838808) (lf 738675560435449868) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17248755897) (lf 7231862344203410636812) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 127554489745446) (lf 11208302727)) (node (lf 125905692565637) (lf 963864889196724268) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 8855211861385427648542) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 16846028880) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 3162443) (lf 8781695104366632828964) (lf 17043571204107)) (node (lf 11611185293) (lf 16107724912) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 7896017207143898185774) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 1130533261996294212) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 3228023) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 8855301925681393827856) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 131954818023496) (lf 14027399313) (lf 14027399313)) (node (lf 16175145169) (lf 135249057988616) (lf 16175145169) (lf 16175145169))) (node (node (lf 101715094462601) (lf 1008889885857439768) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 117657945423896) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955020955674) (lf 882790748645785614) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711431637323710524) (lf 114358739402766) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 90169885884436) (lf 1204359)) (node (lf 1269907) (lf 900827138327379996) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 94568469331996) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 1130522263658627092) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3457325) (lf 17181474884) (lf 110511187370117)) (node (lf 1035927981531652258) (lf 12080144436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 8855256897381701435422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3318163) (lf 8560226100085774745656) (lf 96217938911367)) (node (lf 16040583343) (lf 8855121781696298680336) (lf 16040583343) (lf 16040583343)) (node (lf 14027366541) (lf 7084369478396991160372) (lf 14027366541) (lf 14027366541)) (node (lf 16175177957) (lf 1071975468972752984) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 6641539518842936737816) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 738675560167014408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896951) (lf 1153029265873731592) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 127553416003606) (lf 4630618117)) (node (lf 52228882882575) (lf 864780749256523806) (lf 52228882882575) (lf 52228882882575)) (node (lf 499757) (lf 7084369465202851627036) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 972862741730230294) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3440955) (lf 135255500439656) (lf 1155085)) (node (lf 1333122666856742920) (lf 1080963977066709046) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57729259987013) (lf 6715398563727063498796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079))) (node (node (lf 114908697059465) (lf 3211625) (lf 1153051260133146692) (lf 114908697059465)) (node (lf 131954281660588) (lf 86871082516496) (lf 131954281660588) (lf 131954281660588)) (node (lf 16040730767) (lf 8265105214304626065460) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 1130537662861443182) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532423) (lf 9664225296) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 6715398552731947221016) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1071941932593037320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001657) (lf 6051198665889813790732) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1006706695) (lf 3326231) (lf 118758262374436) (lf 1006706695)) (node (lf 1351843) (lf 1080971123556745246) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 131951865233436) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 11141341222) (lf 942181) (lf 942181))) (node (node (lf 86321394720901) (lf 3293509) (lf 7305793448880598712356) (lf 86321394720901)) (node (lf 1417261) (lf 1080973872671359048) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8855301941074556616748) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1130534360702631992) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 3408241) (lf 1153055659521900632) (lf 14161207443)) (node (lf 16308953267) (lf 6715425569931664982032) (lf 16308953267) (lf 16308953267)) (node (lf 1712329) (lf 109964048269376) (lf 1712329) (lf 1712329)) (node (lf 141303419363561) (lf 1153003977105915912) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 7896026202248525037592) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 972862741059141644) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153056760913395896) (lf 1153011673955860492) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 135251071254566) (lf 13355835527)) (node (lf 1026915284114751620) (lf 1008913530458210348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 95668115193886) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 15570108443) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3178833) (lf 1153052357497307172) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 1080981569252753494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 7896026214343152943150) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 3342711) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 117657408552976) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 123159664394326) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679219) (lf 7969732104954111623176) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280490633) (lf 1080947480969109528) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526453) (lf 8855401009271242670104) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 1130531059349127182) (lf 1810587) (lf 1810587)) (node (lf 25636552798) (lf 17181032462) (lf 25636552798) (lf 25636552798)))))))
set_option maxRecDepth 524288 in
private def p42044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c3d352c986021cd2963c6ff0e2d4b1618c91f4a58719f433f802ea583149c30552bf8d8e128a95ec06525414aee27586faa573231c4bf52b7930a24c43364e0584c20a8a46fce0511bd4ad63d3896792ce25ce4c18972a46b48d404a52b391ca4922951d2a301294ac61e082a2a3df07cc8f752a589024a92957c86710e54ab616d842aa46b48d446c52ab845e0622954c039245d4a9602b92a4a54f1b6442c52a589fe126a951c835118e23b492452a188f61b2c2ca84a4a53f0c6c8fa529d840602aa94dc77d0f4d4a668e688e49023204446b45ad8d021d122d4c5ad0b52182a94bd225127948be23c869f091d171e24184ed245d17162e286010b8d4a563599230a31b12048c652938d961674252529183f201d405443d58dc201e425b43d387a610641ea484392f2210a947c6870cf616c425b528d802e004c0e2528b8026071a42ec95910b90e662b79216872b0e642088394a513085430f87ff22ea0912943c62f095216fa8e5c08523954a160d786310b854a0e2b692818c56195a93fc435087e331a0e6c1cd2046078484441cd83be079481241c9839a007c0e4527da4fa49fc83082b3211549fe15b82b920ad49f67b78f65056a3d8293dd0cd20d60ddc8154f759eb23dd41bb8f60a4f3097c028827aa4ef1884905527587d60f741f38bd8a4e749cc812908903aa40f2939d2732046077480e527383c6075c81b527182ae060292fc5e724bd15fe2bf85e7100a19628c9c02501b6464a937c98d113f258c44f526d8d6e0a0a935c0b701e549a608d802ea4cf120435b828302ee036c017526588ae0f32931c157038d498633786710e89497e4048658a307460c186424f843a484c127525d8eca1f9292dc811127949660ab8186a4af02dc09352558c5e182a8d4c21d2352182a929c5f90a89196e3158544849f18cc12746598cb617e432c5251933e231620688d511890ec61d8924f933222d64c088b484a3116c1284239843608e2926c62d0ca525a64c2896891c7098c16a802e9023204447184a2a497008434652498d9e128e23d84a2a48f0c7c3a2524588f601c4252496d92b225b2921c357085549060fc8814a47f098436f868ca47b057c2d4858ca47718ac2a352398dbe01dc150523780e6485291ac9851061241648f8904a467238c4c1882ea4631204280922f809a126a916c257238609c2915c43308c948a621a87f08fdf183c3f7448d88f2123224fc47b093d489e43e92259306238a911c5ff0a5d488603a80a4a43f01e42a3521d96362c4c0ce8b0aa43702142a3521988f21a54268848ca42f18ac329521585a602ec093521382ae060a908c1af0c62094a8c7c459231d482e905863aa41f08540c98244a41b18f4905c467241324a449588d0a40f0874127418b904e21d20c2c185002e062a056c25f00961ad41c38280815702b400980aa902b01d405548138022205440952058c7a480e4009201a2e62482431c98110c5477e004800123bd47fe35586faa3fb477441951fb84c20a8242cc26110b147e613086e5054121661df82a2903f207c42c51f787a20d5c0c451f584c21b64150432381760c8c09351f3890613bc36b84b6a3e30d5c1e74911886a119a40dc81b1222175a8f7c157039522e64ac88b8853b098414e51eb890247aa8f6c48104be016401751eb8abe126a42ac005000221524a8c98312a1381640f896e8a6f14dc2da860a9c073814701860aa3d3247c46f51e78eee0d1242ac17110aa175a43fc98510fd47962c785d69107056421548239046220a8f1c02f017b088405e51e1862e0c4421551df8bae46fc24751dd92b224428eac6150ac214ba416c87b0c7a20b44964871a3aa21c28edc23b0bfa10aa8ecc6e3054505760ae81c4a3af055c0e251d5932a24828e9c90b0c790946319821d024a09428e3c21b238d0a9613086e5054920ee4bc883aa38b086c8e251d182e2473e46e885792b2215a4a4c979129146f630a852e90ab46f442a51cd930a23628e5c6e50545472643389229137262c44d490ba2fa248a484c92b1215209e4138908a38f18648e2c4470471470e46f891f110147062eb91bf91b246f64c2890ea2d718648b551bb91b2261449f51718cda45c44a251b98e0a1c9a4b0c9610ea52626415898e904b2624389882512be1d5a4c9c75512c3264c4ca895c905320a44b051a1887a46828dbd173130d46d61eb8421064d46ce0768238a363098c132842a910b22144c188d6a35f0aac83451ad9196219e4c58866a357466423148919022224416851a982be093a456c98b1159469e242860aa34b03bc13982fea3471c4c17751a18c261c4c3fa519f86ae467616984490855466e1098613045146668be88caa32f112c8cac17b046d464e11c82350896061a8c8c6130fe5463e10e81ad049d4636359849aa31745b42345189933e461e23188d3905a234a497c811125e19b28c1d183100146160d8820ca307266c452c963114922864ca88a0a303055c017517f843a09428bec98b131145ee10a8467048e45e64649177932a21c28bac99d10f324ac43c5173932a264a8b8c983125d45be233916d93262654464516b843603c42268238a2d310cc109846701962344115882b905621b28b3c8671316212a11bc21b046d45961098611086608a2320c2150c42091231fc6410bde18fa8b1c3e308d1) (q (ReplayFast.packedGroup 6 0x4df682f859720654dee82a9379a0ae0abc83053778d5e14ca9b2c04d00f24d929bac07912b14dce026936b26e31aa424d536f8d524db64948548a6d741749b5807926854dae82e9343009a4d9625b866f093546d622b91b4a6c718cc126465d8cba1232999d33326c94d3e3ac86faa6674d3c999804726c641729a7c075269e2564999804d002e41744c281f9038e072c22c917f0c5a17b29b4d007097640129b3c80f11ad4d9603a93331303005c4c0536381362de49a8cff1025a3f0a9a7d333002e01d44c0807503ee4d3c82b4887910e0a5a86fd35121de134486f53619fb613447eb50e389b6133c871535fa2ee09129aec6dd096d4d6e80584c5200d4cee80584d12009434e86b84d121a54cce99980752676415a9acd1d920a94d5e3f287830fc54d4626284bb21c54cce03a905d01524a440f8934f12b2152499986d326a21bec3af906aa6a3407c1ec86a7072a419c1ba8d32a69f41849a88549132a4d3a9aac03b09154d4e01d8812a6a3258c830934f855e41529a2c6010a8d4d0e83084c520b54cce82f84c320b54cb63b2833ea59b034c0175293a2fa4682933c62d22fd46ce30b8234a347185432b50ed8a92265618d898b8dbe47ea4c2c98521da12ec8704985899e130c86f498390ae00424c0c1c7039611644bdc63322fd25e64aa873492c71b9425b49598dae12da49dc1d7259924560eb89149273097c9334937887e468a49ac07d268924ce0239342925701cc99949298da64bd248fc47b252524763b292468453084c1144241842a0902123c215048d246e30c91b284e3095c138422b842608aa116c213045908961098224844f084c113448988f21222245c4790915124623c8490848b08541224243842a090a14bc259052d129623d84a4894f11ec25348d589aa4cb243dc8d510f521be46a886e90a3235442848f7925623da463c92b12510d5646383549033231c40c4821918e2082423c8c7108d20d64638834917b247c45e481d923e2072489c91f122523ae48f88ea908b247c422483d923e20f2479c96311e5223e4b1888e909f258c42746d193021b42478c98111e122be4c088ae911b260444648c39316230a44bc98b112d23e64ca88f891672654459489592b2225248cc95912f514664bc8518912725e4449490392f2240a460c985118120e64c28838917f260c45f480f9306203a368c93b0da119b649c866c922f24dc33648fd926a19b247dc9330cd917de48e85f691f3245c2fb48f7923617da461c9190bed146647d8518918323e428c48bf91ee146245ec8fd0a311036461840c915722fc20648a99182103244bc8bd08190d564558354912b22a41aa42d1912a0b42449c89305a1206644b82d0802320640084817902e0042407c80f0021207640e80109043208400852bf80d64afa9a6c61724994a3e041928e87ab120c1ea52bd89964af2936c25f24d948e61309238a47b121491e524980e24922908c21d242121660408858a5fb1b648ff432380fa0c8a0b0c21f02c11e2e3f3878a85bb098c16e429f84c20a7a119c21b046508d610d82348477086c11d428384be0a0a140c25f050109f612f827c84ff097c13f47098fd21c2225bc483096d0d8613283608b1b12142c6427b84be09ea126c21d0499094e10e8252849708741255191888246428ecc08123b11b8637092fca54f020495352c580fa4b12152c08505494d2e035807120014d26210841b079d0a86017867d05414d1e0d2802ea68b04f405353438286028a9a0c109005d4cfe37487e0a67b01d499dc1f7015120560fb8814a67301dc130831905414cde3d887e0a66b058c1045333827a028a998c7490ddd4c862fb840d2642246a997c13d25394cb6021848ea65700940795329809a1432993c5f90a8d4c961a2919d068d467e22b919ea6470134054486d90da1034990c92b11854c7e03b92b09113231c444531d83fe0124989531b876e10aa98cc127067a495c1a280bb262f1dbc17f53158c5e151a95cc04d0a024a4292dc6c124b5217e3d392b910bd4c4e03b80a8a3b309841e591d8a623204c472530f874616746a6530d8602040a1e0c26107821b8c14f530b8c661512151c26105460a841db91e0a32718648c952b184c24ac2247c4790d2a123a984d1ad08c14c0e23d9302a60f1b0425151cb84c2472a982c11d005d4c0e2cb84a4a3970efc8e552b18dc64ac2980c14f03ae068296ac1fd25a94bfe2a0860aa5fb120c04185bd096d4bee37f89318e6a19b44a9898512614be60058102a5ef25ec4ac8956a40b187c90249758f624b72006c6c50dfe1e9c4ba897f130a231c498885f0cda00340d052f58ec61bea4a3c985128d4bce94f8548a5e31a7c3c9483f930620fa4aac97912a94a9635492a49177265445d840ca5df053c0eb92ed808605c2975c1e10bad4ba60788182a5cf4b3c95f52e3a5c60252972c8c710bd197632e84a2a5c720d446388ed094311ec250465f88f2078c32f52e188f2197a96fc1ff0092029296ec26123954b6e2f28208a5b31ec41e9497d83e202a246cc0490145197e02185d7121e244c4c2891f11b225f4247865f0f4d4b5e46f8792922b053c0d085d710be231c48a52d5809202a2969c7b10b89126e240849aa5a3128c967c1031086239a959c8d9130a01c495952cd8086053c24781a111ae216e4c1885aa597) (ReplayFast.packedGroup 6 0x210c1ea903326fe415c0ee8b1a96df12e42858b6f20bd3efe180834096df492447491dd11ca47340e88b6f03e240cc7ddc5970bad2dbe80f906b008648bc3e390669303407c9aa8fc291cf140c82c484380ea260235dc00b020a13dc82d410580164174825902f020a40048059009200e1aec9a58501200a12e42f5884302863f747dd48438d2a4acc4c28fbb108624f491284a5126601d47f582af0b3a400c3e2900e9087437c377900d0e8e0abc17d901121de400a082d02f2096002c82e90e10a1a415425c86bb20b64924912893d26f20414094935120c2416486f869520c61bbc17d8747209a0d1a082c4b90d7611ec92488e511da239c4218fbf20c212e49249225127a239c42188e5239a01a435d90df1fae050c5b7810502020c0418380032432439487382fb0eba0d025b7c14309724924912893d040623b444480691fb641648198695032a064c3778b6f052e1d1c1fc90e89fb72c6c3e290330b3a41a27ebd24911ca473482c89851fad3efe101888900d2096403a893326a23f6c7df810101623f5e3eb8fde9f7f47340348259047a071c0e49263029a0e6c14b80fd102640b47eb80431f7d40b64c2803b205943be2398346a1c3140482f502f9fe2415482586bb21c24de27edc07512663f6c0588101047a071c931814d205e00ec41050e986020d12870d05d001612e487090e907ab172c00584b920b64dfc819924920d623a448c83d4a1db219c8b243d58f7e1f2c83483d520cd43a603a893326a2416c23d924911ca239c421806904b23f0c0588101047a071c931814d26a6407a870c00b03ee07f487050e38d261bba870c0690b9612e482d901f26fe40cc92488e910ba4c041d590690f7e41aa86fc6910e9e1bba869d16d1001412e82a8ff1001613d49bc905f001601e425c905d21a6412c499935120c201a47e180b1130a00fc46b88db107e20ec481810301a2156c18082df0e8e0cfc826c47320d526064c080a2a097002c0fb81fd20c201a412c81d108f212e482e904b017e40cc72b901f008623540a788d711ba203c42b91dd016a4132825c4b920663f0c825901ea1a7002c2769058a097010c058904aa09b4bbc0b785db0bae10e4308822b0c6e164c47c8864a09711e40a7880f11ae122a824c63510193f7695989849fb348949244fc1a37e1222521c6150a59002e005807712c643b24c2c03f24310f561d5929a80173fc482a9333130a0f54005937520b601ac055814302521b3c92488e511ce23b48e688431112290c7e0854926c61b4c49487630ce23f641cd829706021d127eccfd91956064c6a64fd9832e065464b4fc197e216742cb90690f82417a521cfc10162040c183904d12521a3c3549049032300fc246400b9fe24154999898507aa064405581291486050c82d904b00ce492447388e9108621749bd90d30202041400580b1050e068c7ec859d0f8a3f72869c3d520ba4924474891911ca1aec23d8067266641840c981951f864e24870804920b24634833906b0f7e4a6c834504b97e216742cb937b20d21f1482f4a43a66640ca0c8c3d5130a4ccc82e807926ba02ac054812900620134023804926c640cc033904b21a632ac5228191148602c47e150d380ce418482a818f032a3f0c82c825915b202c49b3504b80ce279482a8fc320ca4e2405883071082040a1eac3d520ba2614825937526de4da2825d35b27024cea1eac3d500ee258c825807725e5412e1ea807712c6261482e932321bd221e871810287ab221c1ea905d26de4e1a443c3d526851aee36186cf21dd0f564c2933320ba01e41ea895926ba12dc35d904b00ce02a4055804d008e04a48699361016243dc18390e902060eac4218886a1d343e426890e8a1ef43dc26890e6a0974c8c8255381809a4dae03c80a8930b4e0410181ff27224dac4c29333273a416c3e683952066407c833939f06ea415a9cfcd350b3a1f04834539d808e4e740a1938ea73b080c9bd539b888e08da9cbc45504954e067f8933326d64e449c0814313094e0682e854924764d8c9c0939701f64dfc6868d790e7e155c6bd539988b2092a9cbd37f19554e565b5819d16f54e4e1ac8160a72326140a1807926fb011c053536ba0ba4dac9be538f80ee029a9b5d36b130a011c9b85343a68641729c5c35d02c12d8e30c8234930b2d8c4c2820327164e329b3d36724314e36993852ea71701e44ac896326f5290e0808a4321c54df69be9387a0b612ec82c537d80f2256482c84d120c1438e4218816a097412c2689048930b26147f850e1807e1b0490c92990949261682e90e126ea2d8c4c2933320b64df46b948118d822042870d0e103fa41749a890e316c62614999854927164e02870cb6321c64ccc2a490e124730c6c91c50e396c64ccc03c896321c207f49bd50e1a066417c0339061203e41647e1905511aa053c01d8479016209649b34985930a01e44ac90e321c213448794b6396c63fc29b9c3fb07a52d8e5b186a926ea4db25b1d37326ca4e1c0ff8203252a152482e935116c64e2e04b899526f52d8e1ca8b6320ae407c1ba9066928720844a14fd99f82165c7ec5387a6ca4e1c0fe905d26a24dcc9999381012e15249c5899520a94e2e82d847b249223949c4c06904b2407c7e19033029e00ec0588812a70f4d949bd938580ee43b29c1c93d0ddd4e065bd937fa0b6))) (q (ReplayFast.packedGroup 6 0x538638c871f0d19537e307943aa9bb1fa430554db8c22504aa6cc575092a145aa6bc1b9037e00baa6ac61f0426184446154a1871a5282a69c4810a59534622c86310382481aa67c459035a092aa66c631035e0932a65c631035e481aa64c459037a092aa63c611295952f6a5e852ca98b1844a5691c90c75530e30894ad239218f2a60c63f026a52fe428892ca97b1acc9df849b297703b411d54b9848e0bc6438863a85db0bc420382eca96f45cc8bb947b048e1ca407a854ca96b18bc2a654b38f3652c60c69288a95f158c2a554ad887a032c11554aba26e3eac26091469f1f12ec2698f8ea953015ca1f54a78c52177432954a582f60e52a51c5650a5d528635a8282a93f18bc25a854ca93b18bc0d485e50b8551de2259476a93701fc25b549983660832a4bc9990ffd52568b687fea927039c11a549191420c22a47c38f0f2e4f7aa46c6b504fd522e371829ea91316240b0548788a60d02a42c4b50a8d5076404941ca907012405354638806518aa38c6270f4a51c2a40c44307fa11d2a3fc07d053951f6397947b8c4e2002a3cc0bf05d151de0bd8232a8eb1ac413f54618c261c4ca3087f4a8e7058ca1345ad8cf616b29f2c2c727c9494692887fe8f0f1e1c2c65471833a200c8ba8242a8df22ec44c82eaa503185c940546d87fe11d2a2cc43706960f74134837928b20bc2a35c6b104f951a645a88aa914f21e44535467850e0c22a32c8072831518e2238474a8c30b1c4c3898d1142227c414830b05d60aac3a8545f81ce471aa2ec2c705dd516e30b944ea8b322bc44e545785324992a2ac81d122d514e390871b0d1951463c69190a89f2014941544d900a24262b686588b4724242d154478ade195a070c0e1288d512e1f38462a8931cbc400544781aa00baa22c10d0179510e1ab8392a88314bca1fc6af093550f63cd818d07a550ee2319439a3321fd2a1bd24f0ffd50d630b941ca86722d443a54318dbe0a7aa17c617046d50b62268617280550ae2018474a85305ec1c954278f1a0e4a1d7c287075d4a062b79280a84b18a42ef8654a847172c1cc542182c60e52a0fc5df242d25863978960a83b18ac32a48b7914a22da4b0c9611001506e38991a124de0baa454c34b050e22a4452830aa8331144a0bc3f908e9502622d9408a82b1ffc8ba8246a82705ac114541191ee2672a07c6290bba1952a06c7a50ffd502e1a588baa813044c93354078db20a7a430c86103cd2426484899ca80b1e6c3ff540381ca08e2430c86710c1500602a827aa7ff090c3ff93fd831a4fee3cd83d0a7f31aac13e53f78c2e08e29fac45107ee11d29f9c84f10ed176e2ed91dd0086237424653f183e2498a8e0c1e30086470424653ef8d564fb6025827ea7d74dd427b81b501514dd627b93748463013c0c4821b0462182a8c0c07b23014fa60ac8360864b01f419253e7809e4aac0c491b125994f9645d889905dd4f8e3b086faa7c300d426b848ca7bf014413f53dd9176261c3f853db9192119a9ecc6b504f94f5e236842aa5771aa495d53d5a56612322d5c6b70b554ef602a93bca7a718c48bf53d180260a029e7c78506c14aae02792aaa6a71adc02c9352a79b01541c5827b089a49c29e5c0550d6a0e3414053c98ce24f1e16e842aa7630c649d853c582ae0e140c353c38b6213a44b145ab80b2126a2d2c5ab0b4a182a9e0c05926a94efe02b918ca77b1aac9ddc38505014ee6351848ca76f1ddc27d86faa76b1b5c37d53b386ae0f429d8c14106813f667ec882ea75f02049aa53ada7560a8c337828104fe0dec17991e108560eec14e53ab85ea0e0c13d53a985e610aa8f3c31d08d6479a9d3c03302564e9602f92bf274748cc04a53a1901e4e7e41b80d0a44307e49105299a53212329cec50b00964a429c8c6b50501027604e80a6a7130d5c22b83d0a70f17e42e153818cde09fa9bdc0e90a614de60d48160a6df012c03b9354a6d31aac13f536780ea028a9b0c1f101454d6e03a80a6a6ab1b6435593539c0a47ec140919f04fd4d2e35b8280902f20ec40b53438a124d063bb86faa677013427e80a6a6671adc13f532385ee09fa988c1d7260740b42cb881b903623a294dc14f016200ec94d52f380ea07dc051529b88f64c448165219809609ea8dfc04308f2053c4c192eea377208447684a6a1f318bc2a550f780ee028a877c62f0b7d43a603c84f7014d439e3199206a1cb013428180a6a1c301cc051506782f6416e225904d8c3208da825c93f239a1232819d2530a5d262e0ab934124c50c96192898aa05f11641e8502d80de4c0a807c77d245e1e9c48c88dc8cbb00fc32e500d8c76230c491465d8ab6240447f91cd244a1972802c357071d3fae16d868c9fbb18042a54fdb8f6a1d6c35c4fd78b321e9a5b7c93f0ddd2606302854691cf4a6495f409d8bd6028a005c00b013a01dc4ca849d0a911c1e38380b905b9002e04e8077001612e482e905b132a13dc276906520c2416435e874d10871a5437786950d7724fc1ead1cd091105368dd86ee820b18649cd409d9fe2415408286bb0016142c82f905d0016096403484b9249223a48ee88e716de239441c91cd08f613dc285884307aa02740a18fc3130202c401f80cf1026088c0a6818290874d44499807520664dfc2ea855720d61dd45ff81dd0faa415a1eac00b11ce2dbc36784f70a16) (q (ReplayFast.packedGroup 6 0x4ac479985c31d123a8c41780950972132c4b18f089d4716640ed8061244a20fc42d92bd1e1247e496e830106320e6c6f992f903413a2648a8e8d1bb604a47088df3025604bc6f085231e29385e10f86050c12087404091d929f137d60a08e109bb70adc72c44f3922a13cc6ed8e892a05376e6d38ea31b7113ce48a8ee900663ad417c805500a2004c0188059132a13cc3b893b11b3624547748df51e5a017c6ed8f191dae378477984d703ca02c40958095274a20bc784883f261a47e26edc05f2a320ae470b8ddb1d963b4c0f088d5025648d2279cee9002626547574033922a105421180331d7e13cc3588eb505f2015413e83930f9a3ba4a90921a9dd33ba46dc8da3055e369a90dc03309e63ad400986052a513cb676e82b91e5937d66fe82b91be913ce75f8033122a181474d95212436369c75184f31b71486e01989151d7e3a6ca908605243613cca81521b8066245475f8e9b2a42181474484f39c2613cc2a34e9b9d36367c6d182a71b4d3afe019891524361f6475f521b8bfe3ad402880590a5d3afe3028e8d2a4254a4302921b1d19383610d82211c193abe30295210a953a7602b94f69d1b3afc9708db8806754542b58eaf2a7254540a38e9d0d620be401987d90f9a5392019c27d06c6088410f91ed006639ac74082b10572136472f8e652562538c7488e8d0efa48bc46fc8df25e13a7674e95389d5f54e40098eb51d5d3a76a8487d91d3937ce6fe82b71be538de72182b71c6d54e648a8d9aaa6f0be43935515922a366c3b88eaf0d623ad417c805504fa0d1c1ff841508460e4c3e694759cca0ae47404ee99dd251d2757d5090fb2141474ece131d373a7415982ad1d353a7675782a91d39542672c82b71d01540e76b82b71d393a2615c8e889d7f540c75f82a91d49540e15882b71d3551d676b82b11d5d4b866d182ab1b3d3ba615c82ad1d7d3a8e15a82b91b3d3a266dc82b31d4938ce0da82089c271db436c8f049c23088410e8319024d383617d80f285fb1ac417e827e922b384448a8075043e08743b68ea304c2476436c92392a123a447028f051d1239ac362839b0972142c27b94751cf639c40e393f10b2a07449708e0c922b384470989151c663a8e7518e5e9c6754d4024821f082a086c20e842300ee1b6470283d10f6e0e440c44e13922a10742118e111c663a8c72f80770db238141e8876d1e0a1f0427b82091c253a8e48a8e65054e54da55ac21f04422acc55a802e9c2324547328e81056a54da48ac6050c1238440e8820303ee54547518261256254242e19503122a258c7748e331ce239ec748806f1035245613081f7040607f410f82210972027c961802f1c0a120c1cd8e331ce238340378e7b0b2e2452a81c6d907f63812751ce1103ee080c30286092a723a8ca819374aa733a8ca8a9539027a38443e181f7040607448728e331cbe39c473d8e6b1d2201b425e881aaa7338443028ea30a8e1a94213841d0a121dac37d86d3080605241938344aa2b01cc03b80792a2a3a8e7519537aa6a3962a8ac6052a021532708d5351c22087c10e8e3300ea071c0e283c3077e3964a8a8ea2aa6b012c75a55158c0a1824a3a8ebb0fb216faa3ac6050c1213dc28585bea76b179c3294ebb8eda1a949da4e119d7602ac708804700920134911850709e2384e3028609031a17047388e131cf53aee7088047009a17fc0a4852e9c2306342ff8e111d6a24ac75d80a9126651d429754ed843e0884a8a54758c0a182428185012a1213b42e082611d46002a75dc079125638444c04ea39cbe0aac7404ea18cf21c9a708c1491c21384ea768e0c9c2302ac05185070a1213c403b94f71c263ad43048605031a17047088ea129da3a8c1558f189d433c241558ea09c2338841558e109d6b0be4a3a4e138c1218140c685c11d763ad470994ed8b2e075c5fb532183ee53b4979423f847e4c82a99c6ab268154c6494854caa5f1304251552d8c0a4b1494f854caa5705149be5529932a152aa93c6050442087409383210a89549610d85ff044203cc029852caa430c6403e89952a41548e3138246aa4318148fc8544aa3f1dbc74b551d8c2611043fa551ba2f21192a8cc4d909c23bba8fcc08523f1545e4658460aa03008401186d32a014d3e35286d3269d260e4c18170aa2722ec49055078e0a1b7c20e84230d4a541c91f87ab07a13c1635286fa9dd33ba4a8984bf09aa3c12774cee91de613247775513aa263c22a8ac6750cee00baa89c4bd1e3154462418546aa1f120c2a2550d87f606d4a82550b80920822a84c21f04421204026802e8067087c1108dd723da00ca724d2a71c91122e8e6848aaa0f0984a8055058f620f42a81c7c30b85540635284230c121c1434687cf0f861e2aa7fc7bb1b9500ce01980391bb9539620a842327f2539402a83929baf00dc0198dd6a9430154a5054fd8b1e53ea968c06b25a153ee03284a4a9f30efc0e791cb0b7d53de10f821b030553d610f821d0b62071a961c21f04424b0aa79c76b0df553c610f841d084608740e381cf03f60f3aa77d22d09193a7e74f8059009a367a74fcdab00963a7aa76c3bf251952e631094b88b5f16bc1e842a184c20a82a75c4830a9953a6110821d0aca049aa72c21f04425392a73c53f0a65539613f825f0cea00ba40dc59510364a829a9c6e5010a4d4aa71c38704f9) (ReplayFast.packedGroup 6 0x1dea8e9c7370e761a32817c357205d473e36d87370d1946fe225823685b70b6c384473d8952171239cc7390e7a1a328c9c55527a9403e220941a9fb71eec7ed465d897619726e7c0411b9d372e2708dca9b6b14246da4d9189ae36427a0c43529bd3cce03592e69e5b00548c9493980ae24e26e1c6bd1b853c8e032952e9e3f1624a4e4f198c4e505278ac44b28513c3621c94129e131aa49db4efd807a4ee2779c04309190d5612e8354912b097444a42d184b60b4240cc25b1031224612d88909127096c449451988fa1462460c47d118122f623e88bc917f11f445f4eef8c4e1ffa721c62b1c853b7631586509bd711046f54de78c2a379a6e3c0791b8d3b5e02293b889e71b6c2794ed3810653d2765c6d725753afe26b92a89d5f010c9174ea980ea4fc2752c44d28053a8e04193c2923f01bc48f4e9f88aa499a48dc21b123538de3198e369d3701649994963810a258a746c05924d93a2622a94ca9d0b2644740c8d312213946220861310ce45f4114947323213936311940c9c931eac3d794e09c8715842a54de38c2a378a71fc43108c138ee313917722e609141d187fe9c6f116c09282529c5b187c31d4e29a6ee14ba710c0e528ed3876490863a9c371874308863a9c2f07049cc46518c2a15843284e11a2e620043fe85f5074e22ea706c24727e604da4c1c0b10076260a704c625032a0912703c0f5048d380e3198dfd822a45fa6fcc63b1bef48043ff4df5835a11641e64deb8c2608aa6f3c5610a65379643789910fe9378e2b686509bb7376c2a54de18c3208e26efc441045537762b185329bb7495c03f85449baf0e7418445258a4a182a6e7c37702e1372e34a814d2551371e278952a9b871a449984dbf8d52171a6dcc4eb093536d636c938f1b5f15f437d4dab80ea055c0f881ca9b47020c3708da29b4f020c6d1c5b129e1367e7358e7b097a39c26cac023249536460f08bee956b1dac78246bfa44e128a279c7050eb61d121e1d1d30fe90bf648587f48423157c2a341f387ea10040e4414780a20bf2019ce85042207cc01981471cb20aa472f41478d4a0be43b68ea11d6a197c028876d1e0a157c91140338c0a37d47098d95028e1afc01941479b2a13cc0f9879b0f861edc1e18eb505f2004ca72403389e6365478689150066384c0a38f1f1bea17fc30286091c0612e40f98ab51bae3aa46c882b303b6392476e4d958db2265418d80230102541c14f4d9180be378c7a0812b27464a8255ac6a50db2384c25c8df50c0a17fc3048eb505f2004c13e929f1c0a0fd47018f1f1e1a3d0476e805f03ca206a279c6050e52384c6fa84f30d7f13bc2a544f39bea1afa0a3c4f3028e14a428746bf8c0a1ca42a644f39c1a014c291850e87873aa47a082b30f863b720f9c9150d7e07cc70989151bea00cc30483c31b2a02048ec9287253e54b430291f30a950f0e0f986d91bea18141e192dd053e0c6c2a643c3922a063420e842329fe0f420f9c915006636d420e84231b4607cc6ca83c31b22075c2798da7079a082c1cf8bdc89e736546c88db503ae368c302841d084618243e185c307ae371c1d58599040e2f7a1e1c91503e636546d180331b6a1db42138605083a108c3048d8b1d361f0c2e183d71b8e1b341d585991ab60f0c55a95011b7e1cbc67f8123064d0f0e48a87c31b8e00c402b8dab078636e20f9c9151b4613cc0f98e9b1b17015475a41f3922a00cc10f821d0f864ef40f98dc71b3e1b346c5839b1b5e36aca7b83c3008a004c0e3858f1b731f3c8078dc29b5f087c10d805707ea06026c5c6050c1208748eb81c9010616fa279c91509e6197c74d86bf8faa372a32fc0591d6913ce48a8d91006636d46d583c309e61f3c74d8eb500261edc6d38da3043e1074211821d079e371c0e783a10d9a163c32f44f3878624546c8804308f2368c12c876d0d4a370c34f922f11ae23744b684f30f86371c366877d25e224bc1bb86fd2a6e367a279c915082a108c74d839305f24fe21e1c915006636d425c84bd1d7636ba108ce850066245410f821d09e6376c13386b11d6a0be402a94e3002600c413e836304221afc74f8db91b6a36446e1869509aa123446e885723ba25b497792f11b2a1df46e383c3038a073c0e891e48d7f3a041588e5e84233a146ed86b105f209f41b184f329c600cc75a805900aa00c4009805104ce245430286091c2e37d495885c31b16373c1088dfd1bf237ac7038df72a321afc9544dcf9c8638ec7048e3f1ca2393434a93e10efa4b5a6c7c96d0f25084602f82111e323bbc6ef8e1d1e46546409581d314eb48d49544211842216647998efd1c5a1a549f086bfa39e4bba108c21104361afc12d825d14ea28a421e946e8d7f1afc7168d8f1bcd1afe02f821d1bba38847148e1b1b9e546435f92a9201e11e405888e1196206644104ddd9b1e37846f28ddd2a324aa43be88de9b1f076c02f812b016246fc779951925d647f404a4d8b8c0a18242e180311d3e36d46c88d8b1b2a363c6e3847925de053c05880670b32214c571880e9bb7376ca9c4df5aa4201f46fa4df380fa38426edc9151d1a376c744801300fa37cc71b8129025638346f04e37806613cc48a8e8d1c2e38dc6ed8f191d120214784859709963a9401b81db00c24b8a744c03309e624547468e171c6e376c75280371e32076c03086050c12)))) (q (q (ReplayFast.packedGroup 6 0x23248b995551c9a569c5174ab784ce0e52517d57b18c1211609294ae8e030994a84425394b256944068e970166566421a84671196219c464917322ee5694406844905be02cc180825321260f846ae8c47193a2adc55d86132ade37ac11486272a4651ec01d80c1048a03e439582d1029e2072129c43508ce232c8be95152ace112422d8701072639440ba8a2f04a51c0621a845b047a119c465917d2a2a559c467888f10ce0b4c22482df060209941ac82530c2655bc6f587f50e0202fc060870b05fe0b4413388452b56541c09295a8ab5702fc08c8e370356478aad4d0170256041c03482baab4f06bc71b55a5865a02caad1ce972b333a648cf5581931237aa908c5f90a6502ce059958884a7119c4649173188e28cc7268c6124d24842059c0b32b3210d423388cb10ce5604833843508ce23248bb95191196219cabc843508ce23248b98252ab4301f48fd559994b25664059559f8bca0f4c8fc92d2ab3b1fa416b842aab37112413a8797072156662248357086a119c46488cb22ee45cc7288253268f561c9a3425386ae11646fa81ad07a21e6c37187ff0c36094c09091fa874b08548bb88a1074a22eaac6c7290a95560666292bb20ce30baab8c62f295d554eabc95198c4e500aa13ce11061502ce059894f82520cf2059c94f14b202ca9adc987132235e671d918694b305ec224958a929f1124ac6894e94ab1be4a8c494f9222232c8be88c922e6253c22482df0e8e10d46bc80fb2b0e295452c8c9d0c2655bc8c887f5059e0c1434c87fd0e2e1e7c3d191709af324444658867119245dc21a8d7902c6466c9a3d523182535e648888cb22fa10d446491772ae21fcc3c69567119e223c1ca82671af2548c64e4d79a2e604a49a38d790bca4d6a9a3c6f90bd61f843cd9552a32b06ac9a340b38e8e10d4059494f929e03d422484351222232c8be958102f646542fc860d22fe1fcc20c9426ab0324444658867119245cc4a780f5086a56040b1919b188e3934a668c60ab032444465917d129e03d42249515072610644bd494f929e11248ca860d28ee10d448888cb22fa1fcc3c682f72949253e3a384352b0202ce61784670c26112416f88cb2ade219c8be8deb23221fd40598699129d560621a89111192232c8b9886722fa56040b1919b188e3934a8a8c610bca554c3cd87df2b2b1dd43f055819222233c447884f119645f44649173089204a4ac095152ace0e4c1ca826508320d6413395991af235646a78abd0c46024440081370e52153c31995949af339341438d78ab3348440d785e50416565e03980a69af335e41f080910575560648888cb22fa23248b984490df217aca8a87e52ace0e4c3f0826506b21e6c3fe87ff0e52186c3bc95812b2b49a42a55593998a49b461755918e260b1c175558f99de4aec6325541aa823472ac6c17b2b1703c4119558982520d12ac3cc1301f630baac2d5492335560e224842b071e09cc4715581aaa62af2abfc2750f2e0e52abec287292155ee95d8ceaaaf331d495d8c12aaef331495d8c2eaaab555466b5269824249a2abac4612ae745e412255539166228414383e12aa54d6e107935b041155c62f78613048e304a4a7c7011032253c38b556f919623241098e512adb0d2445d530582464c12ab5c21f06b24672ab4c6130882556c114411f8612102c1da4119823e0462ab3c27302fa0e52a5dc17f297555966848d4928fe558e1f2955caac303ec97c555f9fea51fc836555d850e41b2aadc9892321556644f886aaaaf03ec64e5555a576311aaa9c3af08160c22aa8c4930a611c86224872104ea0bfaaa7ce5110e5524648882c729222322aa6c2210a8a152c2568126aa9705dc0bf802eaa9346b42335547835a38daaa2d17908cd52362258f1502f608ec1c780ed2919550e8bc8246aa8303ec65d553fa2d6545239ec5e10e794ba602792e8aa7b02048fd4feba19243043a490c4884f108420984271fd554ee5fe819d175154e621084130721046608c802eaa6f05d4017552f97c235640ca8c9caa531e34a94552d86b61e2aa94c7f10e26339a46fc8df1d5d54961c8839300aa09faa90ccd707c62eea584cb0516121a32a8cc5eb0fc154563c6919118b954261ac802eaa0f0f8455e55038f2e1f72a80c449233a46c41ad868c874b0c241d282409bcb10fc3098de5257553fe4658867257553e621a84651192232c8bb917d0fea17bc30994df188d53de3c68396a9eb05dc01754f18bfe549429954e5a15a41741559072a9c73fcc7f882ab1ff53fae8d88feb0855537e5cb920f182552760289368a8e701449355429a35a11a2a0dc2871fe550567f88ffb056e0aac7a693991fe5504e1ad842aa81b1204241850ca80703ec12353f1833a09029f0d227072d4f5621591b105ae1a329e1d51b241d4ee649e9225257d4ede224837b27514ec630c90b10a4608e29d1c1311ef14e6603b829ca6ef102c185533386f610aa998c79312da23f2991c37b05fd4c362af8530a5f3189412352ef8abe14ca975c45908554b9e16b8708a5c3014499152d7833a189412252bb8c2652b2958c72906154aa624986b8a4db468430989892959492e1f6846885371a348f9829b079d48d638990c4a44f108417f522386fe0bfa90dd19f068947f617f82d3068947ce3d587af0d194796175889704ce0d241c851cfa39e) (q (ReplayFast.packedGroup 6 0x476e224821b02f60e3c17b82f323b53fbe68480fb1a920a7c9cc829d28fe1b640408f4b033a35b47f6c5e523d13d2e7a58fed05723fba38dc0412ac655946848ca501f604a41a28acb159a49746a48357079e0f343cd818d036a09046b688790c4a267440187292b3647cc38d92e6a4bb010409483451a120a1c92e906d2c1b3d8c04882b91ac657de37c9076a4bb010468482872ac6329407d8129068a11247f98e5f1cc248dc039812724ae10ac00a8721014e02742b486f90e4614cc29882ff0bf2171c1c0925d0a8955966848ca501f611240948beb011a55941428def2c1a0d5cb038d9d2bee3d32b06cd4907ca557aab2cbeb089255941ab83cd2bbe36747a68d9b085601ec16a8126abbf112403a95df014555966848d492aca506aab1d5632c1a0d5cb09c1ad2c1637d2b06d5ef2c1958460b1820aac1f44147c582b321b158360208d092ac604a41a280411a920a1c5658acd21021dd4b0682732b6f18cc90395b722fd583683690772c130ad482a5563808204a45f5808d2ac657bc1ab96092c170f4437191fb00fa092ab04c3572c0e087422481bd23ea36749d4927cac0f112487b95df84e6577aab1c041043a2b2c56684492ac60d5c1e7959d2b3647cab02c7ff1ca2265aab1c0411a122facab18d48ac070a1c1f28f849bdf37cc6f7560180fa02047f455ff8bca0832afec555132557ee03a81ca876722d41d94965826e1d544288964abf31e6c40155f7864610aaafac0811329560e224842b2b0605f447155f380f64852af8c0771c0957be14e947f0102092aaddd5bb1f2945d68ba9448abdb1cbca8c917528f5010622f8040abd7188ca2455e98b961f82af3d28d25e557963d881c107a15786a188b06abab189c9075383925e4e0aae2d431054a51fca5a55c181e2562630c8532a9f318c437c85e10ad212a428a850d009a028c03a812129ef4d142e0521b81223d928f4d48b054a0a7404085c4808345ac0204b07854a51fc2a449439f060aac7d94881ab8a51ea409c3572b36467c3f395c0808304a4409880d1d2e3a6490d80b31026203474b94f72bba424caea88cf111e232c8be8867119245dc09484352a2a43345fc808d1ef20104a7c8881188e304c31394de91031c2c094808d1ef202ac25c909305a63a642248deb2336059405f803b01820bfc1338273276e0aec16180a3063e0964374805d21923fac6e18b071285010605584b91d320b7c1b1845b233a4edc1be906b20561a840208271110247a4757909f009a4bcc495824aa9ef5624409c32d2bc20fd4409534782c653da409d5e1268e204aabdc1970f4a0eca409c3d90e8e04a4059843508c22324465917722e645f4a8a90cd2af602347bc80ab09721be486086932732420412c82ab0d8641ac377838504e60bdc49f902b12564bcc0518fd51ffe411c02e8079007602c4854814f08f6204aabdcbc917c25464726828717522ff48408631053a51fc0df824ca68f578405987cb07b210d4aea88cd10c6233c447884f1196219c46491770ede1de4abd95e5268e10d4224919b2bce058c21082f3072d579604691730892579420c841b2bce30bc62382871c9a0aec63082670c620e5c98b8163017e079c099818d01ea0932af3c08d1bd602fc17f82672b5a0aeaaf2cd551a2a45cc72682872bca18c46bf557ba2e645dc2248bc917c22e5ca8c8e4d1bd6466c1438ba917fa058c31895e508320e5c13382bb011204ac098957b28fe3fdaaf2c8b3114245fc90380f5031a578e184840b07595786af083570166112421a84671192232c8bb917d1ca254545cb8c2f072254641798c1307da087422c8e670855578605995e12bba424aaf0c0b30e8e0b7caee876f0ef21dd43b2908d210e422c84786910d7a1bfcaec893f128e1c5aaecc12921be12e404895d8abbf01241c755dd87da0f845f055db811a02445f955d981563d92aebc35902ae0e3aaeac46908ce10cc5cb83e3188d574e21a87f2aba302ac7bc55cf913e21daae6cc752a323312ae5c5e50fc9572621984311845571e934917eab8b1ca4ad555c3a55e5462ae0c357233e115c3f4829aab7f18bc4b155bd9d360e52913c449244e0e3aaddd399220956e637c8514ab6f069493455b58a6a4bbc2d54407880e0c22ad9c4a90a1d56c61338390ab5f058c11280cb19cd56b668a82871aa95056a0a94071fe50e9607d83a48167100405955ab81ea52baaabc2872aad55ee7b1877905ee41cc0988fc4aa0f01cc03d820684a7014411940b384a602cca46c129068d3e3e63a8cbb24da304a55dcd5d24da311a059c2531576112c0bd80b306ae3c541c7878d0d6a10d413f846700a2232c11d917d0c1a1fca059d57b01662aec12981290e7e18642b1948d2a0e534c3b7817b089608ec39f8563291a03b489084810046120c56e911b014e3e3aabdc56901661cfc55d82530df217aca068619291b5234132957aab5312a42a455a59e2a0e3c35a861927be08eaabdc17b0896186411d80ed291a10642108359260a152496e83269577094c059843515760d5cabd8466ab333bbcacad175048955ee22b88c9119645dc8b988672a8e55e431393fd9dde4ff412248458c661cfc422556f8bf614d255dc253016610d423388c9119645cc433917d2aaa54547268a2f157655e41f08eef0bca424c3cd9594957710d423388cb10ce) (ReplayFast.packedGroup 6 0x35248b595830082582c65281f9065a20348ed83190252313c7ff90931c760f94432898717d637aca9f812b2ace157c9c78f78ac170874020958303f2476c5658acd10264b7418c831b0c6615328edd583008257ec65281f9065a476c16983f51a92582c19387292a02064c2008beaac1720340918ca5025235242008beb011a064c7bc9047251a028a8edd583008257ec65296170e52476c6a4957b2b2b0634a80c6272b2a51ea8edd6172bf6582cac18041194a1ca40fc862728f63a5c4cb899d10ce21e4aea824517d606340ce87410e8635b456685e52c32476c0bd84252a0158666278441266a466ab0bd583008257ec65281f905a60c9c07a96171a920d5c1e7879b1e31585e0fc82d3064e560c02095fb2c16329407a8f192c2b42041d09092ac17560c0fc9607865a2032afdc25103f157be2f285c4ab4312fc7d05501aafe5402ac1c32903f155ee1ab83ccaacb218c0f6555780ea01cc12554f98c664cfe903807b22fd4b0e05191e3009208ca8f1c04701454586934824aa10b17e42a6507d90e609127aac349112d37be2548f529613011c05241f983f22c2402083ff07ea34241428129053a51fc040824b194a03ec6f88def276e50524a1c9431f152c260fc83f516113d4e31785449e972fac09494f91ada3934927957a961307e402083ff1a1235241438129068a10045f5808d1ec62c24652907901f63fca584c0ab21ce4bcc03a801729f2072a38dc08d1ec50a367a78f53056a3d520fccf4b0e360a345848337089211d41ab84492b3607e41e886e30f561eec8fd80771b2a56747abd4751b3507e61ab8261089204a404091f5132a47ec0fc907d2c0e49f413982f305f24b0c2158f571d0e3a0c74587492a8141f633e8357034e421483e927ca10b11240f8838f20fb09cc17b82f323c507e6040899523ea47e46f98323024e10ac00a86031cce3a0c2a282b50572396c6ce82f921ee07e405384fd1d0e07440f88e7d097239b434885db1c1d3d2e1468b0902520d5c7a5960aa0371b8cad04f4b843a0d5c22481ad037a577c8fa927d05e610ac6ce8e6705723a0a252c4a5296a5872252c4a52c2a550407d94b50e5e32dc3d2916096131c6c19b828d16120a7c36c9399089249f417b82f327320a7c36c927d053a0204a3f948b28620a1480d8f4b1792340404683e51ec93d2eb0a8f4b2a8203ec5d4872f07ca423a7a5cf4b1dd2557a80dc12928ee083410285e506fe5874b0a8f5701f6561c65b8e51132e39327abcdef1be210aa774c3a31ff92c26af7828c894b3d5c80d82b9202d0a3638d828d094a112423a8357079e1ec41e6833708921eec3da8b0907263aa4774507980e640d4051507182c60e3a837c073014e40d600a8126894b1c6c19b828d094a17662ec9021ac2a34022ecc1290bb22f24641808d1fdf0f940c990371eca4a349b345d98bb241b41f28c012bda2ea2252c28d094a1c6a42acdeb22ce04ca331c62720a209141d08879133a3bba252c3372902555c2f284a50412058c0bd86631a02320c61786270882466c432917722e638ec1228eef075641b2331c4492c2a17648368e611cbe40d41d1907f0f76559483b44a5aaae17942c78129031a06a40d984a50bb22a446808c830c4e091443b8879111e2674777879b0742399473395830cc6083c7b2837f0552415a331c08903e2198c1ca90570f8e0aac845466384ce0e0499f82c28bb30a1cb0a44a5889241b472f9075094a57ecb0c44a59cbe421483681d103e2029cb0b902109721764487890d239a25a491284a51fde0e52252c4b906c60be41c0907920fa1a6475788550f2641bc33184ed094a41c2aabd61d2c2a555c1438e5eac3b340468c8c832c371894726819d2b29555e22495572c2a0a1c8368e61206a0e8c83f87bb0f7a41dc1049565856a559482a56159aba57b464e555788925854b0b81751d52073c03d95572c33553c179842b1b3a0ab4730561788920e4c1c787c705e610ac7308e67055e3a0ab0ac359039e01d403d95fb2aaf41b4aab8ff4abf749743e9820f06fe553eaa782b3055a4152aa7cf63054e3d8292ed25d055e0ab47b7525da0ee0ae47b1428d8e3608741468449066e11d4584c44906ae56741e7959b0f5e1eac3da8b090e8a0e4412f82f323e610ac548872f1d150a3638d8337051a3a2492e8d591aba340455c8abd0c4651244cb906722fa311c8c8878d2bf5497692e8e891a322a4454794810f4a553c84887b52bf7559cadb554f95222a3cadb9567210a1f1c3da82af217d4976224821d050e39848d894811d124214adb86870cfa2bec3d987a520fd4216836908384e63fbcab349fb856a41da35fc20900e60272146c2df06c604a44fd8bc91a0202341f28f6520da02ac873828f051a12e4aef807506b2028cafd803104e6013482b908309521a8c13886bf210921862208861233527ee10e871b0892497423a89fb17c202347b18d9d1eca0abc1538f6f1ec21f4c1798f6d0856078c1bf8f5893f70cdc143954f1ec641b44fb89fb1802024415c82b320ee41543dd87d305f241fc83a90790f461e7c3d285d90e1a1c448ee88fcaacb0bccab1c37f0855553e0469602a4bb1c6c224812908ea439c03a80a304e601241ca8d55050e41b47f7d055056a1f1c83b471b808211246849563194a559438d8fef06ae476c627954f2a31))) (q (ReplayFast.packedGroup 6 0x1144b10841913f658041638443172e304cac3843f042a064c80d90371fea1e5c946807b23ae09fc1c74849952227ecb0080cb087a084c0209621058e21241438a8f0266557c046901b17512a3e07a8a8eac0301046734a918f1a010454855f78c66463aae1c82b133956e68b995eaaab7554c7c791cf2bda3192aa9cc752bda33baa0dcc13114f1294a8c8285114d5056aad92ba874b10fc16383a5130e545280dcdd72a313feeaac82e89baf21cc43b8897114a375a4fdc041025227ec1a04abb9576335a4fdc44313f63e2622a962290ab032c42a4a91985e556cabb49fbac3a110c4fd835708a20e3c5488f5103e211d43ba927c9ea30d5cabd901b07a12a464fd84511ea25874221878d15223e247fd51cfab864aea7fdc4751fe23fd43ba82b51ff53e26020878d2b0e03ecaad9578952301046178c832aee184c220862710ca21bc8bb8991048a1fdc0c6870b2af6158c29991f9264d27eeb0e804108862a448e780f528fe58b4b10828713f5229e45383089f0b15a4adc49fb88ea557c82a877513f53dee7c28f7b056a3e228e7d61d00822a3cb1694152c412a46b0e8041088604a420c838f02fa2a4407a947f2c5a5884143955f20aa553c15a80731dd357dc0534a9180822a3cb16962128360a74a458ff51dd25802547d627151e2a44b154f51ac3a110c02081291ea2115423a877512f649ac023927c9ea304a4020961d0886473c7a88357071e05f493580f3004e00a411080b9085617f430187e70fd240062b1854b0e761a34a7086b30a593d46221961d2c5204a402080bf2c5a588442481332002005400d8013003205f4093829d071e10841ad8f50a00302fc020962d2c422124099812924d603cc00e8027005202e414e87951ea302243cb90012aa63d4415b9014aaa71db437887630cc5400680182ad200121264258867109245dcaa956298252010407a95870426158cb1780f3003600640be838f069258a407d8c752af21104163886cac5f03d401380292c55473e09480412c3a110c20c8451071e05f493580f3003a009c014829d239e58acb175415850e5052b17cff51e9a0ab47f9562d990655dc9579522ac57158cb1396298082340464195770c4e21948bb8245033a34643cb879523a643e28e7c45102520104b0e844308320e3c0be80f3003a0a74014802724d6029c0ff8575239e3fc47fa82a71fe5473e8e7962781f632ca8e7d5870f1a0104abb8613088221bc23689910fee1c2c3cb87950df2473ab0ec041088604a435a827f071a005c009804b2c3a11d44038340a4bb4974845955f05623d92b12c4432c47201c23a5621aaaa570c64e5013a2ee54627a8c28720260ae47a8561fab0e03ecabc8c75088221ac06582c7113e0ba2b0ec45108aa5832b0cd25d1eca41b4158908aac1b083c10285e5039d581637187dcabcf4b742a655df83564d8aaccc2ab20d941c61339070a43706c4a2b4f4b803600b40c1471b88aa11d235fc6df0e89176620c8474894b189c1ab83cf2af61e6c0c6959883f331943978c2e808317640fc84a508a6010422b8d4908b6329409486bf17d602340c9832d101a3de4af390468d7f10042ecc1f9094a114c02084571a92116c6528419025217645f5808d03260f9481b95df1ec9176625281f9062e01040fc84a508a6115c6a4845b194a1064224832d101a4204b0a90930bb20abc8678c4f21821edc78a44a583f2129435f871b07763d2c22e471b8d7e0a1402084a51a1207e409491f92436329422e80fb0c4e54641e488770e3622945f5830f011a1ca4706854f0a9201f40938545002a18bc0518d6d032a3d7290dc4591e9751fc14e808126c51c6e35f8041094a34240fc8ca508ba03eca8c83c910e621dc433884f2c3258141024407880e1fca35fc6bf0082129468481f902520d1490d84591a920a1c2008beb0e36010420081f908b2352414383d902523d2c055521b87ea117235fc4a5008207e490d84591a9234240948345050e41b4b06804103f211646a4828720da0f945f586bf15962b34024817503e257ee93493628d7f01040fc84591a920a1c83683e517d61064acd841b089204a41c7839304e60bdc17c95fb1fe6092435f55fb81ea57ea90dc041094a34240fc841b083204a4652845d01f657b4a8c8d7110e621dc43c884f133a486c5f5808d026602fc390961d07a6577c7b2925d0eea3de2b0ec62715962b343cd88030e521eac3d7907ca437219c0fc841900821124b02921b2c33058c0bd8c4f2c2f11048cd521b8726083c2f587cd1ac6497490d560583f210640208449011204cc05f94771ca2313aafdc79508920bfc13995fb0bd65812afdcacb159a57ecb028569239e1d9483e960b895615228e7d1cf0fc5581624d85630a6157ee3b186f120f912961ff84a4ab07161c3d4953f8f2a54b283ed4530cc71c2434645d98c4e581472883ab20f912960fc845508a20cdc23685d9054a0a7ca18948b28fe4e6436c84a48bb307e42288455066e408419b81f908aa11442368419089242042ec90932c2a0a1c1cf82af055a433c641866321823de43db81f107254c861439080a3b705f405341f9aa7e0104ac181f9065a476c40695fb07ea35242008ca502522fac04681931ef24c84823553f83f20cb4020958315962b344068e971026476c0fc92dd06360c642a495830082) (q (ReplayFast.packedGroup 6 0x2122453c5d92c0251e421f82250896106420f863314b6362c8009067114e0e4c1c8825302ee097c934824d24ba158c2a3500193224f7c46984671a91229e3c6841f0c66362c10d90010fe6092430691bf15d605fc4534a5b844a0bbc20f85d90c62362c20c844b0082296c1c8825f1091362e10d8619234d296e2ec863105de5804a3c843f044a010409487b50f921f1c52d8d8b024209242e285c3095217ec8df817f2942029493e4d8b8c62107c10d8d8b1d0a40063c6879520021fca9efc987132245cc4698e4d08ce35b2800c60d234e2bac8004d8b959a2b2ca0d884893f34fcc9ef838e9093560c318856313f21d6c42449f98ac618c430c8ddd0a5a03b406d94d72b7a229e0bb92690499176617780411b1620344fc8d150bb211442ec82c7114e32ca2ecd021087e0b1caa98cbb0e261cbc1d285d9130e0c343fa88a50bde266ca245553842a03eca8c8f1910e621dc44b88a5291f0e9c1844d8b808251e4a4780b31b16554c2188467119245dca8c8cb2aaa710c423388c922e645dc6418bc91c12548ca3d8d192a0b03d43949570a91f51e46b448a781f6229a9fec62722ee45cc9fe5479900e0bbaa13c7651bb54fce1c786b507254bae22c83ce84a7112c0bf82530729497604181caa003158c2a58737200147961ab92eaa027226c80988968fef1fdca8c42ef80820bbc4a74d8b99ba10d423391792b99296e833822485df04a402082ef068127e6aa98cc48fef21e420647af85ca225a177c2ef13f21fdc112844b0e361ebc5d48c830082406c046835724ba32723fbc22508960bbc3d787f713f21c2c52d82150082406c1a4841906ae1db46c582c72a3221cc21f88969b1734040468d8b03260f943f288750b96559280dc3910d62549252dc215044a112c5e4843f058e5464439889b23c927e63fb822505de1ebc225871b13f2296c112844b0e36010423a8c8308321144a928c9d0cde0a1c1f2829f20d9296e112844b08ea296c112844b0fee0b1c1778419072254641338873087e226ca8182e894b70894225871b05de1ebc3fb89f90c4e0894225808d14b611d26c5c6272baa09147048d01031a34641ab950494b7106422883931a02058c0c9920f07ca295e43a886303cd27e6112844b17922ea421f82c72a320854439889b112e0d241c8861904ce51e46ee47f78082089417787af17763314225871b18ea03ecae6887710ea229445a87f713fa335c1ab83911b160e4a3fbc041044a112c38d82ef0f5e2eec0208cc518ea573443a88b510ee229431380fb044a112c9f980bf011a27f47068cd70a9e0d5c1c88e9b0a611ebe78a841929010bbe112844b0e3632cc112844b0e361e3468a89f90e165804020948f05de02fc07d82c70d5a1fdc1ab84512a3221dc4528309050a0f3cabd87830f621ebc30c87190476365493147f781f60b1ca8c8877114a56b418442ef81f60b1c21f82ef1132227c8bb898d048e17bc3fb49f9844a509c4fc49fd83260a1c1f295e293f30104112948f1a2a112c38d861913f227f452b8a5b203527f607d89fd2a314fce63a80fb2b9a27f604693f293f327f44fc901aaab703ec78c548f889605eca3b94810832523aa81c0bf238d509e05f86191bb94fce9f98132a037112c80d85630ef61be4a5e50e1aab20bba112c129044a010419e4f89850a0f3a4bdd55b0fe91766389889912ba58721d2c8a1284d0896112829380823d42112c4431f120894a8190e1185d0896309822522d25802112c213074a01042ec8d0919ba110406582c725760894ab69593081e58a407a80fb12f63292148c2930522515255bc07b0389089621e88651132089455b82e8ab2710f41c8839304ce058cac95577858e0ba2809c3492b620ba22ecc041202617647a8c129068117662ec8443074a010440390e108aa55dc1ab83910726549413381630dea1f942e58f51087a032c16395939ff608927a8c041177611048cd808d10d2218c0f4818d1ea2092aabbc807088617641d28213088255dc06582c725762194435889f05d2099cab68390aaef01045dd8cd7011a49761f282872b752ade0b18ab6a1c3201c22183a5008204a423a9419083258841c883932a4a0a1c13380550cde1bd4b0f829f24ba43847f945d98082564c22188070bb2201c020957710d2218c5e48443074a0e4c0b18475283211546808c830326572e1f295c9811a079a809c213074a0104ae48d0919ba10fc95d80cb058e2194435889f05d2099c1ca817d2ada0e4420792bb10ca2b2c56690132b6e3292ae4c1290082540c1a05593ab263472a88c5eb0df21f92a81c443074a010440393f508ea10641c895250ce619bc35595032b961eca1d2d511074a010462795c9189e119c465917d2a2958b68cc8466ac57495c009926aac530b1c432886b1142213c44f9627861204cc15482e8aa230e943c68041282a589aa0dc6330ac65444a0d562799ba589621984672c4746648c85587a4d2506a548c45522fd0e96548878d00820e94ac38c2303f2319421f82c70e261fc44c3898d1142227c414830d2c3b24dc0968752ab0f5804aafc78d2829556e2f78800a83718cca57901b8f2e1e548e94a8fa3f215224fdc633295d0e961d284552c492126a7084b30a890e9654880412ab62a44b0082c70f1a2124a0a8c132b0e506c1d28c469093114442480411522) (ReplayFast.packedGroup 6 0x12c140559f8e5e44a2accc08d02d62182abcc7b1036a567aaaac041187633349368d42aa2b1d2c3fa54ff8e1614c2805c2b3201552863c687dea91b219c8be919b06ea4642a0dc37723214d2e0248180a3b7219c114501b80b24d2a809c869115e0de27f7c8af10e93e3e7c78d2507d62f827c7c3e507ba2f5278ac017003e028a652d59921152bee31980bd234e00ba566c43105d52af631991a69577004c0c14a7f872601541c844a58052006c07943158c4e0912112c047271d010611282510081094e2f58516816756f4025838e80830c541fa80b304a6089418a845706ae010455d8cb3044a0d5c22b804114fe10fc225821b044a115c1ab8129094a4ff414c88c92586119ca508d9d23c12aee55d8c75194a55e421f9548957729fc9fe843f10ca232495d8467189d29fe66e843508ce29ee9fe88c88167094c18a80b3194a02cc5658acd044a115c1ab8a7b189e086c2258f15255a564a53dc0b300823374112845706ae4aec517d3fd10c9094e55d8443062a0fc4112845706620d5c0208a2f04364ab480d825314f612946594a7b843604a414c91e125863a1c6ce87132c5d094e112835708ae086c9568041025229fc53d8c752836564c252825323c243dc6ce4abb88860c541f88357008228bc0bd95a4945f110c18a83f1044a115c198835700823e3c9fe951510ca58ec1c94315862a2af4020948c862b2af418a83d9044a01045178cd7193a35240598e3f17c223248bb8e090e7e356431795ab2a4528be18a8abd15762bec5178cb307b23fbc71f88c922ee476a7f7cbeb0326575443a88632b96058c82d4a2f808228ba57dc40106292aee55e831507b2010455d8cd71a9255548d68e3e95770c5455e8401044a0104517843f15763294aa4957895772bec55d8193241e090430d80f52c712bee21f8beb172e53fc2334a2f945e31d255ec3ff06292aee439917710ce232495d8b97189e0f8c71f4315862a32ca517ccdd157a2eec21a875788ca45e4aea4315862a0104094834700820c545178abb044a0c043a385d921261d943bc876f0eea423c843908d21161c3c35e95d9127a254439a45d9abba35241f28bea862b32cc6aa8041145e08942218453157610fc10a87570662189cad78729062a0634122887322fa17648e38619017e08dc80991d7058a01ec0408326862b28bc112844308a60cc43ab8041157656bc394961b0436471c48d86191e5a08dc0bb831504ca10842128afb260a3fbaad7d47b133a21e48edd5d517f12bee57d90418c5e469a7f7c32723b64b7482085230a910c5630c823702ee086c796891b2c36089402092ad20363fbc8d8842b062a0c4c82091db8c5e476a820cd8517fa1c4c0c99040a3b7469c2a6802f096a35fa7f7ce871c6a1c4c0c98c0095773fbc66b4757844a0cc451780411f1e2aec7f791db0e520104112845306622aecb0d963d025256bc18990f92bb6157c05587571c763d92ad7c225008218bca6f80f52a4645dc3ab95538abe37baa6fd5e7064d476e313947b2aa6267443c94de9fdf04a45dd941b1fdd28be8338041145e02cc66e8d49194a58dc6274a2f844a01041988f8f1576189c517818d048a21cc8bb887910ce45f44ce8eef1c9a1e6cb1e85e52c52010422095af0bb20e5410793ef0fc128be3138041025228bc7778e4d0f3658f42f285c5041a0824254807923b558f66308d8524da33aa517c041132e26748b9886710f209140ce8a2f0bca0824b1dd5af2c5358a461155af80821104ad756378c4e032c95d886510d645dc4279523048a03d40c6819d1ada1794106820902fa58dab1cc73f295d58de04481290272153ca7b84a900f2029ab0ec2af1f15406eb0e901aaa2b089422b9514ac6b157c31884a92c6704942a3563185b2036c05e54218f1a5082b17c08d1801563e3cd8a548eaf21944ae92bb2b1e315c38986ed0aaa1d5ab14c86525763172a7bc62f29ed576e2af95daac43065c0c98cb6ac3f218c43a561d8d5a1c9ab02c17f04f20e52b00d0d308cd57963789604abc7462440055cd85b202f2ae3d26f0fe150cea1983acab7b0e3c9f9827eab771ac439355b18f4a200aac9c3570f2e1e5414d52ad8fd24ab2a8ac3572a2a561e9fe89868e871d043a1868caaf7548493555658e5251eaaa9d2bb10ca45cca3d5529837a06dc01743a98c4e3bbc1d48244a8271f9ca095521809e01441ca4f639ede3d8c1558f60a9eb3f147e782b11e913dce7a68f63060e3dcaa5dc08d179152860468beaa8f3478c023801d01e5506e0468bbaa7bf02345f04225844a01044a7422587fe0892826c619089652ea800c5890c152af6a908cdc957318cc8d395c694b710c42334849a2ee22841208309031a1d6e14283cc83d721d443181ea8527112c10d861920ce246c79694f5237d089611282928bb354a46c142ef8106151a112c2ef0bb25804a3c843f044a212422c8357089618cc903917f036e2ae4129839104be18642b1926929a61d6ca8748a788b25792424c2ef0bb23454b009479044a112c02088a70c66481c99f917f01ea212483381cb02ae4132424c43f058e112c0dc8ab914b62444a4888c9119645cc30c8239017e404c2fa8e6310920e843ff4ab98f1a2ae448888cb22fa1fcc30691bf15d62bbc0bf95869573112c5668acb1236561a424cabd1572212252dcacd1596))))) (q (q (q (ReplayFast.packedGroup 6 0x11443408dfd22f61ab452b93f5082210b4222832f1b063d446098c23185e189c68e4f51945e189c1ec8f51198a46844c3917722e64ffc400963b01ea1ca41e791f90aca15227a8cce71a3b1cbc1ec82691a3a1594677905d0e9e512487d89971336596c45283692b961edc8804d1d858e0baca37889b2cbd33be74d946b16b749e42984b418016052a52bc6ad0d02295c19a832f07d62d045cb4a5787d63002356c6ad07ee424a356c681066a1ab452b95411845295e3568681065e0cd452b8b41977622dc5e44a578d0237f419a832f0d5a28bc313843902d6466c432886f22e62644a2491a1198928be63a8c83116f09a4163900e8d5b1a0419783351bfa31947a88c011a3a33bc163964f069211441fc8a2e8d0309ac5b38b31116e2d045ad83d907ba0fac5b88b1d0c4e50cc194826b16ce2d341348b850e2646844c391730ffe1e6c9ec90fd0d5a1c9c34086792c823c142f587990fbd200e1a5816b1fde200c1548a5696b709ac5a08b31170a2d9cacc8b7116b60ca45a682691fde2c745b38b4d04d24f7620193dc9fdf0d2c21c816b2baa3fbc1bc4b5b84d62d9c5b8834b170a2d6c1438803163a2d6c5b88aa588062a92401c193100556661358b8528660ca45b38b4d2a8309a41fc93dc902f1cbc21c947b132e267443388791bd6466ca9180b102da059c06880ff102d22de1358b670c6622dc1ee83eb16e2463c58e48b78c665504128826b16ce2dc41a58455170a2d6c3978287116d55061289432a7bb1c4c9ee5433aa820d02821c72f208537f631984551bf9200ea1995d487571cbc31382150696596c163899710e6228c401824507560c2aac5d1b70fe928be6328cbb1a8628bcaee555d8696596aaabc1b105320f4a9ecd3d927f21f72a9dd279280208ca1e3c3c723c11ab635286ad0fb954bea9d952ea0175944805868ca06b01cc81a80a485073a3414186b10a59555680a8ab6aa775884a9d545581d605e4119542b8096028a80ac025003e049a805cd950052049a146c28d0572402a801d003202a0adc146453f8a8614fc28646b38d661e62a0bc91505fd493e3d295b1249e0eba8c4c29d27320204102517b8426085460950218c3205e4b354bd5a312393245bd20722fe063407a83ad116e0c3a552c2872b3e50c48824aa3836601cc10649f9883227e24fec04704092066226958a8e57079cb0f824084d7010413588191a8627f40208c9122d60104af68cf90c4e2a945518c3b0882184c1948d2f22f6119c07c80f71192232c8bb917310ce45f41228eef28f6591c11491910fea053c3be872b0e5a031c388945493fb010440c8d4304d604a49ef844520420ca40208bd5011a33e439789fd1a4a0a1c8408f79247243224fec44508aa505a40cc26b22d627f40948345060209ac16f8d831ad210bc23388c91196219c8be8c5d00823a54309941b0fea1fcc6f5919b20d61c44386836f0182031c45d881911c2124480d909ea7bf09441a2502188aa50aa4fec26b088a27f419493f508061c6c84983dd2041439e040815c93fb09ac19489fd04d61114873941927be34548108f7929770a1c9cc9080a1cf27f4135844508aa11d41fc93df21ce3de29efd4bb27be1cbc14390c928624202873d3992b5a42024fec26b088a27f4201941921260f746ae49fd84d60ca4b178c0104d6111409490e72aaa27f465d555588aa3de4aab92c2a1cf347460083eb18ca5774acc8865031a45dca8c8cbb08aa439aaa0c44528314ec60b58c5c93fb09ac1948d1d2a3221dcaa08875116a229422289fd2832357291ac3dd2ab909ae13581292327117c1a34f5184d233ba135c041246a34bc02095551ea2114ca318bd5011a111c6668d4302521c4c48d90c51ef24ec48e3827b21ee028c294906b210201e484f826b04da464c8545487a90e11d291ac129246a0d1c673804104d2540cb3a56778abe02aa9eed12728d64372170c43705c20dcc1b293dca46b339cb3b8269008241aca359234acef01046328cef019609a4b3acfd524f241aa52bc6270326295a458c8b1058a227c1754a5794ae0912b39c7b1038d59c636987e2acdf37d418c94ce91530b1c454566d9192296ab35c0ed04691b3636486cd0ff959a621a87f4accf161c30556658f52161c2df56638f1a1f6ab30c7a90f5a514aaefd2692bbe00bab2fc9971146200c3cd95caacbb158c296565b858e10dc44b47f1a2fa1fc4b2cc89b112e0db41754f8990e621dc44b88a506923e2418456578c66086c8d88619123646a455c542987d250a47865655a0ae506ea0d919aaca712642985651804e0084093475b88160d243ad8308ac9f05ac21c8213115722ac1bc5013887205ac8098f0c8f131e242c48360ac9b0d7c1e7564b8bf2152a2c5c58b0f1559263de87c90f15591e6f58c3aac8b461c40056438d7a372ab20c7990fb9577621c95dd180158fe1ef8378ab63188cad8563d89521452a50d1910f3652828c3c441230d58ee3cd87b10ffe188c68c563787d24c247865187932e267ca469186ab97102c1a495caac53065c1d855e786ba0f42aeec16b2335576e4c388650872466c1b79190ab5f56bc46455d985ca22ea995c6d70d194aae8b99448915f013c99592aa915722bc455548d88825232ae5c3cf050a0c2a1d8c7a507623932410c16702da2082adec6ab050156be8bb9522ab4b) (q (ReplayFast.packedGroup 6 0x187c2c584352c01590e20c840f07215906a1894c923f558ee0bd820eac5f0a9470b8962ac5b017c0805621817627ea869c61f21a5587e904846881771d9405d55cb8bf614b2ae0c5eb0a2955362e9954cab63120c8f2c6030a89435e25586e68627136489a424f843a479205dc0bb06261dbc3ba8779049e55ec93e4aa583060e52127c313065a1de43ba876f100e112405d80f507b210041fa87cb0fae51fc127901528665704abd860f0306435c7c3839700fe10842a28f53262e186c2c580bf08d2232446588cf11a245dc433884f118e37ac31e8b2f0aa604cc04695231745093e189832d07ea51fc3eb87cb0f7e10041ec87790eea1dbc4038449017603d4319811b0242543cae0860f154a1c04abd839702c6484c0c1824f02b6106c2e19317017e3e1c2c58469086a232c4678867109e08a45978133011a02445c8557b8b560bdc2984aa581de2a9429854bd89ba2de2a4dd54b046d4e5630f863ca29710cc11545418a8244ec260914aa1e715047cd900f897e3e8a2a0c4cd09b244ba189c0bb062610043b787750ef2150480790f30bca1f241ca957b02fa14c46ee849b24a619bca4d50f38802083c106817d24d614c46ee93bf24a61b843f0500f88961864a5e94a48627201c05d87470ac61dbc3ba8313067a0c64b0c45418b565504a398530863b16ac2984313a9e21efc3e587d7067a0494091811d063a0c4c18c82db27ba43cc2a092530a8a14b429994d30c06014c807926a96d742b483982b11ed515061ec83f50a82120c07a94e51ec61374ad893952b0612cc5b580190cee126a5b5c4dd0d1a1264380802f0b12170c8eb8397085a112c93594f502622cfc58b8b730eae2daa9cac4dd0c6e12dc2c5866f08d2126c464805322ee53d40988b3f272a090aad8d5410a5a14c493585fb017e4a342e1858b08d2232c4338deb165e02345c855ad8ba62c62aa6c5cd163543ce2d590f31d163a0c6ce8e6d2c863a3a331c6f10dea1f1c3b4952504ca108433153798b124de2a90c6a70d560e42a1bc60f23350ed6a1b83b4a9b3187c90554618c1e34022c5cbe70b9e359a05dc5690176494c7c285eb0fae1f242c5876f065a14cc2a282f70c660e5480a92e8a42b187c8cdc43524152a9602c919a8b1702ec2b486f90a2212047c287c90fae201c9298e9b072a015c3b7833d02460474acc926b25dd02ee2b484830a8201fc255876f01765364a30832d154a17ac27487d70f7a1f242c58ddb0a61162e224811b0e02566c1c981830b165482552d461065a47e4a6c80bb0eea12ac03f8541090615a428b8aa5242954861278183083600ac83e52158eea5862552c32d0892201c2b4840107ea1efc3e595212ca2435c90a954d08ba09d455255218892087408d87012a420e5c127818302b6106c20f860b0a4e4c5aa90c25f04ea0bcc8f6858b20f95186a6c80bb0ede15a4935946109d214c2a30c48329b2201c19e80bb0ede0b6c18c926b0eea12ac2b4851729ea586474d87bf0f9614cc24985fb2a5a1a34a3089bca9b31dbc2b494d909d21f5c3e495210a6153663ba94d89bf3187c6fc40bb8eea1dbc255807f090615a422588072b5a572cad885170f7a1f24acc80bb016e046c08e87090472435c19e85fb04ea54b480555b1900e1dd43b795b1065a0c64aeece9b1ef5572e2b48775090601fcad688070ede1f5c28b95b1023a0c7419683131d36403c7418e5b056e3672ad8d5c1067956b6225817f2b5a08cc28b80510fae1f241ca55ad889605fc0298232ab3f1f2c1cb559988961c041c9839104be552aaa0c6190a590df6225821b00fe120c119823906fa17f421591b10176552aa9bc43508c95426310882d0485038e071802ea7db1ac49f6537986b24de25accb5325ae2d62652cca520ad5186a7281311ec550ce00a8013024d4f5622493d4a827069c10253ff841e08340ba81cea7c342cc83a82af21114f768598f6d056241d29ecd05705ce4232999c0492a6e02a298cc17d00b54aae7fa9087025a3f1a7dccfb925563f340958f6aa55704b40978f48a21b01e47fbc04b014d21c643882449f733fdc7dc81311e990bc631082f10489440e0259596a1e70e0c99950db8c3a18ea86bd31908920cf2868d025216a237c84c4f819d3650ac28b4f7b9f02435c86882ab056e3dea86bcf8105720abc7bd50d19efa0ac48684f819f02435c15382b31ef5435e88182a91f253e0686d90d7055a3e0286ac17d02ea49a27c3d0f321aa0aac15b8f86a1ab3dfc15890d4a1e743cc7d782a92219466e224805300ae4f828ccc35902ea0582807c44b04363fbe8d8950908553e3e8cc84689ea31c8c2b195c09bc301ec039820a9a0310d4b1695d2954b504c83e4a7d81ce378253cc621048d28be31088a98c7a21c412348178ba6023c2a984e290070454a6646ad803e004c0c446818d0251721d5c4591c0507e60fc945f07551a069558898875709ac5c041f98d0207e46a18f51187507e63408dfd0d5a0cd4197917b0756311c6118c2f03f210dc45443ab8d0237f43568335065e360c13583ab1006340466283dd04d24f7466248038d0237f43568335065e360c13583ab14ae335c1ee8aa487573e3c4018c13188e308c1d58c2e900728bc40b8bc91006340240bca5714f229f440b46ad8d5a34ea7a8c335065e333468eccf914af1cbc21e94608d5b) (ReplayFast.packedGroup 6 0xdcc88a5109a1e24424153911cad13111420d845105fe1d143d980ef1b8e18bcb43d5970a995a063dd87c30dee1f0436a87b70d1e19cc35586f50d4a1aa488786e9161a1c4cb3f88af06520744b4096851f833f042eb56858d521aac3e187bb21d6446c15382b3220e42147cf568184d618742ab860f0c7a249c41487550e5e342a457c713115e338438996810c1e1e6c2a896838c3e37dab40c26b169959fe19a8b492b5e07e41978ce10aa259d40a49112961b1c4c5868335169233845db85d319cd2d262bd8a42961b1c4c055967f16925a047af8b0cad031c4c0488f9f1f063e547db922d808a0dcc8ad4b4981561c4c5da922d169159fe05587132cfe3b74b4094bd245a2fbab40c26b16f959fe19480ab2ceb59d426b967ba1d60acc88d522d811a3e7c7c18f95008a12241f5922caceb3e7c7c18f95097a0a9c7d391f91f15444e82e9139222601148add22d0921444e82e915b06e6448287ed12721fa0a9c8895629a1fa0acc893497592ea258ab00d1232c0243d2887c6ab0f861f043dd912321ea0acc1538fb1221e421636a80771c0a1ec49ba86a90d4a1bdc9629239044a421429a560185663ec255dc01f157522be521857b0c2a0d04ad7940f08a65804a31853510e222bca95820e9ebf3d7c0f284d722353d7e7cf8f95097a07747d386e11ebd5806a0c87b2a387470c24855cd8886590c23a55afac865202878d0f1097a43aaabec19305e14c8e22484212645553620188072a2154b649194ff90ce45f46f5951d017e53faa7ad617255e0912a71cf0d255e3822a6dc34b2c5152de2b39216a7bb56bc234529b8c3e10d431e8921124624b48b9917d11a61ffc3f984650f361e341ec87e0a1af10d4389943914b54346677900384d24172796d2010c7d358621c822896f701f48fa463796f61522146c28d20050df613d827d002619bc70240b98c6e02e4b3d857108e60ccc3b283f501ce112c0a58239022a494c22e837c992f086c796422582860892637c4470e352c1e21c94da939f0474ae647418e820b6a11fc215047d262e31394b6927701ac94d490580f6262a37ec47912750f0e30783c28c6f18dc19c80b88c6f59ec1fa80b906661dd43b78765100e59ec1ec954d0ae204a43a387cb0f7e1f5c583890501ea045409d93dd1bba14c42fd860d09023a6ca9694f50c6e12e4b1e90d72552187c2c5843508d23d04680920d11921a642ad91771202091c4a389cf0d1a1bf438b82e720c23d845f2c2b120a918deb3e94e51ec611a431b84dd119245dc1238c7d192e55f463749cf94a2173c4e74905817215c43b28333160e59ec403954d0fae1efc3e587750ede0f6409487472c96052c05f967521a252bc29690f90c363a6c3078be50972162c2348f7329c653947a088c92cfe156c387960122e623fc48287ff12a2250436287351b860c1c83b4be58c1e2f9421a84691ee6483446491771ec613746068c551c122e425f2d4e51ec613745f285cf1ac159fe5c485cf184159f66af85d317cd3dce2198f72acf702e419c87652cf5480e30f92030c7559ee05c967b02761dd43b785710a623a6c93e567b817215c419987750a9259e68fc9618aceb18cc08a94aeacd73e6c2688faeac8f10fc3f95621887a08aab05c1b525a55776433914aab5b570c8b2554d8eca02e4aa6813b06720ccc3ba876f080215c46ee853124a63a6c8fc8f7aaa9b02e42b8964b066615248fc83390eea1dbc20095dd0a5954fe21a9276a6f30bf431d530995ae17345744f73a61208aa05dc17526f102e631a80bb01721d943b787790a92592c7b9852d21f24ffe27485ec9f0f183c31d4f7381761d943bc964b0a921dd43b780b90fae17ac2f289630a5a39ee2d58f7a96b303eca5c4b178102498a05cc0b9065a1d9405d87790a9247e43ba96190802588405c8337065a02ec3b2877916d615248fc877507ea117473d8b591f0e43e458b4b59866e1d943bc8549065a47e43ba84a91f0e2cfcb2388c922ee2d6432096751ee53e1e2a4832d23f23ee417b966b29c939ee73d93b71f0d2dae301854a895b18bc2e040b98ac61d9405d85492a9a12b45b5820f041a588405c86e10fc20e3493e40b9841a152404184831fba592c107817b02fa582c28b84a927fe1dbc249853301e6009c05c87090d1a47cca9f554d81761d7c2a486d7095a2dac10680830df22dea7c0c6010a9924e604184b690e3007400980f28cc721c431e44ad8eca158c5b580bb0a9212b43ba954c895b198c05d85490906592c5b5960b0df2145c256849509261dbc6ee80f3004a009c05c81830e121a343ca8f810729198e05d854909063f745b5844b1272198caa6d0f912c65862331c7bb0f8e54b43314939ac96112c11c91bf0a921be428b84ad127249f25bdd0f9096d2c5eaa68b170b9e2dea5b5c56316d552f6ad68b7896d71d94b10880708021f543df83f50f960f6405d85492c964b743b7967921a22dac29685ab1ec659aca5e50d186c63e1c85590b31eda42d485b83851d36137c3be90d0acf3152496e84a9095a3e047c38b6b0b1611a446491772cd62cfc3208f632ceb076c90e566b9ec604bca7156218eca58829dcd3b91b854a5e6e192971e4541f63cb82750d710b5e34682d720f9597e30f920caca310cc906500f9f36403c7d7564f84a20cf26fbcdf70c79591e488858aac03))) (q (ReplayFast.packedGroup 6 0x130c7d345b9ac1e0ab41538f8280db1b2400c801b007a1b5425c86fb0f821eec43888b900da4dd43d485b923a60b5c2a5868d027a1db4055874128663a2419e406d80da452489984cf229921c601e86d509724d02364c03d0daa12e437d87bb0f8221c43648777117122fe89984d7229922e645c8f9f1f62133c7d648b99172137426b9138917344f42699156912322447d884c12279224625e84cb1f3d21c63e087bb0d9221c485c8885897a427a036c06d227a12ec8ab406d893a130c036487d81ce14c2438c6c9007a1b543e087bb10e244cc8a684cf268601b2438d0e9007a1b5425c86fb0ae21b243e087bb2172427c26790b08d9300f425c849a84e301cc052423f85ee3a6a116c1db1f75055617b949c82a71b3c92241078f761f0c849406da27212f48a4403d851e1aa435586f70f861b543e087bb020e00f445c960109ae12f44388f830f620a9cb078fa7010a381201ec7bb0f821edc35286a9007a44f4083822d0d561a3c87a915f22ba01141b9871322b500f6083822d0d521aac37b868f0f861edc36a87bb02a61c4c036914321d63edc1539107258a089491c91d92be240647f2914120a61ec4033803d26ea09c4899887d0b2e1b1c91284a680db08b40a98713020e0a3c35486ab0dee1a3c3e187b70daa1f043dd84cf097a444c0aa87b12be2442488a90d90dc2371c29d85391fbe4044827806d21fe00fc1cf83070d921244442829682ab12f434793751f6a48b48a94153851e1aa435286ab0f861b543dd913f21fa12f403b8e0522a21ec49ba4107851e1aa43e187c10f76448c88d84d71f2a0a3c3dd87c10f6e1f0c35291230d52446c25e84cf08f208b435586f70d1e448488e90dd224e44ac29d86e126ea371c12b80450e1a1c4c3f687eb202e414429c87b11fc6124403380b122524b7446b880f220a20fc45f815502a60c1c0838891047d2ed682b906d05523d925c8c04504e11ff61738f70851f08b414786a90d4a1aac37b868f0f861edc3dd8b911abe2ed43fe903107c234823fec7bb0f6e1f0c37b86ab0d4a1aa4147822d1abe10d4347879b07ce446c895912721ba11e43c7870d04ae512c76b88c911ae45cc497872d0ff92ed637b87b1051e357c3cd88351ae52e466af83630d1e1e6c7f3903107c20fb45ed87b106ae2fc4acd83910c462ed422587ff0e262e444cb9085a2fa5472818d11b224e4374389804529dd3f9e1ca8163294a314c7afc4352b093b76aa491649aa3459443388e19196244241ac623292a2442116c28f0dea1aac37b87c30f6e1e6c470839502c63d7c1168d6507da0f845fa8d51294a1ec462c8d7b0c461ffc41a8996845b1eec354822d213d20d64339616845b08b426784bd09ae1bd41478f5f1ad60f846ab87bb0f6e1f0c37b86ab11c20e543d88357072220d435486ab229244247d380771db908b63dd87c10f6e1f0c35586f50d4a0a3c4708f5f1ad610d41ca81630f363f9ca528c5f0c260f846ab87b106ae3604acd862319d23ed48ae87ff05ce265c433822c9fcf1eec3e087b70f861aac37a86a5051e23847af8d6b2c860f8481887b106ae566c1c88415082e0fb45de8fb522ba0b9cb00932502863f9a818c3ed17c53d7e7af86f70dea35da7afc8e10f6e1f0c35583950f761bdc37a86a90f82448c7af817d2236133c25e84d7224244747ca856521d13d7e5fd911b1ebe012425e84d7223a4dac7ca48e18dea34f437b86f511c235da7dbd11b06e643aa7dac6a90d5643d487590f109ae4dd47c148e18dea0a3c6b587bb0f821f0c37a86a9051e1bdc35588e107ce448c26784bd09ae3ed43dd87b70f8644aa7dacf952242437488e837700f240c476ec0491693159405348e19ad60f9c88d4835881e1044370896307990fbe310863d24023bba147c28f0d521a9437a86ab0dee1f0c3e087bb0f360fbcb0088351aee2d246c185cd0ba636045fd820d1d1206349448cb4917359ec7cf487190e23e0c1538f9490e3583c7cf8963097a3e9a41ac79b1dba22e443843ef851e1aa435286f50f821eec41a83ef1dba21c241ac6a90d4a20d41f7c14907dd20d614786f50d561bdc3e187b70f7602acad788e108a6518c69e832918be2e0c674883504d2032c7ef48e18dee022437a87c30f762384586c71b088a0d02470cd771a2e2e0c65a855301f6188470648b99aee2e0c2a9860f2d0522be356948290e309ac5c2483590e24df21f7c1430a610a3e3dd87c30d561a9414796291f6a421487e428fad021eec3e186ab0d4a1f0436a87b70d1e19cc37b86f50d52443c58687132cfe22bc19481d108be5a14147967507de43747ca80451dae0aa4470883522090fbe88091151dae0acca4588dd1f6e0e6c45c837307dd44067c191011d7e00e415688e121b220d641a91fb00ba0252147c7bb0f821b543db87c30d1e19cc37b86ab0dea1a94354910f161a1c4cb3f88af2d0a11e4b408329088a1c34ad79085051e445486c91012386122424890f1006243a28e1c25903a2117c46b88dd1172470c3c783dd2d1224ba8e1cb51050e0fba88ac04523864452147c47921ba44ac8828257008a124446b88e1104609c43c7892f051e5a26145941916a55a063dd87c10daa1f0c33986710dea1edc34786f70d561a94354910f161a1c4cb3f88af1dba0ca4222826b2d021544b3a91132d1211d288ac271054e) (q (ReplayFast.packedGroup 6 0x121c0568f250dde24fc49e91cd244a414c48f8e1f1c820e147f346bf85ee14d2247c7e906361afa0fac04b0a0e4a42018c0071dda3cdc7948f451e021fa4018866f0e8a0c6c76482af05623b946e68507040636ca018c4870062123c46b9225123e39540fa88592bea3b2242cc2af05623b946e6863982924bca0fac7e90fce006c025923f1b9a0ac47644031806200fc13f82f71bd1001e3f6800703ea1d248188f3c83eb3bb40fa866f0fda001c365879b090e18e47f187dd0dde24fc8e687610ff33d1c78090531c5d1d8602a93ba8c731fb400386cb090e4f2c7808e2f0d2a010c58040078fda1e6c3948eed093a07d437386cb090e180c30380071de216fc34a863920623c743a486ef127e24f48e69225123e390404083bf23de387c75787cb1e4918e681880070f363bb43f08007090e1fb478e8dc3127e4734778869527963bcc70f40078fda1e6c3948eed093a07d437386cb0a9e121c301841f0bfa193c3e4880d0fae3f8c81888590dde24f4912891f257e001c6be860f0ff218e44909177048632bc548920706321d8429a40078d963f8c377893d08f6141c46f86ff13420ae40038ee093431bfc3658fe30dde24f423d8dc5000f1df4003892e91bf3b6c15c8dbc90b31d2474347ed9dda3a0a0faceed0fd21f9c12f885903ea1a346ca88df0fda1f2479b47ed8d9611ec24389a10d221fb24d0c7d11606268481882b91db52c0e00d85071691237e12f87e70fd21a3477688df1d0526868188dbc91bf121c23d86cb1fc61fac3f6c7491342178457047eba0623a1a0fac8590f363bb4243825f0d1e19d435886b503ea3a1c3a48ef51e6e1f5c76c88df00aa1fac6dd803925321b2ca7e8dfe8fd7141c0ff8db283eb3bb442c86b50d6219d434786cb090e105c2fe825f0fd63cac77b8f3b0dde24fc49e91cd244a414c48f92bf1c4a391c700805503ea055c03d802f016e08e490947eb90b2121c3f585e11aed1fae37f86b50cea1a3c42c86cb0f363bb42a7847b090e097c6bd8d891e621df43fc8f370c9e1f5c76c88df00aa37fc47292b704b6097458187eb0fda544c31c4dff8f36107c212891f257e39146ff807b03ea055c93181cb023247ec1e74d7b8dfe1b2c23d86ef127a4894003892f0efa1e746bd4f1785623b126bdcd7b29f6141c6e240078d961bbc49e9225000e4c1a42cc6cb0f363bb424e847b090e180c3038f1b1de216fc34a8f170d621ad478e8f250e921bfc3be86ef127e24f495b922504b2247c75e87e110b2390278bc695090e1fa43f3825f0d1a26848188f1c9603053424649a18e921bfc4d08b010f3a4e0a789cebf11ae48947914977890e3be47908f391e8600e434d92bd11ca47349178ef31e7e4f2c7134487890e12e42d5448792ee121c7398d9d098239b2781c6d327c53bb66c785fd2062055429a4d8f8bfa14bc0a3852c92f340646d884bf1b5925de24384b9009625dc6c795bd203625e47858f03202236cc03b8eb704060abc7674979890e363c80d804b2b7a25e44bb807702923bb425f8e829ddb12e477a8eb320224a741578ecc9b1f25dc0398603090e363c2a349799e0625e26c7c4b91b1e36ce0a480aa9b1f25dc03986030046121c3f487e704be36cc7768f0b0d56363c3464eed92ee121c03b8eb7055e3b3c1018eec9b6725dc03b8db3099212fc78b83d9055e105c2128ebd1d6607fc7894f17882e1094776820303fe3b34789d29507253bb624384b90b5640426d9ce8312ee01cc24384b90c061aaca984d8f8da615324bccef509763c5a4bbc04b0972029c2fe8976890f12e42fe84871b6644344bbd5350dd705240a18532890f121c82884b90dd616ac77a423f8bfa197c11f85328dd7121c25c84df09c21bb437582b9056216ac7768ef11d9a3acc81887c50fa247e496e89631dee3bfc77d830106360e6c2c7877d1df21e9c37f897912ed252e4a5877d1b1d3b4637f87490e2d3ae68188ef69b67121c25c85ab1b5922263bc8dcc890f43f426884d9090e12e420f8425220236cc789804b00f202a494882030b5e3b441578eb8852f222414b51019b3a43fe0a4910ca1fb3a0c828c25f0d5641422d7d2dd0b5e258a46fcf311dea3cd4711877d11bd127e2ca849ea1e3183c94d50eb80aa4f12829c4bf1d5d41463f487e709064caa818c7710fd240c2827c7e90e8e1d246de903185f256ea80cc4cd09b23baa80bcf1b099a36da789d0171de21344789501789aa136c7764f039e0613142688eea9e073c0c25f8eeca023404425f84c91de1404678384d51dd53fde2f085be9fcf07c492c44898d3212227f2cf0b1dea13046dd4fe38d2a1a4c77d4fdf80ee3fda7ddc44704653ede1bf93e89f6b01bc2ce84a6894712ec34d84a3000212327d8c6d30ebe1bea46fc37511bd3e7e3a586ff05ce1c5a702c473265934861c2927897cb3d8c15b8be497e31854941497d8e5e48124bac55701f622a245fc621241922e621f8713078522a6310860f1151224631083c2851f0a3c36a86fa90e318b422a92068ed71a8c8ad476180a20bdc13f866f2a791b2603a804912f90b6e44888bf1f4d01b625c803d0daa1f043dd86fb0d92006c009801900da013445c897523f6381443891f30ed61d8416d48b98f76041c364806d009a1f0c02c85b890e321c445c914d098e455a45cc4cb09ba4522438cfb11f5a) (ReplayFast.packedGroup 6 0x122618c8b6a87ab080c05441fb8912473449f90de8003000473b81fb07aa128c785849f1b75128e35590511b62142478181490baa3c3a1eac1fb1cee00041ea8f0b09461f5478844a38002157ca998ecf0db20ab475b43d5a0a23a0c0fdc1fb07aa39da243c07526c10f560008e730a723a2a0fdce770fd607ec3a486bd0c720f5415c8e6687ab1fac348848716de36b43f58691090e0f520fdc4a30c721af43f587490dfe1a4424381fb127e24f48e689510b0a1aec35a8dad1b8a06447578d8d0cba364a35dd2c923f11ad62c291cd0fd61a4424382b11d663b140c88eaf1bb2385432ec2f71a4116163f3858483f71fac34881fa8c731fac3488001090e127c77586bb1b85175602587290c065a1a251c0011ce5127e27890fe870f01ac096865c83eb01ac98340018002363a003c93f127a473491284a2800b1be4a064001800e172c776849d090e1f9c0008513000a3bd46dd806503ea1ad49e58e230f3236440f083870416206c76c8f35055a476476041f59dda001477a80011b76001c2438f311d7e235c46e922523ba4af41168f351c8a476476082ad1db21efc79b40058d8200040038487000a36b41588eb30ece40c477c8ef71b8624f491292bd205a3bfc8ec8e3c800b0014360800700021f9c0fa849f0b0b1ad41c38798893f40c400386c10002127c79d8f131b79127e00385cb1dda000424e85130d8200140fa849f0b0a3c5c6e24585890e17f42c287130d7e33822c2cdcb0b09127e00385cb1dda127428984870ece127c6e0904f0b0b22246bb449f8d82121c24f92971e7d127e36085cb1b961d1c3a4848f1e8a1efc4bb41f59b5240c415888df1d6207d47708dcb0e8e1d242478ede83eb17f40fa40058d823bb40038001090e17f415c82af1b4a40c400281f58d6a4b8429a400587b2172c1008d9723b21f82000ceed090e012c00086b5279602b413f8e8303ea1a540028e19055e3854818923905ee38947138dd11b8600fc82541f5890e3bb40038001015a3a0c3608ecd1d720abc75992391df2370c49e9225205a38f48ec849f1dfd00162438eed000e00040568e830d82235446b9225000a07d43da8ee483eb127c7714005890e3bb4003804b00024e441b18e8311aa235c91288dd10ae078c9768005260d00067768e83000e012c24386c11fc6000477d81f5205a393c31c8001000e121c3608fe31df607d48168e4f00963b841578ec523b240c40a492391e7643dc3718f3e83eb121c47288eb239a25047798e2b03ea3b841578ec5206248e479d8dc31e7d07d60a481f48003161400085d50f8a1efc24386c1000e40b447291cd029207d43fc47c5800e121c360902d11d62504303849d0c06172c0c685c10fce107c21283cd0f661b6c3e282af1dbe370c8188eda8f8b080475845d58b0a175473082af1ccd17560258007090e17543e28e3900e205240fa8e0b102223523e2c04b0c7100062c287c5000e012c77695e90fda00042eac6391c7900062ca84870baa243c48691cd244a48bc00092a08bab121c2ea87d08fdb18e472947d18096121c3f685d68bab172c03a8e530b2a17543ed863508e61de440647c58c06127400385cb0c0e16fc360804b090e107c212825f031a165c1eb930315d21f146a98193003e57ec6584585800e1b0403b85850f8b012c24387ed260516160038fe30b0a01dc02584870f8a18e47298e3d0fa21fb60e8814901451f462ca91df10351f1600385cb1fc6161477687e08dc73f8c0258487082e10946e18749257e1bfc49f89470dc607c41c9827b05be1c5a371c41f084a0f446f68319273116163608007090e1b8c8ec8585205a48e499c8e4b257e37b22c2c007263e1b0424388eb12821bbc2c286c10402399a2c2d1d90b0a1d2491c8e4a8b0b40c4723420183ba4c0a003c487000e08043f685851daa3c9c15c82af1b6e3af4371903124724ce478e8f21277237ea2c2c7ed0402001c74c87bd1dc60ae41578dc90b0a3b1a3b3c767091d161628381491fbd08060038e930f8a001c1008f26891b4acc75742018f7e3ca20fac04b070a07f4018cf15030d001e776849d000e1d1c01881f504023c6c42c8512840307d401880070e8e1b2c77684870fa2141c24685851b76371434a86ef127e24f48e6922520a6247c6c98d97040243aa2c2c0070062123477685850fae3cda2c2c0650d96121c34a925b0b0912363eb8f0083eb00c4003848d03ea39b22c2c74703f7121c37741f583ea1d1c3658487108507d67768747134207ec0fa87d10d96121c7988dbb1606235c91294fb0b1e2fbc2f6808d0b0a2de2581c4871d5e43ac71149a19d06121c36586950dde24f4912891f1c69123677880070e8e3bb478d803110b236dc01c8695090e12348188767239a3c74790893f1b8500c673e87ed0062001c34a87470d96121c58182b90dde24f4912891f13422222581c7791dc926860fa8e3480633c043bc80078062001c3eb8e7c800f2c0c2af800713423a2c2478d4d1d620ac46d44d4d855e39824d0ce8b0f36107c21289a103ea0f44733848703ea0abc6a683a31c6935363cd86030c0e12742e48d4d0b3a48e471c4b038abe00c4003879b1dda12742438603083e10943038f1b1e5e1f5c76c8b0303ea39142e483d1261d2c0e76c8dbb091e0ab476049a19daa0abc2478ebc90b3012c77886950d96)))) (q (q (ReplayFast.packedGroup 6 0x2b7658195409557553c5da4a958ee62a548cb8a1a95431a0c33a84810a5a298e29782fb0e4d284e56e84350ff212046be8aa70c1e05146bd8a131542187457b892322fa1fd43858d8d15561c4c531861901e214d26c6cd7d05b62a643fc8aa70c1e120c24086f90a1a153c94d4d7d9afa36261f384689afb1fe457788d1118e35ec3078af70c3a2ba257bc2db1b12120c240863b0c7a153c57b850e95bb051456e8a2695ef4c2424184810a9e2bdc40d4add88022164a30878d0036529433a8a5904fd21661b187f905b62b746be88589b132b6c98490da9af735ec241960b156135ee6bd87f915dd35f6050963a9af70f8430f843508c223248b987ff0f363532690c61f0ffd1dce30c87728ff318543fc4b6fa8f626ba581d16b0e4d26160a28a1e92b7165481e488588aa4f4a3e8c1af0b811dce0a28a1a8d97006c01180a685b70b6c44284c30fa21dcc23b86ca908f256c42381028ee70b6c44284c90fa21dcc25c867d0cea12044c2909a910b12043e8848321291f4616d84bd09aa133c241847721491dce16d848309022214854476b8c2e1952365c48309021b2c89884db22591b2e26484c3226d18de2fc823685b7120c851801b004612e416d80a7090218dc0a4876a8c6f006c01184b905b6029c33e86750df618dc25c86750cfa1b2c37d4637827a1d8c31b46cb8036008c36582da8ed71dac89a84bf22a91dae26284bb22751b2e2b880a68a831b2c7da42db8902120c3e88541097219f433a86fb090612043b587d10a821dcc16d45418a82132c27084d722611f463b58b6f0fa21dcc6bd84830902348425e84c91f391f46241848105b51dae3e88b02808b01143b54d7b890612048074b6f96de120424190f31f5e12e433a867d0df52dbe33a867d0972120c6bd84bd16dd35ee2408483097219f433a8f971f36132437d8f9c9a9b120c24290ee9a433e5c26a8fa496df135437d8fa49607120c2408b031f363e8c25d8fa89607120c2408b03098e134c8974b038906120489a84c12289198e310866295ef1be428649658c32237e0a28a268fd7116c8bf457f8dd202242419253264e1ca407a813d12ca26aa2b9c615028a0dd42b985610afe1fac2f387f98ac2485a3f5c375143e185c341867d09061214315860b23ca151c19087448aff0dd40a2944f0c2e15fc50f464d8c2a534a325c62b2a1d191e315860a8ae7086c50f85730c0a17fc9da4375890612041ba4145890612043fc814506eb0dd432586471b3e39c425d86428c97120c73984bf097611dc74146478fd60dd424286470c9a1914325860a8c9b120c57b84770c71191e24286470c9a182a3f5c375090642a44d084bd0c8642e21bac7eb09061204736909f212a39ac26188df213105163fc84b90906008c00d8481160611dc0a29095212e426c2668b491ecd05163fc8b0308ee12e40118b6f098212f425f90ad21663dbc690908b1a9a02fc0a28deb25be219c43790271246264431f919106ea21626a6c7f916de12fc5818477097212f485984c11ede3484845802300363f3c01f8d7b25be48840529027207e07440a78d4d124618fc5774d4da91a47446a64d7b8ff22dbc25f8b0308ee15948564d4da2fa464434f84909a43008c00d83d496df1fe425c84831606428423b90a509b23da4011801b169111de25c867d0cea120c23b90a1130a42a223bcb6f097219f433a84770046006c26084bd1a4242c485c8f7900da1f343ec90cf219a424c34f877d1e0653cc05380a925224324862813f03a2411c7ff8067074616740064d2196de12f425c867d0cea1f4c4c290aa96df12e433e86750902427c4c2909696071fe42418481134227bc3e98af7212a130c84c4af7899e12ec85149ef890612044f79095098a426a4f7c4bb09a242924d0c4830902427c25d90a88fa31f4424184811341271626c95a0934326847cb84c31f31268626784bd1f411f4626b87d0930b1dcc37d47558dda02443aa81370e5203d4a75488984b6097444b47f991121fe457746438c8639d473b88df21611fe63fc8ad692ef1be43e248899112184c9ca8ad70902248c433917d1bd6547405f870b2619247e2b588428fd7247c3f584810c8e19347368e6b234d25a60b19616923f120484b47f98ae61fe246fc64b0c8a469a421c4830c6604542a3464f9086172c309864f124638b2444cad71086153c309848111122bbca9685cb1c5922262a787f98c2a1fe2421c54f10861fe430a8aee90b327140208aa69087153c240861f2a5a153c24084830a1a143c309863b10221be440dcae90b9e2bdc4f7855701422702408c54f0902120c28688111382155c37c8af69023153c24084830a1a1a0c33e86f91bde18bc10881170e89193e2a7848129fd19263c681632ad1190e3278e970c9e190c3248e99234d1fe624094d30a5e1c2c05f87edab0254723f5c481213d1f46241848109ba132c89647c58aea50323b3c98509a20532371c3bb263519a649f894712d21c5c33487928d7f01dc96a46bb9d5e0dd48e846b5887e1c4c30787f48cbb1a6c0c846398c7242cc85584c5214516562ca90390b32429a2cac5970b2a411231cc639215a1324850463989b6130c85245d589764acc76b423f8a061aa44944001847e39dc00080590d6e47aa2c2c4412356547211fc0010a9e08fa251c74b258d0006000854f1b1d) (q (ReplayFast.packedGroup 6 0x192a23bc9a1142500a6014833508ed237e4e48a0b22ea548a23bc477005245ac4d5447791be259423b8a2692cb00a4194857315de155c307897d1415237e8b58028828311440a0485987e247c2414c61f2891206e83f90c7060e3ff2343c0f5013b1934241809c88ef0cdc014409d8ae21522014c02908ee153c2b98aef0d0e0272408c5cb10b105061f893b280531a1c23b8573005205046c58aef0abe25e431785ed05b51fde4a182a9056e44423e2c96520d51a1e2b184768cfb201c37c87e28ceb2ba47268ab08b731f4c867402988ee158c01484770a9e15cc577809d944e187c2dc40298806006c33a827f005219f4343809d15ba1bea04ec023003649f404e857e8d0f11dc00d867504fe1a1c83387990806153c403954d0f8a41ac509909306e62a623e2c779219916e60a28dd0854308543fb40298b7211cc011802d003600a419782a1067611dc0a4867504fe19f47bd85770df51a0e30f89608b7311dc0a48023005a006c014832f0542100c00d8675094b09fc242c5b9212511de241848108ee1a0c24280a10bd6143a242c4850c9a120424187c5094a40ca3e2c4770d0619d43438619232e237a341c6830cea1204414881110521f1423b8481028a281c30c881b0a5d20a63e2945f028a281a40dc4830046120437c91e30a211f16326848324a61204296870b08ee15cc577881b0f8a172c307843f05fb0bf4716447788ee206e3418675090220a4326848324a5121634186750902204223bc33b08ee1934241801b090200a4079903288ef05046c5861b09025504385864f090a0b6c2e5857315de206c2a9847713dd206e4d8843f0c1e4de22ddc4830902367c3b4881a890b15cc5778141090229ac30f860f087e051450f95411b161c2c3fa898f118e183c24184850c76172c9848d4d0b7612b20a0c64d090605048f247c58eda1f120a0c5730ac6050416d8aef12f3153c2af8a6b15c2187c45c41418c0617f40a087d312ed050651c8a330bfa12040a0897916de14d452f84a496df1a0c33a87710e4d297e2fe91c50a463a1a4bcca330abe28e45198141090217f43858535094a105c011897925be08da4bcc4811466120c4bc8a6b0e26158c5704a398c061934a754a338c9a56c2501c4c509be3e5a4e9c0e90a5d27064028656937315cc57749858bd21fe246fc7992a99206e89c914909823eb23fdc61f0ff51fae3cd96628c9b193424088df0fd61d74aa047eb8ac619323aac1130fd500162e580048ea7562ca3d464f8902363a326c72909021d543a9864f130a274c40d8aef23aa0bec326481b94721844902464f8d061d5433a84830902193c40d49858d0619d43aa84810906206e40d932710531c9c296481b8eaa19f434187450cea120408b8811930a37b2327c67d0d061d143aa87530642274c51c848309024c9c2a3852f0c5603a4577864f13711d4e33e86830e8a1d5424187530c560c842a3475393822bbc2ab867d0d061d143aa881b1022172c394863f1242249c8b9882928f6272424095410e161d4a4e0c67d0d061d143aa8675090612044e08117264e14bc29680e90e4d1d562b0875492f325e47f247558cfa1a0c3a285650a7a2044394854f0abe094457785cb0c7e24844939173109e20a45b78a0304a2120c4c5875514bd280e241898b148d274e240861901e214ba40dc4830c6658ca408c7290d0619f43a288111466206a4c2c7272a81206e12887f915de0b6c5708a4728f6265c8be916b0d6a29aa408c6830cfa1d1416d8729130a09443fc8aef090612042af850f1022045c05082110c3618bc7a58a03005a008c0e384810906143428787f915de2bdc490917313a649cc3ea90b9103642c24e9d47b13a520466f68aef1bf642c40a288109bf70ca44064ded8d0619d424084a50e4e14c26c7c6191b1d37a6a8d8e089b97372c4f349ef93de120c2409097214212fc8564dd98c1e55f26e8c8b9140d372e2e78ada9b83184421988be9b77183c21a88be94271204509909e944f051451c4a0b828a282a501c611144d26ae0a289aa9393051450149b9937227242a98ae09373155c2a889b89b3f120c2408d9f295612fc6dbc4cd1f31367e2418481225a27148a34d97a41211926cac2a920b9364e1f282690696404a3e8c483090a179431887d09b23218c46684649b1f039c2974d8d8902186407394a29afb1864073823a952b110c54a4d7b8c32524a581c4c11edd2b762f5857e954f02841074aa1a35a08a254ac35707e20e4a539c4510799293622a946c9427120c8548477097e43024bbce991d2e469a4b2cf79055242022bfca13158e1fe4577857f11bd20464d58557147115fe2bf84030cea006c1b1885905021a1c3cc89770c3e20444b28a4d20ae09a48b58a7292cb15fc1b186870cea1e6410d860f08763a3c3f98965131e469c463862f15ed293633a801b06c60a040e882db090612041b9879120b229341ee8ab11f8206b49bf4977a16a42241b9905e9023187c307881115ee24848bb9173048a3bbc2cc8ae89023187c241881122ee45cc1228eef031a1e6c2e248118c1e2484408863c90b30b6c56b457f85b615fc4c282db0afe419c54c457f9426051454a8977028a100c42c8aa7028a28e424184810abe143c28680a11356155c2bf8aa0954f25dc519c6830cea12042af8adc90b31fe455388591465) (ReplayFast.packedGroup 6 0x119a6c8c4a90959363e2008208908f211c39a4d8d88662a849154d8b9b2207ba6a6d1770c81348e21786132c6d2dbe2b3865883d707ac1224afb877e4e62352c23f0da61a949a7934309ee1c143a28a6306424c9a57bc09f013200ba577d345250d2ba63d881b52bdd2b863608695097e1bba56ec2af26b12b6e05b804f00092b5e8bf8ad1881e08e214dc67907ea0d5c33d866f05352b2674d93ed0a612b1e38286dd0d192af68578ffd025e3dda558c13322ce08aa54cc5311d1a41724c1d617130637aa543c6270afd2a0e432898714d51b2e24a80ed0a5d057e2b0934d043618ac30a85e70bba17a424486cb0c16499c2a3936302be116492e4a6b9bd6547405f870b1bcd15fe8bb91732a46200407a87291c8510962128417000215fa534c615288d297e36f831b0dc60a7a002c0052301291e002949a94830014acc4a39800a4f5216bc00505ad1c0600287009467001486a4a27800a3fba50fc0052665286e002954a94270014a944a0b800a577a503c005232927be002966093cf0014afd49e1800a564a3a1c0050e850a4e0028292939300148e949b9800a45824dbc0052b6d26c60029304935f00149344119800a0462213c005084d204e00288129357001472449a1800a514a14dc00505351ce6002873892ef00148f94971800a535a4b0c00529c1247e00293e681c300140704905800a2412471c00511c51a36002868c805f0014017413f827e565a46fc3f523e1230602a93548493020412483c923ad0bf630782fc8aff0e3c3cc44898afe12243b982b51ccd208e8e68ed69023187c4c3898f22e6231c400874d0c791f468db8eee8f07234c3aac3db08c1176e19580a68aff122474c8e830f8e15fc3b987551ccd15fe741857f0bb61aa4026849a8d43565c00545db884a3a0c74c87750afe1eec20f84890fa61f1c35083cf0002105c1c887e90c06181c6998d3d1a461e0c38586a51d76176c2df87d11a7234ac3d283e11dc51f464048d3b0aa2187c4b0832919e91e0e2fe8001084a105c1c887831a7a1c4c664852d0a6a05246d9952b01e222bc03a82088f07000476d8ea7054e3b0a350c5fd0db2089470986fb0d5214d22bfce831d321dd42448001082e10943c18da91b4215fc3e38dc9072237141b987d10db2384c37d8dbd0d521a846d647d1800236846d482a71b491e0e24480011cb60acc733476987c61d5a3aac3731d1d176e3b48726891f1d2ca8e448990221dcc1558e9908e612243bc880d0c6a1efc3eb8773091e1d543c18e611cfa0adc6ce80770d7e36cc0a48e0f03a24cec2ed8e6c8f07180c30388231d7a1f4480b87831e0d208e30186070992135427088230fa21e0c6d847d180ee36cc0a481f726761f4480848239d6e3acc6d28079009a2d22247c7cb091d12264088489000239841558e5a902b04f440a48118eaa3a0a349c1432539123e00086970d263aaa244ce9909121d942474489a3ca12248fc4783a3961e0a3e8c6030c0e4c7c3c1c5c312c51dce0008e5a8eab1f5474c46a18efa1a8497889710dea208c69e871317211b2e00286170c56046c365841f082e481c48d9181046d1b2e00285610c2e086c315860b0d9603b4934870382b646a420782368d97185c299852f295246ca343c4330c2219d6aa4822a8c9b14cca54852e8c9724448bc95188c87155c90645bb8842104c1c7457f8daa00f437d457381623cca241c26905d9038e00280d701c5120600280df25990dd62c58d6885b7005c945402d8f065932014c98b1241008e1f99388800b008c56b8add0009008e0118375005236344e4402986ea15cc57782db124245dc014861f00590b6e00282db0bca15cc577861f0c1e247a1bac481005315cc014837489030b6c2e5857315de008c32684830902153c2a989af0c1e152407a94b8890312e432684830902158c92986cb0b7614b20a2c7030e6a23044a9402d8d0e091a011c0050afe172c002857315de1f443078e2d124245cc319918f0ce9006e1ab93fc800b001457787f90c860014577864d0c9500160a2802d0c3e20442e580050906008c00d84810c1e10d4051850f0a9e48320a2c029158d00b601489790c1e237c4909177028a1dcc01641458c9a120c2a789a10a8900b601489790c1e237c4909177028a286c10d802d15a226c43aa8abd005225e40168ad10c0626ac4bb49b18052051450d821b0c5e469c74c89ab8c9a120c345c7790a8900b6014860f11be249c427892122e645dc30f81451436086c31a8747117251244068a69150600b474c9040805b0b4c0148005136e2784345802d0046006c3aa80a3011a04dc09c8dcd01ea02fc57d49a18c5e18cc3aa49798c1e485246fc64d0906237a4b2c6111c5a482491548df8c7618fc30d854f0a89210e87689228c9f10bc3274755805227845208e091591193e1f4846488ef0fd49fe4375901a11da04ec6310ea9001604e800505b600a423b87d313de15c4406409d86ea00164dc8843000a02745708565148e279c3268483005a008c2a285490c5e045c0e38adb150e0654821409d90860014523864d090615c404e854501ea18bc6e5860f29710016307864f090619342b58549022e03d430f89c911be52e40028a26908718cc421491f8c76172c57b48438eaa247c543860f1086204490148438e5e2b842b888428c9f15dc327464b8a9e))) (q (ReplayFast.packedGroup 6 0x177451187570056288c22f8771134e20143148de3134f0f644d3922b0892232c8be8af3234229ba3e4cf8f2341071e22481c689cb023c272402b944600ac1ec87568f6715ec56e475788be1dc412f8649ac4a1e341ca81631ebd071e132825f072219241c7402b944600ac22f87710802117c0e387708057117c3b8867f0d1200ac3d983f508be1dc451181c784be10cc30987c88057117c3b88a230056112422f89a70ee100ae22f8771038e288c2198757136a00ac23288c922e639344ef8de9147926d6219861308ca23248b98e4d14ca45a44da402b88be00ac3b849a78866099412f8613134e4d1c6c6475788be1dc40e38a2308662acc4f98a770c261d5c8b48a510056270a3e4c9a7284236320e3c26107ea071c1e94653886a189c2bf93da805718b400c802b04be15ec30a8a690ca61f5c3e48aa493d73a0449649dd900a378a4e5c43523561fca4d9c621241d26b630795d2934f588c23249a594c2232a405c61f10010e96163872f0749195e30796468cab1884a01465190021d2c31e444f90162fc20c1c6150cad06063b8880903064a043b881830b0226144f5802b0032060433b86890f32113c56945818b02497a227c019004212e404980a91539060e3b889850cee0064010802b0d12060c2238181089e179c3cc80a515a62a744f5808f1379113e3b88809089e18b4328444f8ee2261432a83f9089d195632a8019004e1dc40c1844701e600ac4c281810042097c0e2846f24e627744d289cb1f863ef41b88fc683071dc440489850032098c010802b04ca50644d389ad030226cc2fe85ff085611540e2846b24e6060a4d9c9a7283a1dc24d6c771101237d24d3c985003200ac4d38187285d19563b888091bea1dc44048445283219fc131868904ca2f9419b89a70c2a2dbca0786550f66180c302842b0cfe19dc23586fb0fc5269e0158985003206043b88809283219dc010868904be17742f3879915a6072c0528871153a387c4c289b3134a269c4d64be5866a1dc656187711b2a388a3b8c77117c9071e1308021005609940e392eb0395388e00c802b130a061c6bd89bc9c3f023c93d89dc953b097c7ba8a9c9c2b185ca5b4d959b2a04a44c282610032008412f87f90bce1f4c0528a729b2b36546fac62b0c2e503c10d8985003200ac34481870b1a08dc20b860a9b2b2f9456187718ee22a725f2c98513d52ed6130825f14e52b7630a853294e72f947b1907705524182535c67f0cee098412f906b21020aac15490c126863de2533c86722fa5234b2a4a0f8bd218541cc444f84c20084015826508a2113c50741838306277a530c86722fa29aa4e3c9c701f62a4a51dd17d10ce10eca46941b21b9269e4e189a70c26538a507c26104ca29ca3b8cd231445060e3b881831539278e44b95168ee327ac3b8802b0032060c0c08a2302d6408a4ebc45503891ff64c888d30c9d1dc61ee818307ca27720c1c0190056099412f8183071d1db646485ef26bd049e3b881270252098400c826504be009c3fe80f3043618643b68451088e4e6c1e691b1090e553c733476d8032009c079861904c20084132825f067a0d1c22b9265079e275c82b954f15ba029c830857521ca1db429649d7868e0064130802104be275caa782a7056a3ba24ebc26104be32943ba90928ffb098412f8fc31f8a0a9c7e34771824e04a433f867704c20064010825f0ee23f0c7e282ab05523f3c7a490e921ca4d0c7e58fc90baa3f323b8c12907f2008412f83470ee2275c3fe8f6093af097c1309055056241843ba906a8ee304a41fc834704c2275c3b882a920ee1dd484049d784c2008412f86e917ca1ff61fd89328ee304a400c802107f6299a227d673079d049e70c81270d0a19dc130825f089e415c65282e7211a1db4393444f819602fc094826104be275c1f983f7067a0d1c22b844f0ffa04c44f187770ee22f9485d82e720c1278e130825f1b2a41ca227c1290032098c010826504be029c0fe857516c6113c507826913c6396c21549e3aa3e53c2227cb63089d275e09480190042028c4eb845108de278c0468d9d1b3646c24f1c0bf238e272a4ebc12900320084051826104be0d1c3fe8131012202344f185750df253923fec26104be3d8c7b0876d0ff9049e094801900422ed451d812714c2028c4eb808d1b3a366c6fa845108de46c26fac0190042299e0518e151ef12986094826104c60fcc1fb8a61067a0d1c5338457085e118446491770e7e0c9c07a9522976b04a413080190042099412f8e1f176a37d40514e1f88b20fec10e81290032008405189d7011a36748d8846f2c9d386609480190042097c130954f014e02fc70f81290032008412f82612a9e029c05f82a7056a386483b4e1fa0aa0abc8308e19a1d2439428485310eda1a948194127817e04a413080190042097c0138ca5176a43a487280a70a124aac093832120653856130825f1ec61dd41a349cb9396032c4eb4e0f826e52fc31e4b7d80822df2108c62f09520842534c62d14d1382eaa294029c0315942994dff8aa618fa6fdc11526c537b68b583429ba353dc2a4818d0e5254026e5c60f1b93173c0ca82f09b8b52fc09b4dbd8b9e18ea32bc62b0ac2195a6d2c4470c2e4fdc6d282369b6316240dc85c29b5b173c70d4da98c2238b26d2c87115b63a7a6d0c0cb21c2531a6cfc4352872) (q (ReplayFast.packedGroup 6 0x10a4970827f214e01f40408fd305e613347fe904514be04ac0e98082927b19a483f813f12763ddc03f82b7217d24ee026850104064c4a334c07f217e46bc35b813f00fe42fc15892311eed04fe03f90bf1d2204fc7bb8669214e24ec8348e45056241fa49dc07f217e04fc3bbc2b71eed1a5e36186bd20fe431c04289948cd304fc7bb807f217e19a4348c2b9212119a603f90bf0d8240a485b813f1eee138474882b720d2016498882b1208a41fc0408428827f42dc09f90690cd2429c03f90bf0d821a4434b82b5212224ec47589410dde0aac83f9239218e1d346e18776927701fc85f86c1009a40b4822933d25e613f409e8929a15e07d47fe4669827e41a403f90bf009a13b43348929056a4242494c079014e04f405482ab20fe48e4adf89631fba29da348c04d00fe42fc25c84c909b6429c857866980f22d2209fd0b700fe42fc09f84c909b6429c24f90ae827f42dc09f90a709da16aa09fd53521861adc026828106c609fc16f807f217e1a44360813f215e1d3c4949091015a432c33490e292531d3c36086910dde24fc49e8947244a4b1c0fa90c71ffa0c94157907e827f01fc85f86c10d6e4b847e9804d205213f40a4813f1fbe029c7fe907f00ea096449d90448eef430c28e90ae8d8f25244b54083a74a431a03fc5b900fe3ff43549029216e020c7bb8dbf009a140c49490a7218e11ec03586c709f6147c6da81491fa641fc053803b0162096403a90450b2a053c8dd44fb9b7e1aa4281936c810742dc03f9029006a07840418ffd0d52365c3bb851f09f63c0c7658fd3218e429c26593a69b2f3ff404490af157a137441790a71d961dd4867482f80be0254417922524924e9483f929f218d020e81490b703c200d403f8ffd00be02246cb904501060204853907f099638e455e92a29c731aa428f84fb1e063f4c9d390c69b2f40a485b81e1006a01fc044818d040e42dc043906909d60aa483f44eb9ffa017c04486d9010a3c248538595157a132c9714087811242dc7fe81551fa604ac27580870b8a165436c8b1b1e12052a03fd0291c72004c03d807300fe01f48228f77214e41fc0e980351cee41a49b495bd0b7242dc73884cb1b2e48cc0a94e399c723a0e2dc90b69c733a44741906909d6429c71c907f00b240a473e8f77006a078426593692b7a3f646cbc1551fa6018c74882ad012a424409481311b2e479c85744eb89d616aa741ce77258a41fa73bce771cfb01cc09e90e49cef0aa47bb4e418f9a432a570c2b91eed001e91c90c70d7a424415a90692a6a430c3a48e410a0213d4283909d214e42bc0038ae09c830ad48349535218612e491c90c709e23a6c6e182df127e251c72044f1a16e1ba425c909d09e2429c28686c10292254483f9239218e39dc84882b520d254d48618dc3127e24f48e6922511aa40b48148487208939de91c90c70d8239dc024902911aa235c912902d257e41147fe831915f539de87b92f303a24c0c8224e7580ee012c21449518d820aac15790692122012ca9a92f321864114816930311ca075c8e690290cba0e147e982f7243113c625c84f1215e254483f86c305560abc83490912a6a02b486181fb2195254603c8695247247e486383010e9a1af43b386ef1fa624fc49e8933239a254446a873520521bfc0fe90c32122051c739c2b520d139c603d807f0b290d7e3d5835f07a101b63ef806d0fc92b46126824b0bf22b42736c0170026072a735c14f074607540d04e5f8da61aac97a4e5b887e50ea3b6ca5b0eda435a4d3c9a7160d395630f96449ca712a49694e4f8866482a725c4352a89392621988c9119645dc433864103ae08a2723c72917c927861fa89e0884b1f9c21246a58eba1a92365c6190d9539160009352918300044604a4d88862932248c043092139063488ed0938b13444e24e3d87be536a36fc3250dbd38e600093c09c6b00049d744878092121a6d8c6311b61216622888589c5f142c98e41f5898a07d25c8c6a31721109e20d84269c5700049b74e278d565692712c71d25cd388e0008eac9c3f10dcb2c42e185ce0b82148c25905212ae610e8ab88917010c2454df58872506a4f0c45713c1291e2258a468dbf1b7cb2042d793920b5a6f1c2f92af5365e00093b69b2b10fcac8481387ea204a214c0012759109e214842697cb159487c4b6f8c5e58e2579c8c90c9d2bbe1df832695bb365c31d4ad386ba069c9324acb831a0d2c1d8430784c2420412f906b060e3ffc09e82a91ef1247656590c915962b4c3ea891c95a7097c832826120f60a9c8474acb8d0a19fc9234ab3a31651f2552d1af20fd2a7621986211b82119c096954294f310bc3214a65946a531c54049c7938e2972531c4a915dd177e2ef941f035e533429d85c4947f155c4be42fb881e098c12f82fb01d20bfa48ec26104be41ec83282ab21790bee53282fb147e1a1433f891d0cee1524b25814b0b8e298a53bc1f70406170a537c3fb2af129960a48a50947f11b4207813d0276098c12f82ff22d603d408a8a3f14452946130825f14e61f545554a3f8e165474309898722ee28fc130825f1b3e2b2c3fc8a730fb22aaa51fcd9f14f228fa51ec44513e7098413182651cbe420473093d693bf11cc840486187d621824e1c7910f1e19b24dac3e108c9269e43389231b591dc62cc8eee8eaf173470d402b8056) (ReplayFast.packedGroup 6 0x429c4a890b680cb54d4861405f82864432021c037055642fa01bc03720fe010c8348065054e4242021c06b216e1f64021404591ce431a021c05f1eee01ac85b939d208a01fc814814f006a427402180452122075435d8e4080ff017c7bb806b216e4e74822850b27de011401b907f277a07fc84883d301560e7c5ed83ed066a3512035c05f1eee018485393ef04be011401b907f006a42742e5807f20524ef49e5806b2196163c2e2869f02a601d40ab848711ca03848e680ae80ff01fc0228035213a021c84890cb0d3e47042c78094810f017c7bb8061214e011401b907f006a42740568086815f06447e9409580be3ddc01b907f00c2429c0228035213a01ac814807f010f1234865406ba12200dc83f805f1eee018485386cf27de389c22480451d2608048228dab1d524d2412740619c4e4fbc355825f26ea1b5c27b86fb2b060b5a022c05f1eee00d484e84b90b7242dc26784bd215e429c36b804520d21aac6d7910c808b017c7bb8035213a16e485b84bd214e133c8578dc71fa612e436b8ab521860b9c0a4934321d21a9c02490cb20520ddc022405f827e13ac01bc0611eee017c83481f100be41a404380611eee00dc81492a700d61f3c82288dd2196053c42b8dce80bf017c0308f77258a05547fe812b1fa5017e057808700c23ddc01a909d006e40a402186d9258a3ff402f8095106220cc8e691dd00d6424415990692a6612e428284ef216e429c11693a5208a57d48634095806a427404a84b909ae54cc85b90690fb207c6159909083bf17ac10740af806e40a401a909d00c23ddc85784d3015e021c02192c51ffa017c04a848b106102be9628abc810f01847bb80372052077c0e99091254e4112030c035213a00dc81480430db23a4471580772be241a48fa830100c23f4c9628ffd0162021c857812d2472431c05780d105ce430c70984b909ee15cc85340af8d4620f441d894d11b63e7c77e90c30972384a043c509156a430c1738509006a42746d983fb21220dc4022406180ee021c9628060810f1424a9540619ffa011c03b86d92be200dc8578061010e429c9ba84f701520fec96d4087a08a019c01a909d1d2238ac83486a30db257c41cd8077006e40a424e84bb015e42dc28583d5010e02a2057c5950df9021e01b90290412021c7204061808e00d484e8e911c5641a435186d92be201dc01b902927d6429c25d80611de5021e01a909d09763abc030c8d7244a4afc33440378db209847488e93006e163c0308f771c5e01dcaf8804926ea42dc8fa84570b2a055c0f88487078a00bc48282d9085602f4117921280c302bc8578035213a3a44044803909a6021c822806103fa41a49de88c12796424403e90cb03b22af453a41fd856604fe0329090810f1b6404340af806e1b640578f7703fa1414277813f216d07f674180af1eee00dc2c789630db204fe2ca8087a54e021ca9e40af806e163c717850926ea42dc364859480d700d484e87d90f9e42dc75f90ca806f00dc032c7d5219d00de36c9091006e3ddc9628ffd00ca42bc55e806b006a4274269805f007247e4a9e90a7208a0764971406580ca00dc7bb90910db20acca999068810f01ac8484065806e3ddc8488065214e01ac8fc407f8f8e433a032c4b9006a427401b8f770072424436c849d00ca01fc5bd91f52a7a0a7c7fe9045299207640438abd25c5021e282820d0b8a2f1c5d380fb0ad62c6a03fd091006e3ddc035ce911d260acc834805526d256f418b837f233900de1308077009247d418080370d92055c24384b909ee00bc094810b214e02bc7fe806b259e128201bc07723ea1b64af884571d2238ac834904527120f4401b84b909ee429c0378035213a128441188e4806f012413080770db257c41ae802f084247d422b8e911d264e3c48f9444806b3a4401a8057006e3ddc04390a700fe42fc35492a50a0642dc9df90cb027e41fc36c8e2b1b6a1afc03b91fb2be241a4857909101521b240118ae906e6130c2ca8d34827f00d403f90bf254a42dc01b8f770a06021c853828500e21b3c36490450b2a39f411f84fb103636cc0fe84a7212223b41cf829680ff00dc7bb813f09fa021c124807f270a41fa03fc07f235d092603f9069006e3ddc09f803500ae01cc155813d20fe028c0fe800680ff04fc25c8087214e1b0401b8f770a0242dc03f9045205a23ac4a084fd215e437c32f90c280ff1adc01b8f77027e12e404390a70d8200d402b8e911d26055c03a81f123da02bc03f907f014609fc14093cd0252238c1bf842b079209249cc8ffd06024b4203fc035055e01fc8484087806e3ddc6df84ed027e42fa01bc0350d2242fc01b9069277a42447488057010e411471a84eb855a41fa043c0350d2242fc95290b7006e41a49de909103ca0224748818d041a0ab483f88c100fa021a01bc0350d2242fc3548057006e36e48534037806e00d434890bf254a42dc04484cb05520acc83f9091258a1b649538ffd1e12411455e81db09d620ba348c13f006a124c15b90690ec21a42334d239218d04fe01a8669212201fc83482b705563ddc35f907e80ff1adc3b0403580fe42fc01a9091027e19a615a8668827f00d4848813f00fe42fc2808ae08cd316ac83440838d821a5c8534035827e01fc85f90291d223a4c334907f12763ddc49e803520d2016435b93ab1c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43243b190c0827f04fc00c85710eca1dbcb2586eb0eea2ed20aac7f71286436415890fa827f006409e826104be1f14093c77514e503ce31485dd13b902b630f8020812b18cc2a540838c1e28fa015c5fd0bfe46c2013c6211c1500862ab88b88033009c010880700310086015801984be41ac1309081003200843e28a6b055642c486090e921ca42a42ea909e805700ac0418aea810b45dc32a40839586183c21a965f137a009c30787790ede1d943ba874704aa154c0428127122234046cf88c922e6020c8b48a230cee0064aa0849b1bde2b947268aac810b26f42a98435004e183c3ba874704aa0b7c6cf84671a022324041d1730d32187c4008d210d8a1bfc251877d128a251c497893f08fa11fc3778e7f11f100ae561802b28b6009e0418027088210fc51a916b1501009e0418027160a0214567802b22d60d1c042c083004e2c140428443030102160418027160a02b404189bd0d0a19fc33b82610d1211ac228845508a6247455f900b14ba271c54982152a323fcc7fa83031bad009e04189bd0d0a19dc1308095159e009c10d844722d61c9c0938a81157e187c4f98085236211b423584552126585452e839f251102163b98d871d323a1c17184731cce0e841ce9250804f020c04a8acf0c1e26f4130826304ca097c51a813f004e0ca454980f3017e0bfc385861f13e61fd41438987157e45dc8b984510caa1ffc52e879b010a0f3a079c60f04c237ac43291770caa297410e84550c6646c48bf87731cc203d41548ab0804f020c51a89bd0032009c0798a810196374c6ea91b108da3f5209fc083146a084c04a8acf137a1a1433b801904be009c221844515521c9c07981271502299455f80cb10ca0d2c7e88fc305c622ea04ac083137a025455f860f08ce23248b98e4d2cbe187c57f854f0aa6200456f80af8e5237ba04ac083137a183c23388c922e6367c680869908be18d44d1826104aa049c16f880d0c3e348484088010efa1b3496386ff22e1020e0418095027e02bc40681810056285c0e387d70ff1053691e860a827f26f40c1826b0aae29ac85840afa2d602561a380838106111400c8027088e03cc238846f137a424c70c8fd4810b11cc0424083812a020c8d88e9908e627cc3b982a71ccd020e12f89f31d2e39642398082815b02b48d888091d2d02b64048e98812b11ac2369487147a097c8498087854e41aa042c261003208748d886031d92388c90382a925e63732041c2a71cc901fe049960280fb18b42bc89c080d7183c6cf40659192017e8bb9173062a50f4777405183ba07647b640458dda0244273404387920f14215403f84be00bc16c88e3270247ea01bc14f00ce203a01ac0670162221a003c035213a00dc85f8007097212fc26884d909aa429c8578f77216e00fc24f8aa4807318dc9034007807200dc85f80350086430c00390c7008a3ddc028874d215e141c2784045808a41fc01b90bf1d223a4c15c82b7212201ac83440518086430c022907f007200dc85f8035213a01dc0289069056a424427884f50a0e080c85390af12663f4c77e838711ae3ff49128319260e2bec037904480a3010c0324045806e011485f4007806e42fc003907f008b0ac41558f772a6a41a2003c037217e3a44749800700d648e43bb9068808700e401a909d006e42fc34a804320fe0ac415582af1eee41a484884f10096080c27a85071256429c8578ffd0e9e07d41c388e51fa6473417b927909220e148144043807200d484e8037217e1a54003804300be41a415b8f7709e201dc91c82031266141c8638fd3215e1d243b340438072001c01a909d006e42fc34a8e910086265486386bd0e9210a40288fd3029a1972003c037217e42440038ae0808700dc85f8035213a3a44749801d002601f403b80851ffa3ddc85382b921224eac02182f705e63f4c52f80450cb9010e9d5827b04fe0dec337867123c20a7c16e86e2807300d484e8037217e1a540218f770072017c5808e931d2200dc85f82b921220ac483f82b720d201ac8618749219e431c4ca831b2862004c70283b707764eac9d4406b8d620be475a827d002a004c1c1837b0546478433c82dd0dc60a7202fc037010642fa021c05f214e010c83f8037217e00d484e807f20d20ad48489239044a431c7e98087216e080c9978db300d5021e021907f006e42fc03f9069056a424435f90292472431c02f90a70d8200d484e88d511ae489481692bf208a20547fe407f80be429c021907f1fbe012c01b90bf006a427491c8225126a05248638fd300d73ff4857874d070d017e021907f12c6163c37295bf00ee098401a909d006e42fc34a822526724b748fc8ffd0736273c01f90b700be40a4035804b20d20ad484891cb208a019c37e406b80ee0984989802f036a0d74a44405f80921b24017815b0b8500fe11291f9139e0c5c18092dd0dca4ce47fe896300ee098401b90bf263a16c48149045029e019c01f90910b5e0d74017804b1ce500fe1128fd3016200d484e803f08f23a4473a929d20d204a412b8886808700dc85f8035213a1b0c0219069055e424405695352196430c02f90a7093e07ec857405f806a42740219069006e42fca9a90c300be3f4c32e88d7244a012c1579091267a4114361902d216e4a7499781491251017e0219069006e42fc1579091006a427402f86930286) (q (ReplayFast.packedGroup 6 0x39e2204c60f0c3e11fc23e8409201a517c307863b124e23cc23c847b1cd239e473784e9137e205c56a4409958a183c23f847d0c3e4034204863b124645f43f9892d11a637e433586650cc219fc8b192b50f25006600c92068bab06bc2f2817b1b1d16562c481b902ee4e4a1d0c0451462183c1d0457f8e5213e608b8be487430114518861f08fe11f41d084f90afe1a24500457f847a15fa27cc3a114320114518861f031628ac23c847f08f611f4806863b042a248449392031bf228048b988f30e521e6c74489cd102e287427c8a09289228dc2ea8569261513e65158215140218c423c847b0baa04947c085bf1dce13e42a443a1808a28c430f86911402062c515847f08fa37e4806868507b20e844e6867f07c6284433a8a14874318c40d7918f1c620e8c50a418b8d2e062c5008595074257dc50a418b8d2e1aec0228a310c3a08540c58e1c8d771a5c022860f14610e86311847f08f60e8235bc5eb0cf91ac60d381b1073d043e5688109821e042401746978b2a194430e86971496419c8108a9f08761ac43548ac48d63183c90546ab91a6296a354c45505451a5e32882150c3a11f423f860f20191a5622d811904951a4e08794c88d2311fc23e8689842a4032342c43515b916562c786510c3a11fc23e860f0b2a403233fc42f07d22b72328c04515d91746406826a8b3f0b1ca334595808a11e423d8e791cde4ffc73444f1900e29321d0c7a50b3e209ca4b418b88fe11f431188f8808b0114562818b09e20e8451244f19496202427885e9286a062c51244f18d0a062c27888090c5627b433f8651032a091443a88270b2a172c3b585d08d0b19fc57344f18cfe188c3138a2b0742294a0c5c67f0d0a1a240c585e908062024109847f08fa184c46188f7132e263ca5087fe83171a24109867f0ca22b9c56a89ed0d26188c0c58a4b10e2063430984f08d130114562467f8bba1fe230bc8090ed515fe4d48a191bfa2802278c47f08f613c2248d06713d901160228a0f008a27b430a94230cfe15bc30a94a7092215fc500856f0c2a529c30b467f8ade1854a53849114d249343de80070cfe084c30985b90d0b188c573467f94561e94342457f8afe1a2230bca530c46084c34a45d19456174450e457f8c4e184c34844e3950e2a0a248c9ed0c2e508c30b856f294e2b9c53e818b081e380c5254045808a20145f840a58ee219c2022c7f90d2e26fc4c28af5014a274423c85cb0ca227942aa85dd13ea12444778044892318942bf40a58b961a5c32880a5148a062c2ee8ad8814b26fc2e58af50c5626143288555011e138c33f88f5017e214409b80f50ac2475424880a51ed51a5e57a89bf130a1fe40af865115aa155434b89cd0d4710cc34fc9a508cd1a5e2e585610c2a023c33f80bf23aa38a49188f6a8d2b184c2dc469393da17445734691886a11f423f821511ee263c3f988c310e6234433586611c12193c32f89670f251a36469922a8d1328ac0c589cc89c711e423d808f09c51a161d58a148cff023c23c847b0272138c478884c814b013403c80a4831718942ca818b1c1119e60b983168cef1c2c3bd467586ae229a2d0c4a9095a3d4ca7b85870b121d7c29f82ab092e0992278c4f1120e1682338c21508fe11f42fb887b048919a62cc88348cbf19ac332899710e6232c777824525961192328c5e70ff118de050814a8bab12a451545b988fe11f474085f68b5f12a46e8459588fe11ec0ca85a08ae702341f581ee8a0b0d5c1fa93f304924eca27ec2c70862278a27dd1251f660ab488844f188fa11fc46144ef8ac248ea1e1c441078513ae026850326e1139e1728674882f18cc30c826509ce107c20b9207000a08da273c21b0e06182a24fc4312cbd12462b08546891b2df469b448b817a1c02240c8d1118e23248b9861f0c1e194403544298c1e10d4b2f43d592ba257c8b9917d12f50f4631585610a890f3e6998bef02d6314a01ec6d5007a4d0a1e4c77d1fad006600c8ada8777006457b43b780322b1a14dc0190535057e00c815e874300646d2439f80321202071c01901c5001600c8004873b006452342d780320b5a1c3c01914650e0e00c8a1e86ff006450d43738032284a18bc01914150c1e00c8a0685f700644f742e78032279a171c01913c10b7600c87428527006414942ab80322722154c01913710a8e00c89b6852f006455c4281803226c2132c019135d046600c811884c700644094261803226aa12fc0191341095600c8738849300644bb422f803225c2116c01912c1038600c80e0844b0064346402f803200ba100c233046a103c2fc920683ff10bcb2f41fd8aa222e20fdc45d144d07d62258a7c838f483c8bc9162830309a47fd413f81ce1864319811515ad00ae2b280e72b11006609f80190d0a19dc0e381f50286060419a847108da1c9c0158e00830300640fa8143030207ec0fe4181827e071c0fa818103fb00640fa813f038e050c34286770e4e379c4064181803204f40a486850cfe19dc344826505f60cac3a2880d16d628e40c041fb84c6097c20a941683eb29440e3c01904c2097c53581c704c2097c3e28019027e19fc33b813d03ea1bec28184f7271907d6130825f03e341ac0ecd0c1055642020e3c1430f890646153911082b7449488282ab21b904fe00c8333151604fc00c826104be420483583070556) (ReplayFast.packedGroup 6 0x1b1e96386c70f250f2630784350c860c043b489eb1f0e339452d8d9f1a022324387917722e60c54690947b0d8a1cd497b83c88ecf04d46b34559801210fc307863d240a2484491917322fa3bbcb2387f50efa1b1434c870f126110b65bf8cb1085a1562013c435004d10b68b5842d1a0e30b42c5ca9d0d0d10b630780fb0c9610b22accb7f0c3e32c41608d13087e183c70580fb085b162ca5c430d989a009c61642c19986192c66d413596fe0b0409a832917fa010469f8ceb066209ac6c2926d18c2111ca9d83eb04d211cc82b413596fe346465b8bfd2bda361409a826f866e33aa09ac0092a3221dc452884f10e6226c43395ed01f6010469f843b042a2be4163965b25760c341a78c610e661cc48e380bf026a04cc174808f04de156448188fa858332c43108b7f085a0cc41608bff00420ca45dc42c1885a32c419883290c422dfc3bc8ced0aae0b04239808d216259dc7bc442d96fe10b43b3477786ae39423b3c76722d61dda3fbcc81010632e23b3c61f0ece205430788111a3630b42ab83ef0c7a1e6c490892322ee219c18a87fd1e1a06343fb4811abda36023b3cc110c262042216cb7f085a111c3b3881b178e546407d8f1910ee22948b58bb9087e0b1c1508309100e50641d38bde90372dfc3b3842d088e201ca0c81c9208e064c67f80fb011a3ffc7bc891b12551d9e2168447174e3204046880728323de4a5d8c9a885b0cdc658842d172a2f1c8e78bb8885b0cdc658860f08590fc61f88690885b201c21681c90ffa411c439819310ce3114a638cd4885b201c22883f928321d9c208842d08864ff43b08865185a3c3467b48178c4225d40108cc2902b2f1caf68bfe9027155c6c04811990228fc65c47fdaa32575467f47f7828233da160c60f0c3e33b42ab808d07de18f4902879b1242249c8bb888f062a57540c68cd527120f4c665828508760fac160874911211dde30f876b0eee1de60108d808eef330caf68cec8ed731cc0108cb88ecf187c66180fb011a3c6470694b90f36154c2e5867d19c51d8e27a85488ec30854a8c80fb058e3c643cd8f88810351fc14e8081272d1d0eb18802e8e7309a41ee90dc8e4f050458b88588e07005c2c646fd880255fa377c80903051bae8b7944881a300ec06846e581b60c1a371c3d510221d4236ac4471d32595a364c4412cbd1b0e37c89588d7f019c07e869790ce1a5a35dd5db2cb51a5e00484410c26585c115814f00764e821d4c21522ee45cc1d488ba8d23110c1ab8e5101491a263cd86718f1a1f82328c99d01ea21e4a9144818012189c2178467119245cc40087ff0d8a518403584810f1e1e4497d45f7801210e423388cb10ce184c6808d9f1bd6585c37f80b11042270a247c481122111fe0788de688fb103c9fe40a590e6265c77783150f3606340a04045814a05c2004c009042611f423f86510c22187c47b898f2a3a194430f80090c2211fc23e821311ee263ca288045091e100c00486510c2211fc23e82130c3e40342e585f715ea201caa6806d15a917de328861f0012184423f847d29aa248c31e89970e962002247c9ed0bee11fc23e8651001253544cb861f1002184410989230c7a23dc4c7848f15e917de23f847d0ca20024a6a89970c3e1ffc3cd8611042623dc4c794510ca20024308847f08fa084c30f900d0ba617dc4378f0d008a172c40387df0fb60ffc37c8a96808b2b14328800908fe11f4a6a88cb008919aeac688008bef00243288611042611fc23e861f0bed197e3d687a90449175605f870b1c0116e631981150aca152a022c43308cd0026022800915d9124630c8577043618bc10886cb0c1604340888589005d11ee318821b0abe084430586cb0b12099200cc4550c62006444244798ffa59a2004c0091449062e25a80ed81b603b401740b78e26396a052c81f12de1e4a004c18b00122b9c2e685cf014a02dc2dc847b13d902de57385cf092245ac05b84791cd23a3472b8a7104d22a7a052c60f0c3e2b9c525847f08fa0854a0880a48b73471c562447b81b603b430c85cb060e2b54562939b080605cc1dd820c8747111c22a81e5923618cc20b917e833f12ac11640b78c3e183c2dc4047816e081ca838047005d003e0bd80bb28ee0e7c0d98097040d00260f2861f0c1e11fc23e819f00122b147448a4b042a23e44618921132e21cc31e88012a46154c39480f517ca26fa004c1d10b1e187c307800f001211fc23e843508f6292c10a86710cbe23e4461897f1192265c97284650ffe0e8c0d0447b8c3e53442ea8aaf153e0f6c23288d1118e18f44018553137d067e0f281d10b1e062c2eb890d10b625cc56a81d10b1e187c307800f001211ec56284350cbe292c0cf81af1c6216e232fc47f08fa0854461865e88f7187c307847f08fa3a2423d41e58c3e183c0c5847f08fa27b42e98ad503ca11ee525821511f2248433541e5a9a22abc2e98ad50c3e183c23c847f08f611f43448ac50cd6248447c86911cde39a40f284ed1b3119ae30f860f08fe11f431e854f0cd6230c4cb80af815e2002335c47b0cd51a4623f847d11f23a542398e628d13174c56a861f0c1e11fc23d847d22c6232447c866b895239ba332c493055519861639182882f046c20b44098c7a51eca91854f07431ca407a90f88317062c1d0865115ce10244f6861f0c1e11fc23e900d0bca))) (q (ReplayFast.packedGroup 6 0x606408881e826f0ca4180861f0ed6204c307863d124645f467286b515fa1562042c1371ace00dc5bf8403100e02140208d191a7e10ec0c08cb7066e33ac163829f239e318214fc0411a7e111c9fa8d5906960a820c0c0411a7e10ec19b8c6f19d6318416392bb01960602042c03716fe103414f83370c3e0214661941529861e342a9954d1a19021630785050aa60212282c4410c1e141432a887310ce45f4a6387f319c61e34aa64505995631ccaaf954c810b18f4a618921010a31ca14fc60f066e0a7c6088c2d1842188432a843f10e645dc8be89210fe618f43c685532a9a315214fc8070806111c8e3941920ce49e48358505053e19ec33787992bc9141684982a7210110365bf84550806201c38d84112c2613c4637833721261034319856322fe578407a9081055a141442a8cc28a0b0a1c156885519a9103662283dd18710fbe31990210c32105c9b186e515ad0ebe224821d06ae06b422c94cf2b3a0e1c2824137875e04dc5bf87f707de3464af68d8487df2dfc09b87f7042a189c30783ef081a205c21f8d1b15fa03ec32a82c71e3221cc43b9183112e45f445287330e621e043fa83090e2a0e9c41d43ef806e04dc5bf840305be1fdc8b5884d07de1a446c084410c1e189c2ab95ed1122481431e8cf70e922484491892700be219c8be948d111e0a146fa82bc87df1104307862707de346c57e8d5b01f6195478c887322ee21e43d1879f22fa24844ce91912a3a18f4400869909461bfc41843ef8c1e189c2ab95ed1122481445483ef0c7a2a3467f87110e1a1cb407b879f12420ea4449882290e3500c430d2af298d216e15c961c909b21346314137826e35fa417c49500b504de01b840308aa18ccafb82a322fe2c345bf803701ea100c1a0947f026e346c6ad828720da0f748418d40826f183c810882f0aae25f430f863d1246249c433884f2c2e04dc0b180890122083c2f58d0c905f20bc63143af9ada2dfc30783ae85eb0bcc17a842a9043115441082a290af05ec10447f78fee32da426cc2d12ea3042417cc61147e30b2410c17901d63eea27fc4ff0ef51de6410882e806f022c10b884d006e1de452d88c9150e32c23bcc9110ef22322428c73512aa208a426c08b042e45ac3518c5a907b1a643c9c79312da206a41dc7a71232206a419c7171063252441147038e06126a01bc21701161a8c045815f18b500260048036806b002401a482f8012270a413c00913052086004882085230024148401180120042407c009101d0036004800c9047002447d481f8012245a40ec009256d19b6004866c9037002447e4815801224ba408c00910391de65438c728ecf379ca1f91d48be7122497f436d8f2a1e5c15543058fce0b7210bcd670dde022a0f2c8092ba104d63098f0c8117022c6bf4133a2fa59a491485f31c3d022e5fb8305026a07943b3884516fe1de431989111192232c467889b22fa213c68980090c32183cb34870b1bba02fc38a870f135a45cc21a82c705d2095c30f88010ffe1ca4399877d06da52bc47e8217043203d448c949102661e9c04582908ef33d44672476796fe204c3b347698c1e127a3b3c42903cb07946b346d5823258c21d7cd07147e35ba182cbf703ca2dfc09a830518b60b7c6b3860f2852110430f8d0112f2597c4888edd00d623240f1869922e6578c251894b1a410c1662d825119ca4aec43388cb10d6227c6f2870f282a1a6443280cb0882084c30f891106da341a137c34b075d079636a8305026a115468c81e517fa11545bf8c610c26010469f8f0d02d621948b9826f1b0a512430d9207031a0234430426f96fe2ff463080411a7e184c786886b113e09bc22080cb058e09a41744305860a1b561288134860b04d45fb8b7f060a1b543b4916b1026183c30f863d1246219c3bc897d0ecd1de66a08b0718c51da619b86d48ecf30b45838cf68dab2dfc30786d50ed210320f2c44703c91036206855719d91b5622a88070daa2dfc30f8c5b0426110467292bb282a3794065886510d61a64387889f1a260db60049173058e22ec40087ff05d209743c0873306da4cc2182c3050aae1d9c19b8d808ecf0c142ab876719da1da630f87788ecf0ffc4038c6f18b6187c67292bb282a5314432878d0b9645cca0287de8cef2484491917322fa20043fa87290ced0c1622a8305079353e4149430587fe110c30783c9060a0cdc3b389211246249c8b9886722fa39444478deb2c2e54741ab80bf02c61c2c91382670ed220a467f808d240a0f943a482c28ed3346c6ad83e5050e023415d47678c1e4e52182c3ff08860c12206ccc312fa33b2182c4410426183c30f94c30c7a330c4918927118e0234728884f240a04dc1a4830508190f263078c2d0c3e25f431e920518c6249c3948633109e0234ad58136826b2dfc09a83c917fa32dc6b680411a7e0fa421a85d10c4e1da432595e32aea193c6ac8d190e52063446488cf22ee45cc44795231dde03d43cd91b5050a023415d8269065a33aa216c3e327850f26307813516fe10b4180861f19621d9c21a8643079220345ff8afd1d2e3a643b487fd1ab633b48cf84811a810f263b3860f026a187c5bf842d196210d43218301079227c43fe832d17711ff6004860f14b6367c68088c90d321c3c8b98d2128f61df4362893087932dfc09a842d19621d9c30f832d0791) (q (ReplayFast.packedGroup 6 0x5344196862f01de377429885fb0b5601342df82a5024d13260c29025215601be2a983ce807b1324254916b099601bc2f2862f2cca00f459f955304221ca4aca88eb1b221c742fd85890a424bbc0c48046899300f48b5860f16f22dd45978b830aa21b2225fcb8312fa2d5a01ec06f0bca00f208ec11d099212fc58144c9a14a13647b4411da12a426c2668f66807b0474824806f03a218bc8b588eb007a59942e285c10e3a162485c9047215214840c482090f86430426486c12605148607781a32add00f608e88eb209201bc0e8862f22d6163c25484b5091200f426590b90b4a3c7c2a087a90e3a43142d385210a4e42c484f85530d363f022d3cfd50b4e3ffc29d9015216204c42ed8f788b4f04ac7bc85db068916960c488dd2b2e081a265c4cb00dd012e13288dc807b23ac07781f70f621ea438e84c103463f547ff853102563de401e804b2be207c2265d5a70689130638e80ef0a76150c2988e25093208920fbc0ef0c5e244c2e184c10b0e126438e82250a6614e4712411d80de06cc0d481f701d6237408e834483ef01bc82485a703ee157c24a809f0a1d07de8b5806f035e41240778fd50b4e42a474c8e97217218bc0fb879b0b6e182c28d909f097a187c46087ff181a322c8c38ca083ef45ac03781af209203bc7ea85a7215218bcb3290b9031a16a407a84cb1ef207dc2d288e30109132e30784cb0262542430f8c0d2ca232822d4c54d1ffe04ac7bc81f72ce216922d3c1af036606a42de84a90966169c07588dd023a14ec85885530aae3444657864b1ac9169e0778fd50b4a3de409581311ffe14ec85845a583ee236a28dc51b009a4e8c8584541843e4002260c9130b8614d42c3871c8347013402b820680df45ac31a81850b5201bc31a916b101a554c2af87292162155c69e8d6b1caa317a037d16b030a18d42d485a7073645ac0c286350c5e163c45385cb0f62001c406902b079e154c858863f09822484823814f0b4a42a4037854111d221744c581a2914f45ac2d394d1030a18d440690b9205659f41e785530ba636ec5d245a7a2d6061431a85a70b5324cc406902a8b4f12248b581850c6a18bc2c7893d101a24bc858902b1d2e0f3c26090470b4a42a42d490cf0f82169c860860b097e146c84f45a980de1504474885d1cd6229a2d2ce970912169429d85211ffe3f5409595d089833a5c24485b10b5242a428d909f0982574249ed16b030a18d4307880d125e42e4815967d079e174c3648b92926b061449a493ba4ae539a35cc2770d7124d6a5e89332049237646e80dd005d24ce5978b1902d62d92498c5ab287e0bfa497c5530aae35da23dc61908f524ae0358ca292530fa4af1491f924235e44964919a97a38b449688d3086a246233ac3f50ce924763ef8a551019246623283ed07c22c4a48bce81133d244e2fd9386920f1c2411249058e52480a47ec42124451c8613a95390e410f5e1ab83d68e3b1c9438e822491bb2374017485b90b613ea47dcdc50c7d016e055805a91f30004ab148f5a95627146db912c91e3203498b84212b3e16ea477c2650b124bfc25648ed8de61bdc11248eb89661eb42e248e78b0e170a471c66f0f31237647180bc91b71f7c3f186a70df5235e303842b06c24f3c339867b2cca1f742f086fa8c0f181c7fb848891ab161cb2485c28f17161c3c5487b9f0212b2011c1b500451d56217875481d706cc43d40d981b203aa460c62f095a52cc2df46518ca202ba45ec25f05ae1bd483e48a98c42481431e8a2f1242248c49680f922fa234c8b98eef22ee19044d696692a6e1df434c8e3b0019229e202909291270a1c1d64887896a171243dc1a9005d21562f1802f07765262426c5e51b1d20b62b480ae903f532c20c94cd035e046c18b86792911205e2f288130df24d5c3f187ad0ad212a416b84930a1916862b485a09027083410480492b2d1ff6310882d0ca91fde00f8013030d05663948f80806301240184025804a05649e34783a2ee2bca3b5c01f096d1d26ae795188dfb1b0c3bd40eb81d600ba008c85d00211b961fa93888d2310bc3c1468d886a523423246878d32145a30bc923125a52343464039834a05cc01c43b3900e518a1adc3b313310b062f48616851f10e411540858fbe01b414787e4806f02144c28036810b0b0422f8084858335fc042843505820c045bf860f06b6187c321806b28c2119c46491730d323484400877d0d8a1bfc39a895312ae207448c825b149e0ea43d3435b84a20b02186c6950c0205cc9c542c19afe021421a803716fe0d143a3835b08ce23248bb830d058232c2186c43508ce23248bb860f0c3e48347a88cb1048e0c34096868686b72dfc1ad83ef0df90d6e30782df1222232c8be89ad2cd245ac34886e50c1e232c8be9669135a0b7c1ad86908e5b1134a2a42c18caa0b0454687fc8dfb316c307916919c91b960e8843508ce234446388c922e601aca3086990852344c5718d390aa6187c6d488010f1e175c39987311226207a1adc06b0e1610d423388cb1dba058ca30878d0892219c6f580bf08021bf4ab38e5106b20d6c6ee82ab04ca158cb254691919245cc34c8747185a28a430f87ff10021df439987310a2f20c496345058546157c24a809f0a2d103607691c6826f03642fd8317060e0582042c0851ace0cc46bf8b7f04a204da14fc8bd103d) (ReplayFast.packedGroup 6 0x43e42a392610b5a01e42e383b70a4e029a0d4c20d041e3ee40d981a9009e23720e1c0ab007a201c23981c30d1643e4317854d23f21b5c346d53315551a2e9308fb0838700f423980ab0c5e58648f491f925a615340e189948d0708bc2e2465f843e220a2d4c4a90bc218bc531851d0a924d143d68569a9ba1d1228dc7df0fc61a9c28d454584ea540463f451fa4ae01ec443451d8bf612a46c89287264e1ec4aaa451b8c5e1f8c2df928709661bea016c7b10059138680a9433030d00b63ef87e30d4e1e6433d802d2a7a0d7a26ac29903864b62264cdef091112e6b0c927d23f2000417980430b91129e2c387892b3a089218fc001088a0bcc9eb42b78e7a57bc25a80a6855347e43e986d92a7a4b4a0aec7890b7e170c25a815c84eb187c31e892122ee19544be8cb482a70a1c08f40dd8bc6364202ec4e109aa3e6201ec2b7065a01745ba82a9056e00f4ac1805d0892094474c80dd0b9617942f081530c7e42c449080ab1ad63de413a87d90f9a424c156908125fa1b64b218391072a1c74ab586b284eb18bcac1827505ba38947f582250a3a12cc08e898b194109d622482750e4a41f428f91fc81bb00f415b82a904a23a6474b919f00ba187c31795832172183c06e967d0802054c31e8921010a1e5c16e8e250cbe089400387e309661b64b0a898b19290376aa980dd05b90ade1a2803d2b060aa434582a504ea1bd418f85e5015641ac86082b71ef10c7e154805d007a1a0c200967d21710aa6824832d007a412418f80b90176560c20085e50ad20134346868b035e19bc154431fa0920a9482485a90079054e2ab85531ac90376169844904ea1c943d482ff01ba41ac25c8e991d2e163c18f831b144e420425890a902a623948e68ed7213e076411f87c480bb1dd4264803d2b06146c307862f00ba1c9438e82dd096615342a280f50a9e28bc59f405d8e423a6474b84c9007a560c8cf851b00ba09d417b82dd139e554c34d84a680bb00f426482d30f521c8474c8e97233e146c307844905be41ac17f80dd00ba1a6caa989188d370b4c3d480bb005e0a04a4f44a78c1e246202ec62f1d323a5c1b1858f06420c7c18d8a272102017425a90a90a8e1b3c253851f11ca1a6c84f47a9889246923bac25109911c86264832d20911b062a0828087270d5c3d8845707ea008c9d9839314fe484a359d2e911f91a6e43f8b90899313242e589788d1718bc16b85bd855612cc03744c9807a16f4200834509921a0e2ed95830d161a0a2edc7970dea1f92264c635007a16f41a284c90bb61a36200862f054a158c2b4849b231a509c39044c98802560c0d794cb299a132420c88170f5a566c11287651c4916f601e851b0d1a1a6c05c85bc8d370a94055468d8a3618d440685bda17252f430f855f0b791a2e3d682d68d071f7c3f187970de20b5a2b4d5830c5e22f439d84b30d1509de2b4932904ed16a605580b88553560c2d488bd04ea1e5c24c9643055113260d784c90b89176e224827301de05f447844c9896a13222d4c8eb05ad146e28d832d0bb616a42c58665891e32d228dc51b0689176e9ef851b807a16a42198723054a158caa48611089218d48a59165017e058c29985310b5623c49139323072e146c8c645c18aae1a0a2d4c9eb0c1e16a49ca854f0c3e16f648b80ae8b53183c2d445b78c7a188460745a9a2d6187c31e855318a5169e1fd891c8b431844625452781de14c2093c67b0cde1eb43cc87da80df158c2a2403d824e00f4317916b00de158c15290b10b52154c2d08d5e80df049c01e916b00de1304293872916ea187c4008b2f230e2d92037c03d024e0a942b1916b0c1e01bc29387290b4e357c2a992048b4f45ac03781d10c1e0b7c2c792050b4e480a293c5630e4618bc2a58e250ef6048437a865f099101be0c290b100de40aa152c5e1054913060c289332055049e01e862f22d6049c26085270b532dd459f8b2f16ca461c265887322ee232434645278bca0a94307862f0a4e187c6af85530c7a24842908ca2854b158c31784a90549149e29385530b43314c2c58ca88a4f17943ba90f08983049c01e916b0a4e12d4264879b0982187c5ba8b2f16ca461c3ff44c1807a049c2f281af0a4e12d4264879b0b42183c30f84c11abe154c6fb44c98e4606bc2f28f1f1226012c0778ddc898300f4093861f0a4e158c39184c9086a13042d4879b22de1ffa2d4c1af0bca4a1448987e10b0e1acc29644c1896a17940d788eb07b21efcaf192851e3e1ca42c38fdd0982012a2d3c5530c1e34cc62985d7121e340472a87911b3e251c25145278ac6149a18ec0bf063913262f281af11d61eec37a92850b0e0b5a093c03d0c1e18bc09385cb0992187c31d892122ee45cc26585a592f2328a264c12722d6061401e85630992149e3b2930a89931ef431785b1096612d4903824d0832046c46a9489098200ba093c03d0c5e049c2548569054b1be4b32850d0cca554a13bc569095218bc2d0822f0236151a093d16b007a183c317858f126a049c2b184c92cfa0a941e78ca904ee14868bb917309972204a9142a58aa6174c4548ba484ef21948b28c52824f0614317812705f61ea43d682d70ac609dc903824d08320484a44804b01de594a13bc5630f521eb416b862f037206fc2de804b0a8a09dc24c8fda824f36c409382e7037e012a093c5630e46)))) (q (q (ReplayFast.packedGroup 6 0x11d48498455055a056683c8f78814700f4021802d07fe45ac2604029808600f48408e97110a00a484982ad055e3de486080ab0a1216a2014c159005a00f43078043005202ac0514029807a00b4442861f00863a5c31785a90a9e2cfc014863c82b300b401e8043096612a40558159014752f485c87d901450aa625786f30a050a5e397920282b302acb0c91ff155501662a8897c808700f4236804302b2178402c907904e901660ac8043007a11b4239862f088a0874a68812100b2481ca3f85e1052e50ac24382b303210a5e2f0961915561eec139829682b3010c07a802d22d6183c01e846d08e652f430f863b124245dc8b9952302b22d0ca248b3682b300f424b802d29a20164a3f961915561f4c1398934808700b4307862f007a2a4430f80430952178498a854f0a2618f4490917302b1010e016803d22d611b42398445015652f424484a70f620aa43e9961924fa47e417984b91eae010a154c7b1005a52f4055893521123db48f882b9055242ca253d5c5094e1f4cb0c44a7a1123db4156907482b305640c684a68a272d0c4be8b36838712a44c081c28a071eb437341c3895218bcad481c3268a15a227dcf7921260ab484040dd81d60372279c7050da61d643a244e581f203dc40844b9ab8a52d49d9899524c24f42253c5c510f61e6c39487fa892f41bc74480aa870348e454743238ba61392158ceef1739056646081592a01070e254932680b318bc90381b904c900b601e8329007a0164222802d02bb5064ae2402d80b200f42229419007a00b40ae85e500b21f642f080ab03860c8c3e087cd0562573431782f905ee16ac72f956f0a9a17245269554856300f4016805902ba0ac40e143238fb21784259868c85630cdc2f0862f0bca02ac3e087d9088a121417c82f305ee54ccade901b0a6a55bc2598017002617fc2e489d711ad070e01685e50bc201640ae87d901560ac20aec03d00b21114a0c802d0bca178402c815d01565714093415d805a17942f0803d01560fe402c95c5014504763c283810f31029e47291cd0cb900b60e180a7023a18bc01e805902ba12a43799665005a157c108871d06460f3e281807324ae14c2191c55f00b20ac61588484856f0ab488581311fc10ac617b82b6805b5714a9e87b108a20504016415d8386029c08e803d066e016404286a70f6e1bec28d84b30da61b642fd8f810a3e41bc24282f92b690476317803d07f20ffc23584030f9e1f0c0ae878b02390a5e37b86f3250e1824253411d807a01648b584451d2e5674476811c832332940c882af2c11064683082a720ed029e02c80a70fc61ec48f4909321820abc840415b82b6064415782b521b1049e27d885b1f2a0ac488240a78c5e00f41fc91e9014e12a4b32840307fe070c02c81272aa6157c108871d0a3a1454039893a814f00f42018059014d06460c890fa838700f422a8059088a11d401e83f9038618c422a9207037222141ff821d088a0a5c979804d095259941b0959d11da0c8a14bc03d07fe0fe40e1863108aa481c0dc888500b2111414b42b79ef23f5409890b0852f18c410e84a904ca59941b0959d11da049c28984970449070e01e916b00b23a241ff811d815606147bc902b01220f3a053c0ab0147277c86082b11ef1016601e8329007a201c02c85e10fae1f4c05185e50156070c3de85cb088a18bc053811d01ea23eca60927d2c3251d405f82f90b565714ab784b88387153c6f1927c823b18bc2f085cb0c7e2484b3c854d24c2126c08e898b1951029e31780590bc21f5c3e980a30bca02ac00994332c3226548fc854c8147070c02c85e10fa61f5c2f280ab29a251fcb0c4059807a0ca4053829700e600f402c80a31d12495caa9855f056e140c3528530856f00f440380a7052e028c744807324ae11cc02c84a914de47a4aa9855f0a4e155c15b82f929ce17ec4608cb4856f00f423980a314de47a402c8807014e0a5c74480730abe111492b95530e52149c2ab9237013e0bfc27982b7031a540465a4527a15a421c15790728147029c14b8073007a11b42398059088a50ac0519433009a012410e94d105660c8e29f955285671f1c3dd86f70de60e542539286852f00f423680a700b209d6254862f2cca554c2af95b30a2a12543dd86f3250e1cf4303871d0bf6162403d8297127507360e68f591eca078c7b641c3910a00f2053c21100b300f4194803d100e45ac05380591d12100c537906f23d224bc0e18e8920de50cc80a844508da204c551820f155657cca7488f90311070e53791e9210e3dac156907280b302ac0538489007a201c222847308da24bc0e1853b00b209d46f991e90646010c9694275a866586455587bb2b7a171442c955480b318bc99f94d1240e046c8f481b9005e586455580ef0f760be402c8227aade16fa0fbc5531aed070e05590871ed6378c0d4c2b320b9029e0e1803d1d12201c05387bb0d1643e42a7862f1e3e1534a4f860f11ba1b5c13a81f6814f00f48b5880703863a242018a6f23d206a42a7860f2c32022405385270a72082405f81630272212c4278867124e089c2db40a7a3d2153cb0c949f014e01241048275831a09d43318c7e8a7300f44038e89080629bc8f4860f2c3249842d685390a4e082447584ad00921c742fd849b0a69149e394854f031a15120d4c03d100e070c20181a90c5e) (q (ReplayFast.packedGroup 6 0x260b7916b07ce11a44658867001204d462e400988d2232c8be8867043200240b7832b03d210bc4068bf905c216146fa870b20d6406c2b2937a85c3200c3c441e9885e04fc632861328521d64600416f8012094410c833e819f0b1c389836906ca0b849f2400980120f9c19582191b061e0c659400987ce002205bc45727f9002610c8d831966086419f80b7044610bc23388cb119245dc09482151112189c122824719ce22b444d8713001204ca05bc42f08ce23248b99177119645ec44480b7197631949ee83151dde51ec03386c50bed02de05b8c750f92304a05bc0b70f92339a05bc42f08ce23248b9857f016e308a004c2c903d2120c01d8009019d02de21784671196085444488ad113623248bb80b70f921db438985ef026607a42418247059200ec004814f10a605ba248c6190921086610c8d3a8d7b37ac8bb9173017e48442654219843235a22aec0f50eb5086619c8ce70d7a0ce421a823d0afa1d1c09483e704d2119446488cb119e228444d888f10860b1cabb82eb017e1c2c54c855d11fe20fc10c8d55104e212c5fc8d2318b908661638269050e557418482bb043258b2425c45901ce21f46bd9211192e015c903800522fd209e8c794cf0276484235ec6bd1ad10da6a378369104d1af619c8ce707ce0ce421a8465119e223c465889b119222842be8747025209a442182c72aee04cc05f870b0e1e1c5454c86bd19660854444965b069e157448188228d7b0a2c18586bd0579210e1998d14904f571c17544dd8266232a26dc05d104d05862088160899f51742418cf880bb133c02e84d6899f133c26d84dd1f3920de812901d03b63d62413d66b1f51206e63a8269192105fe08a817e8213533405d8108902f00249cf40b381660812409c3fb2c2520467468b5a8ff745dc8b9862f09951ede08b862f0f6d1faeaae89968f9b153c0a547c18a6a2d02390c3fb0e4112462488d7c8f6f2f94305858705b91dde08a86330aca152c03085468aff1ddc313857e8a6b3a34a3585348bab2b342ea82e88f131e243118c608aff15fc40047adab060eda3ccc0f51c8d1e263758c2e819f20dc067449181ce1594248864c8f0b0f8c5ea4783956634523bbcc3b18c21e0c7044775822200ba3acc3ab100635745ea8d848e4306d4aff471d835e57fa144c28905160602382c00504191bee04b802e8de710040efc0a103bd1b9e0ba817d005d18de2b586368db30634b0842d585aa511236bc25b04ba22ea369c441087e2e22367c7290ea51ace39787528d4f0f9c5c646a587c20f9c5e6469b889646fc0bb839f04711a3e1d58bb089fb0f6c1a584fc8d1b1a3c40e44d7a26e455426b8faa8d17053c41345678ace02ba053c0a702111a1630796688be31c4c35a926f0905065e2e7861f0f4a065c2f88df88cfb46dc35a45a38c3e2194433886f22e6248c4c8947b2a2a18f20cbce4d032e168a33cc79f0f461e4a32ecdf9118a1e743d0824e8c130a1c82a45bb8c3a36f2212c08f1ef10de617985ba849f225440d41e9885e09a4566840b06f106f632f8186807f11641fa83572b36112410e959d04924ecc0db81bd031a47c404681e902c6510c1c7842504e600fc127460787ea1dda2e4c3e5112507b60cb81ec8b471e942d1437382360dca2e3c44728c9139e394964a894359b421a935b0752139ca8e438b8c1e435a0ddc7b108ae086c22583f505360d5cac186e509aa4ab411281bb05c64fccb02802f07220b641c541d58866184431084a10c762b740ea82f08b8710c421645bf8aae530a0f6c08d07ca07b22dbc621004115a62b494c28b5b153c13a45a992161ad22b4c54f0a8b219c13a453f82da059c01a453988ae490a250c4330a721284232886503ba353229cd165086612840f184648a4f296c60c451f8862300a110c729022e088228ec541005d0476703811c8a370634a7a4513842621b4a5645038df21faa279c99d015d0ace159886489db176c15544eb87f219f225cc4a909710ad615a90ac89832f142e98d0a897f2fec2e98d76897b248425cc62f131507560ea8842807b12a401e43238aa60c8a257c3d910b5129e0bc86788943184472440618b5a01821c5c38b11f1125e1fe8856890f180c303407d8c2a01f21e2c3c521cd11b60148036888b13b49b2429b88ae0a6a1e7c44114cd0ed621e8da0874310cc375431f81ea460a159d173015d0ab6307868484ef18442198adc84eb265c439947b0742548a126c4a90c5e45dc8b98247048a03d40c695a9268a1ca4afc85c8844315acad441c3811e23ea0bfc56b023b070c3d68a62821f18c42ca810f01be034c084822f0499043e3188595014e043c117810900e1029e225817f046501c68bf841b0179018693083b6808710ec93f403d8bc21be413b8f84805b1efc3eb85c2805300f4194803d066e00f42228029005a4fd4ae284030bca163c840909321720abc15682a721823de483584eb00c20be417b909f215243147ea8071097a029c250402d805a00f4014861f14de028c021955324c23a241089015080650cc42a822101ea157caa9862f0bca12a4b32846d04ea047427983ce823b100c0c8831f1f6e0d2408e82090fc206343cd8f191676057459b4043805a010a0aec2870769028e5378fec8087183c5c18b790aa212fa014c043007a11140ae8043007a111484080290146) (ReplayFast.packedGroup 6 0x2fea00fc01f01c6007c02584552902100404a83af01021aa4ab382730f8e0642025c01f0f06012c03f8b750c220f2204cc0af006d012e3c1801f00fe0cf4014803716ea0ebc3a3840101de02e434385cd0892351c6af8e4d0132027c4cb804b06b23942077c74708021a1c2e68d5f033e544203fc07f20ce02542788e89075e209c4cb917d07fa1aa40be956704e603bc3c692270e161fba04ac4f1068101fe8338c4a803f1e0c04a801f1bfa07d4625401f812a1e0c03f8323171e2c54149801f17d90a4e15b916b1765007e8268293003e18cc2b182e7082e0bba191c07f076e41341b98323006e173c30792030e52413420b89fa86e701fc1db863506e6022c014860f07922ddc33e8b46879328fc6b543738792173c82681970c1e28fc6fc92031aae1e6c394845907ea237c81783730a990f265bb8829132e45f48b586b5168d0ede595860f147e31441e482a5189259f40478553240623ec39483b687932cac51f8c510c6631342e781971bf2480c61f879b0e52116446f91f900dd0c8eac18595031718c40c5407f80fe21f45c942b78e26170203fc4550792101c33a802907fe0adc3cf8b29054a158c59680ab2bc201fa15bd5830cea00a43618807054a158c19182b718850c8e318861f054a158c30792030c761ca4490892713f601bc45088f301ea1274259822d0ef61ba41918c410b3e3072361c60f147e317a203c0370b9e0ffc20388070c6a18cc30792031bf21ca43cd89fb00de048436187e30fba067c2f64407806e173c30f83ff088611547c38921124645cc450917d0ffe202c413879b0e520d5c46f8141036e183c142854d01ea099453f878d080d1536319854b0a9a157cb17487d88aa0f223cfcb33164619f633e882882ff2ccc35a8b22803318649cd8019047102563cf86110f0605fc278857d0c6a0254394920310670dd41b6c2a52cf905fe3088dfd0c6a159404a87292406172c1ba817f2cf9067e37c85630f2a0db4985819f0ef51a1e30892031bf21cc4399879d0c3e531430f86110c76248c8be92030426110417e87f311121a1a3cfc7830f3e0c7c30f8611006e20cc9018df90c761cbc3d289231ad6110c3038d569067173c58c87e5947e2fea18fc0290c220c7c6748a3f16950c7e30f8611063e5314901872f17050c7e18f861f2986153c3f2431f858e187ca5e8b8304221cbc18f47e58c3e184451f94c7056612fa3cfc7830f3e1f943a38611042600dc220887d1c36480c6fc82fd12461cc4399879d106521f631a85cf176e0cdc1ba47e5806e0b1c3f2865d858e10f430882131c36480c6fc82fd1242248c49687310f4a1c5445d8867111219740a882288fcb0b7c31a85cb06ea173c44083ff100e2c6437c955f0fc91e7e3c180290ac619d4152887d19a6110430f87470c22088c10982b7240637e431d82fd0e621ccc3cf8923106745f444487f30d3220ca15bd5830cea00a42e5967d297a0ffc40385db0156578415590f9050e12147c5910528e60ada43ec2a50cea187c01482c710fa2204a628b6c910310f430885cb2cfa52f422183ff100e144ca0a85db06921e34a92487d8ac618cc30f82a5058e10f4308821310fa480c6fc863b0e522484a5788a1117603d4a47487d8cea59f41ff88072bc221f243fc553298521f605595830052088c2e594bd0bb60a1c24280cb055643e4a398fe090f71ca42dc4095822a0252436c5d30c7521767268bbe90b71ad460b485993121ad242bc70b05f921465e285cf1a25212e1309551049117269bb85c8908710c4abb48279052355c7268c62835710041c741098bca04240be8109035e026c10340e3822a18cc4018dfb034a06ac2b2854701c6152c31b935c8f071e0c21a8633022a15942a58729104d078e308861f2406578c40581e32b59209e8698466903b183c3ad920b08622c8a408cce90f92317a3f8c3e117a91f263089168876b0b1c1da4783891e1e0a3e0c6110866190a3d1d5f719e11b1e30786c68e6b187c3078d0100d62444214878d0d3223242a991731002348437f879b0d8a1df439a8a5512a62a1440e46c7886a187436384668f071e0c236861d05be183c48886c79a0201ac46491730d3220d4400879d0d8d1e4e7268b6c8f130a9401b478388be0cf23b6d55309811d6e3088e4e8eb30c241dbc0f513f5062e2b18265031652bc2a3871f076d1afe2e7861d286d0d0e23683428bef187c21a860f1e8211844e595e30d32232437f91731a421df43d188508b07174c6ff418b8c3218c41328ddd0316151a2bfc5d3054a34ca12ec77f04ba187c40087330f25094e2c182528a6b184cb3685852bb23dca267c5832b81120e1a588aa86cb15f4677400980120cd4a2f832f06760d946a18ccd1a3a30ea1b2c0091bfa0d921e7d2790a690d96004833b065e517c19a848303f215942398365198a31d4611861308761cbca3e8753132e1c2c40883ce86cb120c004832f28be0d9445b84830012517c19783652342263444f898722ee184c3898437066a320c13484cf0c4e1d4c05f87291c0e15945f2964b0f810d96389917b185e304c16386270e5e0d94400448380120cec6c1409381263df21b4d05d28d62a621b2c365132d00260048d6886cb10ec3f842e1834e579a10cc9111192232c8bb82470d7e09120f4c61321ad00260048d3a82df1594a2287750295))) (q (ReplayFast.packedGroup 6 0xb9e308862105e252e431d806701fa248c8be8372821b12a405082110a1e044408682e686e7468434b41278c22317a08ecc0f0c3e0e8203fc00f19e9006e53987d50f89003e00d8015001e01fc19b807f066a047403f844308da049c1b983b78c0e02921b9d61b19f9049e236961b18560a5467e411d80fe0cd430f860f088611b4093863d1242248c8b98e4d18f20a543038c0480ff01fc3a3833b05de0474310837316ae33045448559282a154c3c6954d1a150dce1778c2a823b0cec633861f166e3014a6194150aa61e34aa68c7c80ff0dcc03f83b71a2e047466043b79982188468b802116ad0ed655380a102c6146c106411d8882188430787132342168c3f689872c2e02fc8bb816302390ebe310856925750dce2008c67190a187c01081fd0d6a2cdc63e898f20ce17ac553882b12d23012187c56308021794ac184ed21f10bbe221840102f60ecc4fc8fba801f006c0078d05061e0bbc19c848f1a2d0bbe52c8c2b0b162d5a007c30f00363414310840105de003c6608d132c3633f41ab80b3185659b48bb917327fa1904777840f0b32181c4918f8681670d5c225817b28ee1ac4059400f8c1e17940078a6f198230ac2508cfc85df006c1778d0508022d5c3a3873485df341430782ee8647188430782fd0c76248449183a910ce0b946f5430f802a31fa177ccc121ae345a173c495005d0ac62f2800e833302841fe81990422178c0be810d0e090a568cb85fd02f6086c1fe844308a20d5c17a900484bb050412341998bc62a9a0a0c0670d1608a208ec3fd08860914123818d01ea081405980970136108424540958c4245dc71d8641048e3dcc6c681990529022e3088c2a803733d408e80150036022c5ce8807088602545e3961b28322efa04ac33b0c4227643a38b0f00522eb42ac82a50aa62f0a00dc015023a31fc04a88510c1e188431d957d1242006c8bb8e0919fd025663f808b0c1e0a4c0ad408b978a31fc0a080950b9e344c0458141066a0ffc221825d19fa0d5c052917d1ca2216c618408b8b9e0504221863508da022c12e8cfd014a181c0a98b2484bb064ca8087290ed9025630786210c76006c04a82b104b9006e49083ff00350ac619a809482831884a2f81410b9e11b468b8b57004233020a0c60f28be55f40a0825d9b9211b20a0c6210c1e18ec49091771bf20c543cd818d02822d4c6818021197d006e228801a812b183c310957d0c76025465f8d032526248a08ec015023a2f0412e8b8b05de0b9c5ce858b161e0ce45d6966d22ee45cc3209523056251ec07a85990e5255c45e342ef823a2f2c2478bc0852b00ec01a425d802a047412e8bc1052a0b9e21a860f24ee2e7212ec11d002a2e745e586211782183c21a864303ea2c3a08ec015023a097414ac85105270a94260425d98fe183ca9f8d0482b7480ca8294b8823b005408e815b1a0a075461541ed8c0e248a08ec0151bda056c31081ed0b96130442885771a0a392c08e41ed8c42183c31d892322fa07b434281f18e1600aa0f6cdc9011e341a0adcc7b091e3212093cb370aae321204acc051bb230a2047d2030f3252e2043c5571a2d00fe307953e802b00fc071803f002a1e0c0438cf316a23a2467b861d011e02546138611066e33ec2ab863d124245cc72687a2812b00543c1803f010e33cc410808f8f06005401f808719e63a2467b845516a232f40478c27298e219443791731322100c35a8cfb100e1c6c20888131c9a33c2047c0150f0600fc0438cf308aa0ecc1a040879a0a2d5c2788d1700fe184474480370c3a155c31e8923012a0ff422183c31ca21c2c21087a90d5101fe8338c2a807f1e0c00a803f1bfa341201fc01519ea01fc0438015088600fc5878bcb0c1e187c2ab83a3171649b431e8bad1242248c23691730c0e217201fcb570746110c0ad802908da173c0938923124a218c01f8607011d00fe2e78197007e30a20adc1531a2e49b46604153986202b460b41278c7e155c6188dad1a35023e0f68cfc810f005403f84f119e901fe00a87831a09007e3978660802b00546fe808e802b007c0ad8015010e1e0c5b0802916fe049c03f8999133622d445284550c6657dc903917f16be063407a87a502a5067e14a830e82b7007c09380831a79049e043801f0f060cdc69540878682005404784550806201c38d84111026020400f90932102158c6778086811f007c3c18d2a802b007c00a808f22d6049c588808317ad049e23685cf024e183c14b8b68824f173c0ad8557024d056e3438c3c824f183c4be8d3c811f00541a0407f90522da200ac783003e01fc19b8783003e01fc04783f9100e115410e8081024e00540f84127900e1be49fc80ab0f89023e3c1801f00fe201c04780ef8c6647e436f806e802b09ec13e8015002e19cc237836100024f2413e408f811e486405586f902b5023e24293f9024d01fe5b08bcf00fe11b42e7808f1a6220a42ab8f2c811f173c3a386871ea230ca03fcb61198e01fc15b8d3080ff2d84663807f18660ed416380cb087a1844a56886b113e0ba434e886522e6144ca0a870f04b901fe5e78cc70ac618cc163821d0c3249fc307807f1a5a173c2dd920305fa248449189270e521c2c450889b109e27ec29980f5017e589a03fc563179e187c1528d292cfa122404785532406182c707872901ea3f72025cbb724da) (q (ReplayFast.packedGroup 6 0x45c10841a98352421a1cec619192e0e72190c2110642554a330c31905321d0a328c62f0d810e461ab853900020e42213c29b0f2e1e541718427045a0954384464da3b6248a2f1c5cf0bc5192631a83750b9e147a2f6c42108265484a9242a9ab060aa411245e38b9a2fba2a6c43d0c2208a2248c36304a2020e2a68491008a00540418807088650640cc4083802a01fc02284910a9a020c0cc945f174a110c05286071725020e2f18bab01062c2a2f1cbfb2bda2c620ccc199174915360228dcb0922005403f804508861534a32835707fe110c2c7860f0b7624844918e5122e615dc2f195eb1829178e1ab83ff2b361144221821b1032567412487268aef16ec491917d0bb51536248801500fe01141ff854d100e0cdc30785bb124645f42c785cf0c6a065c63596471bf21e343cd85768a9b15342e7860f052d176e65a86b518e115360cb8c9e89231244022854d007e18742e0c9110cd255ca2a6c54d0b5300545d2449180fe153400a8ba1092201142c7863506ea16a22d9d5c3028116a6307861d0c760bc4a5c8b591242067407a8b1517b215c41fa920300be1ca45474595ac362f622a6c045002a15322bbc7dd0ad31f7c37c85ec8923011403f80150a9a12442b48ba5042a187430784351222392c46592f9048a219c4448141172515a62488ba5004e01ac0f88b1889232fb4307858f0c6a12422a6c6bf0c1e3724651451f97f60e2c5db44f38c6a2fb45d9860f0d6a263c46383750c750adeaf58d6a8333586c5ee40df832e3252022c0450332037c19d8036833301140cc833508d9066600a807f008a037c15b819887fb517c01b42b7856e339422183ff1b0218441cfc43d058e08548d08987131a263c45d889f10560d246ca907104510c3e2d4863a856f00dca2f8c5a833332e40cc8c73066a00da0ccc443006e517c608844104260b1c8d08713130e26344c7889f10560bacb0b826702c60ffcab6838e82ff153c0bdd17d04e9037e02280df0676037c0bf8045002a419c01483fd0bca0c3a06fc04502fe0adc03f84f307fa034c10a84430aca0cd406f8c5f04ea33a42208e51058e3d5206fc56503320ff4069860f01be1cbc13a950110ce06344b4884c81bf25f413a855122fa1ad460e40d3817605eca3b80d301be0e7c0758097040913ce03f82b702fe419c014862109e6183c1b98b2f16961cbc22087130ea513ce5c18c5f10e233a20bfc2b702fe011419d807f28be110c2b2860f09e6147c25f872f04ea25f4a80854d0aa22fba2a6c5d318a6181c0c98d4a8a3f15943108651042113ce307945f09e603d44828be489e7188412394b910f218444ce947d18bd0c7e2d1822882ff011403f831f02fd12962b1862f00de376c2598407845a377218fc07f0c420054317831f0c1e143c203431f8c42500c43c899d063e183c5ac431f8c5e00a42e5947b07fe201c15287290bb655c40379433206a47e4252417f8c1e0c7c31780290c4213cc28794b90c7603d44908923042245f4244817f0c32471c2a080ed096a262a279c4f316b1143e31094bd0422157c32844f38c42500c3fe837306a721e42a784f3097d0ade022807f002a0d4c15b43c3904a1ad21a9c3c306760d4a212c09b0df50f0e01485e507fa419c1e1830f900e176cac1862f0ac60a9418782ab286658ac037849b096608b429843c3a0ce127459f8a3f19690ade022807f002a0adc19d88070c1e0ffc221861f078611d420c84f10c7642e449185e11ca230340558b87084a2c821e1c3c309e30a9428d43c38c32183c22192030e5218bc2b182a51bb6193411d42b7856e0d4e65a8829132e45f435a833518e10d4630f8297168631dca628c14856f00a465a8c71056e2cfa12ec4330c422444b3688cb22ee219c12e8640863b188440e405988821884a5c82f10c7647240a0404580b201fc18e80451ace00dc2788621082e00fc1a884010b9615f462d835301720f244d6878d2a2201b46b94353886a119c32488cb04ce2b2444d83c319c90d4662d81d517ed0ac630c802b01ce5102022c059063a011421a862f0a424f6a022c05900fe0c7410a82b10c1e18bc2b182a509e2143c0e88a6f19b2312c6a38275058e10fc433917d112e08a411591912a3a0d4c1a8803b0d320112287c6212cfa101e31d852112410ac610d844b0c32183c3178563054a12243058541080e10042f2817b056208ec2d9850e880f18bc30c967d2972325c1ce80f529090c7600a8cb100b200543078ca30ac60a9420389791222232c433851b0802303c495864922961c2c18e451b9952174c5d244f1867211b2203c2a50912183c7a8840709e22cfa287c0ed1bc2151a278cca918e2154c24f410d8bc60432276d20b0eb6147a24ec611181d016602c8d8100b2123c6b34495a1ae3082248c375052d105e0f8806a80b3005402c8d6b082e32d2245c621119223448bb88c7048e3e1c07a8211097d105e30784350c42244445f88c90a9e45dc8b9824701ea559487c43c3817e210a02cc48f00b10ac605d844b0c3241340bd823b01b603b4075888680b3005403f8ca30786105c05d82b10bca168408680591abd04362b2810c882f188430782972cfa084407a824710f226744144407889612421e4c987131e45dc41582450db2585a1e1c01500fe328c014860f06e62d1c1d0c713087e1aca1b9c5570ff9) (ReplayFast.packedGroup 6 0x93c13c967d037608840c78747060227a45db8bdd04ff296c2fb8e3b119109e682686190896560c37c857504720e74258850d0a2a124c294807500ee09542e2827f05521dec3da87bf2a721c22127c22106c6020c08581eb0b9609e40c7860f0662093c1b64279ab060fd414d84270f620e4c11687df0fc2104c37a875f120d093e5db8b9309422f72110c1eb0216124427841eb86c6020c248810b0662088430f818f0c1e07ac31d892322fa24848bb8363010637e418a879b031a1b942ca84350d0a26b448f869917be02d610a863b124245dc49192031bf2548c18a88890dfe1b143ce859b1046403405a85188443063c085860f06c6020c198849102b607ae4bc8ba0831f042c1b18083031e172c2e785d3044207ac1278621086a10b413c844b0436354c01b8d7308ae0d5c1fa842701ce15f437c92ad10961f8213cc1bb054a352a127c5cf09220d8c041860f149209e421a824e83d708840c785d30b9e172c0858363010610d414c862103aa10b46298c4303d6316a14cc4910b9e292430783630106093c13cc5cb0a3632640f58cb0849f187c1f1916313963d04af188c90d321bfc8b986790ffd08860c78221021618d441941eb8df20fd42139336831f093c10a8621031e183c21a8f872afa3724491917d11121a144d686991bf2480c362877d0dfe20ea0c7c24f0c42183c31d8923124245dcabe821504420d8c04192031bf20c54a91879b031a063c07a81eb20b658c41bf82791a8d07ae3cd83630dca45f44338cd1187e07ac6f582e52a3909e622b829907ad093e11084910b49088608583630662020a0f5c6c522fa46443be81c7a2fa1104a8e9191111222ec34c86ff049d05de39f95528217071c310827902ee042c28f84f2821705dc13c81c702162fb45de848b14b5042e1b18083038e042c0bb904d03ea08820bbc10b04f2416c0bb8163038e4134225821b06c6020c16e860f03d60b8c16c8d5685c7071c13c810b20b6058c16e860f03d605dc826844b04360d8c041830f05b3115c1ab83f5255a0b8c1c882d9005e0a64a2b94b311bd0c3e307830f0b76354a187c921124645dc8be86b51c1233520f5c63503d60dd4abe42dd821609e40e38363010606ec16e8d57136645dc46491631ad50b761b180830216071c0dd81f5061d09e608581c706a609e41fe904d092206641b1808308a60ffc225821b09220d5c95682e3152a0e4439382d90f362904a58945684f30d4c085945f038e1884826861906c6020c180958304422c7c4ff8bbd0c1e156421f854f0aa609d45fa917d2aa608443fa87f305ba1944385878d0dee000495442218c1e188411082790c7a248c8be86b5176d088630786210c3208847c3435382160d4c1fe8dcb038d0d4e085945f038e18841b1808303760c3c3078d57032626ccabe83530cc50c3e307830f02fe334a110c62f297224844c580f5095212d4110430f832655f433182798aae143a110d631091214720e3c491196a071c2488c710d6a26440f6c8d314b6328a0e3c1c70216517c24881ed173602b458541ed8216124430781ed0aee0ff20f6c60f28be413430c849106c6020c1108b350aae07b2110c61f00422cfa0f6d2050e5218bcaa984890ca21504b18949f005d042e2488363010607b408582210c1e2eac5de8b9917da59b4250830f17c5088608581ed04f20e5430782211b92318a1cac491021632d213cc10b03da0d8c04181c70c4208846128c51087e170c3d886e5031a0fb4aba422183aa35aa0e3c4911969042e0f684910216183c0e38ba50da608841b1861f04f22ecc4ea8e4b0c82091c2d1814084f31c4c0f482fd0c922fa20e3c10b03da12441b18083038e09e2110cb8f21ae2e220e3c17f091e2eca085c1ed0216071c3078dc90442125462642218c1e37240ea8d66838f1244085860f044231c2085c10b03da071c0bf848f1835071e1b1808303aa071c66c845706ae0fd4ac386b4861f115c1ab8476821712440f6810b131e176a085c61f09220d8c04188c7021507b60f68bfb03da317c6748491196a0fc430783630106355c4d9887310ce52b41978b8283db12440f6830f174a187c221839517722e24b0d83b717610e561b1808309221ad4010898722fa45dc0528315065e4872187c1ed176e0d8c041849102fe09e65c38b9b24da187c58581fd0cea2e8a0f6c27903da0d8c041860f1b920cbc01b427983da09e41b1808307fe110c1878357072a0294a92917d0f1a183c60f84410fe50c7e3078441063d0c3e3078c1f19a6064c4d986632a0221cc3a5908484f307b40bfc6210d6a05fc45c41ed888612443078279061e1a746398c0303da16ea34ec60f04410c3e13c849106c6020c30f8395061e31c21cac4430f2e0e4a13cc4910c1e09e41108c73032e31aa110c6b5131e231c1104279892231c430f830f0922183c13c816310b2585c60742798c5e1e5c1b1808308a60ffc221849127e60e54210835904f20a0410894df0d17146c482430fab0612441b180830c1e0b74aa9851b061d16562ca8be883d718840c9842d07c607ac21885cf19c91a1eb0d8c428b8718840ea8d570b8630920e3c6210d0e07540e38c428d0f351c2d081932a0255f439495532cf908862dd8cb0821712746518c71181e18ec21887c903c6146c1108b3e81af20bc01740bd85b2042c06b80bc8ceb))))) (q (q (q (ReplayFast.packedGroup 6 0x94400a82d106a600dc22a8633240e0634afb82dd19a60d2c72683b1291a265a16ec61f298e530ca6285bf10ca154c2e591731c9a352c16e8d5686a7005421c86111a0a336430f82c7298e144c4328349069645cc6a387ff035a11641fd93fa85a3094400a815d0426038c5ab8b7f05a22d2a14dc15d0c22038c21980370c3a0d4c00a829b0f920c3c6698467035a11641fd88c91aa25944905824b22e6058c2a985cb023634841058ce10f360b841dd429b86a600540ae84330426038c5ab8b4b12220b1c14d88c9117606b422c94cf07f622842ae435382ba02941a987c919920c3caa38cd286a7038c0528b65061e551c5b6415d81c6307c597815d1d12312c52d88c922e6202c394955318a6154c3b4415d8c3e029461b8c5b06a6312c22a8251185618ccafb9207188606341a587a502b90d4e62d861f183e029461b830f14b6310c46481ad07f645cc4508d2110161e6c39483d3050a551c6159449058e1d6462f43518d5624b218ec3f706320f4a187ce4d05df45b43aa42e387b62f5216ec6f90a090b46afb829b96da1fac3c9425b86b6393205cc25100290296307829b04b602e41b1810b080202940228015001e0b4430e8363021618ec49688d3122219748338c0a85a317342e582d1194632a441a8d010df21a2214dc25b01720d8c0528015001e0a6c19d82d1996a176c389872f087e1b8a14dc363014a011414d85cd04b602e400a800f02162cfc6548a3f196a0bbcaa6955f181d0a6e085906706c60294022861d0c7624848b9844304b602e40858015001e0d4472688070cba4fd4604425b81720d8c052801518e102e608590670c1e02e20b8cb792a9a2e0a05cc17106c60294022861d04b60b4416e80b90b82312a05cc363014a01142e6861d0216074422082a923221ad43c6829b021610046b58d5f2a22028405c42dd8c3a10fc16cc2fd0e2a02d2168c25b02e20d8c052800f008a0b6430e82dd2ac20b448bb966d18950b762e08b7485b32d6418e865d16550a6e48891ad0535096e0b8836302161004052800f04b6114416c833b07e22cbc21f876085b30d8c052800f07e219f462f425b82e20d8c0528045001e096c19d868705a2586c5b6425b86c60294022825b0b9a172c0b8810b0802003c221861d02161a1c168839f1aee0ed45c1425b82e20d8c052800f008a2d64178819d04b60cec32e8b2884b70d8c05280450c3a18ec49182f1033a096c0b8c17106c602940858401008a187416e830f0b9a0d4c21a85cb03a218d467082d9183e29b4171829886a705c416e8cd8861f05c416e8363014a042c20080450c3a18ec8cd892312420d5c60d82e588fa181a16ec3f1183d05c61b180a502e2011216cccd91696162c60f42d190c25582154c987131e45dc41582a88537183c310966d05363532154c245053745dc10a82470dae050212dd17d0d6a355a12ad61b1a8d02960529067021502ce1f980b282e3586c6694103895212f204ac6110b16025412d83a8816f162c308862114b6354446488cb22ee219c32082472c42019c0a780cd018a05c4081883f10a5029612880b718e202dc60f82dd0c4202dc052860f06c6042c0e8863508820b4422f82a90b960b6453682990f36100414d8ce10b9a3394011958319a64d6c3f987f50f1a1c2c12a87e085a30b441988b4685bb02dc16e848f19d10b8e3cd829a85bb02dc16882d9814a02dc5a542d1865e3362154c4410c42085431d94b905e2248c43388890281098e30f84ec83db0cc45ba40b783da02dc052825106662cfa0f6c0b7014a09442ed8b3f13220cbc0f640b784c602dc0528333165d095637a86f10bda09544834263816e02943078b2f065e312c86b8c5e816f02941318331021610043078333016d0a6e050891d0792514214cd2891e3216cc77740b796ea59b425080b716d9098e307826306c6042c200843d03a20a6c8d081e9130e263c560917710560a6214dcd6b2cda128405b8d5684c70294197862117060fc48d081fd11722db44c38b790a9e586c8b980af16fd02b639f856301ea43e401b40a5815a183c0528c1f04c60d8c08581d10c42110467485570c7a2484491917710ce29b414cc3150282548a131c58b06623362052c0ad014a098c198862104f1098e310826304f3008462f42638216100418087471442312c13f8a5b188602dc464424f94b61fec46440a5815a093c198860f295a219c43291770c42530c2ab812904c600dc96b80a51aad098e1d780ac849f183ca56886510ce1884a61858b02161004094824f0b5a00da127d17725ae351c05bc357016d02b61288c7104a2093c1988263015a3052131c60f295a21bc4c8824f066209442ed424f84a2093c60740238f62008a127c7c91945088618a80352a45049e31f863b0aae049a0f5c4e505a106ee8c89647180506660ce9574817318d405c880c8217042c1b180830656063e0858363010618d4194818f04c6581c74b418f8922042c236819901bf042c1b18083065a042c1b18083065218d440695a30c6a0d8c041810b0652203424880df031e163c0ca81c9208d037e085836301060ca4248818f0c3a173ca1b80de831f042c236836301060cac085c10b06c6020c19981eb037612440c78ba502160d8c04183310c6a0dd401b8bb70332115c1ab83f514f6296a0ddc10b06c6020c19881eb0b96) (q (ReplayFast.packedGroup 6 0x188400880f5048e45dc464922b0b16026405283e7168908ae0e38621002203d412391772cd9071e0ae8c7101320254308815d14b6232c43394ad167d026604a80110132188407a82470866551204cc09902ba31c204cc01102ba03d404a8099038e06ee0dd88e0838f10cc109807f0c3e0b1c4888d5123062324465873322e6228445d8d2106120e9c3c08151038d06ee433916522fa10cc3088213291a0bc40dd40bd992620a403f4099822e004204ac01101ea02941a48621048e45dc4648d890a4d00460088cd902ba004405e861f0ac602643088095194608aca5694c510ca219c8bb917304ea082e1058036845702540088b74817b004466c80990022025405e862116ea16fc6b540bd813200440ae8095194e49b459e40998022029404a8099067a158c60d8c3316561cfc5b7964b079e08ac1348ff1001604bc7b0409982ba0044605862118360254595802118a1004604c801102ba1f242c58c708023093c04c8095002210cc30880b7a4ee119c464917722e614843208d210c5e16645bf4011812a026412780a500222d145a7862108661bac3088d5108ce05b40b388c91196094caee401183a2029405b86210866184410992771aa2119c00880bc816f188421980b716d1093e04c809502ba0c1c59a40998692188418680a501323064502842f1c16120204cc60f0692025404c86210862482c52d88c922ee19048b98d21049e0d4204cc349061a029404c8c2518322814af684808133025418683490c1e296c46491770c8245cc2188621117e482c321854f0aa6316404c8d2086a3166401b434982ba303a186c095165d02662cc8098860f029459c84330c22084c6a88d0107ce0bc61b785348597173416c42c981fa205a066c6210c2218ec14b80cc84ef00ec0b38253130d03364909177062a248c4338611087a1534b1080cd029e094e8bb821504431b5c1104203885e1baa06bc301090102f646488cb02da059c8bb88670c82091c8a588890069025604a80bd01ae080c6258cd9014a34ac1998d0504a6359c2be82150c5e148435d827484a702942e68d5f0df2028412984cf1d1a47e47bd83fb04a90976694824d1a59080e04a80bd01ae18842d08203014a18ec491886722fa34ac6258cd908720a3c05f857d06ca09a487a87f50e1648443b2854a81af057465140bd867e02542d0820302ba029405e825d194634ac6258d6b0aca09dc6af80a10422359c12a83fb19de035c43282b5a2ee45cc105c7710629035e1478d61017e058c10581b1034e035a13bc5cd0aa2359c723920484bb0c0404a85a102520574052825d1946188431d8921124645dc4338d2b158233641478d61019a059c110425d812a312a115cc1b21a230ca04ac2b504ee0bc43088433012a068493b83e708ca0d4c46441a1814a332204ac2f104ba0b240d08011812a10cc3088621042a2444aa488c91aa208ac8bb91730dae05b40b380c50c82091c3ff859901fe004498041a185920684b36857d0c4245dc8b9864110021ffc2cc872921f2344a04ac21509fa02520d0c30108661d1c310812903a2461cb3687ff22ee19041238599034102562198755012a232212ec2f10c2207440528a9b04b90b26310875a83330f6c0cc41a1a2e6019c10a88010ffe1b1416488bb03420ea41a7885e85930b24165884685e3307c30783510692188431d835b0c4245dc8b986410ffe132c2cc862f18b5068610a83a911760d340d04277856a080c186827705e20c1c1a9835b919236221a9c62122ee45cc3208d21100216643948be519c90c1e15a830d05e210cc310821502520d4c2b2835b060e345a1adcaf10866184431083011b122324465917710ce190412382290a7e08aa1a9c2b5061a0bc421986110c4208540948a5b1192232c6a8917710ce05b40b38641048e08ac44486eb00690bc60528cc9086618840e880a51a7a02de37580b684ef10cc308862104ee0bc431d83d9031a248c433933504510c3660f838b18bd0ad60ae80a5056a15f460782130866323430f8c71066631fc183c911058e23244658d51117645cc44d836b1002139c2ea411d996a047463f42b582ba1992131c0a51919080e2e5815d0406153c13185a10c3e18ec490892322e6219c15a8ca328f61ca46258439051e02fcb2588570a650ad60528d2a84c7172c15a82630c1e10bc93b426382ba12740ae8262856b172c0ae830d0c421d6c1a442038b960294183857d0c7e248c4338203056a16841a9828f017e3364134836886a7029460d857d06ca400a15ac5cb0c7e24b44698d888407172c05283070c7e248c43383530b4230cc6639621017e331c2be90b102960d941b487d30ede080c15a93d886a7172c0ae830d1b820d260528c36861b127413143078aca18d440690b085a30fecaab845705c200ba14dc845002908d62ab86110d9108061ee924e834b005c0bc8047040105868c781ad07f60a6c2fc817913fa08d201cd0210072069436a83068073116c34a920702e600e4300816082bb0fbc0ae429ba31e06b4186415d82ba0a6c7448251002a10e4168861f05ba3364a6394c310ca153c2a99173015e357a16ec61f0c221f243e0881108ce158c464965122e6154c0578ce085a30574128801508720a6c744821301c62d5c5a58b7512220b1c27e88cb112e2db41a484592a190a6e0ae80e30536) (ReplayFast.packedGroup 6 0x4720d0c2870341076600b80dc836b110414c41a9801a0ce40068335035106c606a877481d703ac10540dd8b1203720d4c00d22d6312c2478c5e834f0d2c10041a18f4a096a077c84501dd01762e5805c8313000417a417186720d92059ce21016500662238018828b0b7c00640df83a2037a041c363010501161b18044801f0d8c00740d581aa0b5209cc6270ab1033610e88ee804b087c01240a38d6a08ac066404fa6ea1522017c3bb230a00ba006c00d014a013c6648139028a307c2238403100e424ca0c80a2828b013c0528cc9028a2d2c09c815d18e2158c0068403100e0cc4660865510e633bc51d4139809e05746388145169618840528cc9001a33a42ab860f06e618f421d88911242248c493870d109e100c0b88c1f088e471c05f953b027202440d4855f19c105c6664917d08761fcc4338b4b14da37ac11480c70182059c1b79177042a548c0f588ba828b003419d800d28be013c60f81450b960034201804f19d205746388621014a332421d860f0b460c7c1da8deb19c202fc2b2855106d20dc48434145801a013c0ae8c7119d204a453682e7065e3302051c3dd19a501b60108d3c809f0034052806d088e028c0a2804f100e0cc4a0c953b20d6095c30780b70a9e154c1348d332bc21be40ec404f81460514006806d0c3e111c201804f0c1e008457880b70c3240848e380db0aa608dc6bb81730bd621541dd80ed006e0834b0d81b11aad0516006806d088e100c0ae80a5191a051440394192a761ce464c4145801a01b40ae80a5191a028c2238cb50aae0f0c3768269195254ec0d040a382ba0034036861f088e100c02780a5167e2d9430780a31706201ca0c953b0e722db2051c437088e1c4c35a83a10ea6261c4c68b570e5245cc44f84530ffe1e6c13485f105d602fc16291c50466273c2fc817302f20a0416894de80db013c006815d014a01b40518621028a05c4a6394c310ca154c8bb8655282a1e34aa683311a1505c60a2860f087e28844038403016e154c62981a72a2105163108279298e16fca62818910ca0ad425c8d808147183c60780a3298e5054433878d1246553430f863d0aa632a2036c60f08062cfc0a28b83100e06d42f281f72c8e1e34036817083ef18844c3898f22ee45cc4638408836b05145b284370c1e00dc5c1862108060b2c5bc8171034f1adc3c6879b03690516310860f03fa1ad45bc8987131e231c31d82b5028906862af905c831316fc0fb94c28147303c0518cb482ff40848e380db10a9051625c8036817b09a437690608147187c2df404f801a0cec006945f0342013c0bf800d0252029420180bd0c1e028c0a28d5704d20f7482b837d24324fe4b0c4145886e1c4c35a831f074209dc3f640a398be0e841978c2a809f09340bf8437014600340ae80a5009e183c31085cb048605146b981fd1b0105162e682491aed013e2e5840318b6317c2e686b518a6261c050814503be45dc106818d034e0624027824101ea18da121c0a10c42100c0a281df041a058c0c681a70312013c114886510ce45dc49182430c7a03d43e6424d82ba176c4c39173196a003465895eb02dd05fe0ae80a5191a09340bf8d3c849b02940ae80a3191a34e469e82498d6a08ae15a89868147003419d80a2839f1884326863a836b1f443f940a3801a517c05140bd8bca100c39081b50f621144719809b05c247da051c0bd039e179400684030492028c052822a84930cbc006422b84d24f849fc905e817b073c006860f014a02f421f832f14de01fc1d08c3d0646349a05ec00d02ba02942ed898722e60cbc05e420b880657fa0e7c00d067606840e784370c42183c31d892322fa1ad43f987f51b021e4405a41cf8342188430780a50c76248c8be86b51a790686006815d0c3e176c4c39173196a51240b7c32f18fd051620181df0bd60284356820d02ae073a07cd4b90b323c6205bc62100421ff42ac40998c3e2b72021c4310023244493b82b511910036008800d19b10046008815d0086003430f809916ea02dc307863d0aa603de1528d5e8023010c01b8011001a0264052815d00862dd405b861f1946186431a860f04aa18f431d83fb0ac6154c2e58d5f0d960a0c15a89870cae1e3448e80f70f36556c68240f78df20fec48e82610e824aa412440b796ea1d1c30f8921124645dc8b98ca3042a500ca9183151dde51ec07a80f70e521b140a2860f1186166cab8803681330264006861f004235aa04cc15d001a187c0218b3d014a2d8421b8b77117207f435a87130a9e2dcc4c382fd049a45dc8b9820a807f123c667400d82ba003401f8c710c4210d4705821508ce232436b8481034100fe00680431695003604c80b703a200fc0358715042a10c452d88c90dae5184310802122ee091c07c864122e6382c690880b04fe1df4006403f8132296c46491770c8219a401f40b78086183c04c843121ae02dc5c14099813205740b7861f004210a465a8553038f0a94654416f82de0264021815d0c6a00dc3b485530c1e32a42f5830f106a340464c879b0f1a169a0b7c15d04c50266021815d167d02568108b63139e05cc0174043802229f42098d7b02e640840738565288a05bc1dd82b08023057400880950132328c07a80a50086184410980a52a4621cc8bb886722fa377c6958cd92bb61ebc3fa4099989602561158095038e))) (q (ReplayFast.packedGroup 6 0xac38587f522fa3a1413a8d66808b000c07c8bfa801f34e4583886522e651f46c0400b8016003c63f400b801e011400580fd02b2117c607819708da085c59f861f18e221fc0e34197801e03f4041800b181e056e5d289a71919056607e80830016003c0228747032e187c0da815908da00dc278815a82b3183c0ac9169004d06d65858b391a462cf20cbc00b001e303a0adc611298a13b463641599742269c64440fd8016003c022800d08da05143a38b3f066e303c65180278426187448888350eb61b1c465879d0f42164472a94d50e62009a005c21b02f2186400580370c1e003c02282a50d160562005c60f0b1e003c07e8179008a3d44041861f0c6a2e940cb85cf0b7637e4491892d0f3645f446989111946201c0058c69190e10fcb23856307f21e342b486768017003c0418ba50b1e0114638856319de002a0acc563048903f60078b3e80b306ec5954027a2fa219c2208deb2322547444481b4801f011407e8059004e01fc0078c2b0b16341419b800d030a2f140b588072055009e02c80fd0c1e1884022865501f62d643fe88790aa62674400872902b6020c0c28249006e090c0138241100e40ac7ff81e102b1092632a887310ce183c6e48b93004e531c5f38337176d056e3078b590ffa154c2e5800d08da0cdc0ad41b581821a6414f415b804e586c07d8f190f361954439917d1896351c6af91910df20fec338405981fa183c0228b2f00b2020c58c8b650ac6269c583854516fd016659789bb03a20034236961b16da0fec19b8b750022016474289ad036a2de43c6958e81fb01143a380fd02b6183c0bc8bc5151237247a8803719820a9409c85531a15056e02280fd0c32086c310865510f22674400872902f2056c01b860f0ffa153c122c62f0992599c2524243aaa62fba120c82d1abd056e07d8f190f36195443c899d1c9a183c0138b591b922f9c2e585e309d62f7207ec04502f23d4407e8b7f0c1e056c0cdc2a5297903f6006860f1b922c62022c045196a03f4022860f147e31fa07ecb3f008b0904007804501fa066c085865510f22674439961b014a11246ab80270c0e0adc14a8c5e83372e0c07ec241001e25d405282df008a003c085862128921cbc4cb899d2a0221e40c6819b2a4603f44dd860f052e123c34b85cb16ea125c59742418482345c1208243048a11b401b85570c42183c31e892310ce09240a9862100fe183c53c8d050473111c30c85570c7a24849028729145e03d431784b9293e12242a082388493003403f8b070b7e2eb2122c2430aae090403f86210c1e10ec448863d0e22248415a80b48483183c12187fd0a9e2d6432a8879133a51ec398873301f63c64af6887322fa188412084bf048a02bc6c042458b9e2fea120c145001a11b43ce8d3d15e210ec120424396ae2d94121860f17061884a24899d10f2091c4be82970a9e172c07a846d001a2dfc2d794bc848703e45c140118876183c00840f98c1e10ec310821528921cbc4be8297132e26644ce95010ea616642cb859322fa222407c87110e1a1d3c47b87f301fa14643c7882305161b42120c7f30fea1e4441884a280d71884001812913b62f5c30790d700d60864385802b171908ee3218c14846f18745db802117f508ce30783e92c3e16ea0c7c02119b1007600e800c82f345ac006413783e211e206cc46d001901c60c78b10803b04dc0b984a700e2007406c41378e5a0a8c20c844d046604dc11b40718c6605e40b984a704ca01c211cc0ed04710696a66881f035e0692005c269011a3d8405590790aea002a115d279280208ea0e0c1c107f203bc96c422990d2218c2b94201a2d62d1a0f5c3dd04dd076608b8b6e83770fa41564181800605c400a8181037637f45e741bb800605c400a8181006a06a62478bd683030cac0524171827e000c6fe814f97ce16e439480031caa2e4a01ac035029e05c430780df1b9232320b8c29b029f10ec01a860f0b9e187431d892322fa1fd4385802b0c1e00d44d3814f1b92303a0a7cdfd0c1e00d42e7861d0c7624b446989a70283193c625411d90f6578a01ac33b006900ee109899722e61aea01ac003021600ec5e784170666000c085803b171a18445e785a9067200d201dc00317ce105c01d410d8c1e187416c40ff80062e9201dc0030c1e00ec19c80ff0087010c5db40ff80062e1c0dd8b9a80cf39545c5403b867200ec001810b02e209a483587650b71018e0018bc48077000c5d9830f0d1d00d60858043175d000e0068335001a0cac001811d0352003406a833900760434310861103a21104033863d0c7600d4432888b130e34146b5961723225474a24872f0e1a1d3c4cb95011ace2b0407c8063028100ee00683390006047431081a90c220514094803b0c7a35ac2a88d5e8077110431082131242248c8bb88671a0a585c6f5803b0dae0914164824680cf11041098921124645dc8b986d710ce45f4a9183151dde51ec68296171bd64644a8e80fd01fe053c3be86c50e6200ec34c8180806b45cc25c82b528f635bc3978d06800704740d484330c42184410981450252392c320824700ce3544233814f1192232c36b886704321a5c8a58003006904360ec810c80b318442e687570c2e016208ec0e3023a328a031c213291a0dbc1bb8897057a0b0c166806305161de208ec1a901c6003419583390446) (q (ReplayFast.packedGroup 6 0x2c00a80f70b721ca421d89291a0903de5aa9429164903d6007800b002a269c61540c180160e8c09f83430016009c1d1861f001e00542e7860f0cfe341203fc00f16ad019e2e782ac804f187c005800f004e019c6fe80c101ea01fc23640f582ba2eb45e585bf171501fe013800f0116019c060861f001601fc2ab863d124245cc72680d92bee33f206cc00f178903060058dfd08aa18cc0078015161e00ecafb920716a60f745654067804e030403340c782ba2eb45c587c91781030603f80af801e022c00580151a0a020e30f8a7880ff003c68b4067804e003c005803d16ba123c5aa403d802a000c2dc8bc10e52019a01dc00f01b22c3a013c00f001600745e583a3001e002c00e813f161e155c2148bc0801f00ec007803d0ac6002c1d180270252187c00a80830b9e174c236803700fe084c583843910ca45cc0578ce103820b1ca058d4a80ff174c03f40838076003c01e800b0746183c2b18633004e04a430f80150c76480c491872910ce45f4a57806f160e03d40908083006e554c62985530385020e307858f08761fd438588070df900f6005800f00760e8c0138015007a183c30f81270b9e160c51f863d18be35dc6c0854f05662c1a01ec00b001e00ec1d180151242248c8b9886710522c1c62f403b801e009c094803b0016005401e860f087601642c185bb006e11b407b82dd00ff0a94629405992460164496403d801e009c094803b0c3e002c00a803d024e173c1a1403d9242248c496917310ce234c4148b070c9e314201dc00f0076009c2c181290016005401e860f0b7600dc03587291016267c469864f01ed01ae2b18633043a4c2c25a8062807b003c013812903a2002c00a803d0b96173c01b806b0abe11ec6f782110d9612a43f487450db6046c341406b8c3e59f410184be807b187c7c3803b80763d4401e406380de158c30c84c90a8212cc30580ed0b0e101a01ec94f004d00ee490917300160054007892d11a6193c01d4027801e074430f800b002a009c2b1803d074637f4307806316fe2cbc583886510ce45cc49188010c761ca46f794bc80c7002c007803d074637f400a89a7165d00f6007800b002a01ac01e85b90e52202c4cb899f00b3219c4698b07028100f60358027001e074430f800b002a0d8c02c8037030a24cc031902b007a52f202cc9a70b9e0162035c027001e074430f800b002a04fc03580370336018a035c00b001e005430f813f0b9e018e0dd8b74804f003c0058015004e0e8c6fe8b2f160e21948b988291705009e007800b002a009c3088b07285221948b9803b905235aa013c0270016003c30f8015007616e4394880b133e234c0a0403b9656080c59940278c3e002c00a813f1706080c5ba400f80fe01ac0318129004e187c0058015001e00ec2368037054a2edc43f8bee8077201c30f8337176e531401d94150b96178c28187fe801f01ac0078b9280ff01ac031800f172618443f2406b8016009c00695f70102018c00a8403066e183c51f92351aad018e013800b1bfa2c64013800b1bfa57dc005802701020054201923516d9009e007861f00160054031806b00fe10bc3758d89119245cc40087290852154c30781291726090c8b48027006d01fe5f3806b80c604a4007861f001600540a2800d08da183c51f806b1b1234046cf883511921e3c3c887a122e6009c4008731258e2514510881480d7003c031860f147e002c00a8129001a11b421d81450c3e35ac6258ac1042601fc31e806b132e266c8b9886722fa2294aed8deb2c2e1fcc3fa8897018e030409681670f1e1e441678717128a20544078733033d01ae31988010ffe3934394879b1a8e01bc8fc806a80ff10ec490892322e645f440087ff0fe61fd439987310f3a1e4428b406b835a4dca031c00f00160054031814f001e2c64031c04500060034236800b002a0c3c30f843b0dd6183c3198b8313762cbc5b68e55230e185c22c81ad07f61ca439987310ffe18f43ab835f00de38943ce855b16f212ac480868d044901160018b74801f002c1d1800b001e183c51f801d02522fec7a8833c801f002c00e813f1631002e0078c7f008a003c00580030106018c646860f0c3e303c09a815b10ca219c6589173124620a431d84f11969018e646945f0c1e04dc6514045801e03fc005400f8016003c2b2860f00c6372403f843b1a2609d4433917d1e1a1fd40f88c2a801f002c0018083008a01ac2b286210c1e372400780f91a7218bc29089210afe18ea07cc223000606142b286210c1e37240ea84410c6a2c1c0b5886729ea073c13a819303ba0dd46a983f92045003e3078dc9001e09d44338f0d2c2e34f4397829703ae5402035c003010601ac5e880350aca08540018bf704ea18bc29095db2cb60ce45db406b8c1e000c5fd83a1091e2edc19a8be6808b002c0018083008a01ac07c860f1b92188462d862f054a1484629892110d903e62be860f28be00ac7a8870b01f249fc3fa8e851a5503e63078dc9087611e43fa817b1acd01ae00580450006020c0358c370c1e3724a2f80f9086a34aa035c43b0c1e372407c8c5f18b61cbc4be82972a0215442e5818d0326314c7298c42808b000c0418045006a01ac0018083171a517c20b8bce80d7000c21d80fc808b01140018b8d00d6517c5e74045800610ec02280fd972603e62b2860f28be) (ReplayFast.packedGroup 6 0xac2368037008a0a9403385d318a5019e0088b92808b004413c8c1e80570044057402780222cba006c00d00420054013800b001a0cb4022800f001600ac187858b046a355caa38cb480571844007861d001635ac03385570c7a248415a802a808b00340058329001a002c022848f065a2e0a013c00d0022002c3078b2f004e00440058083065a317a05bc5cf176e2fec2df8b18816b316c057c5cf172502662e7818080cf003c6a380451ad601663d285572d0500fe58c87c9176d006633a8c52802b0054094800b0602187c00c82130c2210e431d89211246219c583828f1ac205b40b38029007e37f407f403f80160c0409482130c2210e4490892310ce0a3c6b0816d02ce00a4583800302e2185c5d04029a2ee088200cc00b002a0cbc30f80150006183c00c803f0c750086194800a802b002c30780150c3e18ec4908923125a45cc43388d3005200845838e4d17ba0034a46922b0652351a01fc01100b22e3a00ac0110c1e002c30f863b124624b443388d300522c1c6b080151266523495d922b007b2edc1948be6802b183c30f863b0052005430b860f0c3e18ec4918029004210e48be800b05fa464434c80b50057551c65140298022183c01480190c3e002c6258b2f0652307c19882788053183c014842f07ce0262014c00d0022002c013c32918950086236800f0022184431d892310ce2c1c6b08933298a2eda00cc42f002202641f486a6802b002c194800c8023006400a801101be002c01085cf0ba634e433a8d3280430064a2f801101be00548b5927f0c1e536400c945f002a004406f8d2a803300f4008801501be323400580110032183c6e480268033005400880df004245ac00c803f0c3e01b2010c0190052004406f80150032187c649802122d631a2014c60f002a004406f8dc908da00dc0148d3d0c3e183c11c40299a6216dc66340198022037c5b28015801600a4422802900160ccc00a80110032183c0e883e9085e026428d85cf0f1200a600a842f00220fa400580290c3e578c39484f9002a187c00883e9085e578c394802908be037c0e8800b0c6a2034015845b0226092c53e8d7b2126055c20987f715de072a015c011002a00641198cb08053006400a842f00220fa430c821b0016187c32795e311961ca48be802b0052176c3188e37024a554c2a594b5091214da015c0110c3e00541f48067006d009e00e80368033005400883e9085e119410a88cb1112009a00ac01500160cc400c401d84361cfc00e4019802a517c30f8011005602bc2e783fd08da006405b8cb5004231c205bc01528be004405785cf08da0ff4015800b0ba6074405b8321097d02de307861f0aae008431e810319c102be00880150c3e183c31d892510c600ac30c939b02c615ca056c08d1ef9010e1f5905680570054a2f80110056173c1fe846d0032183c5c18b4b167e07dc35a402b802a517c005843b17060bf438983291695005600880150056010c043c1290b9e00dc0e8836c80770fac046803a80870054005832d005610ec0058cd90086211465140438c1e04a4005810d015a52e2015c01500562dd4008800b03a218d40ec8374807709a47be8f830fae3dfa015c43b05fa1c2c0158b74802b004430f8015025200ec2e7846d031e35aa01dc61f08760bf438580150252004406f81d1001635ac0108cd908da113416980f110320bfc71e8d4700aa000422b81bc802b004400a8b7503a2002c31a804306e9005621d82fd0e1600ac21d82fd16ee1c4c100401182f2042c5e8808702f200ec094821b001602dc057860f065a03042a78011006e1cfc87c862f0029030630f863d093e24b43488bb0816f021c0bc803b0252002c1cd80af0c1e07fc00880370f6202dc4228ba4816f154c307842f0c3e002c1808e8513d61fcc7c380070f1e175c48689730f4e199c2404011810e002c008884502f22e92008c011015f021c005833102f22f9a043c179010e123c5fd408b821606a2043c03b02f245ac094800b010e155c2a98bf5046e0c8401b4087807605e430f916b010e04a404589ff177a183c05b8bab003208dc01b408b807605e430f916b00422eda043cbed00422eca031c251173d00f6128800a8077002c01d8003007a018c30c80e7043609442b281171c522e9c5f283050f6d018e031803d0076000c085800b0c1e123c01581170e160ccc5eb8bff085e1b3c5f240638076517c0018be6808719d4b3e403d8076000c0c08ba500761864001945f0c1e2f9c7528042807705e458c402781ae002a00ec62f2ae200560918062801f0034001846c8017003c0058015004e007401d81d1007a021c6fe80370116187c0578b0710ce248c149863a815f00740078c2a810f00ec00e800f001600540458d05285230aa01ec03b003a03d201dc00f0016021c01d8dfd08da05745e2403b803a003c005803b025211b4063403b803a003c005803d0075021e01380d9001a0cdc00e861d004e002c007801518563414187918719fa1ffc03fc1ad07f61e6c07783d2803b002c03f83a3004e007409f800f002a183c682842f07d202642e78789098101fe005801d01b1009e005861f004e03040578dfd00fe003c0058015011603d423680871246219c5838152810f003c043863c80ff002c0578dfd00fd02be060800f01ee02bc68b40f78182003c04580270c3e)))) (q (q (ReplayFast.packedGroup 6 0x1b9c2b280e902ae1bcc6f141578802489a001c0032761054e001848c829f000ca974145800609aa0a0c0030bb104e60018ba8826f000c5dd412d80062dc2093c003198904960018bc88247000c5c24121800635fa08fc003188d044e0018d24821b000c6a7410b80063522081c003196503fe0018bf881fb000c67540f9800632da07bc003182503d60018c9c81df000c64840ed80062faa073c0031ae1037e0018ccc81b3000c5b340d7800634ea063c0031a5d030600189f68173000c5fe40b780062f8205ac003180102be0018b96814b000c5f940a380062d3204ec00319ad02660018c74812b000c66e408f8006313a045c00318ad021e0018a2c8107000c61d407180062cc2036c0031639019e0018c2e80c7000c684405780ae1d9a02ec0031a2901660018d828013000c004404b8006335c3d28cea808b000c62e4041800635d201fc625043100f60748de6804f18544e9401d803a008401b85e50ff1007601080370bca069400186190ba2158c0108037054a18bc2f2821b003a0914244802724aa15042c382ab0dea38a407684b50c7100e626d805d0072135c269913a8073137c18940358006206a014c6290581009e0018d631a1e192c6564021a0ce26140018d3b001a008422983b30006009c0108029005618648e3939b017e058c01794590e26360a017c0031aa900ae0018ce6805300341948020804f0034010844708a6163c19493f507ee54ec01382690c32471c81080db27360b440b987bd0f761e1c2068661005e486c7bd84892b2e1a8421083270a7a08c2013c0030652339a010c0030042007c21d800d0072009c1718c9c804f000c00f8021087618940cc8d548043000c0068161003e32cc3128d8911920fec22b91730ffe1e6c170955701da0252006c985001900660018040801b000c00690671a7500361f7800d28b6000c00c8cb2801b006463f800d0032244446491732bd632d200cc9850006345400680190c4a10ec7054019930a0042006c01928b6003200cc003001a007c2238807283232cc00880031a2a03ec00c8d54801f000c007401f800635a200cc215087606741a587a527e251c4439887710ea225c45288b50606047a006c985000632cc0018d15002203ec312916b0019005600185d08023000c5c0400f84d2335a006c0031b06007c673400b83f2000e0058251001a0294005832d001a042c00180190022003c59f82351969003e00c800d014a042c005832900060054307800f167a325402c8ca68023006400680a50216002c19480110006183c007861d18162c8421a823a80330034052810b00160ca400a800f2c36355c2478254802b002c00680a505a60ca42248635101a3a5c74c8538801b008400683310015003600a800b0032027400a8021006a003469c40198016008400a800d0006006401a81d9191e2f4c0ea8d2c804300540108dfd003211040138021002a00342dc872903c634aa010c00d191a00ac010800d00160ca469e8019088218441098015025200340058301063e168c0b481651bd600a44c386b5199100ae30f80210032184400a8003001a002c5eb8b9f08820ca415486b5175d008600680270042324c2478c88804f003400a8003004d008600c8611002a000c006800b03aa372469686752cfa023a00ac00b002a211401e803f0c3e008443f802b08be01140258217002a0034005806302ee322a031c03d0c3e00fc01094c30a9e531c433802b08be01140258275042d0086010800d1991012e01f861f009600f43088021002a00346e485cf298a019a025c045001a2f4201fc021002a002c3a3800d00220c045068c19009604e401f404b801a00440258c39164e005400585530e7e554c61a404b801a004400a8045171a183c0058dc9007f21146034021804200ae0228015001a187c00c803f0056012c036800d0016331ca6294c710fe21142b185cf10ca0974644402b80320114015403f803211043088213008a00342368071007e018c2e78dad03c637e417e892112461bfc3d0879d0dae45f441e919080c7162c0068063001501c62368019008a00340388b610b9e0fb44b2406d8b161f24033c29b18d1012e5e787c9175d011600a800b066200543a3800f028a0034363803f801a34aa01ec00d16c900ae006807116c2075405c8b38802b0034005861f00322d9400a806d06523322013c08b179d00660068011186d00565b28d2b046a34f2006c00d00160ccc00c8027160e219c49180150c220034001800b0056187c31e854f0cea09d404e851a80572c1c2e784390c22000c31a8d811a46168c1ba8dfd1961009e00c800d0006002c5fd861f004e2fdc2b281170cea43e45f7872903fa395401e4027801a000c00c8129002a002c04c8ba50146123c01e4019802a003401385d30006004400580190169009e006800300cd003600a800d004e00ac01f8037008a00fc236861f0016012c6918331010d012e5db887f0e7e090a022c015001a009c015803f006e11b4308861f0016012c5838867124618f42a7855704ea12fcb1a8cb4807f163c2e780450106002c31a803f06620dd2041c32d0015011630f80b70b9e163c005863517f608d419483748057009c00a800d001600ac23680451632348c0f6404596322c1c43789912a3a2d2c3898b828057173c58c40278c3e003400a8011004e) (q (ReplayFast.packedGroup 6 0x401780698306379c3eb82f90fa60642032c28720da013e3eb9080807f000401f804f0bba0002027ce030836103c1958dfb01aa0ce4004804f037e06e411780e104e61ddc17f404f800200fe08a86330aca03a42a3854b029601e427a935c80031fe4000813d02860224038833906560cd416f8129003600fc11e83ab1bf605049cc880d031a013c7ea90811ffe11a403480b1119a0404431884103ce20e4068404fa732018c990810a807f00fc19a801e807f01c40008149028604f4004801b249623248b9803f009e01e409084a921f202a402685310e4a1eb2027c5470a9218bc394947b01f100fe92588c922ee3824081401b8012112409e814900e20ce4195833505be04a406080ed024a45ac057804f2472006c10880b900ca00fc09c4065886a0eac3f880b6803702bc05a8009027a050c0a480a50dda006c076843508ce41dc46582870c0e02da027c0c1025216e42a581390c36086200dc01b21f2013a00dc23f269e14c2000c07106560cd403280010ff21594074916b015e03b40a586130222367c385937b1c0216ac03b801a80031fe40004077a3f2265492940018146000405e806500e20ce41958335010a0e141c4880d00ee05541e087da80ef20341fa940700ed02164068085071a2aec05091f50115028e0fa80bc8117203424240018146073405e844906560cd4045800105ee0bcc139837b0aca052c08a81b1043e10ac1de845c81171594038832b017e19641fa95e1011502fe224807107ea1f2c1cb841906b2380c55b81f3038a12d498a40bd80e20cd4004942d073217fc0c281cd014610141dc83bd077e062400d406580ca1fe400440658ff2019200dc01b15550196038833906560cd4074806480eb0fd48028abb02cd01962b5814b022a01d4088806507ea01f640684fa80cb019403a814123ae01f41c2801a80fb40dc0a7963d020e1cf2032c075017a073409c80ed024a055c032807c817b01d41fa880d0115028e41b80a303a6078481e40a39eda075c7ae408ba0563de485c908103c2049403ec287016d01de1c287c480eb47e45bd851480e3025c3fc85e9012d01b647a806d09a612ec7d2406d9f3a131c89840438b12061a019c033183e07d48c94033886a00cc021806d0d460262036c46700bf0fd41ab88c905ca232a021c05f01fa138c639403399d200cc021803700bf244441a88cb14c2012a021c04300be1a8c07e405f886a188c3758cbf024e39344cb886722fa37aca8e80bf0e161eca021d40901fa012c41a40338756464a00bc02b002e33a46388c1f100a2424313816b0bba33940ca94f4802f00ac316801719d2172c4ee4017983e005c6918033008615b46744043901218b48d1403380fa337a00bcc1f002e00cc6fe80a2806705ac1149616802f02546918c1e8017017401983290056006406b833100b20cc4021800b002e0514134905707ba0ca403880770ee611c419784530e2649b4831815d02c201d403680f700be036482e855f01163c1405e40d9817e04c42aa93511ec2022c04f828080bf418c7e182ed0a46226444e905d22ee45cc02f888d2a4651ec142812f0e9a0afa03bc0b524da02ba038c0ff00e200ba03ad4cf035a59bc18e835d0f7a0464a85820c80e30cbc0108619006e4e6c0b984d5081901468d080448087114c194832f0662005c005814508e2014400c825101de00d40214051811a051411e80711b360142038c14503a2023411e807100ea0364055947900ee1eec27b85090b8a0634a8087291ea501de0e880ab028a036411e8191062201dc87b88d924e64a341e283cb09520134243842b0c0a245411340d98fa61784055927c80eb006411e808d03a2051401b819500ea1f4c0c8927d06360c6405585070ec501d60e8807505b649c49b381cc80eb07447ae816524e501c60e8821b00a24b0c03b807900ea06443dd87d307a617140a7895b006d01460e88d9d24fa2aac7b287d323c201441e28f5c80db087c56983c705c100ce02e832f0021002e198847307fe002a00bc331065e0ca40b8847308de0514091845307fe028c21f80330002099c13d827d2a76036400b867300e20fe42018361025a01b421588b102b505c6198832902e20164389802a82e30ca40b8921927f251ac7b8908d057242ea091c0a30e26048a0b8c32f02db0064008405580aa059e55591f524f9059678a934a80530084014803680c3158431584ef00c2152a0b0c66f1d41057608f8de50259056e1a5816b2c7d056609c815781da41b40a0806580ca2442071c02f00ba0a1c2e440a1a182424c15c8f7881370bec473825e812f03a42b280d50012025c0be8175084a06c40a540978012100400480a101c6055c2248335065603a42b280d506f205640a589810a8e025c04d860303f5056600480a101c6055c2248111027a08140ac82f92bae58320acc00906f2159422480e90a621ea40ef893082af1124074856506ae0fcc1c782f904e63804993813d282606c205dc4352875028605082f902ad028605d8009089203a42b280d50142052c0ac811126321b9c38081aa8143028404b809b027a10941c187011fba466499e838e82b30ce4765832b066a47e4406815481770024074856501aa150c0a580a1012e109405d935c82af055c2b280e901aa14c490885470296109422280bb0011055e08880d50012) (ReplayFast.packedGroup 6 0x7c833804e806702cc02f80a700b200cc0a080b48167002c0538059000202c202fc0a700b2000402f800b016300cc01581030742517c03e405f80be0022027c04f0055029e004833b0172017e05383ab003e10d4233804500be040a053c009000202cc053801f01fe01741f680b08173000419d805d017200bc3f8812081730cec00f40b581fe02c600f81031bd20482053c4590d261a6c2fc920722fe06dc09d80a681532aaca03927c80831bb402040a589b20102048c0910081028e269804081431344020409f899a010204dc4c70081025626280408127130c020408f89be0102045c3ed2b910036180800c803b04a400e4085887e033a041c613094101f630980448047008c53740198032035a00dc5110036010203bc0410156024a03ac099087e0b1c223836300ea01642e380f5006a54eca8195771132395ca054075813201d4163800a80eb1c4c21f9503126e227c4c687f50bde1a04005406d810609a490c83012732018c86c406b80160c046d9803f0ac60d02020c06d0082202403540718e9255da036c06d1abd01be40283f51f29019e03388c880db01bc020806d00e101be0378ca880e31a8c629406f8ca60102036c15f008101ae0c1804080d30f9468f400381fe000c06b40558032035c1f4842f0252193c6f488c90ff600da01fc097002200fc19b8059001657b4081403fabee0ca4034847301021aa401f96190fa6083c0098054807f025c035833700b2002c744803700221aa404f806d02a600fc089406d88aa18cc903818d2bee01a404b8e89006e00444038059001601bc1ee810d0dda01b2037c06d0dda0684086406d8e5e069caf595fd021901ae04b816c807f1554376803e80d301a404b801080d30cdc0a2402d85de00b2033d173005b39340164063823e0a1c033405d886a10fc04a402d805a00da007c00f0225005e00b80de80b710fc136871505d5012630a8646808f016c2b180490c320a94318821d091201ac2a0860b0e6e1cec2c3822d044a011c0c5405b80920e8c00a806880935344038806300d20124128814500ba00bc239806c8093012419b80628093018c22a8631240e01242b18071005a18c40dc806f00ea151c132805300b614b203ac0690252018c038802d00ea08742da925500b7183402d406f80923774306802d00e2016e07f80450056364c017404980d204a403180750c62087403b858724aa1494295806f00921d74ab8404989520124016806308aa01a4318811b240e0614094822f28d6016a037c75d00dd01d631887e700ea01de38f85bd045901d62fe84550c623774b2e805324d645fa038c04901ad01b6ae2923480d3004409f80111bfa018e00f8049005a014606b80ff1a460112024c16d000201240b6803300b2211402e404982da043c6fe801f086a045470b8363005a0144024806300d204dc05b85b92cda1ca47084069886a00cc48888c9119645cc45d886722fa1b34034811f10f63842034c2592c2e37aca8e919102a205a434c877f00d202741aa870f0cd901a612c8e110e6220541488945018a4b1a024c16d022a385c16380490139018e0b68dfd003e244446488a1256216e2028c435042617d4036811f07c60472024c16d1bfa007c21a8115136a232445988a106020a1c1f086311bf6063419f8571075a102cac6830a808f1264ae54039886600e2016d4cd005a06bc2f2820d0412012408d831701ba0e1c0d28803115d00e65508466805b06bc2f288030072244c2ef802c80731efc2f281af299a00e4a1286590bf614ec2564039900600b6ad38e89068a17940d284011006569c744833d0c6217940d788eb0136025ca6694cb02361064207841b008e025c15288af299a532c20c86310bca06bc475809b0e3a014429d8543005a1bd43e187cf0f160b5a016c71d299a0a94a65841f0bca06bc318877b005a01042fd803903460332028d4cb083e533431885e5035e23ac04d95ef095a59943e187b90bf60b5c06681a30d71011e10394890776440c02382fe807f39343978992806737f40198009007e07d4047403f806637f40008095087e094403191a1130e0eac1d2810a806701440f4803f001200043a3803280a300040048069075601c421a8075023e0e944c3805080eb07d4004407183ea307a036c1f5015d01a6004825100d207d4033406984a200040f48126807f00fc004810f009f07a4022403f800200aa01ec2c709ba38fa013c6a524ea2f3a00dc06d11ea27145014001803615bc013804f0036000401f8071065601a4357803c80d3179c2ee849b0306004c16d87d70f7a0f4c8fc899507a1006e19a8339009e00241fa801b00fa006c0048449009e01c4195806901ca0bdc03a4069866a0ce4027832b003600241fa856502962dec40680a080370024027800106720cac19a8149027a006c1c083f5101a424c84083ed055e0a9c0738063218241ac397850b1cbe4322032c7d31ef5013e00080710656159407495e1009e18ac0c191d51bce1f5c3e9806905f23dea027c06506561594af0803f000201c419a8125016e0a1c027815880d3159409e8501009a487c054406586561594af080e9000201a403b83e506561594af0916b007e000419c8335010a01940334085803e0f94219846111922284459810300ba01640c982870b0a038c3a5907280ef0cac2b295e101d2))) (q (q (ReplayFast.packedGroup 6 0x9c01e92c1003e00ea01ec21d007500ce0009241003616c4370928f12c6369c91e8489006500ee00a81c8806b00f401a803b01363eca01ed1592292027c7d6403b812a00d201cc00f0066014c24d86730cde1dac2c64035a29e023c7d340038cb6000a019c049000500c63b38002805f13bc001402d8306000a015ce43000500a63228002804f177400140258c56000a010c8050005007e3168002803b158400140199012000a00bc615000500562f4800280231fe4001400f9bce000a006c5e70005002e0128026800b1eacb264003807a000c00a8005006a005401f800c800b0054005800500320114094800f006e016409a95b910c9003e0238033002a00ec02c4005802e003c0088129000a079200bc00f0bce38540074011801e04a4014400fa2d60032002c129000a00840468034800b00142f08090800b00141088090800b003c8e380db020a111c48d80051b220242007c00f088e246c08286ef025205b4021400fa38e036c223891b011203aa006c0010016003c7df4003825200340088019003e000c01580ff1a46005c0224003800605b4015801d018e044c0338910803b007c001802b005a00ba001c011003a011400f807d22d2000a015c02b0206007c03e8d9f0e16012a015c01f00220074019801100aa03fa001c0030055005e09f916b002d00961f68030802f0e8cb274009802e002405180a11f25005e88b8f91014a447a004cf8d011e4462000c0090306010400480390af61854000801723aa38a46f385dd0bce00948dc8161002612dc1e840178082002401c857b000204ec0a18e43009e018418d80170fae0192027c0090c5615ec09d8547028600e430a852d09d217743eb87d312c639ea020c0090c5615ec0c1876f0eca379c09d854a80731fe400440038082000c1d5816c8007011430980470756004401b8015000601fc41a4003808a000c01c40418082013c008809700a1013e08180150e46012e2b180450866119c46488cb10ce1af2020c00902d900f60048010807757b400540358dde03fa018c02724ea01a2010c021006d00962f3943e801f0cec007844f0021005e74d8a43028e46f2007c44f001b002c00682c7066e00aa006c017001e006419b833106760094afb800d066e00641b1800f004a57dc01a83f708a2005c21d800b20ae00c460f809901f6201ca0c8411054221241b388652c2d00c600c800f004a57dc00b843b001600f404380f701f610ec03882a12a460324061834f069a21cc43b889b114a016c17583090e1e0a22012c017001e00641b1833706620cec012800d006200d62b18cee80630cdc0058019001e005c21d83630662201c2018035006202a401e806c806b0a7435691888063182404e400d8016003401b83630c324e6c0b9840d0366111c115840300ea082c2f2817f01f641bc0358079201241740499006804b0cc41d18081004a084c0318e5c804b003c74480190876002c19b8025013a012c1a5946903d500961d18017003210ec0058331004a018c08f834b07ba502cb2d888b1132228c15d95770256167a012c0190876005c06582e91132502c0174017866e0064134802a801f005c30c939b066e005c223801906c6186411583a300160cc419d8163001e04dc09c80fb004a00d437c803109c20a3201ac3a302720854134800b058e10ec1ec848307f202da012c00b002e0e8c007813901f6006419b813704d2111c1b1861904560cc419d80ab012213847a7400f866e005c223801906c61864115833b006200944038035012211d4228800f07be3d9201ac09102c6111c1b18619045600ea012c33b002e0e8c00c8363066213843fb8031066e111c30c822b0016010401a847308d6471c48d840d24b201d42ba80fb1e9a37c47f480250cbe076c38c87071ff213fc296404187d6006201ac03501f63fd201ac0350159003e1b1800f07d601da01dc3a306c6002c1ec83f900ea03ec3958193001e3d8200bc807007600641b18269066e04dc3a380168077006421d836300160cdc19d803b19de41740208f611e2a4d2c001901e807b032c01e40418262023409b80af007b55dcaac92ba807700641b18337067615d405580911ec250040018f5a8067040c019944d0082328c21a803d167e040c027801d174a00cc0798cb10f0a32641f6808d0af2172c2f38d8b0156058c0378819191a33bc01d8c7080670104651803d167e040c027801d174a492c4649173119a218c1f6808d00ba31c4019870b103203c46cf816323aa17bc04581ef00ae159c3348cb0809f0104651804f181d0176020803d05be0d1a020c6ef020500f602e8cb5000231c4389803d1946017c6468437065e31fc39783d50ea200f4651805d196a040c2c08040807b0004638805d196a017c646843702061c4c01e8c7f0106118c05d88c90bde18ac2b7811722e619aa041c05f07ce323201ec713058e00f40998085132e17d4a24405f8106303c02f8ca3000231c402e8cb514ae05ba041c05f28be328a02fc04f03ea303a02ec33b1946040c40292810d46303a027c4350d3e040a019c47f0205008e36e893880130004004800b067602c402c4009806600240008023003e03fc02e83ed08c623248bb9173008e040c31382470f3251ea011c4010046034c084801f005600bc0818083008900ce05980a700b20024000805d0066) (ReplayFast.packedGroup 3 0x4284852808f1ed20134138802e801f40e481f80952075002e0068027002a258c0078423083a3b4c1e6800a801f009c006800f002650fc2448038801f009c0068017096e4d7433d866f00561c0c2f9400b801a16ac00a8e9d082a108c1c7800500163992002c0190059000e0138003004600cc95c80050fae00d2002c4890006008c0198005002e0094017807b007500160198001003e000c00a8489004600b4014802f001e00c403d9527064a0b6c2928459000a48f201dc053093653b4339814c800700cc0018ea3251e368c015923d002e17ca00fc027003e00cc00a8e6d287e003a00fc03300a6126c339923d0912)) (q (ReplayFast.packedGroup 2 0x284047909f088a3de2001c01d00021f5c3ec800d2162430404a90a88003007400087d300590006000800d004e000c003801b12c6002400284af1ef600846f18346800f001c03c8073005d001e00a800d000e00045844007802e14bc001c01d002a00040138037001a002c01687d30f7a000c003800f0b3a) (ReplayFast.packedGroup 0 0x11003a00043eb87d9001a009c00190b12182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42044 : (runProg 6 (evenMask 217) (s42044,get4 s42044 0) p42044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h31 h42 h62 h63 h64 h80 h84 h88 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s42044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7082,(R u1 Z3 1)⟩,⟨Z607,Z4123,Z607,Z607⟩,⟨(R u124 Z1455 124),Z5047,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),Z6152,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3495,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R Z933 u84 84),Z4354,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5229,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3690,(R Z7565 u64 64),(R Z322 u39 39)⟩,⟨Z1148,Z4680,Z1148,Z1148⟩,⟨Z1859,Z5527,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z6568 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,⟨Z1342,(R (R Z4884 u42 42) u106 106),Z1342,Z1342⟩,⟨Z2074,(R (R Z5839 u42 42) u106 106),Z2074,Z2074⟩,⟨(R u49 Z2908 49),Z6800,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3327,(R (R Z7189 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4161 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5096,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6210,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z185,Z3536,(R (R Z7453 u16 16) u80 80),Z185⟩,⟨(R Z985 u84 84),Z4448,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),Z5258,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3758,(R Z7711 u64 64),(R u103 Z344 103)⟩,⟨(R u88 Z1184 88),Z4751,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u102 Z1965 102),Z5588,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2773,Z6640,Z2773,Z2773⟩⟩,⟨⟨Z536,Z3958,Z536,Z536⟩,⟨Z1369,Z4926,Z1369,Z1369⟩,⟨Z2211,Z5976,Z2211,Z2211⟩,⟨(R u63 Z3016 63),Z6848,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R (R Z7302 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R (R Z745 u16 16) u31 31),Z4212,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5128,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6268,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3594,(R (R (R Z7478 u16 16) u64 64) u80 80),Z249⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z4525 u42 42) u106 106),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1822,(R (R Z5424 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3799,(R Z7765 u64 64),(R u88 Z389 88)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z4779,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R u103 Z2021 103),Z5639,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),Z6694,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z557,(R (R Z4024 u42 42) u106 106),Z557,Z557⟩,⟨Z1395,Z4968,Z1395,Z1395⟩,⟨Z2237,Z6016,Z2237,Z2237⟩,⟨(R u124 Z3086 124),Z6918,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R (R Z7405 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5178,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2493 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z285,Z3641,Z7524,Z285⟩,⟨Z1101,Z4576,Z1101,Z1101⟩,⟨Z1838,(R (R Z5466 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6524,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z3829,(R Z7851 u64 64),Z455⟩,⟨Z1304,Z4827,Z1304,Z1304⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5711,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2872,(R (R Z6779 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,⟨(R u20 Z1418 20),Z4997,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 Z2276 124),Z6078,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3102 124),(R Z6970 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3309 124),Z7088,(R u1 Z11 1)⟩,⟨(R Z614 u80 80),Z4135,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),Z5061,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6170,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z141,Z3506,(R (R Z7437 u16 16) u80 80),Z141⟩,⟨(R u20 Z942 20),(R (R Z4393 u42 42) u106 106),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5236,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2519 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,Z3719,(R Z7604 u64 64),Z328⟩,⟨(R (R Z1169 u24 24) u31 31),Z4696,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨(R Z2731 u101 101),Z6578,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z510 u106 106),Z3874,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1349,Z4906,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5930,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6812,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,(R (R Z7200 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),Z4165,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5103,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6222,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3559,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z992 20),Z4454,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1796 103),(R (R Z5270 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3762,(R Z7729 u64 64),Z353⟩,⟨(R u88 Z1229 88),Z4756,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u102 Z1969 102),Z5598,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2787,(R Z6652 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z542,Z3979,Z542,Z542⟩,⟨Z1376,Z4932,Z1376,Z1376⟩,⟨Z2219,Z5988,Z2219,Z2219⟩,⟨(R u124 Z3028 124),Z6856,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,Z7310,(R u65 Z63 65)⟩,⟨Z767,(R (R Z4225 u42 42) u106 106),Z767,Z767⟩,⟨(R u93 Z1531 93),Z5138,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,Z6278,Z2472,Z2472⟩⟩,⟨⟨Z259,Z3614,(R (R (R Z7485 u16 16) u64 64) u80 80),Z259⟩,⟨(R u29 Z1050 29),Z4532,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1826,(R (R Z5436 u42 42) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2588 49),(R Z6448 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3813,(R Z7775 u64 64),(R u88 Z398 88)⟩,⟨Z1254,Z4803,Z1254,Z1254⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5658,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2841,(R (R Z6716 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z561,Z4036,Z561,Z561⟩,⟨Z1403,Z4974,Z1403,Z1403⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨(R u124 Z3090 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R (R Z7409 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u20 Z894 20),Z4328,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5209,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3647,Z7529,(R u102 Z289 102)⟩,⟨(R Z1116 u24 24),(R (R Z4652 u42 42) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1846,(R (R Z5490 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨Z470,Z3843,Z470,Z470⟩,⟨Z1311,Z4834,Z1311,Z1311⟩,⟨(R u103 Z2062 103),(R (R Z5733 u42 42) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2877,(R (R Z6784 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4093 u42 42) u106 106),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1425,Z5006,Z1425,Z1425⟩,⟨(R u124 Z2287 124),(R Z6100 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R Z7094 u64 64),(R u1 Z18 1)⟩,⟨Z618,Z4139,Z618,Z618⟩,⟨(R u93 Z1485 93),Z5067,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6178,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3517,(R (R Z7442 u16 16) u80 80),(R u20 Z160 20)⟩,⟨Z953,Z4404,Z953,Z953⟩,⟨(R (R Z1737 u38 38) u42 42),Z5242,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2523 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3729,(R Z7622 u64 64),(R u103 Z333 103)⟩,⟨(R u88 Z1175 88),Z4738,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1867,Z5547,Z1867,Z1867⟩,⟨(R u62 Z2745 62),(R Z6600 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,⟨Z1355,Z4911,Z1355,Z1355⟩,⟨Z2192,Z5962,Z2192,Z2192⟩,⟨(R u62 Z2964 62),Z6831,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R Z7247 u64 64),Z35⟩,⟨Z715,Z4171,Z715,Z715⟩,⟨(R u29 Z1502 29),Z5111,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3568,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z999 20),(R (R Z4488 u42 42) u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,(R (R Z5292 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z6408,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3767,Z7735,Z366⟩,⟨(R u88 Z1236 88),Z4763,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5604,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u63 Z2802 63),Z6664,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,⟨(R Z1383 u31 31),Z4954,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R u124 Z3035 124),(R Z6868 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R Z7352 u64 64),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z4230,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z5144,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2482,Z6286,Z2482,Z2482⟩⟩,⟨⟨(R Z270 u38 38),Z3618,Z7490,(R Z270 u38 38)⟩,⟨Z1065,Z4540,Z1065,Z1065⟩,⟨Z1830,Z5443,Z1830,Z1830⟩,⟨Z2600,Z6504,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R Z7790 u64 64),(R u1 Z414 1)⟩,⟨(R u29 Z1266 29),Z4813,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2047,Z5668,Z2047,Z2047⟩,⟨(R (R Z2862 u24 24) u64 64),Z6735,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,⟨Z1409,(R (R Z4984 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2251,Z6036,Z2251,Z2251⟩,⟨(R u124 Z3094 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R (R Z7414 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z908,(R (R Z4343 u42 42) u106 106),Z908,Z908⟩,⟨(R u88 Z1647 88),(R (R Z5215 u42 42) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2507 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3654,(R Z7538 u64 64),(R u102 Z293 102)⟩,⟨(R Z1121 u24 24),(R (R Z4657 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,Z5509,Z1851,Z1851⟩,⟨(R u124 Z2659 124),Z6544,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z483 u42 42),Z3849,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1321,Z4844,Z1321,Z1321⟩,⟨(R u103 Z2066 103),Z5743,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u88 Z2882 88),(R (R Z6788 u16 16) u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z593,Z4097,Z593,Z593⟩,⟨Z1440,Z5015,Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R Z7136 u64 64),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4147,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z5089,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6192,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z176,Z3527,(R (R Z7446 u16 16) u80 80),Z176⟩,⟨Z979,Z4432,Z979,Z979⟩,⟨(R u102 Z1757 102),(R (R Z5251 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2527 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3735,Z7691,Z340⟩,⟨(R u88 Z1180 88),(R (R Z4744 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5572,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2763 102),Z6630,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z524,Z3883,Z524,Z524⟩,⟨Z1359,Z4917,Z1359,Z1359⟩,⟨Z2199,(R (R Z5969 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R Z2997 u106 106) u126 126),Z6840,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R (R Z7298 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),Z4176,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5121,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),Z6244,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R u20 Z1009 20),Z4494,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,Z5299,Z1818,Z1818⟩,⟨Z2574,Z6420,Z2574,Z2574⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3774,(R Z7747 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1243 88),Z4771,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2009 103),(R (R Z5632 u42 42) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2817,Z6676,Z2817,Z2817⟩⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,⟨Z1389,Z4960,Z1389,Z1389⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨(R u124 Z3082 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,(R (R Z7401 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4235,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5153,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2486 u80 80),(R (R Z6294 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z281,Z3633,(R Z7500 u64 64),Z281⟩,⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z5457 u42 42) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6512,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R Z7807 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z4820,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5693,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2867,(R (R Z6749 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z573,Z4065,Z573,Z573⟩,⟨Z1413,Z4991,Z1413,Z1413⟩,⟨(R Z2267 u60 60),Z6052,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3098 124),Z6952,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R (R Z7418 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z929,Z4349,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5223,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,Z3663,Z7555,Z305⟩,⟨(R u88 Z1134 88),Z4673,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1855,Z5516,Z1855,Z1855⟩,⟨(R u124 Z2671 124),Z6556,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1328,(R (R Z4861 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u102 Z2070 102),Z5774,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u88 Z2886 88),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z600,Z4102,Z600,Z600⟩,⟨(R u124 Z1446 124),(R (R Z5037 u42 42) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6142,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3228 63),(R (R Z7075 u16 16) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 (R (R Z3237 u31 31) u61 61) 63),Z7084,(R u1 Z4 1)⟩,⟨Z611,Z4124,Z611,Z611⟩,⟨(R u124 Z1458 124),Z5058,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z6154,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3496,(R (R Z7434 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z934,Z4380,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5230,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3691,Z7582,(R Z323 u39 39)⟩,⟨Z1161,Z4693,Z1161,Z1161⟩,⟨Z1860,Z5528,Z1860,Z1860⟩,⟨(R u49 Z2693 49),Z6572,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3866,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1344,(R (R Z4885 u42 42) u106 106),Z1344,Z1344⟩,⟨Z2075,(R (R Z5843 u42 42) u106 106),Z2075,Z2075⟩,⟨(R u113 Z2921 113),(R Z6805 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,(R (R Z7191 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z671,(R (R Z4162 u42 42) u106 106),Z671,Z671⟩,⟨(R u93 Z1494 93),Z5097,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6212,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3538,(R (R Z7454 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R Z986 u84 84),Z4449,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z5261 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),Z6374,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3759,(R Z7717 u64 64),(R u103 Z345 103)⟩,⟨Z1186,Z4753,Z1186,Z1186⟩,⟨(R u102 Z1966 102),(R (R Z5591 u42 42) u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2776 102),Z6642,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,⟨Z1370,Z4927,Z1370,Z1370⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨(R u63 Z3017 63),Z6849,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R (R Z7303 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4213,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5131 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2466,Z6270,Z2466,Z2466⟩⟩,⟨⟨Z250,Z3595,(R (R Z7481 u16 16) u80 80),Z250⟩,⟨(R (R u20 Z1015 20) u24 24),(R (R Z4526 u42 42) u106 106),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1823,Z5425,Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3800,(R Z7767 u64 64),(R u88 Z391 88)⟩,⟨(R u88 Z1251 88),Z4780,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u103 Z2022 103),Z5643,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z6696,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4026,Z558,Z558⟩,⟨Z1396,Z4969,Z1396,Z1396⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨(R u124 Z3087 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7406 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4320,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5179,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z6305 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3642,Z7525,(R u102 Z286 102)⟩,⟨Z1102,(R (R Z4649 u42 42) u106 106),Z1102,Z1102⟩,⟨Z1840,Z5467,Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1307,Z4828,Z1307,Z1307⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5712,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u88 Z2873 88),(R (R Z6780 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z581,Z4082,Z581,Z581⟩,⟨Z1419,Z4998,Z1419,Z1419⟩,⟨Z2277,Z6086,Z2277,Z2277⟩,⟨(R u124 Z3103 124),(R Z6991 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3310,Z7089,(R u1 Z12 1)⟩,⟨Z615,Z4136,Z615,Z615⟩,⟨(R u29 Z1477 29),Z5062,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6172,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨Z152,Z3508,(R (R Z7438 u16 16) u80 80),Z152⟩,⟨(R u20 Z943 20),(R (R Z4394 u42 42) u106 106),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5237,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2520 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z329,Z3722,(R Z7611 u64 64),Z329⟩,⟨(R (R Z1170 u24 24) u31 31),Z4734,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1864,(R (R Z5544 u42 42) u106 106),Z1864,Z1864⟩,⟨Z2734,Z6580,Z2734,Z2734⟩⟩,⟨⟨(R Z511 u106 106),Z3875,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1350,Z4907,Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z5954,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6817 u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z695 u16 16),Z4167,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5108 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3561,(R (R Z7461 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u20 Z993 20),Z4456,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1797 103),Z5271,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),Z6392,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3763,(R Z7731 u64 64),Z354⟩,⟨(R u88 Z1230 88),Z4757,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u102 Z1970 102),(R (R Z5601 u42 42) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2789 63),Z6656,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z543,Z3980,Z543,Z543⟩,⟨Z1380,Z4933,Z1380,Z1380⟩,⟨Z2220,Z5990,Z2220,Z2220⟩,⟨(R u124 Z3029 124),Z6857,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,Z7314,(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R (R Z4227 u42 42) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5141 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6280,Z2473,Z2473⟩⟩,⟨⟨Z261,Z3615,(R (R Z7486 u16 16) u80 80),Z261⟩,⟨(R u29 Z1051 29),Z4534,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1827,Z5437,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6494,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3814,Z7776,(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z4806 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z5665 u42 42) u106 106),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2843,Z6732,Z2843,Z2843⟩⟩,⟨⟨Z562,Z4050,Z562,Z562⟩,⟨Z1406,Z4975,Z1406,Z1406⟩,⟨Z2242,(R Z6026 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3091 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z895 20),Z4332,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u88 Z1637 88),Z5210,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2502 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z290,Z3649,(R Z7530 u64 64),Z290⟩,⟨(R Z1117 u24 24),(R (R Z4654 u42 42) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5494,Z1847,Z1847⟩,⟨(R u20 Z2638 20),Z6536,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z471,Z3845,Z471,Z471⟩,⟨Z1315,Z4839,Z1315,Z1315⟩,⟨(R u103 Z2063 103),(R (R Z5734 u42 42) u106 106),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2878,(R (R Z6785 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4094 u42 42) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1427 20),Z5007,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2288 124),Z6102,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u62 Z3175 62),Z7054,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7101,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4140,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5068,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6182,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u20 Z161 20),Z3521,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u20 Z161 20)⟩,⟨Z954,Z4406,Z954,Z954⟩,⟨(R u102 Z1750 102),Z5243,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2524 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3730,(R Z7626 u64 64),Z334⟩,⟨(R u88 Z1177 88),Z4739,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1868,(R (R Z5566 u42 42) u106 106),Z1868,Z1868⟩,⟨(R u62 Z2749 62),Z6604,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,⟨Z1356,(R (R Z4914 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2193,Z5964,Z2193,Z2193⟩,⟨(R (R Z2970 u42 42) u60 60),Z6833,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R (R Z7293 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),Z4172,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),Z5116,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R (R Z7468 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u20 Z1003 20),Z4490,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1808 103),(R (R Z5293 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),Z6412,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3769,(R Z7740 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1237 88),Z4764,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z5610 u42 42) u106 106),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u63 Z2805 63),Z6666,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z547,Z3998,Z547,Z547⟩,⟨(R Z1385 u31 31),Z4955,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2229,Z6000,Z2229,Z2229⟩,⟨(R Z3051 u127 127),(R Z6873 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R Z7361 u64 64),(R u65 Z68 65)⟩,⟨Z776,Z4231,Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5150 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2483 u80 80),Z6288,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z275,Z3619,Z7491,Z275⟩,⟨(R u93 Z1070 93),(R (R Z4562 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z5447 u42 42) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6506,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3820,(R Z7795 u64 64),(R u1 Z420 1)⟩,⟨(R u29 Z1267 29),Z4814,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2048,(R (R Z5687 u42 42) u106 106),Z2048,Z2048⟩,⟨(R (R Z2864 u24 24) u64 64),Z6737,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z567,Z4056,Z567,Z567⟩,⟨Z1410,Z4985,Z1410,Z1410⟩,⟨Z2260,(R (R Z6042 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u124 Z3095 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R (R Z7415 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z926,(R (R Z4344 u42 42) u106 106),Z926,Z926⟩,⟨(R u88 Z1650 88),Z5216,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2508 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z294,Z3656,Z7546,Z294⟩,⟨(R u88 Z1122 88),(R (R Z4658 u42 42) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1852,Z5510,Z1852,Z1852⟩,⟨(R u124 Z2662 124),Z6546,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z486,Z3850,Z486,Z486⟩,⟨Z1322,Z4849,Z1322,Z1322⟩,⟨(R u102 Z2067 102),(R (R Z5768 u42 42) u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2883,(R (R Z6789 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z594,Z4098,Z594,Z594⟩,⟨Z1442,Z5016,Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6114,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R Z7162 u64 64),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4148,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5091,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6194,Z2382,Z2382⟩⟩,⟨⟨Z178,Z3528,(R (R Z7447 u16 16) u80 80),Z178⟩,⟨Z980,(R (R Z4441 u42 42) u106 106),Z980,Z980⟩,⟨(R Z1762 u106 106),Z5252,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3739,(R Z7696 u64 64),(R u103 Z341 103)⟩,⟨(R u88 Z1181 88),Z4745,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u102 Z1961 102),Z5573,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2764,Z6632,Z2764,Z2764⟩⟩,⟨⟨Z530,Z3884,Z530,Z530⟩,⟨Z1360,Z4922,Z1360,Z1360⟩,⟨Z2205,(R (R Z5970 u16 16) u80 80),Z2205,Z2205⟩,⟨Z2999,Z6841,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R (R Z7299 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z722,Z4194,Z722,Z722⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5122,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6254,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R (R Z7474 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4495,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1819,Z5303,Z1819,Z1819⟩,⟨Z2575,Z6422,Z2575,Z2575⟩⟩,⟨⟨(R u88 Z382 88),Z3787,Z7748,(R u88 Z382 88)⟩,⟨(R u88 Z1247 88),Z4772,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 Z2010 103),(R (R Z5633 u42 42) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2819 103),Z6680,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z554,(R (R Z4021 u42 42) u106 106),Z554,Z554⟩,⟨Z1391,Z4961,Z1391,Z1391⟩,⟨Z2234,Z6008,Z2234,Z2234⟩,⟨(R u124 Z3083 124),Z6887,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z87,Z3422,(R (R Z7402 u16 16) u80 80),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z4236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5172 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2487 u80 80),(R (R Z6296 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u102 Z282 102),Z3635,Z7516,(R u102 Z282 102)⟩,⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5458,Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3825,(R Z7816 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z4821,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5694,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2868,(R Z6763 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,⟨Z1414,Z4992,Z1414,Z1414⟩,⟨(R (R Z2268 u42 42) u60 60),Z6058,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 Z3099 124),Z6953,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R (R Z7419 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z930 u84 84),Z4350,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3665,(R Z7556 u64 64),Z308⟩,⟨(R u88 Z1137 88),Z4676,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1856,Z5517,Z1856,Z1856⟩,⟨(R Z2677 u84 84),Z6560,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z497,Z3855,Z497,Z497⟩,⟨Z1335,Z4862,Z1335,Z1335⟩,⟨(R u102 Z2071 102),Z5775,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2887,Z6793,Z2887,Z2887⟩⟩,⟨⟨Z601,Z4103,Z601,Z601⟩,⟨(R u124 Z1449 124),(R (R Z5038 u42 42) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),Z6144,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3307 124),Z7085,(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4129,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1460 u84 84),Z5059,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2321 109),Z6156,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3498,(R (R Z7435 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z936,Z4381,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5231,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3694,(R Z7587 u64 64),(R Z325 u39 39)⟩,⟨Z1164,Z4694,Z1164,Z1164⟩,⟨Z1861,(R (R Z5535 u42 42) u106 106),Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z6574,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3868,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1347,Z4894,Z1347,Z1347⟩,⟨Z2076,Z5853,Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z6807,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R (R Z7195 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z692 u16 16),(R (R Z4163 u42 42) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),Z5098,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6216,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z189,Z3540,(R (R Z7455 u16 16) u80 80),Z189⟩,⟨Z988,Z4451,Z988,Z988⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6378,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3760,(R Z7722 u64 64),(R u103 Z346 103)⟩,⟨Z1193,Z4754,Z1193,Z1193⟩,⟨(R u102 Z1967 102),Z5593,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2779 102),Z6644,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z539,Z3974,Z539,Z539⟩,⟨Z1374,(R (R Z4930 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2217,Z5980,Z2217,Z2217⟩,⟨(R u63 Z3018 63),Z6850,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R (R Z7305 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4215,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u93 Z1528 93),Z5132,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2467,Z6272,Z2467,Z2467⟩⟩,⟨⟨Z255,Z3596,(R (R (R Z7482 u16 16) u64 64) u80 80),Z255⟩,⟨Z1042,(R (R Z4527 u42 42) u106 106),Z1042,Z1042⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z6440,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z392,Z3810,Z7769,Z392⟩,⟨(R u88 (R Z1252 u84 84) 88),Z4800,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5653,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R Z2835 u127 127),(R Z6700 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z559,Z4032,Z559,Z559⟩,⟨Z1400,(R (R Z4972 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2239,Z6020,Z2239,Z2239⟩,⟨(R u124 Z3088 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R (R Z7407 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4322,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5183,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z287,Z3644,Z7526,Z287⟩,⟨Z1105,(R (R Z4650 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1843,(R (R Z5488 u42 42) u106 106),Z1843,Z1843⟩,⟨(R u113 Z2617 113),(R Z6532 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z460,Z3832,Z460,Z460⟩,⟨Z1309,(R (R Z4831 u42 42) u106 106),Z1309,Z1309⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5713,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u88 Z2875 88),(R (R Z6782 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z585,Z4083,Z585,Z585⟩,⟨(R u20 Z1421 20),Z5002,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 Z2278 124),Z6090,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3104 124),(R Z7000 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3314 u126 126) u127 127),Z7090,(R u1 Z15 1)⟩,⟨(R Z616 u80 80),Z4137,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5063,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z2329,(R (R Z6174 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u20 Z158 20),Z3510,(R (R Z7439 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u20 Z944 20),Z4397,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1735 u38 38),(R (R Z5240 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2521 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3725,Z7612,(R u103 Z330 103)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4736,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1865,Z5545,Z1865,Z1865⟩,⟨(R u62 Z2736 62),Z6586,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1353,Z4908,Z1353,Z1353⟩,⟨(R Z2133 u106 106),Z5956,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,Z6829,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z7205,(R u65 Z32 65)⟩,⟨Z696,Z4169,Z696,Z696⟩,⟨Z1500,Z5109,Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6226,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3564,(R (R Z7462 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u20 Z997 20),(R (R Z4486 u42 42) u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1798 103),Z5272,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),(R Z6400 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3764,Z7733,Z357⟩,⟨(R u88 Z1231 88),Z4758,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5602,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u63 Z2792 63),Z6658,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z544,Z3982,Z544,Z544⟩,⟨(R Z1381 u31 31),Z4952,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2222,Z5992,Z2222,Z2222⟩,⟨(R u124 Z3033 124),(R Z6862 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,Z7316,(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R (R Z4228 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5142,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z6282,Z2475,Z2475⟩⟩,⟨⟨Z264,Z3616,(R (R (R Z7487 u16 16) u64 64) u80 80),Z264⟩,⟨(R u29 Z1056 29),Z4536,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6496,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z3816,(R Z7781 u64 64),Z406⟩,⟨(R u29 Z1260 29),Z4808,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5666,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2846,(R (R Z6733 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z563,Z4051,Z563,Z563⟩,⟨Z1407,Z4979,Z1407,Z1407⟩,⟨Z2247,(R Z6028 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3092 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R (R Z7412 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z896 20),(R (R Z4341 u42 42) u106 106),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u88 Z1641 88),Z5211,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2505 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3651,Z7532,(R u102 Z291 102)⟩,⟨(R Z1118 u24 24),(R (R Z4655 u42 42) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,Z5495,Z1848,Z1848⟩,⟨(R u20 Z2647 20),Z6540,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z476,Z3847,Z476,Z476⟩,⟨Z1316,(R (R Z4842 u42 42) u106 106),Z1316,Z1316⟩,⟨(R u103 Z2064 103),Z5738,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u88 Z2879 88),(R (R Z6786 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4095 u42 42) u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u20 Z1430 20),Z5008,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2290 u106 106),Z6108,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u62 Z3176 62),Z7057,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z7122,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5069,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6184,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z163,Z3524,(R (R Z7444 u16 16) u80 80),Z163⟩,⟨Z955,Z4428,Z955,Z955⟩,⟨(R u102 Z1751 102),Z5247,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2525 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3732,(R Z7631 u64 64),(R u103 Z335 103)⟩,⟨(R u88 Z1178 88),Z4740,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1869,(R (R Z5567 u42 42) u106 106),Z1869,Z1869⟩,⟨(R u62 Z2752 62),Z6606,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨Z1357,Z4915,Z1357,Z1357⟩,⟨Z2197,Z5966,Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R Z6838 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7294 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z719 u80 80),Z4174,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5117,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,(R (R Z6236 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3575,(R (R Z7471 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u20 Z1004 20),Z4492,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1809 103),(R (R Z5294 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),Z6414,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3771,Z7741,(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1241 88),Z4769,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5611,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2810 u39 39),Z6668,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z548,Z4002,Z548,Z548⟩,⟨(R Z1386 u31 31),Z4956,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u124 Z3079 124),(R Z6877 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R (R Z7398 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z830,Z4233,Z830,Z830⟩,⟨(R u93 Z1582 93),Z5151,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2484 u80 80),(R Z6292 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z276,Z3620,Z7494,Z276⟩,⟨(R u93 Z1076 93),(R (R Z4563 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5448,Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6508,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3821,Z7797,(R u1 Z421 1)⟩,⟨Z1278,Z4815,Z1278,Z1278⟩,⟨Z2049,(R (R Z5688 u42 42) u106 106),Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),Z6742,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,⟨Z1411,Z4986,Z1411,Z1411⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z6044 u16 16) u80 80),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3096 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R (R Z7416 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z927,Z4345,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5217,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3660,(R Z7551 u64 64),Z300⟩,⟨(R u88 Z1132 88),(R (R Z4659 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1853,(R (R Z5514 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u124 Z2665 124),Z6548,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z488,Z3852,Z488,Z488⟩,⟨Z1323,(R (R Z4852 u42 42) u106 106),Z1323,Z1323⟩,⟨(R u102 Z2068 102),(R (R Z5769 u42 42) u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u88 Z2884 88),(R (R Z6790 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z595,Z4099,Z595,Z595⟩,⟨(R u124 Z1443 124),Z5017,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2305 45),Z6126,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R (R Z7173 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4151,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5092,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6206,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z180,Z3530,(R (R Z7451 u16 16) u80 80),Z180⟩,⟨(R Z983 u84 84),(R (R Z4442 u42 42) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6358,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3741,(R Z7704 u64 64),(R u103 Z342 103)⟩,⟨(R u88 Z1182 88),Z4746,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u102 Z1962 102),Z5577,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2770 102),Z6636,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨Z1362,Z4923,Z1362,Z1362⟩,⟨Z2209,(R (R Z5972 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u63 Z3011 63),Z6842,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R (R Z7300 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z724,Z4206,Z724,Z724⟩,⟨(R u29 Z1508 29),Z5123,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6256,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z244 u101 101),Z3591,(R (R Z7475 u16 16) u80 80),(R Z244 u101 101)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4496,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1820,Z5418,Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z6424,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3793,(R Z7753 u64 64),(R u88 Z385 88)⟩,⟨(R u88 (R Z1248 u84 84) 88),Z4773,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u103 Z2011 103),(R (R Z5634 u42 42) u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2820,(R Z6688 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z555,(R (R Z4022 u42 42) u106 106),Z555,Z555⟩,⟨Z1392,Z4962,Z1392,Z1392⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨(R u124 Z3084 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R (R Z7403 u16 16) u80 80),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4238,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),(R (R Z5173 u42 42) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2490 49),(R (R Z6297 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3637,(R Z7521 u64 64),(R u102 Z283 102)⟩,⟨Z1091,Z4572,Z1091,Z1091⟩,⟨Z1836,Z5459,Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R Z7826 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z4822,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5698,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u88 Z2870 88),(R (R Z6764 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,⟨(R u20 Z1415 20),(R (R Z4995 u42 42) u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 Z2274 124),Z6062,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3100 124),Z6957,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R (R Z7420 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z931 u84 84),Z4351,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5225,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3668,(R Z7560 u64 64),Z314⟩,⟨Z1140,Z4677,Z1140,Z1140⟩,⟨Z1857,(R (R Z5525 u42 42) u106 106),Z1857,Z1857⟩,⟨Z2681,Z6562,Z2681,Z2681⟩⟩,⟨⟨Z499,Z3856,Z499,Z499⟩,⟨Z1336,Z4863,Z1336,Z1336⟩,⟨(R u102 Z2072 102),Z5779,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2895 49),Z6795,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨Z1451,Z5042,Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z6146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3308 124),Z7086,(R u1 Z10 1)⟩,⟨(R Z613 u80 80),Z4132,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),Z5060,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z139,Z3501,(R (R Z7436 u16 16) u80 80),Z139⟩,⟨(R u20 Z941 20),Z4384,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z5235,Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3718,(R Z7596 u64 64),(R Z326 u39 39)⟩,⟨Z1167,Z4695,Z1167,Z1167⟩,⟨Z1862,Z5536,Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z6576,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3873,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1348,Z4904,Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z5894 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6811,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,(R (R Z7196 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z693 u16 16),(R (R Z4164 u42 42) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),Z5102,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6220,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3542,(R (R Z7459 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z991 20),Z4452,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1791 u39 39),Z5264,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3761,(R Z7726 u64 64),Z347⟩,⟨Z1200,Z4755,Z1200,Z1200⟩,⟨(R u102 Z1968 102),Z5594,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2782 u126 126),Z6648,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z541,Z3978,Z541,Z541⟩,⟨Z1375,Z4931,Z1375,Z1375⟩,⟨Z2218,Z5986,Z2218,Z2218⟩,⟨(R Z3023 u60 60),(R Z6855 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4216,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u93 Z1529 93),Z5133,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2469,Z6276,Z2469,Z2469⟩⟩,⟨⟨Z258,Z3613,(R (R Z7484 u16 16) u80 80),Z258⟩,⟨(R u29 Z1044 29),(R (R Z4528 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5432,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6444,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 Z395 88),Z3811,Z7770,(R u88 Z395 88)⟩,⟨(R u88 (R Z1253 u84 84) 88),Z4802,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z5656 u42 42) u106 106),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2840,(R Z6708 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z560,Z4034,Z560,Z560⟩,⟨Z1401,Z4973,Z1401,Z1401⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨(R u124 Z3089 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R (R Z7408 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z883,Z4326,Z883,Z883⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5208,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2498 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3645,Z7527,(R u102 Z288 102)⟩,⟨Z1114,(R (R Z4651 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1844,(R (R Z5489 u42 42) u106 106),Z1844,Z1844⟩,⟨Z2626,Z6533,Z2626,Z2626⟩⟩,⟨⟨Z465,Z3842,Z465,Z465⟩,⟨Z1310,Z4833,Z1310,Z1310⟩,⟨(R u103 Z2061 103),(R (R Z5732 u42 42) u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u88 Z2876 88),(R (R Z6783 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z586 u16 16),Z4084,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u20 Z1424 20),(R (R Z5005 u42 42) u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2285 124),Z6094,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7021 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z7093,(R u1 Z16 1)⟩,⟨(R Z617 u80 80),Z4138,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5066 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6176 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z159,Z3512,(R (R Z7440 u16 16) u80 80),Z159⟩,⟨(R u20 Z945 20),Z4402,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R Z1736 u42 42),Z5241,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2522,(R (R Z6340 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z331,Z3726,(R Z7617 u64 64),Z331⟩,⟨(R (R Z1173 u24 24) u31 31),Z4737,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1866,Z5546,Z1866,Z1866⟩,⟨(R u62 Z2743 62),Z6588,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z513,Z3878,Z513,Z513⟩,⟨Z1354,Z4910,Z1354,Z1354⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R u62 Z2953 62),Z6830,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7209,(R u65 Z34 65)⟩,⟨Z714,Z4170,Z714,Z714⟩,⟨(R u29 Z1501 29),Z5110,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6232 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z194,Z3566,(R (R Z7466 u16 16) u80 80),Z194⟩,⟨(R u20 Z998 20),(R (R Z4487 u42 42) u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1799,Z5273,Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z6406,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3765,Z7734,Z360⟩,⟨(R u88 Z1235 88),(R (R Z4761 u42 42) u106 106),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5603,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u63 Z2796 63),Z6660,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z545,Z3984,Z545,Z545⟩,⟨(R Z1382 u31 31),Z4953,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R u124 Z3034 124),Z6863,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R Z7319 u64 64),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),Z4229,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),Z5143,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2478,Z6284,Z2478,Z2478⟩⟩,⟨⟨(R Z269 u38 38),Z3617,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z269 u38 38)⟩,⟨(R u29 Z1057 29),Z4538,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,Z5439,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z6500,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3817,(R Z7786 u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),Z4809,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,Z5667,Z2030,Z2030⟩,⟨Z2852,Z6734,Z2852,Z2852⟩⟩,⟨⟨Z564,Z4054,Z564,Z564⟩,⟨Z1408,Z4980,Z1408,Z1408⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨(R u124 Z3093 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R (R Z7413 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z901,(R (R Z4342 u42 42) u106 106),Z901,Z901⟩,⟨(R u88 Z1643 88),Z5212,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2506 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3652,Z7533,(R u102 Z292 102)⟩,⟨(R Z1119 u24 24),(R (R Z4656 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5499,Z1850,Z1850⟩,⟨(R Z2649 u60 60),Z6542,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z481 u42 42),Z3848,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1317,Z4843,Z1317,Z1317⟩,⟨(R u103 Z2065 103),Z5739,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u88 Z2881 88),(R (R Z6787 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4096 u42 42) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1436 u60 60),(R (R Z5014 u42 42) u106 106),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2297 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7062,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R Z7127 u64 64),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4146,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z5088,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6190,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z172,Z3525,(R (R Z7445 u16 16) u80 80),Z172⟩,⟨Z962,Z4431,Z962,Z962⟩,⟨Z1754,Z5248,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3733,Z7689,(R u103 Z336 103)⟩,⟨(R u88 Z1179 88),Z4741,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1870,(R (R Z5568 u42 42) u106 106),Z1870,Z1870⟩,⟨(R Z2757 u38 38),Z6608,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨Z1358,Z4916,Z1358,Z1358⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨(R u124 Z2987 124),Z6839,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R (R Z7296 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),Z4175,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5120 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2440,Z6238,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z221 65),Z3577,(R (R Z7472 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1005 20),Z4493,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1815,Z5298,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3773,Z7742,(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1242 88),Z4770,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2008 103),Z5612,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2816 103),(R Z6672 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z550,Z4008,Z550,Z550⟩,⟨Z1388,(R (R Z4959 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2231,Z6004,Z2231,Z2231⟩,⟨(R u124 Z3080 124),(R Z6882 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R (R Z7400 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4234,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5152,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),(R (R Z6293 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u102 Z277 102),Z3632,Z7495,(R u102 Z277 102)⟩,⟨(R u93 Z1077 93),(R (R Z4564 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6510,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3822,(R Z7802 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z4819 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z5689 u42 42) u106 106),Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6747 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z569,Z4062,Z569,Z569⟩,⟨Z1412,Z4987,Z1412,Z1412⟩,⟨(R (R Z2266 u42 42) u60 60),Z6046,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3097 124),Z6949,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R (R Z7417 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z928,Z4346,Z928,Z928⟩,⟨Z1659,Z5218,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,Z3661,Z7553,Z302⟩,⟨(R u88 Z1133 88),(R (R Z4660 u42 42) u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,Z5515,Z1854,Z1854⟩,⟨(R u124 Z2668 124),Z6552,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z491,Z3853,Z491,Z491⟩,⟨Z1327,Z4855,Z1327,Z1327⟩,⟨(R u102 Z2069 102),(R (R Z5770 u42 42) u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u88 Z2885 88),(R (R Z6791 u16 16) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z599,Z4101,Z599,Z599⟩,⟨Z1445,(R (R Z5036 u42 42) u106 106),Z1445,Z1445⟩,⟨(R (R u45 Z2312 45) u61 61),Z6130,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R (R Z7188 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4152,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5095 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6208,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z182,Z3531,(R (R (R Z7452 u16 16) u64 64) u80 80),Z182⟩,⟨(R Z984 u84 84),(R (R Z4443 u42 42) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),Z5254,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3756,Z7706,Z343⟩,⟨(R u88 Z1183 88),Z4747,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u102 Z1963 102),Z5587,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2772 102),Z6638,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z534,Z3886,Z534,Z534⟩,⟨Z1368,Z4924,Z1368,Z1368⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨(R u63 Z3012 63),(R Z6847 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R (R Z7301 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z742,Z4210,Z742,Z742⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5127,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6266,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3593,(R (R Z7477 u16 16) u80 80),Z247⟩,⟨(R (R u20 Z1012 20) u24 24),Z4498,(R (R u20 Z1012 20) u24 24),(R (R u20 Z1012 20) u24 24)⟩,⟨Z1821,Z5419,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z386,Z3794,(R Z7762 u64 64),Z386⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z4777 u42 42) u106 106),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u103 Z2013 103),Z5638,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),Z6692,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z556,(R (R Z4023 u42 42) u106 106),Z556,Z556⟩,⟨Z1394,Z4967,Z1394,Z1394⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨(R u124 Z3085 124),Z6903,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,(R (R Z7404 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4240,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z5174 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z284,Z3639,Z7522,Z284⟩,⟨Z1095,Z4574,Z1095,Z1095⟩,⟨Z1837,Z5460,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6520,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3827,(R Z7831 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z4826,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5710 u42 42) u106 106),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2871,(R Z6778 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,⟨Z1416,Z4996,Z1416,Z1416⟩,⟨Z2275,Z6074,Z2275,Z2275⟩,⟨(R u124 Z3101 124),(R Z6958 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R (R Z7421 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z932 u84 84),Z4352,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5228 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6325 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3689,(R Z7563 u64 64),Z317⟩,⟨Z1146,Z4678,Z1146,Z1146⟩,⟨Z1858,Z5526,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z3857,Z502,Z502⟩,⟨Z1341,(R (R Z4883 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2073,(R (R Z5838 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u49 Z2902 49),Z6799,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z606,Z4105,Z606,Z606⟩,⟨(R u124 Z1452 124),Z5043,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2317 109),Z6148,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42044 ok42044)
