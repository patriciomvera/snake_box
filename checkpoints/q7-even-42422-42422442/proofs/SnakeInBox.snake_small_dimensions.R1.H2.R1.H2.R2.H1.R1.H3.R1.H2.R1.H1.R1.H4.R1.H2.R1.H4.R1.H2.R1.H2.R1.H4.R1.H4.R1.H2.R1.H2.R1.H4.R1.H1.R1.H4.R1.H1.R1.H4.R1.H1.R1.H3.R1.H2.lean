import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144000075715018768) (lf 57349) (lf 57349)) (node (lf 7315234853) (lf 9298167937122211463254) (lf 7315234853) (lf 7315234853)) (node (lf 1712271) (lf 1153040262869221412) (lf 1712271) (lf 1712271)) (lf 7986913385)) (node (node (lf 1138699) (lf 9371729701549977747484) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 1130511269750145062) (lf 134702591025317) (lf 134702591025317)) (node (lf 794713) (lf 1153051261475323992) (lf 794713) (lf 794713)) (lf 3178765)) (node (node (lf 12147925125) (lf 7084333445201925619756) (lf 12147925125) (lf 12147925125)) (node (lf 1007667) (lf 8781289765007005958152) (lf 1007667) (lf 1007667)) (lf 1892581) (lf 3408225)) (node (node (lf 1368103) (lf 8264961099116549947444) (lf 1368103) (lf 1368103)) (node (lf 126458200129670) (lf 7969741115451901263886) (lf 126458200129670) (lf 126458200129670)) (lf 1941613) (lf 11678277678))) (node (node (node (lf 1089541) (lf 864786790262095888) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1130522262853320712) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206729) (lf 8781713119864653971494) (lf 15101206729) (lf 15101206729)) (lf 2089211)) (node (node (lf 112711552835723) (lf 109961632350236) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104703966975552176150) (lf 140754334187576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 104576584825608356753915930) (lf 3522845)) (node (node (lf 5973155863) (lf 9371765739143089799212) (lf 5973155863) (lf 5973155863)) (node (lf 4094009373) (lf 7231952413996934955016) (lf 4094009373) (lf 4094009373)) (lf 7852630117) (lf 3285391)) (node (node (lf 127005338427527) (lf 123157382692916) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638012101) (lf 1153056754067488782) (lf 15638012101) (lf 15638012101)) (lf 1957999) (lf 1135007172595253302))) (node (node (node (lf 11074183301) (lf 1135012667535654928) (lf 11074183301) (lf 11074183301)) (node (lf 3154452497) (lf 1130485979371716622) (lf 3154452497) (lf 3154452497)) (node (lf 14564237461) (lf 7969930296323065118788) (lf 14564237461) (lf 14564237461)) (lf 14093884496544902529118)) (node (node (lf 11745222795) (lf 7084324435803647606824) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 140754334384208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305037) (lf 3375413)) (node (node (lf 121506572181645) (lf 139649520484396) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 1153040260990173192) (lf 17114325175) (lf 17114325175)) (lf 1892455) (lf 3539325)) (node (node (lf 7046766629) (lf 9298167919530025418806) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035209) (lf 7674584207470803320854) (lf 128107132035209) (lf 128107132035209)) (lf 16577880243) (lf 13423108168))) (node (node (node (lf 11208417415) (lf 8264898035527627112476) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 140754333892628) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419557713788950) (lf 8707836094666878156880) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304291655872)) (node (node (lf 1543675923) (lf 9371765736944066543656) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1130537662861443182) (lf 106115288719541) (lf 106115288719541)) (lf 1585320401457348688) (lf 3227973)) (node (node (lf 1466531) (lf 8265042160611307880494) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9076626823570268815372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908841) (lf 548880)) (node (node (lf 1044936279962468516) (lf 8265060189303468556360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114897932) (lf 7674593222366639472676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523800631) (lf 15033172035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11274616848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 138553498501216) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958031) (lf 7674674288259443916838) (lf 1958031) (lf 1958031)) (lf 7986815033)) (node (node (lf 11476787339) (lf 9297969746852769595420) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319140) (lf 1130533259983028262) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622509769) (lf 9076870070726705397868) (lf 123709622509769) (lf 123709622509769)) (lf 3277077)) (node (node (lf 10256777044238822162438) (lf 9371729710346070769708) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 1153002877594271752) (lf 2056383) (lf 2056383)) (lf 1925351) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 105565196386356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 1153029266276384782) (lf 44535120437257) (lf 44535120437257)) (lf 139104127639757) (lf 918833285130903604))) (node (node (node (lf 4630585349) (lf 1144009971319816208) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 1130537656016338952) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761491) (lf 7674728341350577111096) (lf 1761491) (lf 1761491)) (lf 14020088513050675347516)) (node (node (lf 112711552966797) (lf 112160655638556) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 1130533261996294212) (lf 101717107859607) (lf 101717107859607)) (lf 1728715) (lf 3260709)) (node (node (lf 5973155849) (lf 109962706092076) (lf 5973155849) (lf 5973155849)) (node (lf 4362592311) (lf 1153022668803866632) (lf 4362592311) (lf 4362592311)) (lf 7852564517) (lf 3424633)) (node (node (lf 8486322024707295297670) (lf 9372080995515052818484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 7674584206371291693076) (lf 14027399305) (lf 14027399305)) (lf 140203773485231) (lf 918839882200670272))) (node (node (node (lf 1006706695) (lf 13422362640) (lf 1006706695) (lf 1006706695)) (node (lf 4362444817) (lf 1130517865209397262) (lf 4362444817) (lf 4362444817)) (node (lf 16443285653) (lf 9002947964452679057476) (lf 16443285653) (lf 16443285653)) (lf 141304358953199)) (node (node (lf 1171591) (lf 7084333443002902364200) (lf 1171591) (lf 1171591)) (node (lf 3825655861) (lf 1130537661385048152) (lf 3825655861) (lf 3825655861)) (lf 2072797) (lf 3424567)) (node (node (lf 1564815) (lf 98967723868206) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 1153052355618258952) (lf 1581121) (lf 1581121)) (lf 7449927719) (lf 3441023)) (node (node (lf 57728185999369) (lf 9372080996614564446262) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 7674728322658879438870) (lf 15772262603) (lf 15772262603)) (lf 8389566565) (lf 1008918473160097859))) (node (node (node (lf 2751602697) (lf 6715389547731715719196) (lf 2751602697) (lf 2751602697)) (node (lf 64325255864357) (lf 1130517865746268182) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384919) (lf 1153040265822011472) (lf 14564384919) (lf 14564384919)) (lf 3293443)) (node (node (lf 12013723795) (lf 109962437656616) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 140754334679156) (lf 105565532897460) (lf 105565532897460)) (lf 15101305049) (lf 3539273)) (node (node (lf 88255274414894044026257412) (lf 9298077843139431333934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 8707800028486463782924) (lf 125907840344261) (lf 125907840344261)) (lf 128108541542600) (lf 139646432993296)) (node (node (lf 1044936279962452104) (lf 117661166649416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323589) (lf 7674674287159932289060) (lf 130306155323589) (lf 130306155323589)) (lf 140204310421687) (lf 16912449603)))) (node (node (node (node (lf 1335429) (lf 864785690750451728) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 1130481580922486792) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535388905489) (lf 1153029267886997542) (lf 44535388905489) (lf 44535388905489)) (lf 7852466233)) (node (node (lf 24740957921293) (lf 8264961085922410414108) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 1130511270958104632) (lf 1499191) (lf 1499191)) (lf 761939) (lf 3424537)) (node (node (lf 14429642887) (lf 98967589650476) (lf 14429642887) (lf 14429642887)) (node (lf 137451705614506) (lf 7674584199774221926408) (lf 137451705614506) (lf 137451705614506)) (lf 1925283) (lf 3342691)) (node (node (lf 88859811120685952352403462) (lf 8265042163909842763828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 1153035863346249742) (lf 57730333810761) (lf 57730333810761)) (lf 130307497500845) (lf 1008905279020490804))) (node (node (node (lf 4630814725) (lf 1135006070465789968) (lf 4630814725) (lf 4630814725)) (node (lf 1071952929991475342) (lf 1130493675819008012) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352149) (lf 8560226100085774745656) (lf 14564352149) (lf 14564352149)) (lf 141304224719069)) (node (node (lf 918828892453707914) (lf 9371909845535072895004) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418983) (lf 140750642249755) (lf 135801968418983) (lf 135801968418983)) (lf 1810525) (lf 3211559)) (node (node (lf 1261056277933621256) (lf 9298077842039919706156) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341879) (lf 1153029265873731592) (lf 8523341879) (lf 8523341879)) (lf 15638241477) (lf 3187075)) (node (node (lf 57727112241189) (lf 109963377180726) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013061) (lf 7674728321559367811092) (lf 119311039013061) (lf 119311039013061)) (lf 16040911023) (lf 12886237248))) (node (node (node (lf 2617368583) (lf 1144026463994478608) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 140754333843470) (lf 1466419) (lf 1466419)) (node (lf 1098997070428668052) (lf 8707836088069808390212) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 141304359002337)) (node (node (lf 44531361898509) (lf 9371729708147047514152) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655849) (lf 1130534363923857512) (lf 3825655849) (lf 3825655849)) (lf 16980353181) (lf 3350935)) (node (node (lf 1843393) (lf 7896026214343152943150) (lf 1843393) (lf 1843393)) (node (lf 17248559289) (lf 1152999579327774732) (lf 17248559289) (lf 17248559289)) (lf 1908967) (lf 98960543219728)) (node (node (lf 101716168335497) (lf 9298077853035035983936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 1153035863883120662) (lf 1679437) (lf 1679437)) (lf 16443662517) (lf 1144026463994478659))) (node (node (node (lf 110512261111943) (lf 94568469331996) (lf 110512261111943) (lf 110512261111943)) (node (lf 93091568025198314593337364) (lf 1130537656955863062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 9003074071839315427408) (lf 16577650839) (lf 16577650839)) (lf 3514795)) (node (node (lf 3557007381) (lf 9371864816135868874792) (lf 3557007381) (lf 3557007381)) (node (lf 516157) (lf 7674476113383164837896) (lf 516157) (lf 516157)) (lf 15101272273) (lf 3293521)) (node (node (lf 99517145063557) (lf 9298167915131978907694) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878649892996) (lf 1153040261258608652) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 128108541313192) (lf 1008898686447255592)) (node (node (lf 11611234443) (lf 8265105227498765598796) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1153029267752779812) (lf 130305886822541) (lf 130305886822541)) (lf 140204310192311) (lf 783712100156669968)))) (node (node (node (node (lf 1204363) (lf 1135001672419213328) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1130494775062216712) (lf 1433647) (lf 1433647)) (node (lf 1513262256791027728) (lf 1153035864956862502) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1693417238545760312)) (node (node (lf 42334217805837) (lf 7527136358968959959068) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 1130533261190987832) (lf 65424633159703) (lf 65424633159703)) (lf 778315) (lf 3391773)) (node (node (lf 3825393685) (lf 7527091331768779194412) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 7674593206973476683784) (lf 8389140541) (lf 8389140541)) (lf 7315726437) (lf 3342697)) (node (node (lf 100616656707719) (lf 9298077846437966217268) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101460473106039078920) (lf 1153040261392826382) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1067481769849749676) (lf 918834384642531382))) (node (node (node (lf 13221568645) (lf 12214255632) (lf 13221568645) (lf 13221568645)) (node (lf 3154485289) (lf 1130534357749841932) (lf 3154485289) (lf 3154485289)) (node (lf 14832836805) (lf 9076861034940148318264) (lf 14832836805) (lf 14832836805)) (lf 1153060609606975708)) (node (node (lf 9961448974183116652550) (lf 138548935098396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010591510958326464662) (lf 1130531063778312272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369933) (lf 3326247)) (node (node (lf 10478164980977407000588) (lf 123156845821996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 8781587002582412951560) (lf 1581247) (lf 1581247)) (lf 15906676901) (lf 3416479)) (node (node (lf 31338833174537) (lf 8265105215404137693238) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 1153035863748902932) (lf 119310502109321) (lf 119310502109321)) (lf 16577896691) (lf 1144019866924638272))) (node (node (node (lf 11208302727) (lf 17046683664) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 1130522263658627092) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1153049061109858372) (lf 65426915254295) (lf 65426915254295)) (lf 141304291885280)) (node (node (lf 44531361882121) (lf 7084369471799921393704) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 1130534364192292972) (lf 3825639465) (lf 3825639465)) (lf 1843297) (lf 3506497)) (node (node (lf 319523) (lf 9371765740242601426990) (lf 319523) (lf 319523)) (node (lf 680003) (lf 6789140486433576091660) (lf 680003) (lf 680003)) (lf 16040911015) (lf 112155286855696)) (node (node (lf 128105521160357) (lf 123158187999296) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 9076861016248450646038) (lf 59928551661581) (lf 59928551661581)) (lf 16443547829) (lf 1135024762163740739))) (node (node (node (lf 900812293645844612) (lf 6715398554930970476572) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 1130517866685792292) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 1153055658985029712) (lf 6510288983) (lf 6510288983)) (lf 3211529)) (node (node (lf 12147925139) (lf 138549740404776) (lf 12147925139) (lf 12147925139)) (node (lf 516147) (lf 6124958618387998687240) (lf 516147) (lf 516147)) (lf 843877) (lf 3539287)) (node (node (lf 125906229502117) (lf 9372080992216517935150) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 1153003977508569102) (lf 15503909065) (lf 15503909065)) (lf 15906726091) (lf 11544059948)) (node (node (lf 8633859947400709554314) (lf 138552156323916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 8781587017975575740452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144050111280234678) (lf 900805692213133328))))) (node (node (node (node (node (lf 90117) (lf 774711497837576208) (lf 90117) (lf 90117)) (node (lf 7315234829) (lf 9371954913417183887446) (lf 7315234829) (lf 7315234829)) (node (lf 1958091) (lf 1153049058962374692) (lf 1958091) (lf 1958091)) (lf 7986913369)) (node (node (lf 1006739467) (lf 7527082315773431414812) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1130517866820010022) (lf 134702591025301) (lf 134702591025301)) (node (lf 729161) (lf 1153052360986968152) (lf 729161) (lf 729161)) (lf 3162383)) (node (node (lf 810733704834072708) (lf 7895990184446622285868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 1152999579059339272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925349) (lf 3440993)) (node (node (lf 30239724216359) (lf 100067638165556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1153012773601722382) (lf 1646665) (lf 1646665)) (lf 68726792478797) (lf 11677491246))) (node (node (node (lf 872488965) (lf 918829986595848208) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1130531058946473992) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 9076861025044543668262) (lf 123709085556937) (lf 123709085556937)) (lf 2056435)) (node (node (lf 95118293049477) (lf 9371846795140289593372) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 1130517868833275972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810643) (lf 3178789)) (node (node (lf 3825377289) (lf 105564659515436) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 7674674271766769500168) (lf 8389107757) (lf 8389107757)) (lf 7315693637) (lf 3342703)) (node (node (lf 127005875298439) (lf 9298167918430513791028) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490495625) (lf 7674521155976508391444) (lf 13490495625) (lf 13490495625)) (lf 1648378493627318318) (lf 1144014371850010678))) (node (node (node (lf 13221666949) (lf 1144019866924613648) (lf 13221666949) (lf 13221666949)) (node (lf 4362461201) (lf 1130494775464869902) (lf 4362461201) (lf 4362461201)) (node (lf 16443449493) (lf 8560226106682844512324) (lf 16443449493) (lf 16443449493)) (lf 14093884496544902529086)) (node (node (lf 1171595) (lf 8264916056523206393896) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 1130531064315183192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980386013) (lf 3391797)) (node (node (lf 120956816359564) (lf 9372080991117006307372) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564847) (lf 1153049057083326472) (lf 1564847) (lf 1564847)) (lf 7449944167) (lf 3359103)) (node (node (lf 3825541129) (lf 9371954895824997842998) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906121) (lf 1153012774138593302) (lf 128107668906121) (lf 128107668906121)) (lf 9224480056519836713138) (lf 13422362691))) (node (node (node (lf 1237127) (lf 92369446043676) (lf 1237127) (lf 1237127)) (node (lf 8929043885775664726162) (lf 1130494776001740822) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856315822102) (lf 8781623070961850581072) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 141304157438144)) (node (node (lf 10134659219) (lf 8265006128515753967656) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974313) (lf 1130538762373087342) (lf 101717107974313) (lf 101717107974313)) (lf 1585320401457315920) (lf 3293509)) (node (node (lf 1351717) (lf 109962840309806) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 7969876222341210996748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13282128667113555558440) (lf 138549404860432)) (node (node (lf 1044928033423917192) (lf 112163608428616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 7969741127546529169444) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 1135030262339436640)))) (node (node (node (node (lf 1106053) (lf 783720896249823248) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 139653010145376) (lf 130303739125901) (lf 130303739125901)) (node (lf 130855844003982) (lf 8560118003799113007142) (lf 130855844003982) (lf 130855844003982)) (lf 7986683961)) (node (node (lf 909820592747806859) (lf 9371756723147742019612) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1098979476296319124) (lf 1130537658029604902) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272265) (lf 9076897092324469669996) (lf 15101272265) (lf 15101272265)) (lf 3277079)) (node (node (lf 12282159251) (lf 7084360466799689891884) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 7674521149379438624776) (lf 1466539) (lf 1466539)) (lf 1990887) (lf 3539297)) (node (node (lf 88859811120685952419553314) (lf 9298023803242437673012) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745221) (lf 7969930266636251168782) (lf 57730333745221) (lf 57730333745221)) (lf 139104127639725) (lf 963869287243235380))) (node (node (node (lf 2483134469) (lf 819754091852234768) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 1130538755527983112) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 8560172056890246201400) (lf 1990867) (lf 1990867)) (lf 14020088513050675216444)) (node (node (lf 774704907278172292) (lf 9298077833243826683932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 1130534361507938372) (lf 135802102669479) (lf 135802102669479)) (lf 2056403) (lf 3309861)) (node (node (lf 1261038683465875464) (lf 9371846803936382615596) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592303) (lf 7674728314962298044424) (lf 4362592303) (lf 4362592303)) (lf 6778560549) (lf 3449251)) (node (node (lf 1384489) (lf 7527136373262611120182) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 7231952420594004721684) (lf 15638143177) (lf 15638143177)) (lf 16040943791) (lf 963875879145463872))) (node (node (node (lf 1543577607) (lf 1135017065582231568) (lf 1543577607) (lf 1543577607)) (node (lf 4362412049) (lf 1130531059349127182) (lf 4362412049) (lf 4362412049)) (node (lf 1098999269854691524) (lf 9076734940747651481668) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1153061709118619838)) (node (node (lf 1433743) (lf 7895990182247599030312) (lf 1433743) (lf 1433743)) (node (lf 3825655861) (lf 1130538760896692312) (lf 3825655861) (lf 3825655861)) (lf 1810589) (lf 3359035)) (node (node (lf 12751913102) (lf 7084369475098456277038) (lf 12751913102) (lf 12751913102)) (node (lf 1441187619047702584) (lf 6789041407241773760524) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798631) (lf 3506559)) (node (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 1153029266813255702) (lf 13758980235) (lf 13758980235)) (lf 8389566517) (lf 13690830915))) (node (node (node (lf 4899086345) (lf 7084324429206577840156) (lf 4899086345) (lf 4899086345)) (node (lf 64324987297813) (lf 1130531059885998102) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 9003056057440805912656) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 14161207443) (lf 8265060171711282511912) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857256) (lf 140754334695542) (lf 101717040857256) (lf 101717040857256)) (lf 15101305041) (lf 3391821)) (node (node (lf 99517413531813) (lf 8265105211006091182126) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495621) (lf 1153035863212032012) (lf 13490495621) (lf 13490495621)) (lf 128108541542568) (lf 864780749122306076)) (node (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8560118002699601379364) (lf 114912724033677) (lf 114912724033677)) (lf 135805995245751) (lf 17046986878)))) (node (node (node (node (lf 1138823) (lf 900814488306286608) (lf 1138823) (lf 1138823)) (node (lf 129753983303820) (lf 1130484879457419272) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395921) (lf 7969930279830390702118) (lf 53331750395921) (lf 53331750395921)) (lf 7047159865)) (node (node (lf 42333143965709) (lf 100066027552796) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772698647) (lf 1130517868027969592) (lf 31339772698647) (lf 31339772698647)) (lf 761931) (lf 3490073)) (node (node (lf 14429905047) (lf 9297969755648862617644) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 7969732104954111623176) (lf 4362575925) (lf 4362575925)) (lf 1990819) (lf 3178857)) (node (node (lf 100617059377319) (lf 109963242962996) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 8707836058382994440206) (lf 48933703852041) (lf 48933703852041)) (lf 139104127393965) (lf 1144013272338382900))) (node (node (node (lf 9463472261) (lf 1144013269854748688) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 1130504670935449612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400389) (lf 1153035866164822072) (lf 16443400389) (lf 16443400389)) (lf 141304224653533)) (node (node (lf 7527046286980775231620) (lf 123155772080156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418967) (lf 140750642700356) (lf 135801968418967) (lf 135801968418967)) (lf 6510321741) (lf 3227943)) (node (node (lf 237595) (lf 9371864818334892130348) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 7969930263337716285448) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3219847)) (node (node (lf 3825541159) (lf 8265060179407863906358) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035269) (lf 1153029266679037972) (lf 128107132035269) (lf 128107132035269)) (lf 17114718383) (lf 12885450816))) (node (node (node (lf 2617434119) (lf 14362001424) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 1130494775867523092) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269451923604) (lf 9002983993249698086980) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 141304359002305)) (node (node (lf 1140973577) (lf 7084360464600666636328) (lf 1140973577) (lf 1140973577)) (node (lf 466999) (lf 1130537662458789992) (lf 466999) (lf 466999)) (lf 6510338135) (lf 3375425)) (node (node (lf 15101075613) (lf 8264961095818015064110) (lf 15101075613) (lf 15101075613)) (node (lf 140750441922744) (lf 6789068428839538032652) (lf 140750441922744) (lf 140750441922744)) (lf 15638257831) (lf 100060054863888)) (node (node (lf 128105521160359) (lf 9371864829330008408128) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 9076770944255903072278) (lf 59928820162629) (lf 59928820162629)) (lf 16980549861) (lf 1008923970718318659))) (node (node (node (lf 110512261111941) (lf 9297933718055750565916) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716973740197) (lf 1130538756467507222) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 9076861048134287851600) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 117659019165736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499763) (lf 7969624018563054534664) (lf 499763) (lf 499763)) (lf 17248821465) (lf 3359063)) (node (node (lf 125906229469349) (lf 9371954891426951331886) (lf 125906229469349) (lf 125906229469349)) (node (lf 1761481) (lf 1153049057351761932) (lf 1761481) (lf 1761481)) (lf 128108407095464) (lf 1144006675268616232)) (node (node (lf 15772000427) (lf 117661435084876) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 7969930278730879074340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805189939383) (lf 810733698323546128)))) (node (node (node (node (lf 1335435) (lf 1144008871808172048) (lf 1335435) (lf 1335435)) (node (lf 3154436111) (lf 1130504670667014152) (lf 3154436111) (lf 3154436111)) (node (lf 12396644407632368042000) (lf 8781623047872106397734) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1024123)) (node (node (lf 81000834017446539126980612) (lf 105563585773596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93694038668630720082395158) (lf 1130534360702631992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007711) (lf 3440925)) (node (node (lf 5972877333) (lf 8264961094718503436332) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 7969741112153366380552) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 3309933)) (node (node (lf 127005875314855) (lf 8265105214304626065460) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593320968) (lf 9076861011850404134926) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1135037413930401964) (lf 963870386754863158))) (node (node (node (lf 10000375941) (lf 1135007169977434128) (lf 10000375941) (lf 10000375941)) (node (lf 4362461229) (lf 1130537656284774412) (lf 4362461229) (lf 4362461229)) (node (lf 16443482329) (lf 1153051259327840312) (lf 16443482329) (lf 16443482329)) (lf 1153060609606910172)) (node (node (lf 9961448974183116652550) (lf 139648446742556) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925158) (lf 1130534362313244752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755165) (lf 3178801)) (node (node (lf 10478164998020038606868) (lf 9298167914032467279916) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 9002947931467330224136) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 3441021)) (node (node (lf 57727112241161) (lf 117659958689846) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1153040261795479572) (lf 128106595131529) (lf 128106595131529)) (lf 16443662547) (lf 918844280247222339))) (node (node (node (lf 1122439) (lf 1144052852273938448) (lf 1122439) (lf 1122439)) (node (lf 16308936883) (lf 1130531059751780372) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856315822162) (lf 9076861041537218084932) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 141304291885248)) (node (node (lf 5435957261) (lf 7379517376979811090472) (lf 5435957261) (lf 5435957261)) (node (lf 466997) (lf 1130537662727225452) (lf 466997) (lf 466997)) (lf 12986944728738600517712) (lf 3522881)) (node (node (lf 1351843) (lf 8265006131814288850990) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 7674584201973245181964) (lf 1613893) (lf 1613893)) (lf 2023655) (lf 117653516083216)) (node (node (lf 128104447385737) (lf 138551351017536) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 1153052356557783062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135041812513980596) (lf 1144031964036055126))) (node (node (node (lf 900812293645844612) (lf 8264925057125391384604) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 1130533259848810532) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 9003056061838852423768) (lf 5973401673) (lf 5973401673)) (lf 3227913)) (node (node (lf 99516339626117) (lf 139649252048936) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 7674485120582419595272) (lf 516123) (lf 516123)) (lf 876645) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 7084369478396991160372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1892567) (lf 7674584203072756809742) (lf 1892567) (lf 1892567)) (lf 15906726059) (lf 11543273516)) (node (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 9002947946860493013028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1112522164304265398) (lf 918820090991050768))))) (node (node (node (node (node (lf 90119) (lf 783718697226534928) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 138552827412566) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663119) (lf 9076861023945032040484) (lf 1663119) (lf 1663119)) (lf 7986913337)) (node (node (lf 9597722763) (lf 8264952078723155656732) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 1130522264866586662) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272279) (lf 1153055659521900632) (lf 15101272279) (lf 15101272279)) (lf 3244303)) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 6789068426640514777096) (lf 1564851) (lf 1564851)) (lf 1990885) (lf 3473761)) (node (node (lf 30239724199943) (lf 9371765743541136310324) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852101) (lf 9076626824669780443150) (lf 48933703852101) (lf 48933703852101)) (lf 68726792233005) (lf 819754092724666420))) (node (node (node (lf 1409359877) (lf 11677319184) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1130533257969762312) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 1153052357631524902) (lf 123159329734856) (lf 123159329734856)) (lf 2056427)) (node (node (lf 112710479093893) (lf 7896125283639350624284) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669491) (lf 1130522266879852612) (lf 135802102669491) (lf 135802102669491)) (lf 1810635) (lf 3195173)) (node (node (lf 5972860937) (lf 9371810775139363586092) (lf 5972860937) (lf 5972860937)) (node (lf 8389107741) (lf 7969822176946659196936) (lf 8389107741) (lf 8389107741)) (lf 7315693605) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1153003977911222292) (lf 14564335817) (lf 14564335817)) (lf 1648386740300070958) (lf 1144014369366499382))) (node (node (node (lf 13221798021) (lf 918844280247222288) (lf 13221798021) (lf 13221798021)) (node (lf 4362444841) (lf 1130504671069667342) (lf 4362444841) (lf 4362444841)) (node (lf 16443482309) (lf 8707800059272789360708) (lf 16443482309) (lf 16443482309)) (lf 14093884496544902398014)) (node (node (lf 11745222795) (lf 94569274638376) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 1130533263338471512) (lf 1515577) (lf 1515577)) (lf 15101304989) (lf 3424565)) (node (node (lf 1237135) (lf 7084360467899201519662) (lf 1237135) (lf 1237135)) (node (lf 17114325167) (lf 9076861008551869251592) (lf 17114325167) (lf 17114325167)) (lf 7986815079) (lf 3383707)) (node (node (lf 7046897705) (lf 138550679928886) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443753096) (lf 7674674279463350894614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007157) (lf 1135017068199903304))) (node (node (node (lf 1368199) (lf 9371702679952213475356) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 1130504671606538262) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 9002983999846767853648) (lf 14564384979) (lf 14564384979)) (lf 3195139)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 140754334629998) (lf 106115288719529) (lf 106115288719529)) (lf 1585320401323098192) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 7896125293534955274286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 1153029266142167052) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 128108608430249) (lf 138546787147792)) (node (node (lf 8560118005452542083208) (lf 9298077857433082495048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871749) (lf 8560036937906308562980) (lf 130305886871749) (lf 130305886871749)) (lf 69826975031351) (lf 1135030259721961539)))) (node (node (node (node (lf 1138821) (lf 810742494416699408) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1153022670817132582) (lf 1712209) (lf 1712209)) (lf 7852597337)) (node (node (lf 1155085) (lf 7527091322972686172188) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 1130538757541249062) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687688) (lf 1153055660998295662) (lf 123159866687688) (lf 123159866687688)) (lf 3375385)) (node (node (lf 14429642899) (lf 7896017206044386557996) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 1153003977105915912) (lf 2056371) (lf 2056371)) (lf 1892515) (lf 3195235)) (node (node (lf 88859811084653856798556166) (lf 9371810779537410097204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 8707800029585975410702) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590605) (lf 963869282075697204))) (node (node (node (lf 4630618117) (lf 864790088797028368) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 140754333794312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 1153029269094957112) (lf 1728659) (lf 1728659)) (lf 14020088513050138345532)) (node (node (lf 918820095354028164) (lf 8265105201110486532124) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669463) (lf 1130537660042870852) (lf 135802102669463) (lf 135802102669463)) (lf 2056395) (lf 3326245)) (node (node (lf 1261056277933637652) (lf 8265060173910305767468) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8523358271) (lf 7969876220142187741192) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 3506553)) (node (node (lf 2751782949) (lf 105565330604086) (lf 2751782949) (lf 2751782949)) (node (lf 14564270217) (lf 7674674278363839266836) (lf 14564270217) (lf 14564270217)) (lf 17114718439) (lf 1008911880586788928))) (node (node (node (lf 2617319431) (lf 13690830864) (lf 2617319431) (lf 2617319431)) (node (lf 1369119578441187344) (lf 1130537656418992142) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 990910679371776148) (lf 1153035866970128452) (lf 990910679371776148) (lf 990910679371776148)) (lf 1153061709118554302)) (node (node (lf 9346855575561) (lf 8264925063722461151272) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 140754334449752) (lf 4362543159) (lf 4362543159)) (lf 16980353229) (lf 3391803)) (node (node (lf 1581213) (lf 7379517380278345973806) (lf 1581213) (lf 1581213)) (node (lf 12953575609) (lf 7674485122781442850828) (lf 12953575609) (lf 12953575609)) (lf 16040927463) (lf 3539327)) (node (node (lf 92919941079177) (lf 7896125303430559924288) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925323) (lf 7969930271034297679894) (lf 1925323) (lf 1925323)) (lf 16980549875) (lf 1135019267223158860))) (node (node (node (lf 4899282953) (lf 7379472334386467536924) (lf 4899282953) (lf 4899282953)) (node (lf 93089501971846011145191444) (lf 1130533258909286422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650899) (lf 1153049061915164752) (lf 16577650899) (lf 16577650899)) (lf 3416479)) (node (node (lf 945853788350218387) (lf 112161460944936) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565532897448) (lf 5239505895649074839560) (lf 105565532897448) (lf 105565532897448)) (lf 17248821469) (lf 3457357)) (node (node (lf 95119098552453) (lf 117659421818926) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609413) (lf 8707836057283482812428) (lf 15369609413) (lf 15369609413)) (lf 1049465172316979368) (lf 10940022812)) (node (node (lf 3154485291) (lf 138551887888456) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 1153022670682914852) (lf 130306155323533) (lf 130306155323533)) (lf 140204310323415) (lf 17046683715)))) (node (node (node (node (lf 1204359) (lf 918828887084204048) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 1130485978969063432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 8707800042780114944038) (lf 53331750363153) (lf 53331750363153)) (lf 1693418338862694456)) (node (node (lf 42334217707533) (lf 9297978754052024352796) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 1130522266074546232) (lf 65424767508519) (lf 65424767508519)) (lf 761883) (lf 3522841)) (node (node (lf 963870385950048390) (lf 9371756731943835041836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 1153011673687425032) (lf 4362575917) (lf 4362575917)) (lf 1089999768121016482) (lf 3211625)) (node (node (lf 96218610196615) (lf 7896125296833490157620) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 8781623034677966864398) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413930598604) (lf 1144013269854871604))) (node (node (node (lf 10000343173) (lf 864791188308672528) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 1130531059214909452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14161584277) (lf 1153040264211398712) (lf 14161584277) (lf 14161584277)) (lf 9445872513900345131228)) (node (node (lf 918828892453707908) (lf 9298167905236374257692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322663) (lf 140754334285892) (lf 135802505322663) (lf 135802505322663)) (lf 8389402717) (lf 3260711)) (node (node (lf 1286173) (lf 8265105209906579554348) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8560226073697495678984) (lf 12953575607) (lf 12953575607)) (lf 16443613413) (lf 3375485)) (node (node (lf 2751782921) (lf 112162400469046) (lf 2751782921) (lf 2751782921)) (node (lf 114912455598217) (lf 7969930269934786052116) (lf 114912455598217) (lf 114912455598217)) (lf 1144045712696983726) (lf 1135012670153392192))) (node (node (node (lf 9597689991) (lf 15033171984) (lf 9597689991) (lf 9597689991)) (node (lf 3691405331) (lf 1130504671472320532) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269854576788) (lf 1153040265016705092) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 141304358772929)) (node (node (lf 5435957263) (lf 7379508369780556333096) (lf 5435957263) (lf 5435957263)) (node (lf 4362543157) (lf 1130538761970434152) (lf 4362543157) (lf 4362543157)) (lf 8523620447) (lf 3408193)) (node (node (lf 15033958556) (lf 100067235512366) (lf 15033958556) (lf 15033958556)) (node (lf 565315) (lf 1153002877862707212) (lf 565315) (lf 565315)) (lf 16577847527) (lf 105564055535632)) (node (node (lf 128104447402121) (lf 117660629778496) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1153040261929697302) (lf 44535388872717) (lf 44535388872717)) (lf 139104664461493) (lf 14362001475))) (node (node (node (lf 92368171745412) (lf 9371720694350722990108) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716973740181) (lf 140754333909014) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1153051260938453072) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (node (lf 499739) (lf 1152998479547695112) (lf 499739) (lf 499739)) (lf 17248821457) (lf 3424599)) (node (node (lf 125905424130181) (lf 138550143057966) (lf 125905424130181) (lf 125905424130181)) (node (lf 1892553) (lf 9076861010750892507148) (lf 1892553) (lf 1892553)) (lf 7449976939) (lf 810742495423397932)) (node (node (lf 11745452171) (lf 123158993305676) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 8560226089090658467876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144050111280365782) (lf 819740897712504848)))) (node (node (node (node (lf 1335443) (lf 810743593928343568) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1130511267736879112) (lf 7449468967) (lf 7449468967)) (node (lf 14027432137) (lf 1153040263003439142) (lf 14027432137) (lf 14027432137)) (lf 1040507)) (node (node (lf 95118293049483) (lf 9298023790048298139676) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407855654) (lf 1130537659237564472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 778267) (lf 3473693)) (node (node (lf 3825393673) (lf 100067101294636) (lf 3825393673) (lf 3825393673)) (node (lf 4094074909) (lf 8560036922513145774088) (lf 4094074909) (lf 4094074909)) (lf 7047258181) (lf 3162479)) (node (node (lf 100617059360903) (lf 117659824472116) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399365) (lf 1153051256509267982) (lf 14027399365) (lf 14027399365)) (lf 9298226494919463764140) (lf 1008906378532118582))) (node (node (node (lf 11074117765) (lf 918839882200645648) (lf 11074117765) (lf 11074117765)) (node (lf 3154485265) (lf 1130538755796418572) (lf 3154485265) (lf 3154485265)) (node (lf 14832836757) (lf 9076870042139403075640) (lf 14832836757) (lf 14832836757)) (lf 1139548161054703836)) (node (node (lf 1215997189231337482) (lf 9372080982320913285148) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9076653869361651925142) (lf 1130537660848177232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369885) (lf 3211569)) (node (node (lf 10478164998020038606860) (lf 9371954890327439704108) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 1153035862943596552) (lf 12819292335) (lf 12819292335)) (lf 16443547813) (lf 3473789)) (node (node (lf 3825541157) (lf 9371909859828724056118) (lf 3825541157) (lf 3825541157)) (node (lf 128107668971721) (lf 1153049057888632852) (lf 128107668971721) (lf 128107668971721)) (lf 16443662515) (lf 963880277192015939))) (node (node (node (lf 11208351879) (lf 6420223628153316507676) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 1130533258775068692) (lf 12282388627) (lf 12282388627)) (node (lf 12617996333166656897046) (lf 1153052359644790852) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1157564759124213952)) (node (node (lf 5435957257) (lf 7527091329569755938856) (lf 5435957257) (lf 5435957257)) (node (lf 532537) (lf 1130538762238869612) (lf 532537) (lf 532537)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 1368227) (lf 105564793733166) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 7674674273965792755724) (lf 42336097181701) (lf 42336097181701)) (lf 16577781927) (lf 123151745310736)) (node (node (lf 128105521160329) (lf 139650862661696) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827885064449117683724) (lf 1153056754604359702) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023543) (lf 1144031961552699459))) (node (node (node (lf 109962438189190) (lf 95667980976156) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702322573461) (lf 140754334023716) (lf 134702322573461) (lf 134702322573461)) (node (lf 729175) (lf 1153049062452035672) (lf 729175) (lf 729175)) (lf 3293449)) (node (node (lf 10537312389) (lf 9372080988917983051816) (lf 10537312389) (lf 10537312389)) (node (lf 1007679) (lf 7969633025762309292040) (lf 1007679) (lf 1007679)) (lf 827427) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 7527091336166825705524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761415) (lf 1153011674090078222) (lf 1761415) (lf 1761415)) (lf 16040943787) (lf 1144008874291871788)) (node (node (lf 3020251173) (lf 9372081008709192351820) (lf 3020251173) (lf 3020251173)) (node (lf 1712331) (lf 9076734923155465437220) (lf 1712331) (lf 1712331)) (lf 1144050110474928310) (lf 10469212176))))) (node (node (node (node (node (lf 155655) (lf 864783491727163408) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 139652339056726) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 1153052357497307172) (lf 16040681615) (lf 16040681615)) (lf 7986815065)) (node (node (lf 11476770955) (lf 98966515908636) (lf 11476770955) (lf 11476770955)) (node (lf 828761849185206420) (lf 1130531060959739942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384969) (lf 9076861061328427384936) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 5838921751) (lf 9297942734051098345516) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 7674512142180183867400) (lf 1564843) (lf 1564843)) (lf 1876131) (lf 3490145)) (node (node (lf 56628540203047) (lf 7527136372163099492404) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 7674728318260832927758) (lf 57729796874309) (lf 57729796874309)) (lf 13429720636300764741676) (lf 864790088998453300))) (node (node (node (lf 2483101701) (lf 1135002771930857488) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 1130534357481406472) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1153055656166457382) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 112711552835717) (lf 8265060165114212745244) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 1130531062973005892) (lf 105015777091751) (lf 105015777091751)) (lf 2056413) (lf 3227941)) (node (node (lf 5973155861) (lf 7527172396562072010796) (lf 5973155861) (lf 5973155861)) (node (lf 1564735) (lf 8560117987306438590472) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 3252619)) (node (node (lf 8486322021408760414342) (lf 139650057355316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 6789140490831622602772) (lf 15638077641) (lf 15638077641)) (lf 17114718443) (lf 900825483422752832))) (node (node (node (lf 1105927) (lf 1008916274136809488) (lf 1105927) (lf 1105927)) (node (lf 3020234769) (lf 1130511268139532302) (lf 3020234769) (lf 3020234769)) (node (lf 14832672917) (lf 8781587035567761784900) (lf 14832672917) (lf 14832672917)) (lf 14093884496544365527102)) (node (node (lf 11745222791) (lf 6715398561528040243240) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 1130534362850115672) (lf 35737953558581) (lf 35737953558581)) (lf 1810637) (lf 3359031)) (node (node (lf 1564823) (lf 7527082325669036064814) (lf 1564823) (lf 1564823)) (node (lf 2089151) (lf 1153051256106614792) (lf 2089151) (lf 2089151)) (lf 7047274535) (lf 3408255)) (node (node (lf 7046766601) (lf 139650191573046) (lf 7046766601) (lf 7046766601)) (node (lf 1679563) (lf 1153022669743390742) (lf 1679563) (lf 1679563)) (lf 8389566579) (lf 963882476215304259))) (node (node (node (lf 1122313) (lf 6641602571436743295004) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 1130511268676403222) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667287) (lf 9076770976141740277840) (lf 16577667287) (lf 16577667287)) (lf 3219847)) (node (node (lf 14161191059) (lf 9298023796645367906344) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703145) (lf 1130538762775740532) (lf 106115288703145) (lf 106115288703145)) (lf 123709890961617) (lf 3457353)) (node (node (lf 88255274414891845003001860) (lf 112161863598126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758963909) (lf 7969930265536739541004) (lf 13758963909) (lf 13758963909)) (lf 128108474212521) (lf 139648916504592)) (node (node (lf 1044936279962468488) (lf 9371864833728054919240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 1153012775078117412) (lf 112713566560397) (lf 112713566560397)) (lf 140204310421719) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 819749693805658128) (lf 1204357) (lf 1204357)) (node (lf 95119165653132) (lf 1130480481410842632) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395977) (lf 7674728331454972461094) (lf 53331750395977) (lf 53331750395977)) (lf 7852597305)) (node (node (lf 42333143932939) (lf 7896026204447548293148) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098979476296204436) (lf 140754334040102) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778333) (lf 1153056760509939822) (lf 778333) (lf 778333)) (lf 3408153)) (node (node (lf 12282159239) (lf 8264952087519248678956) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 6789140484234552836104) (lf 2056363) (lf 2056363)) (lf 1990891) (lf 3309923)) (node (node (lf 88859811120682653817520134) (lf 7527172400960118521908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 8781587005880947834894) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590573) (lf 1008905283517022260))) (node (node (node (lf 4630683653) (lf 12080021520) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1130484879725854732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564352197) (lf 7969930289725995352120) (lf 14564352197) (lf 14564352197)) (lf 141304224719085)) (node (node (lf 918828891447050372) (lf 117658213859356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 1130538759554515012) (lf 100617327796375) (lf 100617327796375)) (lf 137453719142602) (lf 3162407)) (node (node (lf 1261056277933637640) (lf 112161729380396) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4228309039) (lf 8560172030501967134728) (lf 4228309039) (lf 4228309039)) (lf 16443580645) (lf 3539321)) (node (node (lf 22542605918217) (lf 9298023804341949300790) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 1153022669609173012) (lf 15638012041) (lf 15638012041)) (lf 140203773452463) (lf 1008911876090257472))) (node (node (node (lf 1543626759) (lf 1135019264605519888) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474180055056) (lf 1130538755930636302) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1098999269854691476) (lf 8560262135479863541828) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1148555360443678910)) (node (node (lf 1140973581) (lf 95668786282536) (lf 1140973581) (lf 1140973581)) (node (lf 4362543159) (lf 1130533264412213352) (lf 4362543159) (lf 4362543159)) (lf 14832738461) (lf 3506491)) (node (node (lf 1843357) (lf 7527091332868290822190) (lf 1843357) (lf 1843357)) (node (lf 17248559295) (lf 7969633027961332547596) (lf 17248559295) (lf 17248559295)) (lf 16577798375) (lf 95668450738192)) (node (node (lf 128104447402149) (lf 112163071557696) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663115) (lf 8707800033984021921814) (lf 1663115) (lf 1663115)) (lf 139104664576181) (lf 1135019264605519939))) (node (node (node (lf 79791760605864921497911300) (lf 8264916049926136627228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93091568025198314593337380) (lf 1130534358420930582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 8781713142954398154832) (lf 14430134423) (lf 14430134423)) (lf 3449251)) (node (node (lf 1220629) (lf 9298077839840896450600) (lf 1220629) (lf 1220629)) (node (lf 105565532881064) (lf 6789032397843495747592) (lf 105565532881064) (lf 105565532881064)) (lf 141302345441489) (lf 3244369)) (node (node (lf 125905692598437) (lf 123156980039726) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758931077) (lf 9076770938758344933388) (lf 13758931077) (lf 13758931077)) (lf 1049465172316979368) (lf 10469531676)) (node (node (lf 11745468587) (lf 139651399532616) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 7674728330355460833316) (lf 130306960629957) (lf 130306960629957)) (lf 140204310323383) (lf 1144052854756982908)))) (node (node (node (node (lf 1335431) (lf 11543085072) (lf 1335431) (lf 1335431)) (node (lf 129753983254668) (lf 1130493675550572552) (lf 129753983254668) (lf 129753983254668)) (node (lf 1513254010118275088) (lf 8781587019075087368230) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1693418338057388088)) (node (node (lf 42333143932933) (lf 9371765730346996776988) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508503) (lf 1130531062167699512) (lf 65424767508503) (lf 65424767508503)) (lf 778323) (lf 3375389)) (node (node (lf 1543675913) (lf 7084369473998944649260) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 6789149491433807593480) (lf 4362575901) (lf 4362575901)) (lf 1876069) (lf 3309929)) (node (node (lf 127005338443943) (lf 112162266251316) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 9076770939857856561166) (lf 57730333745161) (lf 57730333745161)) (lf 1135037413930598572) (lf 864791188510081078))) (node (node (node (lf 11074084997) (lf 918834384642424848) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 1130533258238197772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 1153049060304551992) (lf 16443400341) (lf 16443400341)) (lf 1153060609606975724)) (node (node (lf 1171471) (lf 9371954881531346681884) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 1130522267685158992) (lf 135801968320663) (lf 135801968320663)) (lf 6510321693) (lf 3309863)) (node (node (lf 10478020865789331144716) (lf 117659287601196) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 8707800026287440527368) (lf 12953575599) (lf 12953575599)) (lf 15906676933) (lf 3391869)) (node (node (lf 7046766631) (lf 9298077847537477845046) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906181) (lf 8707800032884510294036) (lf 128107668906181) (lf 128107668906181)) (lf 7986913395) (lf 1135012667535679552))) (node (node (node (lf 10134560903) (lf 16912449552) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 1130511268542185492) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 9003056050843736145988) (lf 1761367) (lf 1761367)) (lf 141304224555201)) (node (node (lf 1140957193) (lf 8264952085320225423400) (lf 1140957193) (lf 1140957193)) (node (lf 4362543157) (lf 140754334580840) (lf 4362543157) (lf 4362543157)) (lf 8523604055) (lf 3440961)) (node (node (lf 303139) (lf 9297978763947629002798) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1153003977374351372) (lf 614467) (lf 614467)) (lf 1958119) (lf 105557613084688)) (node (node (lf 101716168319113) (lf 9371909865326282195008) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 1153049058022850582) (lf 59928820162573) (lf 59928820162573)) (lf 16980549813) (lf 1135024764781297750))) (node (node (node (lf 109960357789828) (lf 6641611578635998052380) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025331) (lf 1130504672546062372) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288983) (lf 1153052360450097232) (lf 6510288983) (lf 6510288983)) (lf 3178761)) (node (node (lf 10537312403) (lf 9298167911833444024360) (lf 10537312403) (lf 10537312403)) (node (lf 1007677) (lf 6051171642093026263048) (lf 1007677) (lf 1007677)) (lf 1153045214430691536) (lf 3490135)) (node (node (lf 99517413499013) (lf 139649654702126) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646727) (lf 6789068429939049660430) (lf 1646727) (lf 1646727)) (lf 16040960235) (lf 864785690951942188)) (node (node (lf 15772016811) (lf 9298167931624653324364) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 8707800041680603316260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144050111280365750) (lf 864776894657298448)))) (node (node (node (node (lf 729663413244969092) (lf 819750793317302288) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7449468943) (lf 1130517864806744072) (lf 7449468943) (lf 7449468943)) (node (lf 15101206733) (lf 1153049059096592422) (lf 15101206733) (lf 15101206733)) (lf 2072827)) (node (node (lf 112710479093899) (lf 7527172387765978988572) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 1130538758749208632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 680011) (lf 3490077)) (node (node (lf 5972877321) (lf 9297978762848117375020) (lf 5972877321) (lf 5972877321)) (node (lf 8389107765) (lf 1153012773199069192) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 3244399)) (node (node (lf 127005875364007) (lf 9371909858729212428340) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 1153052356020912142) (lf 14564270277) (lf 14564270277)) (lf 1135037413527748780) (lf 12215148598))) (node (node (node (lf 13221601413) (lf 12885426192) (lf 13221601413) (lf 13221601413)) (node (lf 4362461225) (lf 140754333827084) (lf 4362461225) (lf 4362461225)) (node (lf 16443449541) (lf 1153052358839484472) (lf 16443449541) (lf 16443449541)) (lf 2089087)) (node (node (lf 1215997189231337478) (lf 6420241649148895789096) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9076626847213796245654) (lf 1130538760359821392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843421) (lf 3244337)) (node (node (lf 10537312397) (lf 138550008840236) (lf 10537312397) (lf 10537312397)) (node (lf 1564855) (lf 8560262102494514708488) (lf 1564855) (lf 1564855)) (lf 15369543845) (lf 3506557)) (node (node (lf 2751766537) (lf 123157516910646) (lf 2751766537) (lf 2751766537)) (node (lf 119311039013001) (lf 9076861015148939018260) (lf 119311039013001) (lf 119311039013001)) (lf 16577880275) (lf 1008916274136809539))) (node (node (node (lf 1171591) (lf 7527028272577902870556) (lf 1171591) (lf 1171591)) (node (lf 16308953267) (lf 1130534358286712852) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 8560262142076933308496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1157564759124213952)) (node (node (lf 10035389073414974177288) (lf 100066832859176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 466985) (lf 140754334613612) (lf 466985) (lf 466985)) (lf 1585320401457348696) (lf 3195205)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 11953940561512800755778) (lf 7969822179145682452492) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1892519) (lf 1335312)) (node (node (lf 828755251310133384) (lf 9372081002112122585152) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947084) (lf 6789149506826970382372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523800663) (lf 15033720928))) (node (node (node (lf 109962438189188) (lf 9297942725255005323292) (lf 109962438189188) (lf 109962438189188)) (node (lf 101716973625493) (lf 1130504672680280102) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 9076861052532334362712) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 12147990677) (lf 6715398563727063498796) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 8707502788712033533960) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 3375457)) (node (node (lf 8412526040113556504708) (lf 7896026217641687826484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1892487) (lf 7674593210272011567118) (lf 1892487) (lf 1892487)) (lf 9224444023324234301610) (lf 864786790463569966)) (node (node (lf 3020201997) (lf 123159664394326) (lf 3020201997) (lf 3020201997)) (node (lf 1958097) (lf 1153035864822644772) (lf 1958097) (lf 1958097)) (lf 9372058511608756486326) (lf 1134992876326060048))))))
set_option maxRecDepth 524288 in
private def p25168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x374e13a83109b930f1c2054d5182b235426e2c11d02522f046bd8bf28b0f15d42c34dc3827e02b26cccd9901ae2d6a6cccdc31b8a36626bdc5511af537162a88a79023e045c5f98ba90756362c1c083c708ca10f42574d7b875635ea6e1c0d316f50fc61f883709b8314c46e04dab88da12ba6ccc1451781363e1aa83629a3b153c1d58d1c9b1700ec0698d8f16f5167e09f803b01590ad65fa859f056a372415a81ab0a2e154c2b544fd8a4e2fea15ac51709fa13e46d58bf3056a145c6c58dab17e615446cc8da8856b2f840268dc485630ac415a83109b5715441d585689b1713f427c8bf70a42148c5fd8bef1ba210fc5f98d8b009a36ac5f04d8b9b1619f437e86b71b56370c5f04dab83a636a22cfcbf51b56167a6e6c7330e1a13fa0d3c15d034d36ae6e48dcd17e615440948daa9ba315441d08dcf8a6215ba6e6c1ab1b970eac2b84dc9836a2f826e3c11f17e537166c5867d0dfa1adc6e1c18d043a086c5fc840916f536662968d989aa3152c6a84dc1874215a26dfc2ab034d36d629685689b33074c2b5459f97ea36d45f98d9917c201346c586790e661b7c2cf83a11b762fba2cfc5511b76167c5f74dbb86aa36ea6c5c55114f201bc09280210052362c5d48bef074214c41b883811b7b10a422383e7095d36ee01483629b730dcc2fa4d999b6a2fcc2a88d991b5736ac5f44d999b6a36626dbc1f7062135266a486de9b6b15441d5838108d2119c5e08bfd009636c433e86fd0d6e36d45f081590a960a640c74db58aa20eac1c08469178204745f48db383a615c2690c5531a4136c6037811700522ea46d7c44117dd36b610d818c9b57348408f8bc09b5304a45f44da797fe119c279848c9b4336842464da5824a2ea26d1c063023a2f026d0c4f317fd367e28785b49b3b08740c64d9b86aa149c1b14d9982522fca6cbc5f70b5214526cac42908e5364e2048bf89b2300ec6c7c13f1aa9363614c8d789b17009c0118b5a9b131bf433e4d8780ae01ea160c55b00b60e0215fc2bf060a0b026c2c0331ac5360e297856e9af305646bc4d81806e016c03d4d7f82b2086c0c680b981721acc6bec7270d0935ee23483809af3151c029818e9aef07746bac3c300f935ce0b88101051d335e0328cd699c30d14670459f8a6215a22cdc0e30205140e2cf85030b3535c629f817e886b10d42574d6f810a02aa6b6c5b90bb535ae19e82b89ad3140428185b4914f02544534d678da21c626b2c0ff0515358e04280ae8bfb188430f865c8bf317e428585fc9ac305740d4c55d0351357e19b8ce49abb0a7c3a486c98e561b226adc5550c9217da6acc6210621355e108821703e202b26aac0850159170e21585c29aa7057c0f8801e9aa30a540c74d4f84ae0c426a6c15d0ab214526a5c6db0ced1a9603786a51a931ccc33c46bf8e4e1afa6a3c563031a351636d87128de31bf437846bb8e621aea6a1c7310ced35063008abe9a7f07bc1164d3d8a2a188c2df84ae9a770edc2b447378a9a15aa336c7370cda1c0426f47298e761854337c66f0e5134e61aa836082cb055c0b246298c3618a269bc05700ed16ee31185ba9a6b0d5428e838706c134ce21984ae8b7716ec2574d318bae18e205ac3470c9902c6058800d016934be263836707e934b62e985cd0a2934ae30e85df0c8134a619185850c59124e38387090db10f862bb807e87bb0f7424983e08ccf0cec326463b899a18ea03fc61f0c7218ec2dc85350a2901f603f800b00f9199600486670cc9349e27086471a4b324c37f46918e561a42691c3450c9d15b629981cf0ad934860ae82a903a6069a68fc51f02c934762338380888b10cc22284ae9a370adc6824d1984be0c4268bc5510701345612b82ba9a27038c08a464f8c42193a688c429095d343e26384ae9a1b07bc107471d8e621c72685c46f095d342629f804506e11b8e37e86e29a0f1ccc3524d058b7217ea356c469074a0e02072c0e5062119ae33586ac9a07332c1b14d01812602544384cff8aae157c1174cfd89820f1c20f83f499f705b400f4cf5880233d267cc5a1046533de29c859899eb0ffc1194cf38c4206a42ac855d0c9d33c62ae81a699df05740d44ced83de33ae2d980cb046533a607e80f7003d339e0658ce583de08ca671c4c70899338631085b30c99337e0ae855f035119564fa8655139d33764fa865113f11a26390868899b7187c31d4cd98e661b7a66bc55f034d1bce3a286f299ab1a643804cd3992a1c0237bc7090ded1bd633786f499a31b8c37e86aa999f13341fc4ccd8d8a1cac34d4ccb8dbe1ccc38a4cc98b960c7c3154cc78d8a1cac39d47438e861d143604cc583de08ba2b9c1ef0b2205bc10845718ae214042b94cc389ca1cfa660c08d0b0232e265fc10106de115265ecc930e6932ce18e8cb29977057c0b08310997307bc1094cb7879612ba65ac61f0b2618f264ec61b193932ce30d84bd0b9618aa64fc329193d32c6650834a995f1b5434cc7390d3132b60b5820e8d871ce43614cab84e63292654c0ef0b8a113a653c257194b07bc1884ca3826612f409d4ca1992a1b5233ac6750de6117a64fc253053d327625e862a99371a8c36dc7310d5d19ce33986da9933038c00f4c978852113a0f2c17103c9325639c873699271d143a14c91811a084a338c7430e8a1b4a272c6710d3d138e272848f09c5) (q (ReplayFast.packedGroup 6 0x2ffc2d286b48d17014c1b0803500b60ad42a3807707060e8c5f7851d0d151ad62dc86491b711a2e6a38d928d0b0ad40db836100a6016c2a381590d09169615a855b0e3104261b0805300b60ad41d68da517fa0a640db8d790d721ad436887210e461a2c2d28def01c204222d2c2b506c236945fe83ad00b6151c22b83810aae2fe410e85df0b4936ce04180ba86c700bc1b14daf827e040c00c80aa9a8f06dc6a34da9875a016c2ab838108ca100c21dc43b095d369e0e8807c9b4b0eb423382c0994f15dc2ca43f18a6e0fc2367c33d194d1a7e34f83030e121b3a6c3c0e31b0d368e02c81d116b5368636886b89b3b07142b14d87856e04526bdc3c707ed359e02a8076962315545884d4782b208746a34d459a8a158a1dcc0390772361a691c115001e01d2678c15d056e33c25adc15d16b534762348da086c70d5428e8362886b111c21a4d0382b2088c0c6418f82b2063a588c6490be906a6030815d056e06a233ec00300dd0d8658883610cfa0ad408f8bc108e21c6266bc13f020519f615a8b1106c219f408f8bc100c604945d48d13055a1c663038bfc8d0705746d2467f818a007a33ecb111b520d8227ec1591b390d865f98b11056a0d841c78bef09fa11a46fb44fd97e60d841c18da086c32fcc5888361175213f42348df489fb2c445f9868306c22ea40918be90e32009415a81c7022e2f046d0867d0cfe2ff427e806e8e3301346d3815d17c119fe069814516f513f627e867e8cfb018c2ad82ad05d6045468280e9051913f6368871909f911560ae82ab19ad0d865f9868308aa2fa41b0846717fa0ad43008bfb17fe0a0c1a882ee86c32fcc22a8be916220ad41b08bc100c6038c08a82ad0cf913f615a81c71a390d8615a804b09fa2f841b0855b0cfb110c6b38bfc86c30ad40e38d230cfa01bc0698b7b00be368c6818361073e2fba33ec2b50a8e071c33f867d0da21bf438c86b71b4635ea6d3c04d00962f845e08da58552335a22acbf3056a183c22a4da380be0ad41c0839f08122fbc5fc8d8b8a3a150c2b14d7b9b5a2dea6a1c0d700dd2d6e2ae8dbe8dbf15e42574683856a15840f481e31622071c36f8bc100c20aa42af846919be0e0410c80cb07060e7c5bd8bef0092034c01480bf00de350c341473384160c4236fc2b50ac207a40f18b11038e012c08b8ba900ca157c6818383073e2fbc28e84fd08ce2ff42a2856306c300a415a851d06aa071c38a87170e661bf436f867d06c201bc1e880d71b162d6a27ec0650abe340c1c184fd17fa0ad42218d678c022fea27ec15d056a071c15585f9035216cc5fc854309f9340e15a81c70702119c5fe8545088213f41c78bee89fb0ad422084fd17de158c1aa80291a05348e0148dae9a3b0ad41cf8bef0a3a0e0c2a2856297eb19fc6b3856294f3359c33f470d8b66348a15acda3056a2c445fa81dd1bf10ad66d981b517ea154415a838314f21c345e08063070235ec2378bf3071a2fbc2988da48e1b1c346d9829917fa371c386829117ea154415a83831bd51c3615a8bf51be614c45f7838d17e61c345e08bf780c635ea386c2b517ea37cc2988bef071a2fcc1aa852d17ee14bc5fd85171b6601340ac8a791a3a017c5bd821b03121ac4399870d022e2ea421e8da717fa152c2db84ff0aea2fe42018431886212ba6d3cbf51be614c45f782b5071a2fcc1c18da69a3b0ad45fa8df30a622fbc1c68bf306aa14b45fb852f17f6145c6d9804d02b215441c18a79070234742328bfd0a9616dc0c786b10e66045c3868ba909fe10f42ba84af08062fe26d2cdc51b4937ce15a838317ea37962a885689bc7018c23883809b672f845fa8da3056a0e0c6d94de1898e113a6d1cbe91b46016c6f08bf3024e37cc01a8ba89bc32fd46d1805b1af637826e2c04306e2111c6fe4da397d22c446d18dc517d22c445fa82b51bc62fec3028bfd1a3a2fcc1c68bef03be37426f1c2b507062fd42a88dc50a5e077c2b74d2789aa349a6e2c2b507062fd42a880651b8a0eec0ea856f0a5e37945fa82b507062fa46bd8de29b8b2c445fa80651b8a2fa26fec3c7095d37ee01c807a8e631cc4341471f8e4e1c7a2c3c2030a460f642c34df9856a0e0c2b88bf48d5f1abc1264df788822ea46fac117178137ce15a838300ed1aee0ac86ba9be300d403d4ded8b4636c635c86d10e451a1610d818d0d661c9c3428ded0176020c6d84de197d20ad41c18de1178137be6ef8ba89bdb033c6d8cd9916b51b2e3a286cb06050fee26383fa856b2fd415a805f16f6016c5888063178201945f080471b8e0eac0ac8551036a034c10d8db10cfa1bf435b8dad0312152c1488bfd1bd7119c2fd85050ad137062a88dc09b5b05640da8dac9bd316e42fa4ddd835601f215acbf5056a37745884de19bc201da6f3c15d19ad378e6f18bc09bbf00d403b4ddd8aa20ebc6ee8d7b1bbe2fa40ee8d831ba2379603d803508a1377e2a883af070237742388bfd1af6182c5f94ddd875e376c5e08be91bba34746ef4de380f6378601a81191751377e5e08be917fa04643028ba908ab110c5fd445188a2128c22a4ddd82422fca6ecc11b1bb1376e0ee807c9bb32ea46ebc03500e9373e01980748d77063412786af8d761aba6ccc03300ed0eee2a981d50776373a15acbf51b320ad21f8c03f07e113f6220844309fa2fba6eac2ad05d9) (ReplayFast.packedGroup 6 0xeee0e285a50c1e322c21f8c5b04ce0e1c5fc8b750066365c6b38b9a84cf169456e8267190e183c2a18c8b1b523222133c5410b4a0f0c1dd8c7304ce06ac0de856f0a6630121ddc5a507860eec6988c228777152470b42678b4a38441338c230a9232245fb840917b22e6c029829304360622133c5a50786150427c82c515ba01641dd81d50dca316c6f88d83180a00c45df828f005e099c46a86ab0dc60d945f4840f090a235a708c5a5078613e456e86b10d66341c6be8e11184601641dd81d50dca316c6f88c05005e2efa708c5a507861524644805b17ee10245ec8b9b00a6086c06a80bb1b323842710c02b03fe0592017c02f04ce059a705c0530526063a704c51b18b610fc6454ddd8106033c6bf4dd788822efa6c2c53d02f91b960ed803700b23892335c6e50cd6059a64cc449191516966eb805718fe16940108039006e00cc62d8c0516ea07fc64c8d85190e345c2378ddd03fe14ac56e8e2702ca0e143558c730dc60ff41b284af07a212fc2124d8583820e2c7134c9987060ebc71381c1190d16966eb8c7f1c122e6c2d281ab1b39169602b85a5184634dc1c183a3075e0ea462d8c8718e614742a3856317f21c545ba8cd9010a36141b18c05177e056c64c45a580ae01dc2d28c39075e38b2704cdd718fe02dc69b83af190e382c61185a51c1138460418b749baf375c5ba803300b638446438e13875e01da708c05b1c22375c5ba80331c26308c03b8e0b8706382a709c05b17b2375c5ba803318fe38a403a4e119bae2dd4019805500ea375c5ba8bd918fe38847088c2303a207547094e2d8c26321a708c3831c2230140d583a3075e316c64385471b0938866eb8b7500aa366270fc54d0ad1383610e8e0c9c23075c7084dd797b231fc6eb8b9b1c42387a715c03700ed387e02a8e1e9c4f14ac0b28cd11b1d38860468e2107460ea462d8c7307f60f544264e2181b60ea46394e1d9a0e1c542b14dd797b231fc04180cf1c42387402d8dd70356389c6118e2983a23842713cbc10a8e0ebc6434e1d9c3a2f62712c5530a66069c0d2817d0d9e05ea711c53f02f938865ec8c7f00b6387e03b80351c3b046c5df4e1b877e01f270cc53f02f5382e1d18e0a9c2f0ffc6444e158882316a709ce09190d38460908c389c1f00dc03a4d858062147c2b1871519b2341c69c816507a207ec6c24e0d88123222705cc5b036e365c5cd4e098c2630e2703c0311b1d365e2a38d969c0b0e0c1cf8bfd18b5380e2a381bb031938060ae855f019632d46774dff845615646774dfb84562fba65ac10b003d2fe665a8bf89bf30cfc15e4431887a10c268dc55d1a3537de105857b1b8d37ae19a83528943137c250870089f713ec6f54df584ae0a1a6f9c55d034937be09f828e9b8707dc28a40bf8952102a05ec3c7079e370a002c0bf000a02f26f5c21f0b45378e28485949bb315f46e3c08703f136fe5fc83d51b7d371602d80749a6b0f4c69a4dbf99be105a6dcc4c71b5f0f1c1f94dad86820c426cec05700e918d626186349b2f14742b187130db62ffa6c9c13f0115361e07c80ec97f300b45fc4d718b722c426a3c33f029534ee10d818c9a63075403e4d2b807234a629883709a43095c1444d1f8072347602d807697d700bc6cd407983aa016403c4be58a9e37a25efcbe517d606dc5ef4cf3889a12a41fa4cf1878e0fd266fc6cd0dc1332e02d8d1699930f2c0454cbf87aa34e265acccb17f9327e5fe851d005e1c5464eccd91b1d2ffe028821b0a8e06325fec51d0ac52fee2ab838097f30f5469a4bf38a6e0dc25f2c1c503662f925f7c55903492fa62af838097c315546cb4bc180a235fa5d4c03b1b5d2dee2a38d468e8b14646ce4739876e37ea395c15d19e51c9e0308d868e4b01346d6472382ae347a388c61b1a511c3e30f8d308e13135c69547078a6234ea37ec4c7197d04ee099813a82d3055c0b4416782ae059a09ec133027904de0998136827304cc09c435f86aa0d7a1b2c35506c91bee1638c9e832305640c8418982b206220c6c1590319062e0ac818a8c87187432146458c3a1912320c61d0c811b7630d8cc88c57186c315462d8c3618b2323c61d0c8d0d8e1c583628d431b7435046958dba1a52377c7090e0d1a4e384869280131bf400446ed8e4a1bb2373c7250dcd1a1e39286868d8b1cac36244a18e721282181c73906051bae39c86ea8d8f1d1436346cd8e4e1bba27fc71109fd19a638784fe89431bec25043038d9a0c0a004c66900111c860ad8d708b87188c2e1463b8c3e18ea333c6210ccd1ab603186ac8adb154c2b641f982be07e2325c6210c951936310864c834b05740d2417f82b605fa0bec15b02f905ee0ad817a8aff18942bf46398c3e18e231bc61f0c6d18d630f863484c70584131463d8c3e18f238cc32519391b460308cf08d73156c6f146b580c2348205ac62101691a2e0328cde8d0b133465a436187d60dc215ac30b060e0aea084c36102120ad45f983ad1a3916960e88682856b042415a86130c0e18345f48bfd17f611c42ad82ad1a0904261b08bc1021201642d28be902322ea46ef85a517d22f040908bf3075a0d822d2c3610b4a2fcc08481d1075a01f22d2c3610212074402c8dd9178104265e08be100a604245f9811b17521a2c5bd8685056a151c1b0838307462fbc28e8d470c0e18345fc8bfd17f6))) (q (q (ReplayFast.packedGroup 6 0x3660378c9d0cf102e62be81f881030e5403cc3ff18e5000e64480790102321c0018b750172036460280e78a3e150c70e8e2081b30e8463f80e701b10e8606c86770db6322403c802b168a0e84611804d054d0e8606c8d890e2e02e46448081190e150c03c8bfd0ac6316c28b851b0c2601146458c390502072c0be414183961a0a06cc0d917b200ac5a283a1009205021d0c0b900562d140018b75004601e46a140d9817200ac5a2800316ea008c03c804b1a86362438b86770db60364602802b168a012c05c8c890102321c2a1807901ce31fc2b18bfd0a2e146c3098c5b191630e4022828102fa072c1538c2281cf362438b80b919120204643854300f2158c5fe8e0881b302046438c8900f202e428f802b168a000c5ba804b01b2039c63940d98046150c06c8bf500dd039e0158b4500062dd40738081190e147c0158b45009602e40018b75004601e403786791a0e388205cc0b908ca2f6205cc00316ea0204643802b168a0e54639839718fe0e8464486ad0abe10046118b9b009a088c04180b9078511960408c8700562d141cb8c7f071e316c08b8dd68877119425743a180562d14073c0cd0dc9000e0408c8700562d140018395072e0e3c6398c7f18b60d8428084410d5a2fe2001c081190e039c602851f1912150c03c83a117ea000a1d0c02b168a012c0248bd9028305145cd4003800601e40158b4500de034c06e872281cf000c03c802b168a039c5cd80490282034c037414181ce2e6c6448081190e150c03c86771b121c7438b84fb0ac5039e01e808501ce2efc0018c890102321c2008c7300be150c03c802b168a0374424812518fe381438b8d8900de012c0268bd91c02308a073c02b168a00f40ad843b1736017c042801f01c62f64025800300f20e84037867b0d9a039c56e840109fa31cc0a0841707a235521d0c3a1080231ca21dc03d000600ac5a2804919120204643854300f2087c069806f0cf6362435f8717049a2ff42b181fb18b6146c390828519150f0e1118e02800700ac5a28add0002000c0138029004a301462d8bbf0a7e0d8463983a108762e6c6448081190e150c03c802b168a35fc404884918460e7c0e583c28877101421a43a1805603745a24361873a069205dc125177d02060158b450176037463984010101069601f8360817700ac5a280bb009601345ec843b184502ee6a58081080231cc02f802b168a2b740d280bb004e00a40118c0518b62dd41d08d091b7a345a0d2c02b168a0e4c1c48e1518fd02ee6448081080231cc02f807900562d1403786790cee19ec66c86db0d7e1b341538c2302ba06945ba8085007602ec00f80e317b106960d280410086301465f8c5a834b105c1e883d518b614c41dd40bb820a322403c82a718460574040840118e6017c2a88085007602ec67781a5003e073c12e81d3027e0af41838211082e0f4405944fd880a12ba153c54909f902ee01d808100f2086412681fb013704fc6b74081991200ac5a28b9b0092087c06985a51872026c36d87310e4a308c2a981d3017602040418b7500ca379c0d282a7046607bc340813f007602aa340cb9b0b4a30e40158b451912026c36d872518461ad45fc409b8b4a30e4706802b168a034c02480790cee1a04351806f02ce2dd40418d4b02ce2dd41c1802b168a2b7404d8c5b07120e346398c7f07fa10c204dce0d0a62010c6ee8371180a0f440ff809a82cf0e0c706802b168a1a9c5df803b1bba30140b38c5b088231fc1c985311b51059e3538bbf0a56059c0b2826503f62ea2706c02b168a00840138025180a2efc6eec1d90a6636fe13f817c9b530d8463947258a921c922d2c02b168a04a408e85a4997f14ac65f4d97879215fa6bac2570579352e3538bbe877f01bc6a5818c80f301e41df8c8700562d140da81c3037e308c61c8c050d6a01045fcc02f17b11c8e63986e588022e6a353c02b168a045c09285a597b22fdc63f443b80562d1435a8bf7078730e40948c7e877f00ac0e38b4487770e841b842678abe069203cc02b168a01e40df8c0480f300ac5a28267187201e40da8c2284cf00ac0e18b4480f306ac0158b45038e321c29986b502fa2f6413f802f822e2efa015c5a50056016c1d68d988057099c0d5802f18720744611807917b2014c0ee8c870a8e075c6028b75005607fc39186a30db634ec5cd8e0d03190ee61d6807a84cf01f41d685a480f32dd42d280790772316c1338383077e0f0c6398c8701b636fa133cb7500fa01e60178c390356075c0ee81d1180a321c611851f03fe388435186a70db61afc5ff8b9b080231cc06d8e0d049900be2d283bb1aea00bc5fb8bd8805f04145fc8c73005e2dd406d83bb058a076c0ea8c05042e308c15f81ff0526203a017c5a507760f0c0198d3717b200bc62d8441087500be1dd80331aea076c60280310a5616941e1807918461b941338e0b0d62341c0b2802f02ce07ec5df826517511b961dd8add037a06cc60286e5184535d62d28d750775359e278848c97f316941dd8add17ee0ff45ec8431087704645df43bb97f2308c02c8c870b4a0eec63983bf0c1e322c56e8be908ca0ff421d4bf980b6321c5fc8b75077631cc0e2826708022e6c698c0511bb92fe62d28c87077631cc1df8d98877716941d681c50b4a183c645843f18b6099c1c38bf916ea0eec61180591b31) (ReplayFast.packedGroup 6 0x17a428a4e93898e3a4a752c42b08953a8e1948cb09d4319cc1a54e9f883a34ba74ec41d1af53a6e2d48d969d330b3c1a54e97867e0c4274ac2dd06953a4e1b38dae9d2305ac72f828c9d1f12a41f94e8d81fe02a40a14e8b83ea0eea744c4bd1afd3a1e0b58e809d0b0c2c10a4e83827e0a1a6fcc2571bf13a060f782109a4f18746934de58a8e379262dc31b18b538ce1218e32876f14c41db46f7863a1bda073c1c101cd02f601d80bc9c4f00c47134d3b80a234ea73fc3211c191a76198869c9cbb0c9472e4e5b8982396a5ffc1b717fd38660228e189cfb134431c4be980ca2fa2390c0450e4139ee1a285af032e3312706c4bb1c1939e625b831d0902137c66a8e049cef13d42124e7581fa050a39bc325097a1a6464a813b0e6e1c626b5c1931ad51a7626b869c9ce70f1c20f840a9ca312ec7284e718686032c0a54e6f89aa137a736c2590e6139ae3318ce09cd3134c25b84de9a8f044c6a34e678982107c27b4e6589be398e692864487770cf41dd4e61868e192a72fc30b02d60842398c22f0466021439846c18d820a2272ec4bd0279396e1e3841f07ed396609e8e578d421d043164e55890a13da729c5930c753946049813c9c9f0a1c726c0f51aa5380e0b581e887df0d1c0a543e587ca0fbc25742a38a6a38a2150c2a305f20a82695c04d1c051ce602c81d50e710ebe01583af1a56392e26383c71a21392602b8d129a8b119c2fc418d9a8a0632723c2bd0d153916018852b02c9390e0ca822c9c8303c409b4e3f8a3a38f62a38562816707ec0594e3b8a3a34e271cc39d07d23422712c03d1c4938de2f882c29c4b14e4106817a9937326c0b246a58a5600c4352816499bf337c69c4de58a3206ec2b14cd1897a0c94316426780ca099a35ec3c3049b1af412646af843a1abc15348138a5a37920b3c0310a56204c0b348458a6e00e41da8e249027334469c47f9908a1fe404c88129c6b209441f8e338476205a718c04108a538be64d818c878707041e14e2d8086166a714c5771a990ec629b83b11c4b0fa41b84e118c5e112a2b7c52d077a15a21dbc3b70add05a60b489279c221aaa436c81310da024c4934e1d807200d42264e179a723524037471b8e361b8c69c46bd9a0e1af270ac4670579384637183649bdb37b40c6470f89921c3a706c0990279382629b85350895381625b86f69c030434088801e9bff10a4243844c9bf7173c2ea85149bbb135433d8d2509bd275e26984d513ad375e25b8d7e8cf70cc433d4d339a660fca6dec4b71afe335426f4da9896e35fc66a84e09b3f02940a14d7f8642024409e4d4b86720d1c3304ccb832608c2392c4d119b508d62d98231846a0c1c118471189661c943884cc783260afa645c4c3191532fe25a86dc997b128c2394c9d8d722fa415d4c99879e022a39bc0ef0e6d322e32b8cda8a17142c6cf4c89832a067417547298e521c62643c193045d31fe29e85390c7919ee26a867a98e712e43884c5b85fe07f41374c39832a007a334c19d1ad5002600486689737135c5cd4c23865a1912602c67708bd1cb6377872c97f3130c328834119b6192c326858b00fd2fd60b581de97b3095c1454bbf83320ae2372c31f0dca18aa03fc55500fd191e64986469753097421680ec9737177c3224b75864a12f42c0862c968b05ac39e8add8c5e084239ec16b05111cee1bd85148e6f1714145473180ba007a392c73f0dde136a391c47709c51bde078813a8dcb331c13846c18616084235ac58511711a9e65e862a8d3b17943224683820e0a7a340c3310cf71784322467987b61bb434e46778dee1d2a30cc73b0cde18622dec73d0dda0f7a2d2c6990d1d14a610781f30b2913ee0218bf2887314d42ed850f0b290eee0c9822c82cf14ac710402b875e332a001c003081200aa040c05d1bfd012629f83b1034900be02e8dfa805700ac5a2802f1846020402481af0776010460240798d8209c2024c07900562d145cd804902ce316c014843900de19dc36d802f184634ec03c802b168a2e6c024816718b600a421c806f0cf2336427c8d8e888f0dcc08a4439973600ac0698b4480f3059c62d800300562d141c4807882cf02040b3844118fd0eee040802f184600ac5a281af037206ec6028c391bba321a0b3c1670872321a0b3c16716ea02040218add0a620eec1f38434887302043068c9882cf02040b38c870892322c21c860d18fd10e6220808082cf14c4040804307760f1c04085310086111c1dd8003011a0ffc1fb40d9807a05ea040cbbf0d4e321c0178c2300562d140dd80251736012400180d317fe1adc6c4806f022e04941ca8bd918fe31cc2ab86ac805f00ac5a28081190e13ec61c86b517b200bc0408c8709f630e435a802b168a10e460281bf01b2059c62d4439808237720b3cbd900562d14220811f18fd03660408c8709f630e40e98e0d00562d145cd80d3009203643558d8900de0e0c2b840d98006020464384fb187210e464585291c1a00ac5a28b9b01a601247108b7502ce036227dc0810b4a321a232c52b1c0d10e629781d30e6d0e862de826282fb018415481a68177010429e828502f90206040802b168a2e6c02481c701a602ec1d08c5a8177000c0328add017631fc1cf8be9080610e468840bb80562d143068c8b089202ea040c003005602045a243c38a3e38821d0c0290a3a)) (q (ReplayFast.packedGroup 6 0x1cce2eb817c8a9b153479d45a5850605522cfccaf06950a162d38f3684fb1694098427b9d522762104c10f0216354a0d0c283034205f430f82ed02aa095c19f83110412082c756420982fa0a0c0aa84d1119906862cf828302fa187c3998155194a32ec268820904fa09ec0a1861f09a20a142c581ef1e9e3c2433f8edb1bf6068411647338686167e1418732850b0a14741830b04f60842142c217050a050a104c4d10c3e18f4104830b0b3e3d14147459f84f2167a104c31104120a2203fce6100fe02d2466c5d70c791cce46688e28b3f08340a1428382fa0a0c173816b0b3e0cdc0f78353168a32b4108825b0b1e164c317828f1b221b061198e290459167e0be828305ce167c12b85d70e79167e0be828305ce0ce41a9865302d6187c65d86c10b1e162c2c9862f0e7a3b94147825b195a00ec6c8859f002614543998f491ac226fc4b78a0b05a6178461e821f17091b060be828305ce05ac2eb86c08e6707840ef856500ed0a0e77683511e9509de30f84d11cfa1c9414182770e66050a6cecd9d1e3e01d2139c2730f593bb60be861f1e721b3c7764f11820a39c2776c17d1e720cdc30f8ca502c23cbc788822b0ab23bb40d34f11866e0d4c30f8f0903de3c446af4f4f82ee3c92788c67f02ee083c10880a71b223c427a6c6530e1d3d2e387817c9e9315642da4f478c9a192c2d38ea69e6f16b46fd4ec78baa163c31b4ced812604e2045c09d011526ce1928e5085ff070c0e381b5181506661928ca282fb0bfc4ec833902fa0bfc4ec417d83323cdc67682e705c205f42ac89b282fb05f4763814a9d9716cc386855d1d953d1609f820e99db06641a98ced0cb13d0e58f81b716853cf612b82b89e6f0664797c1ef1e513c8e0358483025d066617f819913b13ade02b8eb69e370c9478d4e59811a3cba0ccc19905ce3ce2727c24112dd384e19284bd1cb12c2608d8b0892b73c0472e47ad84120c420ccc2ff1c261eb44ad88e302d63c8c12b8199050e055407d8e4e9e470bfc709895b11c605ac7918f3c92b7384c4ad816b03be3c8e79182ff0f5a055479b8e4f82d6393a4adc2ff1c26238e471895a9e1718a40a54e4f9db632b41858e4e9c2728247098f0b1e8305344594f3d83d2154c79e8cee9e7f286c0e28a229e7b01747764e1384ce384a785c16b064a3c2c39e82870b8a03bc38c8cc319453c2e25e83250616397c65685811e15384e79c816b03be3c8c0f083531c263cfc39e8f3d00aa0fbc32c4f3d8a5e3cfc77980770aca19643108cbb1e793cfe0b0830b04b232b432c83ef00aa021400f4e1382d6077c79181e100ae384a79ec5d10a293cee2a7864e9e7325bc12088f49e6f015c78f4f2382d600d40198f229e6b153c2fb4f3386662e6a798c6c70d2d3cbe2728e5c9e5b05dc07d82869db7028c76d4f2b8066083a794c0cb0459348e02b8d229dd3003c08a4edb827e027476d82868c87168436487490c852efe32c83529367032c6af4681821e2efa17fc34914121a040f7831902aa3ba419682ff058a0d2c36986d519263254754816b05c60844794858113653a467008e7085ff3ba4196831902aa3aa474880ff05fd3a362678e8c9e533b54054827f041d3c9e1a18ca4936718b424784b90c8a17844d94f258146083a4b8c11305791a06340824312e11a06774832d06321a04748c7410ce63a52340cee9065a233418c81551dfa0b741a586d31926090c4a98681091e03fc7484f23995a3c8618582869dfb0b8c0b582571df93a46316862b0b0217147484ead89963ab278fc05502953c7625c83d70c593a661948e989e37328c38c8ed381de3b4a0d4c34703513c6618c862a9e2f17c43274f15893a1912741ce830621088611086428aff18f46fd81f70afd3c4e0b882869ddf0d142d7822f0aba3aba0d4c1a91dde3aba788c62f051d3a8618b8e509c5f014c717474d9d421d32736c305061639b2787c4a309520fe2786c1611db53c2e0468e589dbf16cc76f4ef38c4a07cc18842ff82d60bfa76ac0a91da918a60648ef285ff0a1c1478e5f0b8a1604314429d897a18b2110c2ff04420a72784c25919493c1e25e83251e0204ea33fc0c70cfd3c162f882bc9e0703ec6cf4f0199861c6277fc8911ca226ca77ec0ff050d3bee1b38dfe9d07081c74140f581ea03ec00f4eb5898e3ad2774cee91de13be62bb82109def0c2c13c820e9deb03fc0aa4ef38186007a0d4c1a90e5601741f74ef1848625ba777c0810e563bb6030814a9dd7041c0964ee99cd6282a773c30b1b853b9618582889dc71c9c1454ee185120a2c020817a8fbf1f7c28a4edf868a339a76ec0ff0996050c106828e8aff0f342bf4edb84b2007a76ccca51976096c28a4ed7898e0d9c747844a9caf0c8c25e8e571d113b56267814287970c441e584ae9da717141464ea78bde3a9a768c1f5003d3b3e0ca80c704613b3626383f29d9708bc763823287970f241e581f89d9307d411b45e9868a18842f785e91b8732ec6e183109d8f01740d348e38482238a762c1eb04293b0e0b581e29d8303fc1464ebf84b60c4275ec5050a0217ea742ce85051923ae4758e5110c13aee00c8114919b092c12188cc9d7316fc28a4eb780aa0fba655c1ef1956083a75ac36707e53ace12489389d63084413983109d5f0d1c3274ead81fe050a755c5af0a293aa612588f49d4f) (ReplayFast.packedGroup 6 0x18740788253066209b40fe869e96970c840488e410d361a4417280f105b639c406581051696034c095463b817226842668091064204cc329861f1416187407882db026e1a5c34d86c50c7626fc1298f588c770b941e384af01960cdc0c982b511c608c42df85b10be90a6e4598321030a0cdc7a480b90c763c7c7b28353134227d44df82c51c1a094c34d80f11ec507ae36386cb053607ac0c0822c8c770cdc30f8cbb01220c8405c84cd0c7618e42e28f1f1eca0d4c4d08a0b137e0b1430e83310d3e03c462d8ccd026d3c5e1a08f169ecb0cd4172835292a7154428a45a58b4a254c19889728d3f04cc4df80f104a61a7c09b4f638d8a09c42e284c90c71089e18582269d833b0434d4f61885a10ac1314089845202227a4cf4914113d66198826d03fa1b2a7a4c8b31e923a243508741196635827a4c86f01723b2c48742b583260ad4663814507753cde36386cb03d639c40658105045a060414d4d5d866217946ae869c91ef23dc43084bd0172139446b42af855e08b2397c47d02621a5439786169e5f3d2c4ff80f10dee09f623e827c9dd314cc10b4ecb897a13962728cb29d5712f437b4e2386520d2a660c325097a1a6464a8cc09b870cdc6e146c984a61d1c3a486c30d9219bc138829f023618526e1c1ef1d9616cc6624d85864a12f434b873519833974660862c9adf07bc6b2c3430ca9358605c89a099d701147114c398d361b1413643a1874203a47384b5d8a5e176a398c08d07f51b9619b835289cb1cfc27286f680eb003c00a807484eb12f43724187842608440bec03d1b0905c601e803b050d042e2f085e3140502e60858ead04ea042c7b0817d01723cbc7ae81870cc205c41858669868633aa0b8c61f06863d540b846318b523aaa057cf5f1dd202ba0b8c13f06220a340fa8171015d15fe1b984248217055405ccf49030e09d47ad818704ea05f405c82570cd20cdc65a861f197618c4398857f1ad6064c08547319bf618ce1458041051118c612b819f1e7a0aec0a28555046115fe12b80fb8bae35847ab40b98afe096418580b904ea13447978187066e187c65d8631028603ec61c463184ea02e42bf825904b60c2c7b08f2f030e0cdc30f8cbb027e3cdc398828f02e62d622bfc2751aca02e67978f5d04ea061c19b817d0afe18c4185825b04b202e430f8cbb019608b41198e290b1a05cc29680b1051e07a401a8c38817318f426680b10172370c0658e71045a2d2c0ca80d5022a2d741b98e768c6315fc13a8187066e187c0be828902e63d5c3198f591ade0f1c2e7c42b095d15fe13a8187066e18bc31885cf0616187c65d857e8b9f09d42ea85cf0c3e35bc0c34dc385a626fa6b7ccbb019635bc6e14f618bae09d27afc013001602ba7aec70f04e93d6e3298ce09eb332d414481730b3115fe31e85d50b9e2d6411781970afd35be5ac8d6e9eaf175c768c4c90c79338e1b7810119c53b2626383f90952114a085c2bb028a044c0858ec90a2614342fa4ec99d9217d47688ebe9d931554764801e9eab032c73883c70b661c347a9c40b083a1ae27a8c1f5013e33227a5c06911e93c4e299852f051d09d613a8f128a1f143c28485fa84eb09d47a4c2e71e5d3d161b38ce28cd3043c3344f3b9d66276213ac2751e2727640be8eb2844f19241134c9983ea326274dc15f02ba08ba1e6c3cd1a21036675680ff01b109d60a682749b6f0a1c754817a987319fc1168c99187135ce29c85969adf065c1184cb58c4a36da113c22705752d662d585b10a2924ee2148487098e0d9c22547df821e32d232ac0cb1ce224b4030822c84eb05540c3817d04ea3c7c19b825703260aec6b583530cb219240a2823084eb061c19b8353069205f449d8f1f0cb2188465d8d6f04ea28244df88b30b8a024472b8581040216146b9865505a62d640b98e9b06223c4c0fb8ecf0b5e19242e187de9d370c2c12d8eef1d361452789c33719760a2c18880f91da135be0be89389277061c19b817d011a3cec78f8f131276171479b8d6f0b6608ca79dc187177f0cdc5df4ebf8c463afa79bc03b007a0a3a49dc27512753c4e18581f5015600ec789495b9122178445b4275941209d4459493b9276256c4374f2f82fa3c7e47a8247127124b6119822d0ab2069a453c4c71a2102e6453886f012624b2044c08901713c161a3864f08e20fba781c4d10e4a01fc2bb80b48c77133431d858900fd229e04888a69e033adc03b4eed899e3c0a770c34702263c12341c5e30d053b6e2148453089e121c1f846778cee116a76cc0fb1e2535962eb8d649d831a44096473b88160f3439d40d99d5203641434ea9850e14f41454e97867e0aea741c06302291a0619f86809cf7095c74b4d61851214e47704cef83c207a402c8cee85070ce41a9418782fa0616141896e8013061c0c2800899430b7c034813084430cbc64986c704421b2a61ec03f1add2e16650871892e3095c4b849c385be04ba471c11302951cce2ad85f68b4b0cbc19989c2850708f449c42759e023a220d0c4ab094e11320bec17d0c3e0a0c0d085a509a21ccc73e863d0b1e162c13a8661068a39ec76c427582fa169426887330c7a162c2c78e7d034205ac141861f11c60b8c33081a91a9632ec760816b04b6096413a851502861534051809d03c63adc00f48e382fa169426887331dba18f2466cc991c01)))) (q (q (ReplayFast.packedGroup 6 0x34c5794eff8952129422748c991921d2a731ce6309c1191e32386fe9dd713546114ec58492242275dc25b0b853a460ad8e909d73134431e4db795722af43078a929a4f0cb46934259801e096407c8db69b0f10b46c34d6184b63582759c38f18813a7679f81c3038e2a5a5e6cb33179a045c5da4e9182be084273ac20103fe2da2732c11d1799205640a883c97c7334c31547f59bba1fd258ecaf1166e0f645954b179bf618f217fc4d51cc9071617f8b1d036e071458b4b1d85fe2c740d98b2696272f8c58d81ad16252f8e0df81b517c5393e684828e9b0f09646c346d18da208c2720c28108a538360b880ac9b5b17641444d85896a12dc25988aa9ac317442e14d5d80ba33ba69ec699027933be3458df30682193a60dc30505192f8631082571b5924f6185828c88db11b427e490189b2055240ac82304762052401c4b51e3108e6401823891931bbc27048c181a6035459948bf843e086c60d48078dde138a401c8071006202c1228804900f0924121824b117d185e2408616873311fc035841507311cb630a872d09c508e64608821102208e440348c19182240412388c891ef004c75d4803847608fc40148c1847a090446048e38992336a040c08102951dc62648d2d0c71067e0cf85b104610a761928699192a397414e808d119909d62e582748df712ec37b427b80f22152114c53d0bb50206114831080f301e40a6827b00f23d7437d814d1cc202d42aa83470c42238c65d893d05d223dc0f785a906221dc411485c107de2f84040816f199f14b40f0493d80f2053437d8621068e238c65d88f703de0eec188825d127933360b68f24927b316c33f48e391c601e2159c3470c4232ec7814229856624f20f5c0331aa901e60aa86fb06760d4c03c81ab0172398405a81eb0452393a651ceb9095d098e1318310927b03a42e082628453188415282ad062208a41f746fb8172268437d893d04f5316e26580a31ce930e62638e9c927b053437d88f505b23d2c49e8c391ca627d430f80b911660c740788e5109761a6c3488131025611d40828f3903de0cdc1a98f2f05d60c4421482a508e530e65048ecb1e8124f678f86fb941606ac49e80b91872316c48d89a1137e0c4c31d85e10da61b1c78886fa98b73bc449e4c399d6624f25a5c1131ce10886649861d1e2a08824fbc3190c5927062658d109347156c69e431b8bba1852181c483026107b60f6831b06052606280853919dd256e2bf840a84e30b24138493d80f205344ec48e3829a3cea16bc2d711c516960b685a491ef3bc44ec48eb8a72165246bc1631d8906161a38621197623aa03cc15511ae01e40c284c911ed24d6164829e91ef0cec3108cbb0ca623ae66d858b00fd235e4598a0901723b2c4d048cd8b02085a430c47d1dd51f8e188816304a20c740788c390ded1dc665d8311042217040b785148cab145475385ad0c9d1696053820e80f3282c03c85a50caa1f8a163c2c71c4519561a180b911ae218418e818503de2214475865505b603c43b848858b26061c34247718c3e0d0c0f7831104be094418e87710d361b1413681630422162c2c78515033e3ca23f1c5a511ed1e3e0c9833d19891d0e1d480768d272e440698b3c8c8b2dac06b8b3c8b4b16940aa46438c46098418845cf8032003c05645a5830a01e405c85a5110a0b6c48d889112b6094c1988e71019604146af8643053d169605c89a1030a01e42d2833703de187c188891b0b9e094418e82db0d26390477f85e1011a0cc407886f7041e123c0b186450e8609b2349c18500f2169419b81ef0c3e0c4448d82510d2e0b6c18e8133066e18744df83311e6d173e19b861f197615cc2e745a5817226843c78133066e187418e85a50d2e246c16d86930662094c79b45a5863a39442d289f68f1f07bc05c87e313461e3c6c28c93123624d44c0820f0d3a05b44cd8e710196233249ac0a1014e1e3c48d89810d3a3a444cd47e38ae607bc3f18935011a083c0ad85ce926b0c7472046418b4219023f1c31d066e19641a986a10e8215cc49a8581053a1f8c2e74935866e07bc74081cb1e51173e26380cb078e357c5ac86230b9d246e0f780cb0775243e189863a91c732c4659469f85aa167c37b407982aa01e447a41eb86720bac1a940799ac222cc0c288e303d60b6c4b78a0b063a04cc03c89bf13ea094c728869f0d2d01e618e81330d0a17144df825301e21a7c03c48e3941622cc0c281eb12de0ce430f8cbb116a0c74199861f067213244fa8e510d2e324c5cd89ff11c6230e21484fc916b187c26683c7095e1a142c9842d086622d466741eb83d6358245bc033015922d605380a10fbe3c2a437c1071ab91b2612e82bc83d719640f545a581e2328a0f5c33906a63d9416285a503d622d443d88b71122256c30d831f0b96094c3648645091e127431582210e691a7e30e85e104411a4e76589c083d73b2c50441859e9206140f58f5b1e7507ae0f581548c770cb414dc2d7069507f63698c93173507ae05c81fd121e0614461829b12360b2443780f1127a0cc412983370c3a0c740998e71019604140f5868d0d2e04ac06b8136853724f405c890f10de064c07882db1ce2032c0828113046224d42d0847d0e1204b4349874a83fb05544598f1f1e92061414d8653017218ec05889a101220c84720869b0d8a2d2c16d8a0b137e) (q (ReplayFast.packedGroup 6 0x379402682a70a42155c71c8ad8883309fc39041d986a217f2002c005075a076402b8a23150e01340d5867d1572037452d841908122b4220cc61f0c42152410e82a70d761acc1a486cd0832136432e8ad694b70eb40ec81ab00ae288c54380050cfa2ae4312830f0c460c24253861f02b608b45258f1f0436155c2908515154e14e429e8173159e36bc56983d312d2172c4a3467d809a0ffc2008ad11496152415380d30d6e2f046c4867c800b0eb40ec805714462a1c02681ab14b62a9c1c48ab907fe2b4410e82a70d6635f42008a4b01a6001252dc38314b6342429083ad03b22a1c02b8a230356129c2558d510aae1c84140827f089e11a424681451ce5296e1d681d9150e015c51181ab14d63544390827f022e296a6c7c0490762084a6a8c1fb0a4214fc026855715a2354451a8361157203743574d518a42155c56881fb009a035c3574d3787061ae25f5ccd91b1d2a7e0918a5a92a7056c29986250c46254a541c51d14e70e3c6dd4a6d8c4a12b425389a3155d2966094812314b128be0118025145d298e3078a289427049c5094a538aa2079a527c6011eea3dfa526caa5158e29062ab852092a30ffc513494d8c4a188c310815b0a2a14f422c89510bfe119c4a649518c1e2b9a4a6c6230c4212ac2fb847288b3047453543ad80ae079c2a8815b00ae079c29986250c4614521afc6230c423cd20edcaa10c122baa0e6c1a50425015e02d8057070638aa02bc1d7039a076c0d58309061a254436d8057152e2a1c1af8a6b129a36941d68ad5057611645c0494d80ae076c0d589510db6075c54b81cd150e0d7c53586230c422534525821b00a234ec0c48d510a820a445298ad4929b076c0e681d700ae3dec0d589510db62a5c5438625095a129c0ad840915a2152410e818b129a0a544d18ad4929b129c2558f7c86bf014c14982a703122534568405792a21b6c0eb81cd03562a7c38a8cd900ae29342a38bff06be014c70582a7148a102454d435f94ca29045278a730c4a12b4253815b0ab6268c29085390a7a299c5368a7106be10045344a4f852a062c10e840914dd293602b81cd14c6075c53f8037149a016c1d68076949b04845424057835607340eb8a9f0e2a336402b85410a8e2faa02bc1ab12a21b6c3118621149a015c5ff818f0522293c2ad8a5388e217fa527c1d7149e05145224a4f8356254436d8d51028a293a02bc1cd03ae06ac54f871519b200dc184830d15060aec5f5805714a6327c54083a31a6d015e02b8e4906f201da5f5c30d061207340eb8a830576189431184a70956056c2908515150214f45458beb14a63924234844a9507189425684a702b6156c35c89a30a420ea429c853d15022a0c544835f151529360d581cd03ae254454f871519b21b6c31284ad094e056c0008f6f0ab6268c290853d149a2a046cd8a8a949b2ffc0a28a471b362932235c46b0be93dbe0e681d712a21b6c0a28f6f17fe293c3048a449eff18243038a9492a31c4c0eb81cd03562a7c4a845218c4a188c0ad853f0a290d7e29083d306bd25460ed81cd03ae189425684a70956056c7bd895115aa268c6d28f7d8a7a112a4a8c1db039a075c54b86250c460c24186815b0bba0aec22c85150a7a1814569494d843610245254459950e0a5418783090aae08bc568821d129a0de41d68951158611640938a6b1c92296a7bdca87152e189418784ad0c460c24253830d02b614fc1d189a30a2a2b5415d8557052a08bc568821d12992a7e31284ad094e056c71f853f13462a7a7bac43f153938fe7ba8a7f1c7e2a427bac625095a188c253815b1eea268c28a85571ef618245574f7b9b163de63048ae29eef2b646c58aa89eeb14e429e8f730a8e183c5454f738e8a3dc63078ada9edf29fc7b6c60915192a7e7b686130c0e2a7a7b6cf6d152a2a7c21f860115393db63078f6d0c122b2a7b6c43f0c122b9a66fc51d0a362ab220dc3d30a46337c20d4f6b83ae01f20b2c20102c9063602881b704360632273c4e708753da629d8c969ecf215c2c2884c9ec7205c4048245107d06362a3818c855f0c2c1574f19865a12d478c4d0f878e343a6c7c0290a46363a0b4c52b02d105f6140817c9ebb03744244d43804606d46a1471b809a06d4037458787b200b438d858680b301646f84f5b8e9a308a464c4d51192308a4f1c4a9094a112a207c9e31092103c42649e3882a104c4f14e6389aa398a7acc4c7089531e60848c7904d230ca7a5c48109c53a1632b8638992f12fc2428c969c1305ac74246df9c12165431286de90df094c4374f19863239bc17f87010e1632543398f190c0a0d2a736c25b16b239b2403c34b100e1b627a4c4e3092618ea6cbc4b70ff916262c48d968ba716342e9863c85370c4c14d4f4189a611dc26f4f3f86660bfa79dc2e5056933b625d8cec99cf0d0c6734e05863a381264cc0c5193132760138108972b018c64e413d862e04f2323c4d50c8e137a5c0c4691e292cfe196832b06522562596cb2d070e2cfa45fc8bf170208745ca4f39864618aa79bcc7310d504f62cf813c9e5f324c33d4f29887e0a2a661ccc318e5324639b8e5d061632424a1c943136621d2792c0d3019e03545784f1f895a102a576c0dd01b62bb278ac06307013c0e009800b01552d3e2af851495fb3c0c57e80d7169d23064608b8a9c9f393c2294f03819e) (ReplayFast.packedGroup 6 0x386411b86090c02293c2fe8abd149a2b2211bc15b094e1894256853f1346001470c8acb149a2afa0d2c6230c422a940e781a5155d073e3048601152217f455641cd8c4a12b4253815b155614fc4d1843f15c606e63008ae082eb056c0238a1d0a7e129c31284ad134628ac1c18953144606e40ba8a1e83730e44510843f032318045144175800a01b670c853f061e38e40e6404782b6188c31280470a2a155c25384ad13461ccc0368387071e0e0c002830f061218840328a1f143228ac513837b080208dc5088223036e232c2ef88d0819b289c50c830f061208bc0db81ce80cb00146c0404780da0e1c1c5838f070600140238d81143d011e29e85390a3a0d5420080cd008e018c032805b142a28645108a25145228442a383ff144e15d4111817509de28aa0bac1590b6e0a6427f8da10321033629e835b094e12ac718807b144201ec30f862109e21964516407b800a01ea036c00512a601b451183831b0101b61c683890706001455c8ac302ea03340dc806c839f0874463406d94d613bc56a8de7150e0a64187830907fe100456882371496088c03688c6837313bc002830f06120c34161814199ea099a066c4ef15aa17f456985b70a4e0d541ad800500c61ab4234814117f615042008a8715a2292c0ac804d044606e414881910d621acc6e68d7d0aea2b3c7128a35019a36ca0dcc4a70956344c2294175870600141878309061a2a5c22c8d3700c61ab42348ad517f6157c5ca840115a22a1c11b8a4b03720a5411188c680af379c70a8be8800b0c3c184830d00ae00140e781cb02ea0e0c2af8be90a42105c20c8a2307120e3455c83ad158510661c18be90abe0c3c184830d071e0e2c1c38a21075a287a20bc38317d2157c1878309061a28745538395072e2a8c55283ad99ea2e042338e4682eb056c002873302ea05bc29e855f0832105c1d687210396073c0d584f90de2146c00281cf03961c841d6815b0e6614f420b855f09f2116622c8a968a371d14532804b0a36362c1ff8a9a8e8b183c08e8a708de32a4c08e8a6889f336dc25384ab0d5a112a20cc417075a1c8400281cb15462a442af811d0252299c3568aa4882f00140ad84f8875b056c00283ad0a7a1cca1d6c721000a072c0e781ab02b60eb420c855f0e66148428b817502e6105c37885630e2a336451c8a91023a299a378caa714d6037401483d30096385a20bc065035628ec20b8a971522327c52a441781ba105c37887170e8a2a7a20bc41707a6048c52b4a41952e2a743068a949477038c00f830f095a166c0618d92947300a469a4419800a056c20c84f98a7e1cca20cc4f9075a1c8400281cb147214e454c8aa908323dca51cc00502b61cce3128623169d13e600281cf0c4a188c0ad8acf0abe1cca1d6c721000a072c0e786250c46056c2a08521075a13e43998ace89f300140e781cb0e421504290815b075a189431184f90e6714e428a44f99ee22a621d6c4f915222a9c2a28aaf023a299c23883ac89f313e4366c02907a634e437086cd01ba105a390c0050396073c02b86250c46056c5118a1b0abe145429e8a628d6f189430f8d730b2a08341e88a0f005a38ea2ffc4411e51146e01487150e2e33646c48e3b00de0f4406b80d31466358c52243ad8c4618842ae82b70bfd01163078a90800b0eb40028045073b0e7454285fd151613bc3008a8c89df188c31081a4873b189425684a702b6181c54689a30a7a0e7220cc71519b22a0a1d8c15b0a7e129c31284ad13462a342fe860115150e763068a8a8093188c3108732808b015c022800500920d8651482298c1a288431186210c0228ac0d2c55b08ce17d2024c5fd075901161b086db0e261ac466c80050a8e0eb40d586230c3e011402481a5045209fe29f8625095a129c0ad8a490a362b244d1860715cd069602485fd19be28e2024c0490bfa337c5398aad0c1a2a92024c6230c3e08a471c839d0a7e0c3c25384ab034a113c1098418808b0d8436d87130d6e362435880050a8e0eb416281ab094e056c23a85fd09de011429f8a3b14921c841d8804905c609fc0a18a4107fe151c0ac830f0612187c310822f14be08742ba878312ee21f44ba89551b9a17842e387289483189425684a715b6268c30080029477013428c851b14822b6c1ca8d43073e0fc451d4a4994920e542b14a498c4a12b42538abd13463502277c3ad0bfa0d8436d8713000a06ac66f84ef147338f41ca838f154513be1d685fd06c21ac466c800519be29cc30f8621155a180455a8aaf09de3514172865c86c3013400283ad03560d841ca8397071e28e42fe8a5b02e6013453c8bff054e292253cc04d02b60a9c1ff8a5f8c4a12b42538ae1134618045714a5b97fe0a9c524872107fe2aaa390ca4d0e41292655d840914912936022830f1b1d290628c851b15b638e455e4a39854e29321b0c3ad0c46187c1148a39009a06ac0028361054e2ffc5558409148d28e6002836114721c5466c8cdf1b7528e666f81ab1c7917f6311861f04510d8602680050a8e0eb40d582a706c2290455d80dd0bfa0a0413f8ae114be146c01286bb8ac629e438d45fd809a0a9c29f8625095a129c0ad85fd13462b8a2fec04d054e188c30f86010d7508a6140822886c306ac02682a70a4217f438b8d891a86155c29f8361147117f60d585fd00091aee1148ae08bfb))) (q (q (ReplayFast.packedGroup 6 0x1b5c1a541fd865a07f21b1c2e11bd507f618981fd0c750d8633080788557397c39e4281995e04ea13fc25705c20a2a127c3191d3108de12b82e1066a0ae2114ce7f0433335427141d9865a0bfa06fc41309c102de0828117029602dc06f41cf9a4a136a0e6c4c30ca213da0e4c3371a7d05962928164834b08047224169806205a20d0ccc31cfd063606689b282fb095c170873682cf094c49a40cd812619e205dc6990e023d2a03dc32d069501b634c8c951e3a3972032c5c501de3c1a023c6211c9500b62c08029811a384a012c5010a121662002c3d502cd000e2618e84800300940018029156e0004290800519d6011c5498281157a1834301802c808f182c309802d957e153c55c4029805a01940238005005202ec0128a59142501960238005000233ac01482810176295401681251435015e550861315ad011e00280011c32015c0028029017600940008ceb05022a540238d0880af0c3c1f583e90425011e1da8a59144100a60028001004a00a429f8417094e12ac2274029804a000402383b31482000402383b3076a009402b80250051015e307807b1591011e002806d000100a65618129144500960128005000233ac18685fe804b00940018ac100ca0002011c32519623342001c1c90002015c11b815b000214fc3998023076200042908557000a33ac02b815b0a7e071c06e84a70c4a12b44d18023050200a420685411c3207ec1ad8047009a000c0378d890e2e09fc35781cc80af00140008ceb00460a0451489530452288a011c0010a4214fc0028625095a0c24253830d02b6008c50d89530e66268c2ab8a2314320aec51582950199008e00085210abe000411b80dd005200142b08e9d02fa38942b080dd000214842a080051c3207ec29f80470c4a12b4253815b1346155c02b8023031a2a6c0e78a7e831b3db402686090d5e2b8a0bec005000238640fd85211512155c02686af15b1009627981d880071584000853f000a00940118e250006297430484171531008e000853f000a008c517841700ad00a600085210a7e00140ad802912a60724511830f06121ccc2ab8a19144e08bc0db81a482eb076c56b4057946a28f43048a32805300040148236808b01340da86ae805300a40338581081a0004290856106ea000429f8047000a12b425384ab1a1223a41fb8e9d02fa105c6f0402980020e7c0238f5c8003056c0c687330a2e06844a980570002011c01486cd154d00a60c6800504ce08640d08057000210340ba80470c3e18840228a390dc21afc1e98029038e037412788f111de106c0dcc4811e3101160ad818d0e6614f45568045031a00146f382ab09fd06360d0895300ae000402381b90a320d84540818d009a291c5bd840915550d8600081a1008e015c4a981b91472336438a8de5038e0e7471f41b9954e2a1c014852307a603740dc8d38852f06ec2a380dd0d75068602b8001000a068406e8808839f08741d641a192a6015c000840d02ea071c27c8ace80af254c000840d02ea015c0d084f9144906860d0805b006e00141dc4057800a050402b41919be2114a02bc0570c4a188c0ad8a23144e155c28a853d06c1015e00081c9143a0f4c51185a1081a05d4002830f06120efc4b388ed00ae08bc74e805f16b617f40c88a2a839300140a0c0371b89015e47685a1061e0c24119826712ce087c28d40018a4e000402b8953005a288a02bc9530002149c0238005061e0c2402b81410cfa2a1a02bc953036a16dc54340018002149c02b802d12a1015e000852700ae0ffc20c8ae480af0004293836307fe0e942b08047000a0c241868a9b0392073c3568057057229bc46d829712990d8e000852707fe2b1c0948a9a839f156c7bc407b8c1a184c54e40018a4e0004016c03700b60ea403d40018a4e150c0168519008e00141878309000228740e385630e261b6c0e781411501073e10e8d2a8003149c0168519008e00142c381cf0a3a283c0be8a290002336438a8d8b06c6180422c8a2a8003011c0028d9b0c0200045158b7b08aa286228ec047038e362c5f58714839f011c2b08e9d1b161c4c38e85270a8600b42ba8005039e168c1dfc219043a099c50c41cf800a011c293802d1b16202406987130e3a150c2ba830f0612168c2008cf5043a099c52141b99a921c6a016c047000a1894311815b12a606e45538acf1c4a14e451a87330a2a00b454385410aae2b4410e83ad039e288a1d6c1b501ae01341df41b987fe00141878309037205041b1c005036e071c50c81cf875236020dcc1b902b62aa429c81cf14d906e60238625095a129c0ad83631eee362c29c8733134638fc57185fd03710d8e38a8cd90a3a011c00288e9074a0ea41b1853909f21adc1e880291a710d8e0028ac506c618341d645b7800a0c3c18481408a4f254c55c852712a62ae431284ad094e056c29e89a30bfa2afc3048a928a4f2af4300860d157e13bc55b451b949606dc52144ff839e2aba27cc6250c3e23aa22cc6230c42157415585f68833187c310835109ea197a20bc0411b7d0fce3008ae88343068425584a70895068600280bb03410eb652e80bb15b505d600284ad094e0fd471283f280cb00145268e18808f0e0c023806502e9069610e88ce808f011c4a981a5154e08de4a9815b0a7e1ccc54380051c3206d46a841a5808e0e541cb8005034a) (ReplayFast.packedGroup 6 0x46408b8b22832b0cdc0ca80c5041a0a3c0f78ebf0a6a032c36041a7842205e401e8e6c818b14ec3678337194a07bc656820f02ee069c78680c5125909e605c8846834f07bc10783370a7632e429c8ebf19762d646af805d09fd06560f7853b066e065477b8310832b0cdc0f78195042214ec13c8310832b14ec3678337027e07bc29f85010b22364411681a70a7e14b419b8e0303de16446c8822d032a00ec03b853b0d9e3c242238e70834f147c0d3453f866e14ec6528cbb007639b229dc1510c3e18845df452784663a6c33f451f8026002c05643d79d82066214bc4bb012604f20fbc1f70b11051e41c8147029a26b43cf82430492092c4aa891d11be07bc107816d1932032c1a1823307ae190c14b44ef8bae3b747ab44ab882a138a0a3c13f029e26fc0a689ad0f3e20e42778147028a12ac12182490496255448e88df03de339476a809d014608b42d089b51c02065425981151a4e03a46ac89c6895720e409f814f137e05344d68413136a3b5425544ef907205344d68e7104862552255c249123906c60d8864a88d717b42f38514889711e47344443865a0b7420dcb9b0ce2146a1f9c4cd0ba6187c687842b078e102c1f98191086618f21fbc4d101fa367a1f9c3c70816064476643e1848620e21ebc1ef045a32e41eb820e876f0f1c7a94281862e0a0428d435f889e38b422542d7865a0c4c16b4297803e19fc7214223884213da101c699192a0664654862a835f130c32581b10c99063e2d685a70a29009e01381af009a326c0c741ff8a9e170428a41db836a0a9a0dec5d71db63d5a0d8c55507c2336a0c8c5770aae14520bac4bd027a008c04685811cb5055e2fd8be10be9039e32c807881c712d426a82ff09be0bc45f1409b896a135420d40838076026a037c0e319ad01664d289110b0a265a02bc00100ae286c0de8a1680af00040df81c314ed0016002861f0c42196430f862102a2196a027c3951eb90126000804f009229ea027c20103fe28da024c203146100160008a7d000a01240e08ad68093001402c81ab094e12ac2a88d8308a6129c25583b7089d001602b8175159a00140248ad70aa22fdc22083b714ea29840ee81171459012e02d8d98809305d4566800500922bac21f83f2800b05d4566804915d62ad40278005145a01bc0258ad7010629d42348d668107045c530844307e5012e0008a7d0aa22fdc2008a750ade29440258adf01a60804352406f800a28b4027800114fa2ad40ba8acd158203740378ad717ee29d402586a50402204c56f406f800a28b456080dd009e000453e8ab50a5600c40ba8acd00922bac2a2829717fa2a3c38b8be91b1211a4037804b14e900160278ab500b6064456b80831582000453e80051b3228fa041c05b000229f41ff8d9915ca039c51f404f956a000453e81b115ae0e3c1c38a2d1582016c1ff8ae51b3228fc027855f151e08740ed840114a1013e02d8175159a015c6cc8a3f00922bac0008a7d00620d540ab8b81080229d4528804f1bbe298407080830cca1ac46c68da7151d076e06785268363000453e8ab50a5600c40ba8acd061e15445fb8a75032228b41c48ac10ade2b7c10881a50d561b8c08b8a6106ca0f441ec8a3f027e02c20c8c55100ae129c255805b03ba37c46c1845282eb05d455a804915d6015c3038ad703220e346ed8a2c8323012457581750c0e2b5c2a886250c4606443e08514832311d425384ab0a5e112a0bac04915d637043038ad68093015c277855b0d722b3453a804915ae05d40c88dd082eb2b3402b81750323077408f8a2c82eb129c2558d830895012635c8a7500ae13bc566800114fa05d45168da3151e06c42a3805300920e441c58ac1156a0ffc422840115ca2b7c5288575044637b2024c00114fa015c0ba8a2d1b462a3c0d8851f0d7229d42778acd0c1a012457482911af2046c3588a6119b211247038ab482eb1ae453a84ef023e2b3202bc1751542015c1af8aeb0c0a182c57483f71599015e55080010c46187c310830d15ae015c30781db159a2ba429f85f682eb06442af8175145a2a8408e812914ea2e04566419186120c3415d86b9057105d602d853b02ea150425384ab07ee11ac39c81d5032111ae31183090c420c3415d82b90a9e11aa1fbc0010c46187c18683f68a8305d429d80010c46187c186854107ef0fdc5ae454186be2bac550860515d114fe28083f71ad905d629d8da502e914ee5668aa10a76048453a453b959a2a8435c860b15d501660d5800114fa06fc0d68a2d00b22a3a226c429090a112a1f3c143089a113c01f853b07ce0dc229ec2130422021467d4527838207fc35e452585b60b744694245848a24ba1ebc5391c510f4e29283d716ce0f4c5b143d787ae0f64620452598c22db41ea8c508a470c5c74c45218bbe308a28ec6610e1d124e16e84b71cde124c28dc31700f512b619a84ac8a33120410c450989aa39e227fc3371989037e26a80de839f073c33d44f98ca6199a20bc4170e7d12b61708d7488b30d440f4445597be06f40e081ad1815106e336862c88330cb416e813c882f1bbc7a543f788860a1a0dbcc03036e2f9a10cc2191c090fae3298e5287d334f438043bf81de023409c43b980020c3c10843a5896e0e921dac4dd07671bb438243b189260d2a1d6c34912010e9626e839d99aa38121bac1310d22)) (q (ReplayFast.packedGroup 6 0x3c1c38c80ef0e7e396467946a780be345a320c4c9036111960188464845f0cd46b58cc703260c2c2ee8641045d182e19683191e3212d41a5860b0c221a9c77545bb878e133c30f84af1eaa032c3308cdb1cfa16342dd867f1b920fb421b858884f312cc06f401186761334008418984f226420afc21b00a20622008c01102bd06c600881b08adf00442b743f380220fca0c8c0110321063e008818e88d70044235401b8022006a29ec0110a791ab60088b168d4b0044651469f80221dc207ac01101e91a0e00887de8a77004429d45458022151233fc01116b118c60088630850b0044142467d80221cea33cc0111e150ec600883b08c530044314466b802219fa32fc0111d4d19560088e008bff00446fd45f7802233a22f6c01117f1176e0088d2c8a2b004428a401f8022007a0bdc55f02f51196232852b0cd511ce214848508e5174e1a180488b6f05bc74045978a020dc2126c165040209322c3c42b1a1d003e007800b0229085610a8e048adf1f7c7384563867a0c2c12f86c0844f0d04113407f8b6e01fa2afc0010f5906f626481bc8a43135429042af860a0aba111c2c910dd07fe25f8e5483b712fc111404d809a076a0b0c16103fd113625f844c80df00ec037454f899a174a187c307061d151e0a3889282b3000453e400982b20022110c32f0441151619f88b4815f23dc057453b86821952288c52d1301143616986828a0f0b4c4304273800209ca1d8c3411e8d0c3e1878ee683630cec0af41af882a23a20afc653036213e20aec61f1c95056e1b985c082930ec426f401b8ca206ba00bc5cb18e100462cb85110a1a05740af81610022005c29d815b003601242da834f0e9e052414ec587173e086c612415b9d22057c0ad820f053a02a428885070b2914ee0af81610c420cec188429d8fce057c0ad820f011a3a442c08e130ed9005e2cb8e910022005c3c082430ebd012630f8310802f16042cb85110a0e012414e87b5002e165214ec01b0ea9005e04680a91c261daa008c0170b2e057c0ad853b026a004414e87b50a8a1a843a08cd10b0208422a2c15f02b63974046820e853b05742a340118c3e0a74008453b8a76165c0ae85450a8f032c0e44545802e165c288850702be056c2a2876a802f165c1a48547026a00442a381350692005c0aa45478a22141c0af815b0a761db42a2ce91041e02a42ca453b868614ea289c345062113fe25c89f6838312ec09e41ad835a070460f429d866e32ea00dc61f19760a741a1801b0f61106e2f0822085770c74728401b84861e02008c011003601242a78563015901260af815b0092083c2a7404982be056c1078048853b187c2af42158d321c04225401d88123aba00bc017090a005c2838011003a144c27f829d042a0aec3b6429d842a005c3b6816102b617dc16e85db05120a1c22480ef062e0d2c36a8699083604dc0468cfc842b005c2838011003a144c27f876d002e0b142a285dd053a16dc10a429d858a0a742ee856f0226365210ac15f02b61fbc3b384bd04921df46ca85ff0046085409e45458eda005c2a285ed0a8e10a423985b70bff0ca419681130f4517b616283170696183c36a85c50d3217b22a2c0170eda15142fbc32d06521fbc2ff87a08bcf17142f34545858a0c5c1a587630b6e12fc1a4865b0a8a39522faccbd09ed151e00b876d0022007432f8547020616dc28685130bea17da2a3c2c5097e0d2464b85c50cf2196c3f785471ca919e62f887a10a461b5c337861506e6120c3e2465f802e1db42838011003a144c27f85b7058a0a743f545f582be197c73d45db8a0e004400e851309ff176c0818c96802f16dc00b441b8f9a3a843b1432785c613fa15dc16102b601961448065050d0a76196831702c2056c25e860f1da60a0200bc76d053a144c28685f502ba0aec1628017057d0aee15d832d064e106c3eb432785760cb418b816102b612f4193860f050217142e5867c864f0cb420d42bb8a2614342fa87ef0fb60b740af815b0cf21df415d8699192a39746688215811a160410a42bb862e05740b0868f0daa0d2c19382bb05860414765847d025e1d9c3c9806905c61dca33cc2490ecd0a763b6831702c2056c14e87ef0f4619e419485230c1e1b542e285cb0d321e4c0cc80ef05190a7618b816102b60cb414e851b0da61b546498699192a2e6c3eb860f033232cc2e2867d81de0a343c5429d82b60b3c3d0879b0bbe0a742cb4679859e1e8a338c74d1735199627e865f86e6001231dc3191d4618aa309ccd31e81183e5c2834a8c1b12046ee460988fa178c30a460796822f5408b8bba8bff0cfc0ae8161022638da2fec4b509bd17b60cc85e781de325a2e0c0051c9516de31083471975165e024854e8b1313440a1454f8f62153c3af4049867201222c3c21f043a2e0a111c48b0445012665d8779029a141c30f85110022006c0558597009115be2f087a08ac7164c748455f867232ea00bc15d002e00740b08e970229153e12487788a8f1d8c28d85458daa1a64750841f0f990a7626b8c23053a1d1a2a0c42309ed14fe18e869e8a77187c65d430380d60c0a27fc1931a29111e7928aed15f6035c5a641a7812a024c43a41959ece205a062c53b066e07bc65d8ca5018a06540d343e985e20fa2091c4b51171047608e8b0b178a048c5d1411d888e2c1c08e8bac888f) (ReplayFast.packedGroup 6 0xabc1fcc06102290ece34c8c951cba3344046858118710d66264818486af33e469343018da61bfc39a834b0bfa184440142f789a2164c34283c701523b5422483f885530b740a4418d88d61c6a099c42d1d0503360668133026a19da099c6f90eaa033425b835906ae0aa43f4861b0266128437382f70d5e1da40c687d11c96001424382fd883a00a217bc2a90fd21d5406684b706b20d5c30d81330942134c3ea82f70c42392c3e542f78ec206360668755096e104c0c642a98c821be4373861f0eaa03341548e4b0ed21f4420984e307661cea154c6e7019a1d5425b813306b20d5c35787dd09be128473c86ff0e020bf417b83010f2a1b1c34c813b0bae143407782a88df312043aa46e78eaa135406684b706b20d5c30e813309021282357c75509a613543ee465d83ea1a0a31fc2e101890fd6319868287cf0f1c74f43b786da0dbc0c787630cf20ed61db8eae8733180c31540f78cc601e2066c0cd01ee1f821bbc4cb078e3d141b3841d085a0fd41bb809e86eb0f9c25743558caa052a17dc41d1d69007600e83ee813f027c052801e85eb14bc2968eb882bb278c1fa40f7890203dc3b786af05f605740a682f509aa3c6425a875709be1c14373835507320dcc3d342f5896a135417a878d029a1be43d542f58c7e135417a87c7096a137c38586731d5a05340468753049e1eaa17ac4b50c4e0d543ad84df0e0a1b9c1cc87bd019a0d9c0a6865d0ea1057607b87d50ede053435782fb09aa05743db815b0f9e12cc17a415d8ede0574268861f06e905763b786af05f60ed40ae87650e8a12cc3c48313121e3d243698c931dd619ec2ee87990eb2044c20a8d95090e1eea3a2c6af05f6135417a43b58b12023430f84d5076a392c3d443b5876a1d5a17dc6af0ede03dc06687d305f60b6c3a643759a220f3c1be85f685f703343a782fb01de03343a287910eba0c4c19680cd06ea0dcc3df42fb819a1d3c19683490c7e03343b887e50cba0c641a586d5192a0bec566848700090bee066875d019a02e43c882fb0db91dc619684290996033430f87670e8a17143c8829b0dae19bc30a85e10f3a1db627e8d468ed700fc6ff47678b12134476d8eb88ecb03fc0de85888e370d1c32a8eaf0812052a357c76f029a1ecc3f687610492090c35741b189a206c234ac3470be225c2325c6630c950bee72582fa8cef03340aa45bb8dea1c0c27142fb819a12d425c87c881ef1dbc3aa8695029a041c08280f705f61e5c0b887870b761edc309c4b50c261b722ddc7a90c3e0fdc2dd87650f7116ee0668677066616ec3bf42fb820a041c07b82fb096a1fa4082871b0f960fdc30f87ed0ecb0fbc3b1c7651a1d0bee26982f589be1c2c339835906ae1d8c25082fb05ea3a523b1c2fd05ee3a523a8c35506b20d5c5598ab1094103de26984b30ea6023475687630df21e1419f875109661be40468ead0996025407b87748ec7023426587970eae0cfc04a877701ef316c0a180f70cf11d4e25983b50eae1d4c0b887510df30c4c16a835906ae052417d82fd09410ed61aa83570966104c1da46958ede1a540a687b28dc317142ef86e08d2b1d541ac84d308ba1bd438184e30df21a543b14765885a18a23b1c2dd025e03743b040fd81de03f407b812d0ebf041433c4755819a1f821dac3b507b51d3e0a687ae8e9b1e443a2c0cd01721d72370c2db0c29033606686e08e770d541ab809309760f6a398c37d00ed06361aa835703191bb62a685688bcf325434c81990bce1c62066c0cd0dda1ccc3988760819b03343e547398bae1a12399c3c7098239c40658e730b623c542378005095d1ba634a86e88e63090c3c1471786e2113238ac4bb0a7d033637687c3029e1dbc3b0841101990dd603583748a8303bc2a04713868a006a376c4210dda053c3b746ed8e261bb423e87168ddb122c37086ed0986073427b87150fda1f2c19682dd052d1c861b38efb127603bc3178731026d1bb637687e88e370cb433b471389161bb437087130eca07343b4832d0cee1c5e1b9875a8e27122c37687130fd207343f6471586ce1aea389c6e1065a1bb424584bf05ba19dc14b83730fb21f1c1b384f70d7733c435d8dae8de30bcc286467786b2135c2ef867717351bb624586e10ec212fc27b862706920924121865b0d5f1e0c76f877a80530d9c35785c51dae278c2c080291a5d19c6196831905ba19c2370c1510f651b3632d81da8d7718bc2c9845101060fca2a0c5d7192d03361aa83571d4212ec066451b85ba146a154c27f0f490a661e385811d69067e2608540804f0a640134171867e3ab40a686bb02e20aa40cf82388d7f19ac0a540d99d5a03fc06c8207050d021e04386830d79067e05186bc82e339c419f81451d5a05c4341825701fe00f414685d90ba20aa465a819f0a290aa675681710d06028c35d814d047105c60b882a9028a1aec756814d067e0274043822d047105c635d8ead04ae03640b8809d0d051aee75680ff04ae0b8c76c8287000239ec04386bb0d06361a35ecd870cf11aee12b82e31db21a0400f4525899617dc229437f85be14920fbc3c70a9e0fdc264861f095e161c33f81f7085a14543358f5106fe007a2b7ce4b078e032c73884af1ea210b42b78e828d6f09e466a82ba81bf12e406f41678dee3cc40b3445b8bbe116a2cfc31301e2167c09b46af898e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8206bc37d06f61a2c06b840b079e14442b4867d03c21e4c2af8261003d035e1be80d68b6b15dc6cc80d68aef14442bb85950ca616d206bc0d7042d1d860f3876103bd1d6e0f381df0a66387a365c38d1c4d070e65c875b042106ce36581c303651e662498b908f2f2d2c6b7479584ce07123c9c16d03c11e462808de28f1b0d44045478b861607c47064789869e0d52294c529042d1e1e2bc840a8f0b05ac7728cac8f07147c6cc40d782da01da067c0cf1606035c5a840cf81a6033c57a41b383662c623c0cc19036a2cf2398c3730e611dfe20989668efb104c476427184a603c4138477b872e0e2c59544a389463a3a3bcc3290656207a086c5d902191dde121824b119d1dd6121887c8ee7104c45447618a6615a22e9c1ef0ba51d6e01e8d548eb300e45f946bf89b21afa3a1c4030875022e045890081db03b4050801e8a2718840f785128d972c8c0da8c088233046461a46bf884a103c63446b785ba19de16986768d5f00bc161467785b625ea332c413139d195616988d88a8b3c4409645098852132c33242c384ae0b0a076c0ed003d124e06a80cf16d510565dc8bd1023230ca184c11f185d0c161a186be821b0db47ac40ed9aa63322045cc5b01da043404540ed98b6132c214841502960c1418484af079e0df400f85f701d9105662d84cb0852030c06486290bee03b418684fc874307bc6664359806a1622163c313058d0ad602d87428443198473e408b8c52044432a8d53011508363b4822102160334387820c85330b9c1414221819a0d64085c0eb019a195c4ff88530ed203ac0668653021622bc49b8299140d08364578a070a122672085c0eb06a2042c062834f019a194c32b876910a627fc0f7861f062208343a98221110a1b2c33b8f4a84430ad4588878e841b08841d0868482170334085854501d6033432b87690ca6214c10689ff0d961d8445786af0a32267a106c8530ed203ac066810b06a20d3c30f82571a9e07c47068758821703ac066865713fe214c3b480eb019a194c457810b0e72164c25b8a070d5e103474984148217033407586530cae1da4429820d0216088636588af13e63d2c37f870119261a6415d8493133d08363b48853019a03ac11083510d6e0b2c1068f568d6f1da4075851f069e00ec07c81150cf10b2e7908add051d088632986570ee60b2c085c99b12d6280c4dc89f1115a0c7415d825305b6042c110869685971dd42fc8351115e27cc3ad8b6105961adc4ce4775915e024c4f9477386a21d663ac877182d632b410b862f1dc9105620a89e88d971b2c4ff476f81ea3bdc0f880488ed305340754757987a36ba3aac3c70c3e1a142c98d328bfb02c45b5458785c617e2075c5870686033430f88531ce2032c075875703de0c441dd80e981d208b22c3c75510a5124e33d897e876b1204249418f8c3e0fdc2a785870ec6063c1da83ee8a4f187c2fe4345868a07bc024861f1e9e397c7848ebf0b1e18c42934761896e12cc452458b8b1e162c28a468185c605ac12b8e7b1e421a047968e4c8ebb0cf464347578eae24da3adca070bc226ea075c0eb13a91d664b6824111e5037e4d98cd501bd1d5e12489d48eab25b412189d48e8b160478743b78c42343c2168587068e0eda39dc4b509c2334c63946238d323242165c9bd0596267a1abc4151b510336429874506ae214c3a2873b019a07bc06583bb01d7092c47940cd8eaa00b439d80cd0982107c1e387331ce23a0c07584af0c4619fc2c8836986d236ba3aac02d0e7603340658e728ea7188c68c47518c46161a066c02d0e761d14429814f1dbe032c1a181ef049608b44f98a07115e23cc0c98093065a26ec16681c080130334004473b8e761d163a289d48e9f10bc687474d823631f23a2c15100591cd606d8b508cdb13c45a0402d805a27fa1d9c33f0cda052a016c73510a60ecc0168413082a27cc4f484e506af092449b402d8e6a00b41248852805b1cd4502802d0e76032c1a184b51cd624dc50381ef06ad1cee429824312d91cd601689d48df3380c76182e3035119b6341820901170f3c04543db811a0d6c1ed44e581520f9a1d9c02d02a9060e195853e805b00b4500814d10a622b425e80b909ca266a016ca05005a19b40a683390b66032c3868ce11ce208c41a882331a361c9c185828b03050a6626a86e6805b2814336814d005a060e4578ecb133900b6457896d10a6060c2068413082a27cc01689e88307214c14c86210902138c3808699192a39740cc871919a2023407785c50b0209fc70481a9192a33442c087190b8a1a640cc80ef1cba023442989b313e61be44798d0f1d920ecc0c18069085e01f458d429989021cd42068413082a24dc4f989e90532395a39ac4e30e021a6474489368e370d9c2468efe82af3afc0ab466d940a214c0a68a07096a13543368413082a120445789f313d2137c1d987008cdb135425a866d09c21c042408ddd0df322bc0be89ba805b131c1b38cf1005a36ba373c4811b791b2e20989f28cdb12d435788b1133e0e7433646af89aa138433bc7010d32267470288ae8cdb12d427084d5140d186e6608700893b0b7c24dcc351652386c619426f893a126c36588d704dd17f63b183f289431b54291406582d6095c032446b8b42339a1fcc6611ca503a607483f885531204154441d8cda1b72157c0e90392) (q (ReplayFast.packedGroup 6 0x14e40bd406f87a201ba0e4c1c903bd075e12181d681af142c06b4271863a09c206cc30b01b10cd619a8d4e841b015410643a38746347a2b9c1ef07750c9e19e832688370cbc20d456b862e183a2acc2d30c1114a60e488148a2b0cac196882880df01bc20980551c69129e25a84a68a1312d418c8148894f0c641544499896e0c5c0a4406d864a01b438044698bfe18e21e6c06f0cca20fa1a6c5f70ecd08e602a834d1079072e4d78c73122d01be03781cb00aa1264253831904720f34762832d06bd0f364058823079a20a211cc16d093201540e582390ef211a2253c8270492241a24cc1cb0656126418c835e8933072c02a806f048608ec40c445582d60bb21aac73b18e6161424c85bc839708e441f406f86aa01bc0e5805508aa0cb411c846990160c541af44559d8a20a21aac1cb09b20d5422a8055047211a4259881488d3135427086ff0476324c33d880e86ab015403781cb04760d520e5c1cb047220820e5c06f09b2072c22acd4702aa134430f88c2839708e441a883d10860cbc0e5406f92020acc0b6806e887339fc37b890a879b135439d435f89020b744034359849e151a1aac24310350d36420873b10210cde79b889c85d7175431b42638902073e26a81ce847301540ef80550391077e4ae81d7847a248a0e5c5e10966398a0e4ce330492241207ac0f50b1106f6789856a82ff03b40f1406f86e601ba088c17f008200f42c440ed80660d62037c4d90cc6198402a8d4b035203b40a580c900dd03b626c8055022219840d48d4b0cc601be0aa80ed0eca0ba4037823881db15340eb40d79ad20642037c1e11c56079a02ac08b00aa035c0378f650f2d01be0458055066e035c1a9806f03de03b46b2406f80aa2d2c02a80cb01ae015404581c900de0a646f3406f8116015406b833706a607246af85b105d6072c6868e810b560534738806f0d3e173c0458055066e07bc21c85951db61414253826282db044c2f8801c81af022c02a833703de136406b80c505c20b9c6e186590c3e32ac6e981bc81af022c02a84d908520cdc0f78797029a032c76f8e7119ce0d442d885ab0cb209842ed84c9079e18f41af83550b1e121c0b680d70ad207a20a0cc9503bd02f64138cbf1039015602a826700aa050405e837306990ea640f860d105102f605e805510110d3603e80051c96136420784250f01050602a82670281077e5ba86228283022c1a88055017a20240ef81c5028211520efc3730ae1015605e81df011601541a68d971eca120441c8ddd10b1077e045805503be0cec204864c869b14240efc37303bd0a0e31283cc83bf170402a808b050612040458055069a052c23486be83af0bd42b440278a96009a0e3c16d0cb206a429481de836b071c0da8c1e823b0ee475840bd83ae1e5c05e808b023a075c37280ed81960b9c0f785a50ae60cdc6af81c901da15640e586430d26145205ec1d7019602f20ebc15b023a022c19c8353029a136405e814501860ea445b857f0116047439a86670cfa06ac7b281dd03a2075c322854398ee2f445b58c6d183204241e18543043a38ba1d4c4d90afe02f40a2808b023a1cd4333876b0efa0ea23b5c145029a3d941d4864588261dcc4fd89b5094b12dc30643a98c8a36443b040bd8116053419c811d0e6a13644ad84a5079e0d541d48425017a00d401c8dfe817b1cd426c895b023a022c0a683a9084a0ce41e78355094a033c05e876a87530ea406a473588121cd23b0cbb917a2045c59e473587fe04743b0873507530ea42494735823a0352349c1f31df10ea628f80330751035634980dd01aa2c0a249c4930e6a1e623bec77f04821df23b0c14d011519f61b9807c838707bc0e140ed83923224076419d833a072208ec11d09b219f432c8ce70d17100c130467d9dbe0472130c61f09923442107c621095d06ce2968ee8823b0dcc08e41af91fa1cdc432411d84c200140d7811d081e0f1c2c98685099a34ca08ec08b00aa083c03e8351028a06cc002848111d201ac08e8b33087a230a0d7c4d9035e19620d9c267036506be045805500fa194c02a820f0d16022c2b8867d035e0d440e2467d80aa083c33e808a8d1700bc6ae467d86a20534064867d036600bc677467d8902138c3808699000a392c2a9c8f910c626cc476420f80aa01f410782618b8239da107c0550ae2022c1a8820f0f2a06ba107c08b069e052c24084691181035e0b68f2a80ab035c0a2808b09b209841a7878d00aa1cc40b68033041e085c1858ee1057219640cd858f0ad90156130878d01ae0154039873080ab015403b80330d160dec33e426181ae022c3c684d902b60dcc0a2834f000a09843cd87610aa61e223b0c0050be21d8432c479b828a05341a7845903ce05b40b7819b1aaa15b43a982130562162c3c4c01d0cb1035e045879b01ae1e74038807301da00643c4479d8b82035a395c4291c3a347206bcd4701ad16d64fe82bb1351035e3cd808b0f1a035a294c033001605b43958217199e14a206bc0d700661cc21d4c37300ed035e06b83a91ced035e1a7805b06f60dcc2da80d68f37351c3cd4761899217ac2f9858b0ec218f415881f30bb51e6e1b9878d04c11e4e43f86dd10ed15b618581f3057a17ac28a42cb82d60b2a130c68b04c1154e15f82bd0aa615b4185825f0b16084233ec16d0f2636d410b426194a6) (ReplayFast.packedGroup 6 0x171415782cb03de0cfc024825d18b619ac1d941cf80de01b407581c304f21bfc649869d044a1c242d089ad00da1364330841300de03ac23c81cf0f1e2392112cf33044a2512165c5df0cee1852157c4790bbe3ccc30a82db1289030e1d981450192030c31485f717510896799861312bd073e0d582df00d20bbc24d41c380da20fa0d3c90100db01b40a681a6835f041c0e741a790b206bc45d8413034e25020d7c4b310b2083423c841309a6137438186910e021a6437f86c7035e08940e182af0596225c43283010a0d0b2e7288ced05e20bcc077850d11c20a6417382ca86030a6417380ef05950abe03482df025e041c4e341c38966070a112c1af0966216410684790826134c26e87030cde1a443808699044a0b8412b82af06020a641bd878b16890c06432809919d90abe0348ca105be03bc097827f020a171418d84ac844b12cc10681c388f2104c26984dd0e021a6445d82bb134d06be2598859041a11e420984d309ba1c0434c86ff0d8e136432c81c3053206bc11288ba835f0b8412b81af00d21272112ce5113660bc4179850d1391070e0e188bd0c26222a0e1c9b30b6901b60a6806c817b1794602406d862a12cc26a847909be1bfc649869d00da089405e8547044a12cc26a847909be21c412386ff19261c2479985a110c6070c43e42258966135423c822509bd070e1178145199502f625984d508f20c0426f406d862a12cc03684130ffa112c37f870119261a6434e86f7107220bc31f80bc80db01b419c806f038607bc02480cb055e39c20e1c315038612cc1d2835486f71dc414c435589aa11e426d86ff19263ccc43e41c38966070c26a84790966136c37f8c9308d61c220e1c4d508f2136c37f8c930179037e09d80ef0bae2f6205ecf33104901b618a80bd0826215c03687fc817b0c5426a84790966136c37f8c930d3a02f441c854701be271205ec31506720dec05e84d508f212cc26d86ff19260e940e188b8817b135423c84b309b61c0405e863f07321ff205ec4d508f212cc26d86ff19261c043fe8c9506aa05f405e41c383de2e6c38482f10b42026c119858103850e9626a84790966136c180c7010d321bfc649830087330e94660883086f7135418a84790966136c3808c950dfe324c1cc837b06c63ccc3c9437b89aa11e426d87010dfe324c1bd87030d2232541a885df1e661e4c43f825701c60efe2e28bd90e7a03bc650885c8733135423c84b309b61c0437f8c9306f61a64180c3011ca10dee64a80bd05c20d540a08f330fe10d567998826817b3ccc05e431589aa01bc4298413041a22bc6d4893686030bc45cd42e5920a31cc4ba426382d61e141df828e847317142ac406d80da112a05bc47d0117177c79f407b86320cb426a8f190c160c0436a8c93192a0e64775406f80de022c11c80b700de022c03d805504c60b942408f1913f10b9642882491265098e09c807b090201bc41e866509c61bfc64982e5135619ec04589d2847304e448042378dee261a114c329094d073e03482d1025d04e6037807b0272022c4fd413980f6135402a814d017722a442686e7125d026607785d704fd01ee037807b011716cc0658f0480f7022c04c807b0176092442c40bb80aa250203dc09909661354270870b0ce60b9405d8315049201ec166883881770b9404c84b309aa1384380869900aa02ec750887104c6051a05dc0550b79026604580bb013202de268814d0c3e015426c86611cfa1c9429a85990af2344204cc4d9045202640aa806f016e069c20740b78966135413c8da90dfe324c12384d510c6098c11c8546813308a405d84d902aa187c02a806f068612cc11b809910ea14647a589150e021c1438181cf0d321a1c348892102720b4c07780b7085213242eb844f1e46121c495423780aa187c03784b3046d08e6089822e846f21c428c82631222073c48e422980aa12cc11484d509c2089638086990b3d073e6a38113066a089411b40bb896601bc05d814d039e08e404a835513be098c5a589ae8473210c26a8238839f01542598b4b0b5502ee02a84b300de02ec0e7809506aa2d2c4e282631419073e11484d509020dea05dc05500de2d2c05d81ce8b833c4409741cf839e250c11441cf8b8212040e745c1896616f6131880e85cb2d2c037422f85ca08ba2d8c4d5065a0aa22d5c92504c6245a2d2c2e70dc900962688725004a11a22bfc73b1245142e37b8e7f1225105e30c86dc881f053445d406f80de259c037884d00aa08f4497406f80de022e1b9840e80df022c037850b082e02544ba835589660d5220bc50b00de022c20b88268a1701bc02a890480df01bc045850b047a142c02a893f029a120427187010d3226cc438450b8a16215c20bc41718e5142e02a8816879b215c639881686f7138c380869906f50df664a8699136632fc43341cf8966073c06f8ddd123d073e0e7886886f739fc38887fe869b0f3410f821d16fd022e240805501160d3442c850b12ed0d361b9840f09b2109430f84c908520a0c26a84e30e021a6402a84b3016215fc2cf83331a02191c10f84fd16990a0e30f89c1079e1324141837b06fa176c1a6459f8ffa39fc40b42299002206c0d3c481045102660d388010132206a2bfc82510fa36f4482450b847a25021e6cc1704362e3a045c64100df0f34045806f0a51077e16a859e82f7))) (q (q (ReplayFast.packedGroup 6 0x12403789cd076a2292142c14d00920a144da84a511510a16142814d00920a62144cf570bae15ec144855f19ed0a6645484b708961c0434c86f7132e22a422586ff1926135405d863f1e66259a142c06f009227ca13cc04904e609e402489cf00f627e213cc14d009209e44e783b5115109e60378049019a3d0437f8c930d3a26d40bec04900de03344fc80491e821c0434c88a90dee05f44cb4273896a27e205ec69d020e02f204ac095132a0c4c2d8423f8c2626da11bc1fd110507e64988d7f109d07c611b889883c322ac3098882839703c416d8ec0837703c476041438b8a09c207ac683060901b612188568093050c024834900da01bc0e580f5037a39c438680cb046a0adc39380af0b1103d603684b300de01241a4814301d611e426984df0e1619cc37f86c70c423b7c07a81bb018625520e5c049069201b426c81cb0cc633840de41cb80920d2403684b300de050c075847909a6137c38586730dfe1b1c09a86211dbe03d40dd80c306b2255a0ddc1bb07c106f60e48e3483770cac11f824305362024340882e82c30d1c31081ef0a261b3c3a9825d044a3bbc2c581871d7105261718f3c82870eb40244141868e03a41f740f586521bc474c409d84ae05e2040c32b053501260368141082601bc04080eb0902134c27186ff0de60124738870d020a17742314049828201240e48081829a01b432084b300da0504024808108f2104c26984dd0e0201bc04e80f501963384738870d06a219a411a830b1a363b8a07ac14100da012404084d3096611e420984dd0e02325434c82e5047a21c44d9893e8147055c04481f911ee0fba04ecc950d32104c25981bb11721cec1be408180de19040664049828605242598141041a11e420984d309ba01b41a3806f014603d426882b3009216b42d3864901020a143568ebb0b15020638186910e021bac35b84d10bb603f475c85890b02162c046842b037a0f72024cedf09b2104c10684790966134c26e87030cde1a4438086eb068e18847578049001a3b7c1a384ef1eae3bd435e82c505da09cc082812f02c2019c37c40498bba083423c86b70c2a171475c858101fa1624046809d1bee0f74024808106b63d84064852481eb13640a48154814705240e5400d801a002c05180f48397030c480414382920504106806d00de13643318e61016a17742aa8155018617ec2dc85bf096611e420984d309ba1c0c34887010dd61bfc37989ad020e141c22f80ef093e050a0d4c06703cd0526036864100da3b7c0a6806d0966050410684790826134c26e87030d221c0434c81cb029207840d48547020e06bc169812f0aa6019c1738bf483c3188473d81c503e617642e8853a829312cc10684790826134c26e81490e01072e03684b30282083423c841309a6137438086990dfe1b1c7288ced13660bc417980ef0396071c28689c4839712cc10684790826134c26e87010d3226cc0f841c782ee0b846fa41c582ee0b8469041c380d2270a0a0c141107d06f61ad8452828301b40e1814103963d3425984d308f2137c3808c95079906ee28586f700b233420a4cc950d3207c465f8886828305040a481bb107d05861a3854d1d5e34142878ebd02c20a320ddc14d00da3b7c0368f4d00de01b4259885308f2134c26f87030cde1a4437f86c709b220e408381bd0532398440485dd05a20a840dd812e837b214c41c810703520cec0de82e702d6071c6ab81e10a2215342ca85770a1e3aba0dec33b10120b44096812f01de019c1a881c50a9a06f20ddc1bb0c2d05260a0806d096601bc0a4885309a611e426f86ff0d8e20d44168279065e3b7c410427984a614320a4c14d029107c64d28e051171050613c8171028224020bccc950d323c6a0bbc16b0c4239ec0f8834104ae3bcc0bc81770cbe1a0c75786af07dd05060a6806d04f2072c0a086531d8e0ec20a0c2e10ffa12cc23c84d309be1c040a088568387070c0a6883e829301b4037814910a509e606181c380da12cc037885309a611e426f87010d3205243fb86f71059052632084b309a611e426f87010d3220bc70286130ffd01b603681c304f205240d3c24912810526036827900de0d2407584130e461c2c339824b034e04d40e1830102920c541ac81ef06863afc47d8a0d074205ac30f82111e12163c33586c0862b07bc20987230e1619cc37f86c706860c6c0248251062a2614194850c86370c544c2824f13510c56163814682930d2407584130e461bfc36384b302920b34121895882932cfc23c84d30292090c179850d12b10c0606181a68287132c0a183db08a50b2e23c8148855f1b1c286427983862162112c3a10cd615ca110c30b0515076632e8e7a839701bc42941c380da0d24259806f0386104c07585df1191070e03684b300de214c04ac4790bbe0762036c06d13ba01b426c80950a3a02540e1806f00da03ac41f82790dfe324c34e8701192a072c34c8b9b05e239440b88336812b070c037806d01d611e44eb84b309b21984110883f082609e437f87010e061bcc34c86eb0cde10e4112809512021c942c083df093e116a112c86b12161b8473e4221907e104c2bf89da839f095c1718ed90d0635aa061cc5b0185070e0d3806f00da070c13c86ff1926073c075869d02e226b20e7c06d09b201bc07581c304f21bfc64987030cde069c23c81cf0442) (ReplayFast.packedGroup 6 0x17142c0809c810f0a240518351016e194c0a6862109b20254091802f066a00b42698479010e08e46de893e847308f4439408784ae0d1c31084b51e821c0464a87371a1e0edc438825706463ce431685c50b0218cc0438f0e8247053404a8653068e188426c827f005a134c23c82a91a1e131c2138123089636f437f891f0d8e1bcc11c412388f2134c44a8123020e178c33a86fe855311e42698095068e188425a8f410dfe1c0436386f30d32325468783b7098e04e411c854682733974668808d0e89028e05b82890c4202d473085a702720b840514139816e0a241a383528147028c725813882e705cc6d64299898e1c6c22940a38aaa0d1c0514289837a1364165815484ff188414c4239865e178c083850d08be094421383ca831b0f240c641af88ee0baa05bc0b700f608e420781af0472025424084cd02b6135419c861f078e12bc21385d70e1e10b40858f33004a1d242a385df0dea095c170845f0c661d7a11cc1af09b214720d7c1af0472240415980cd0902009404584b502e226ba11cc9dd035f103c0a6809509b206bc0ad802c835f135423c8f330e961bbc091c12309bd02de006807b02b602dc0ad8239035e1c3c0858e690e021a6414485d70d0a25020d7c4b702b608e40668e690e021a6464a87030d220a244ee8859128228341928e5d033218ac316808d01de17142c0827f1c12271c0d788fa8513375c42c423985121c3c23c810a816f12dc11c870f016e042a144c479019908e60668479096e022a0f8c36f06da06320dcc9770d3a25520bdc28d17b20b8c0bd402f868e351c78b86950be2044c16182e3005d02761db8ec880f708e44a482e5047201ec413809d00aa03340dc8829096a0a247a0881f0e0205c40f887f0813b0d240de407b85ca08e403d82cb075901ee03d834909b2198c05a85ad068e192c1d682b302ae3764756407b80f6083404e82cb0551027623b8e690dfe1c043858c930ce61484125852312f223444ac816b013901ee1248907096a01ea154c87f0372220203dc90700f6242211cc24305a20aa41958349012a133411c82f7037908e616e8d970fe60c5c1da813d06be20cc046840d04710aa6168824310620cac25a807b1066188418c8349012a0aa426982ae85d7177c17f42e5812a0eb47768f571d5a0fb429342d1875a38cc165ce8d01290ace0ad806e855f392c07542999c960252144c4d306520c6425a82cd05950a1623f84aa84ef09dc13cc2790ef6078213cc38507220e4c5974277965a2cca131c04306e1096e08b8bb6830f13240c3414781e204b40c081470d1909161e485da847f175c49d4239876e33c20a4c193029104462688c7f022108de185825b0d8108a6353840a841712fc2274203864a080a104c3fd1b55061e31e8f57030d07e62c7852f0c7907866218c5f071a2cd20e5c4031a1506ee2c785b68363032c2b141a99752007a0d1c2c9030306ec37b416183961bda04ac00d02fa02540b080bb0092273c139884d0496090c476834512cd058605d8900828f124433a40bb8412025602489f902c21364037802d012a051c23c84b51e821bfc379810709a6178c23140959202053426c806f005a11e40be8161009236147a087010e061a64348866f034602ec42788ab035e07e404a88ee81771364037802d009205840be81a3020e36147a087030cde1a4437f86c708f202ec3fd81af0bc60b4c30b885f054204bc2b082e7030206a205dc04902c205f426c806f005a068c6c28f410e02325438c85c519a2160434c819901de397404684d30362382405d41b188f236147a087030d221c0434c884d035e154a0d1cd851e821c0464a869908f2134c4db888d106e36f472e819919a21c6448c808d01de16042e28cb91c12253c12088dc82fb068c037817d0ed204d40b0800d009206c42a3899704a608dc4e741a38092068c037817d0ed20584269823903c225f4114899883c308fc1298236834705340bec161009201bc0be820903c105f635b81a309a611e40be897d1106261c194849882fb134c0be8253041608de19482c7055e1b4a105ce791131068e10588a482fb39e4446416182fa05c4024800d02fa08dc0d1824504c60584139c92f04922132131c0c30a51091611b8049139d0896289825d0449068e11b800d009201bc26c80eb0472068c38586731cd609144cc808112d109162698613094e0cac4a34239930e184c4e84237829a05f20d1c2731e8105f6006804900de05f40d188a90c420d0425b89f309a608dc18b82a9065639ec12b89671e4e0a2412282e311d908de4e786211cf6194c27c82e11cc215f42f7865f0bfe0bac29c8ee4834705f4024806f041222a425b820b1e821c0434c81a2841712dc4e6899505ba14fc70280f109020cac34d89650d221512104c641001907c612b817702f105f64808d8502f907866c2806f009203347a087010d3207840d1c6f7132d0256173823904c5003602489fb050a0034024806f01d626d4012c47909aa0cc42f280bd09220bfa006c1f104f20124142809509a2187c26c86610e4a39f42e2833f046e39ec2bd802508d20034105820904ee16243b781a31e7908de11b81fd132d08de23c8987107a177c16d86650e5907c6142806f01d5025614c828504f2012403784d90cc21c3c04a84b7046e226204acf41012a33540f84299850a)) (q (ReplayFast.packedGroup 6 0x18c19984d50c3a00b426f8495096e12d445c88af1142187c0d783e71e66164c6fb874710e204e418840a5802200340ad809f029a018c01686ff0e02324c34c8e051e6622ba04fc4d902aa0044006809f02b603ac23c84e3081a03ec7a084b500c600b40fe89da813f004400680630dfe324c0ad8f3301d5020603184d5005a39e4040814d0ff90206008800d02b603ac0408011005a09940624081802200340ad8063005a1da411181bd02b61da401680c302d6004426c83f880c700b40318627002200340ad814080c7018c0a68011001a00b40ad8a070022085445d406389b205540318011141a004400682f703ad018e0408011001a00b4400821500c502060a6802d0102365c04f40818022003442d884300c600b404086d90dde00440068723081a03ea04fc0111002060c421407b802225da037c01111620a141b988a280c7056c4294011802200b47aa8094808f12d42698313012a0b5423c8f411daa02a4284870101de0be43618c9504da18b40b188cc8023004426c8155008e063c04a4047812a011c1a382db02e2004426c80eb0c96177404a84cf00f6109c1a380af076e01bc391840d19e2029404f80630cf101be2698481012a136437f87030de61a44337845f01fa185408285c50cf21144052806e82e3004448040bb80c220ba008c0bb002103d612e80f481773d5405d416b8c2620ea008c16b002202520b5c0bb02b200b430980bb02b205340168215117105660ad80cc8283184c066413b9d961ff209cc25103d904ce4c48523130502f626b80bc825b11d413c40af898e02ba051c0a30a85048e2648720823b132435d4115860e15b207dc3f70a4d03e620684e10e021a6464a8139040503a673a810881c7018448840df81ae02fa06cc5bb08bd033e69783fb0c5e278a062c8010fe607f43fb40af885a01ea051c1ad036d02760698b7681330924462408b836a3d0a037c3e709190186132802d019609940168061011601bc22b84d9013203142658ead01fe033c31080b51cc20fbc04e85130b5216bc75e80af0bf61a942e880a2819f09940168e7100de115c132802d0116026406285f91ac203fc756834301be033c05781ef19ca05ac116821105460a32067c265005a026403784570116031400780ff0996033c1bb80050add033e132802d00c2022c04c80c5035601bc22b84d9091a0e0c1b380cf0266343a067c15908ca2ad2062ce8b039d0266132802d0116136403085a502a9022e0458265005a39c4037845709b2099401680c5029a0d0c77a817105da037c06c8ea9196a08b404c8232818b2404132802d01960184132802d19c20254132802d068601841a980c503de04742c88ebf0d810316062806104ca00b41a1835306c601bc73884d308ae099401681051a4623dc00780df0156033c2408d9709be1c0438186910ffa0b1409680ef01c620ec306885a81c705e470c84c7192a1a6409c8e4102f10316387806180c2025204ec30b04ae0502030c265005a13640308f550cc10186132802d1ce20514132802d1ce201841738265005a01bc22b834309b2031406f8f5502e60d0c32c85f90c3e175c188828b0b8603e4724830f022a02740cb875b1d9d031617382571e76064c1dd823103ea35c41fa409d832e15940f3406186a20994016834309b2031403083ef0cb203ec7ab854f046d0186132802d018a1364030825701f619645f082270da23aba030c06f08ae099401680c504b2045403080c506861364116830b01f6027206fc30b01d101be071806f01bd038e0ad80df819a042c38740b78852131c10783c903e102767aa865881333afc6a6408b84ca032c01640878852338a03dc6211bf90156042801e805b01544a4805500f600b4006802d02b6022c0a680870dfe324c380820d0e7202640dc825705c21cdc4ba4099841a027443f408b8116056c4058853029a1fc46cb844b06420ea4380825705c21a6439b813b0132209a045c15b029a021c37f870119261a6443e84b71bae2424045890304ae0b845cd873705e2037c483408790fa112c4b6402d817600440ad814d09b200b44ba84b5010e21f203dc05500f6257204ec4b51e821c0c34884790fe2220401285df10f2038c12b82e1077d022e484860d11fd01260248996810f3d043808699192a027202ac0b7010e01ec0458055012a048c1f589a5041a02541f5817d0e02325434c809d110d06be1e382fa82fb3d0422584b51111048e05b808700f6022c4808055824605f40548ed500aa1da423c8621078e316c27284310ec63c0457e40b7810e02dc417408b810e01ec0e3808b041a269c1998887096e06ba045c0550ed2071426c800d08f205340458661096a394c4c541c7810e071c4d3882f09aa24443738886838f021c03d80b7024507160a6898c816f021c05b4123829a20b205bc23d1221028e2548298810f0a2404380b70c42025409181c5038e0254106801108f2134c310844b0dfe1bcc6878427014627120e3c14d012a004445c4123896a02dc0438095041a11e426984df0e021a6464a809d010e02dc14480950c42048c0e2c1c7038a10dc6874123841a134c25a847909be1bfc37980950c42343c21385470147041c2f1845e810f02dc14480a3010e0534329809510ae365c26c8047005a3d043808699192a1ff404ece5d03321c64668808d01de) (ReplayFast.packedGroup 6 0x15542ee8047005e038c38789f907ae1ca412480ef0b8a24bc0cb8157127a11541104047888627ec73085dd016a02e425f83470c4211f416e8105020e052c4da8407095e10b413985ed13f23b2c39480e30b8a065c080867880470b742ef8146801304b4004885702a220fc04782dd029201ec42c832d0c3e0d2c3698c931736214c04b88390bc2051c725884d02b6008c247832d06961b5436186d303820a0404680ef192e17142eb862f008e038a0adc07b10b204b4004885702a220fc196870f029e038c38a87fc829304b40a8883f062e008a047c07b10b204b40a8883f011e053c3fe80970886214a0a3c32d1eb5025e096800910ae130c30f8d47022605f2047c00910ae187c04780971c96214a04bc12d02a220fc03d88590886008a047c839102e04b40a8883f109a053c3fe8e7f0d32128203dc12d0012056c42b402f828e123c0c04023829e1ff2004c18f107e04b40a787fd00f6002441c802310a600bc2f388590daa146a011c12d029e1ff40c7883f088621643108023020a023c36a8699012e0662047c0091072063c41f812d05ba053c03d83190696023c19586cf1049025e0968023020a11f40048839029e1ff40c7883f0886216431081950b8a01ec0778197011f0cfc0de81491ec5008e096847d001220e40a787fd031e20fc22188590c4206542e282dd00f60f5c0778197102e0684426818f107e04b416e814f0ffa3d540ba832b10490026096818f107e053c3fe82dd0652148c36a85e710a6110c2f1810710b218841a3800902ea2132004c4b9031e20fc16783290632388c31d81a10382008c36985c90b8e205c04b808f0b061b1c150829f04a2095465280091049065e3108177127a39ea0cac18f107e0b7409a872900f615ac2ee832b104a0c9c3678f62831f0544096418992c6090c4e5418388020fbc35c83ff1d5d05fe34186c9003d05f6236847282f30f1c20f80d7081505ce20f84c10eae396a0b8cf0317f505ae2608dae82c721c435a88a882670654645812c80030c34000828681eb08f406c408982223abc1a0862101120514060822b0ea60c4415f863101ea0bbc17a817e81c7038c0b5809581c6053c443809502c6269c2218485133902560718133134a02544d3815b868e006a04ac0e302662694261815b09ee0b740a78887105e0cb42218297133a265c21180951325056e071814f110e20bc09989a50986187c32889a7065a110c16e899d052e10a46fe89968267038c0ad80e3026605ae0a88988826704cc4ce8443134e058e41782491222090c76f89488267038c0a8814f1312221c2f386d50a3604cc0b689a682b7053c44340e78bce1b52006c00d01cd05660068188828300341b0413b801a09ea09cc00d19b904b6006885481fb003450440fb801a224207cc00d13fd03de00689d881c700344d040d9801a24e2062c00d11e9030e006887a817700344b740b9801a27d2057c00d116502a600689be814f003450540a5801a25ca050c00d13d5027e00689e0813700344b040958e5601ac2418b4080ff15e403f40818916114203dc13b105d01e616d814680df101421d406d86ce384475a406384ee04b403181e10712313a031c3951d6501860068ef0809301b4413404784a609ba016c00d00f100a600680f6804b0cb45cd401181720036030806f001a018c26a8025005a004402489111b7a0d5c4c98475005100460128011001900b6037882e8023083423c80a6801b01bc4d28481004a018c006801109aa01bc6de89108023018c26a8025096e00b410680950b2611e42ef8cb909be0bfc04683e8801b011c03184d5004a12dc037802d0022003430684811056020404f8b4b00f5018e0378062804b01bc012888680f7214c6de890c8053131c25b836701f200a2037c48100de135403d80a080df026c052806f1d9612dc016801113923c440d140a58136029405040a7805a083430d8e68814b00b410a8b4b0199028605084b5013601bc26a841c8143026c050406f804a004440088bd004a184c65f873f0dde01ba050c0251171026e04d84d5014a01ec01280a7014202a479786ff050a22841b988ae81530044006802502b6223a053c0251b2e1fd2052c09b09aa01ec04d8025005a02845a588ae8143025404fc4d50bbe187c0168e71019604141f98d0f081a109c06c409b805a004404d800d0432103406583f28137004401288ba8103187c2c9833d03de32e418880a701420974335819d003d01ee25b839d09bd011e48080258136020401280470492038a012c07b008e018410680250186260a04dc047017502060a6804700c2262203dc04700c2018e00889a6808f0044006815b00c61da40fe8063002201ec42c8a0d008e069a031c14d0102189c008800d00c611e40ac406380220034031815b13a9018e03184d5010200b4008800d063e026c2c084b509be1bfc37981af000a39c46878105084e1172040c9db00f7004400681f70059018e0a6801113b900b60318011001a056c4b6807b00c600b410a887c80f701ec016814d01020acc0758223013e07240a682b301d6018c01680c31296011c4ab409f802200340a6808105ee0722040c011001a053403d84d500c600b4410851505aa243c36c86ef0566214c23c87230a12103407d882680f701ec031c481010202941428011001a056c04f814d0672)))) (q (q (ReplayFast.packedGroup 6 0x2c1a031c063078a003a04ac0df0cfe02fa048cb3302422c2a044c05b07fa02e41c0407f87721f8c108407985be01fa038c463092e1182032c42f0945003e019800e8087399c006403382a20032007c00f139500b621486de801f0024007824312c5003e007802984920022007c0291dbe003c4f74029801e24ac73886b90e19003e014800f125100a61248028801f003c4f6802d00520194019824b11a900ce01988a10ce2010a032c033114201940388efd136101c603280331142093c3698c930d3a010a032c02d012900ce196800d0692146c36986d5192600ca020c2e300c900b6016800f13d900b600682d7029e2282014c029001e212c00680611142039c28d4029801e212c18c8349004603aa007c00d029e0cb44508071001e00a428d82dd08321b4c0e0802c801f228430f832d069221240078189052e010416786cf136101d622180ea80e30034261841f0eaa1ccc4b1823b125101a620f81731af605c47394061829e003202bcb4b01d5010e1328159098a00141a480eb01fe1214214837480830cb425d853f012900ce2f38b9b01d500b604f8c930692123c01689e7184617742ef85e101d626c40898472805b228425e89e50962027c328870f131e06140ef8029812221b2011c4d7004500867b48370802b0a5c007401388fa39c40828078801b04ec00a81010026053405780f1001a02a416482530ca609d407e4015801a02a405380150201004e07b8101001a02a4194829b0da61b1c129850d002500561118013805203e2006c00d0112002407b8061002302b4006c011001200a40064011829a0302006c0af00e2004407180f100ae031400680150032004c008859b028a027200cc2db01c500560068057015e004407180f900e200540aa82db00d6028403380c50022038c0788145013a00b4020803b08b2111c1de847d15f900560068057018a02bc009c15500d6028400880e301e200b407c801300661d1a009c0b50ca6029c26b8f33045e02ea006c01101c60b6c05780f90022038c02b80f1005a01c40aa834f0042003400a8013003201dc021868f00671a6401940438ebe04aa00ac0af0022038c03880f100ae00843418679002a01dc13e803381c60c7409b82bb011a0f9c023400d80e202bc00880e301e2015c07c802d02aa00841a780c514362c142cd81030032005412e80e502fe0ae46b5855d017603d40f9803303d2081c0b78aef0cbe024c6f4800d0d0a011a019c5dd0ac21cba010c02100662c14021804100762c84587806915dd00ce0108033006a00dc01c8b53174e2eac034c0930a56249c7104057815e004407180f105b201a403880110356015c00580c31b9e383c123824100e9030e5828241048e010401d80758176343406c4057867e06ac03880c30b36040c00c801504ba01d40bf82b900ae37cc158824703de0362061c33f035601c46ce8b0480e3045403880c182820022038c07101ee0226004802d0ca602d2038c349018605541f78009002200b433182ef023208940c980c1018e022408882a50bd20bd40f180ed00e201da08cc0610011030e15680090e1a018205ac0b5018504561a8813a8187038c07e8ecb029a02ba038c07100e617dc34181a8812307ec06187f90122227a064c0c90e2d03ee2a48d02819311340218c96818734043fc40b9897e3442052cbd502322eea04dcbaf02362f1a014c09b0506026c0a680290011026e004809b0c4e02940b6800c814b02bc08080a501363aac34d86c50b9609c2052c09b02023b2c07d409b81360f1c13080fc813702e400480b5015e026c73f869b0d22038c07882db06060dcc050409b81b2040406480fd014a032c0aa8009005a194c16d8115018603c415d869b0d220dcc181809a822b02a412980af063a0aec34b841b014d0296004802d0202032407e812d015e0aec25d869b0d8a055419c86530296041408a80a904e2180c0b3832f06620292096c1550d16357a08ac4bb02c1032607e83d1001200b40aa861f1a8e03241a8811316960cfc09685eb0be6162c09c8311057204546f9816f042e07ac22c84c903f104e6185825d0422084c01e8628825b351c064811316960cfc15f82bd0616097412f82670336162c29e410181c602d60088008815b39c4065870d056e08d204bcbd71686045c5de408f978a0c24591407f85ba195203dc28d04ae0bb202ec4c303f1011e02389cf02a202e2023c0b9001e053c454402f84860022007c02f13f202e400782dd008e27ec196851b0da6324c02e8c23091e14fc140854101c5017605c85dd0bc211cc08989b4808f00bc4fc800f017204e4261842911c601fc107402f801e02e42f386d50a36093c4fd816d1369003e01789f3088627ec1a380b908fa0b7418b80090272194476584bd01c60924497800f0c9e177439485c5008e26d42878ebd06523a640838595027a1b5c1eb808d0d2203bc70481c311d9011e31080090d9e090c4b3400f93e6002422189fb027209244978ecb01c60d1c3108649001e0414083814b136a1b3c6fc82c305c601745f7400f85ba27cc004844313f604e4124892f1d96038c310847d01720f5c077800f0bc626d40cb86cf0b8a259c195856a801f0f5c07781350e5213cc27a85c517a6319c0cb88f7001e05140568b9701a22dba017c9f3088627ec1a3847d05ba00241a480b51cc2) (q (ReplayFast.packedGroup 6 0x1360898b4080771bb40038570804f201407a8b12803312fc2458441085e10fc727400f87c610d2003c52d001e009c00c803b000e00342788c3b0c223202013c019007614bc006856709e203d4642400f803200ec013852d0a5e159c2988533000e10041ff800f17d20116226800c801f06ac118829d009a003c5f38c2704d2080448282ab01c5003e00780590a920144022818b0d720a545d04059991a2e7c302815f191e0a4c35c8bda801f1ac43598d070e3e06940078c06809b30445c48c5d001e36c402840458a9201447058b78804f159c00280190076001c29985310a5a30b461d8bed03560694351871d004e075459480ff186a0ff45f484e70019009e606800f07fe30fa00cc03b000e04546198533000e045401d852f18f214c4626852d18ea01140b58635021200640138059009a37bc5b540198a5e14b400382ab0031013601385fc808b04ec01dc00d09e6003427a85670a5e14c408a8007001a1404226802b1e2a023a013c3d9040a24ba00bc4f11869001e29681dd000e009c022801701a600ec5a34017808a009c00381d30a5a0ffc00b821f0436308200bc0070802074c1ff8231009a0b1429785670ac201741e88017084a0b9c001881d0232209a02ec00d1ce6208a022c007003a001c01d8045004e013400381d303ba14cc0d58b1f162a069435186db00a20ffc5a44045809a14cc2b380ff1802009c2b3804d01fe074c0698c1d000e080402283ff1905009e02680070802159c02e80ff004e00ec5cc40278ace001c035805d03a62fdc20085330a2e00ec278848d16fa2e0c5bc84670402009c5d0406b880214b401d8b9c80bb0134003840103a60774299852d03562be457b8aff034a1a8c38e83ff001e2c02026c007080200ec29881dd166200240698b8880770d4427a80c10cc100c627a800c803b13c4006400f8aea08742a485a2800f0074007811503ba14c45fb800716562ec408b8bc8800f00740078475022a14b42b385010076001c12d80a8800f045429981dd0a6200c408485170356059435586e3000e0d9201dc01d001e14cc08a81dd021214b42978b3716762c1c100826b02d2001e003800c803b14cc08a81dd0a6200c408481d30a5a159c28281ab003a03d4599401d803a03fc6098c6102ca1a8c36d804d18c610245c5815f1a760a442a58c671ab6026200ecc41188a2cac607816504021a8c36d804d188e10245c38d3b0a96312c35c809e801f10f4298852d1b5e159c0028533022a077429880310212074c162852d0ace06ac037801d08160d341e7803b001e3114595806b049900ee60a8b7f1632034c126400f88ea03bc2b0803b001e1ba4098403b80d609345c68c6f009a15243588d311a0e2da4722803b027e02ca00ec4030861005e2b383d1084a001c20081d307fe159c1e885310a5e053c0958231036606f2003c56707a2077408a85330a6214b429781ab0212005c00386b11a0e39140fd80e91ebe030a00bc3d10a6214b429782f50c6a01740588b1d01fe13cc1e940078ace0774298800709d213b404c40078ace005c00e81ab0ace04540ee81d3000e0f440ee85310a5e159c09584470011007600286a709fa11b4037846f0bea007432d4007800a14cc08480e50a5a14bc2808135098a00240358b3702222cec58c8af102ca1aa43448007027e2c1a003c26b01e6001c07082a716162ce40e58f14802f077408a85310a5e159c17380170366054c1e8812b8a3e030e2268d16802f0f4429985310a5a14bc0a980b101d22c7403580c31032005c406412980d6002208cc0f50972172c20b41158ace045407cc04701f2002208ac52d0a6210346dc407b80f60bba07bc0f7165230cc0278dd1186d043e08a810f01da039c593411598522c8c07e8c30821f2c840278c2a81ef2ca461680ed186500c60848c9d00622caa010c39f088200841c040a998c22e045e740a798fa013c63440998132315463480ed1681026604c8c4d01be2cc204cc09101fe2cf2039c06b025d015e12b832703260764319807317ca0792011c4c702b9005661780db16bd0046008824b01ee02a404c81ef022a005419f8cff1ce22d2c0878380802b02a400a862701323b7c36640158132004412589db015207bc00a8114802302a408a80230022239c04c81ef002b174c0c3858f0361004600880230152045404c88f903de053c30f85ed030e218c05388fb0b260cb400a40118152004408a40238152045402b88e50152045400883190152045404c81ef029e008c43188fb1d962f84071406f80de1a9a08ac0991ade02a2089cb4301f62cc2055c1f503de02aa054c7770151026604c824b048e248a04cc09911c9022601c83710a020222088c3d507b22cda081c5571e29040662b809118f502a647280a90011003e1cd800e81ff0e3400740fd871e003a07dc38b001d03e6208800e81eb120c00740ed8712003a073c387001d03961ae800e81bf0e4c00740d988f6003a063c397001d03161c8800e8187160409940a189920282028c05101f503061d381828037006c00640bf8a62098a048c385001d023e048808e81771dd444d406b80d6003a05ac4bf001902be274806e815b01bc1c040a9849609044ae40a780f21b3c1bf40a18b9a3a9204fc11f037e1b2c5e44091812204a4732409d979a027408d8125161502765da8ba3023e) (ReplayFast.packedGroup 6 0x25a025c0f501f2012c5b8803116cd012e04f801d16d500f6342865a803f01bc08f805300962fa4042805f003e00f40f140578746015a049c8bb138e021e19482cd010d01ce310861f0cb500260398008802b0054004401180220022048c0bb001102266508008810f0a5c00440839d42002203ec9b3001101ee676800880f3024c004407781ba0022022c347003500660458018806f010c08483c707ce030c0d78367006e011431780a108a2020c04a406d8c3e24ec1bc8245114d01ae08b82fc80cf187c73d405b816a10a43b64057809601ba02ac2e300ad013602680b8808b02d4022403f807e010a029c10900f1013e0478086809b04440914045822e01b201fc1090239001e2ef8006806f164c17d4035806204ea016c09f166500ae4e28585123900365fd800d1b91008605f8008801b00fc02a400788fa319a001c02b0042001c001800d00fa06ac0168f6b03a200d400e83ff00b63664022803716e2046c5aa40458e9a2ef201bc03707861a8c36d804518ba03ec641404581ea307402982a6806f2fc407d8c00805b0084001802d006b00d415a402d8042003400e80a50242026a015c021003a000c03e81dd005603d4052402b800600d415a80218006008402d8dde8043000c03e802d03ba001c0068021014a001402d802b1b3202bc2498008805b000c03e8007000a003402d80771bbe366401b8021009a0384016841500ce0744051402d800e000c02d8d99005a039c04e8b64805b000c02d8d99013a2dca010c11b176602445dc400f85a60b744d640078746000e001801d0006001c0078b3d01f22cf407380211661003e2b0800e804300143a7400f81fa013c0078c4c800f00845a185510042001c5a1402180420164636402180b203b4001807b001f11040164003800602640078021008a31b406f8b42808b031c0628b3c8043026400780a71681003e096804300d5000e02c8045000a02a4224800f01b2000c0728d94801f04a45a0400d801a2f44084800d17a202cc0068bd10192003c5eb800d17a229d407d80c717960224586400f801a2f4401083c1001e003400e8bd0804300345e8801d001a2f440598b0d14ea2f5407f8bcb00ba01aa006c00d019a01440108bcb14ea15441d78b0d01be1c1c5ea40cd80a200845e58bd7009e347c5864051822e010a010c05100b20082028c02107560142010c40d02560082028cbd502560242006c00d081a0142006c40d02560034586804f01da2f5c5e5812d00d50036095840d001a2f2c0108da517ba016c03e8d991aee07545ab8bc7057e2f0c06d83d5052a20da064c01d17a9003e5ea800f00fa0ad41d1803517962e9407d8bd703ba049c5e3400f94ea2f5458680ff018e2f2c5eb800f015102fe4a0824913b902e608a8136800703ac00180cc815b30bc04f8c32813b036c00440978a6e0642039c0f500e5022e047813e8033016400c407b9662013c62c4079878e08a2013c09f167900865e880e717ad0066047810900c5000601981170ae20074000811700fa023c0138019021e01e419f825717d22e5479e4019822e001408b801d00fa000401382ed067e023c5f4809f00420b0c0a2801880430bb419f8117016a37542ad80210295006606a80088003027c019801d0032110421f80011daa386403d80190882000476a8e19087e045c147808a8003045c00082ef01170dfc03e80f680030064220842f01160bb40008d0e8117372c04780eb088210fc08b807d04ae0a3470c817717d2022c47d88630886239200cc441087e045c684807b022e01f400c837f01ed019e02d874317f5003e00780be80bb0ff405c403981a20022006c05b00720032028c0b501e5013663e8c5501ce31a2022c04d00a231f407e8c54805b019c3b0804f012d009e1bf82ef021d00362cb800c8043017c056400b801618bc010802700b61e441c0402780422fa4005862f0a6a01640748031013e00140318d0907e210cc22284fd080600b42238d0d03c6042c06c88bf004d0086005862f013e0082005c0590062027c00585010a6e018c02d8045070100b63c3859c80170164018809f005a018c27d8bf301923bfc0058bfb081603e40a2809c805b03e4018875900b203a4002802d05820174236814080bb0b0404f847100b61cc401b8ddf01d200c4002805d08da351c0a58c1b0d6e0ba409e41418b2a329c3c3402d80b200c404f83a3005a03d4633860118bd04fe05a872a802f00c400b40e581ca082209ecc29186203ec617410181a632da02cc551000d00b602c8101018a039c6294021816a00b2006c0210019005e00b800c8033006400640898112003209dc66d001902be057800c80d301a400641398416003209bc19f00190326064800c817302e4006413382f20032040c081001904c6389800c825f1ccc006412d83fe0032095c1db001904960e6800c8007000c006411f9ce6003208cce5b0019045e245800c822b122400641138ca20032088c4230019042620f800c81e713dc00640e989da0032072c4eb00190386274800c81a7130400640c3801a107c260858d06d10306173865a8167108400640a98c0e02a45848b0c8153049408f8ba4813f13cc006408f890a0032037ccfd0019001e2b880070ad101ae68b800b1a51017632b800c80930124121897480b331ac62480fb18c9014606380ff18b1))) (q (q (ReplayFast.packedGroup 5 0x44409b8125003a02340ef832d004100761b38111022e033a00dc00d022e011400d8037008d006e022801501c603c400c833f00260b7425d802f050225dc00881ef0eba06ec3a9819100fd005600c8135001a004c00a870f0226019c018801b008e12ec03c802f005210644bb81ef1281006e2eb8ed10af6045c1b387390dfa008c0558dc6802b00640068013002a196c0288047097601e40178029083225dc4a0891b0021005600c800d00260b74310816d01d611f41488117026a00bc014801105c6021461a806b008200c405880148033004c00c801d008e12ec03c808308321a843a0801f138e0d1c00d89c509fe00bc2c0802b12aa3a1c008401f802600740438046803b0064006811700260b7418b813706ce01cc00e8e230daa1b5c34c86910cde007c0858429009a229c0278101021a063432d401f8a0e156407785c5010100760068117026e01ac00c8013138a044c11f8075138d006600681170026038c7658019022204dc1b3801d138a044c4e3844300da042a00ec329058e077c36a808d0d86050c01140198026038c765804701061a6436a80790976106409a80930a4601144e24005800a022c047842900b6229c00c8b2502020f941f182e905da02dc0968f5701810036002800d011a01e4023806f02320dbc09783b70ec604ca006c01d000a04a407a80b5026a007c02980f3078e016445380571a1e2bcc031842d001a0edc222803d1e05007e0478001004d007609480f5026a04240238079003a04240214013826a004c07a8129003e011c03c803f0096014e07c8b670f062cca025c03f003e011c03c8013025203d409a804380622dc43c18b40807f007c02380790026009e00e80f9025204d401387830095007e00980f5025200fc0218001800200140978d0f02121d3c032842d003e102408183ef01ad010e00980f5025200fc0028135008604241e3805900ae018c1db844506de196c342876300a500fe002808b1c96023c00280f900ba2cca009c12b022e004c0358367007e276a009c04706e6042c03889db0226277426b85df00aa038c37d869719263ccc009895c80ab01c44ed811313ba0dcc085847d008e01cc7ab85d700fa03bc03d86970d36324c348869d1e6602244d6895d11ca0154738407d88fa045c228813906d6109c05e89ad067e095c0bd407186e6042c23e80470c4e01f40d08ecb0cb61a5c350892301c61bcc3a087190b8a02540778197135a041c2f18070812b01f434d86911d96038c0d0892308fa022428388e5008226b2042c93f12ea1b3c4e2402d806a00b2034c1630a06318202fc13b1679014e0698069023e2fec781806f0ea2) (ReplayFast.packedGroup 3 0x4a001c0b50032001c07a812901f2000c075808f0e5600d45994003801a018444d80610032001c07c812901ea003416e80150026024401480090f0621c40828cb90016000a003c061001a0dcc44d81170166003416e80eb08fa006445d801b03fa005c00380e30b0e004200cc019022e014401b865a803301840068018803703e400e80250035007616e800d0e921a4404880770b81005e00b80ac80370dcc0754019825e024200ac68d1926009445d4013805a017a006c019002600540718ecb001a00a449f801112360122006c01501c603c4006801305ba006c00e8047097600bc0148281120a04c4010401d822e)) (q (ReplayFast.packedGroup 2 0x41b980010006001400680eb08fa044c08b8009000e058c28180b1037a2db40658039172500260598113022e01a4003cedf0121001609580018006001409480f5000e000400940079d6e2fec1608eae80030d1c01d840d01f2015c00083b700c5001609480f50006188405a808f00b61cac007800501f2) (ReplayFast.packedGroup 0 0xcc030800d000600047aa80908003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25168 : (runProg 6 (evenMask 217) (s25168,get4 s25168 0) p25168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h60 h64 h72 h76 h79 h80 h94 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4767 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1108 24),Z5855,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z7551 u64 64),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,(R u60 Z3054 60)⟩,⟨⟨Z194,Z5114,Z194,Z194⟩,⟨Z1348,Z6412,Z1348,Z1348⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7826 u64 64),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3372⟩,⟨⟨(R u106 Z505 106),Z5420,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1479 29),Z6744,(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u113 Z2506 113),Z3759⟩,⟨⟨Z936,Z5593,Z936,Z936⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7100,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2734,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4815 u72 72),Z35,Z35⟩,⟨Z1161,Z6004,Z1161,Z1161⟩,⟨(R u103 Z2061 103),Z7623,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z283,(R (R Z5153 u56 56) u120 120),Z283,Z283⟩,⟨Z1384,(R Z6532 u64 64),Z1384,Z1384⟩,(R u45 Z2312 45),Z3458⟩,⟨⟨(R u12 Z575 12),Z5453,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),Z6829,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2527 49),Z3823⟩,⟨⟨Z981,(R (R Z5643 u56 56) u120 120),Z981,Z981⟩,⟨(R u99 Z1847 99),(R Z7172 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2787,Z4506⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4857 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1207 24),Z6108,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u106 Z2177 106),Z7741,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z340 79),Z5316,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1411,(R Z6628 u64 64),Z1411,Z1411⟩,(R u109 Z2357 109),Z3563⟩,⟨⟨Z715,(R (R Z5505 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1592 93),(R Z6868 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2575,Z3879⟩,⟨⟨(R u24 Z1002 24),Z5700,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1863,Z7312,Z1863,Z1863⟩,(R u113 Z2934 113),(R (R Z4574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5083,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R Z6232 u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2213 u35 35),Z7798,(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u1 Z408 1),Z5362,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z6692,Z1440,Z1440⟩,(R (R Z2459 u16 16) u64 64),Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5546,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z6990,Z1735,Z1735⟩,Z2628,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z1037 u88 88),Z5756,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1950,Z7493,Z1950,Z1950⟩,(R u60 Z3006 60),(R (R Z4695 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R Z5864 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u103 (R u99 Z2022 99) 103),Z7580,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z232 65),Z5125,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u94 94),Z6432,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2273,Z7844,Z2273,Z2273⟩,Z3417⟩,⟨⟨(R Z538 u15 15),Z5430,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1492 93),(R Z6763 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨Z957,(R (R Z5604 u56 56) u120 120),Z957,Z957⟩,⟨Z1831,(R Z7136 u64 64),Z1831,Z1831⟩,Z2768,Z4435⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4825 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,Z6020,Z1190,Z1190⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7689,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z293,(R (R Z5161 u56 56) u120 120),Z293,Z293⟩,⟨Z1394,Z6552,Z1394,Z1394⟩,(R u109 Z2322 109),Z3493⟩,⟨⟨(R u12 Z585 12),(R (R Z5469 u56 56) u120 120),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1554 29),(R Z6838 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2531 49),Z3860⟩,⟨⟨Z988,Z5652,Z988,Z988⟩,⟨(R u99 Z1851 99),Z7207,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2828,Z4519⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1215 24),Z6140,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u106 Z2182 106),Z7745,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3242⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z5329,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u12 Z1416 12),Z6644,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 (R u106 Z2361 106) 109),Z3575⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5517 u56 56) u120 120),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1606,(R Z6880 u64 64),Z1606,Z1606⟩,(R u49 Z2588 49),Z3883⟩,⟨⟨Z1009,Z5707,Z1009,Z1009⟩,⟨(R u109 Z1905 109),Z7354,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2957 60),Z4603⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5090,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1322,Z6264,Z1322,Z1322⟩,⟨(R u99 Z2224 99),(R Z7802 u64 64),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3325⟩,⟨⟨(R u65 Z446 65),(R (R Z5378 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6708 u64 64),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u80 Z2474 80),Z3660⟩,⟨⟨Z908,Z5557,Z908,Z908⟩,⟨Z1750,Z7011,Z1750,Z1750⟩,(R (R Z2675 u120 120) u124 124),(R Z4047 u72 72)⟩,⟨⟨(R Z1041 u88 88),(R (R Z5775 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1962,Z7514,Z1962,Z1962⟩,Z3038,(R (R Z4715 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4802 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5960,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2043,(R Z7596 u64 64),Z2043,Z2043⟩,(R u60 Z3068 60)⟩,⟨⟨Z261,Z5133,Z261,Z261⟩,⟨Z1360,Z6496,Z1360,Z1360⟩,(R u45 Z2298 45),Z3434⟩,⟨⟨(R u79 Z556 79),(R (R Z5439 u56 56) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z6798,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,(R u113 Z2517 113),Z3774⟩,⟨⟨Z962,Z5612,Z962,Z962⟩,⟨Z1835,(R Z7151 u64 64),Z1835,Z1835⟩,Z2779,Z4451⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4836 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),Z6048,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2166 106),Z7706,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3196⟩,⟨⟨(R Z297 u72 72),Z5182,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1401,(R Z6565 u64 64),Z1401,Z1401⟩,Z2329,Z3500⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5479,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1566 29),(R Z6847 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2551 113),Z3866⟩,⟨⟨Z993,(R (R Z5668 u56 56) u120 120),Z993,Z993⟩,⟨Z1855,Z7249,Z1855,Z1855⟩,(R u103 Z2832 103),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4875 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R Z6168 u64 64),Z1254,Z1254⟩,⟨(R u106 Z2186 106),Z7749,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3293⟩,⟨⟨Z357,Z5339,Z357,Z357⟩,⟨(R u12 Z1421 12),Z6660,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u109 Z2365 109),Z3613⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5526,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u80 Z1651 80),(R Z6900 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 (R u99 Z2604 99) 113),(R Z3999 u72 72)⟩,⟨⟨Z1023,Z5723,Z1023,Z1023⟩,⟨Z1924,(R Z7376 u64 64),Z1924,Z1924⟩,(R u106 Z2982 106),Z4619⟩⟩,⟨⟨⟨Z177,(R (R Z5098 u56 56) u120 120),Z177,Z177⟩,⟨Z1330,Z6284,Z1330,Z1330⟩,⟨(R u99 Z2235 99),Z7809,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3337⟩,⟨⟨(R u12 Z471 12),Z5389,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),Z6723,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u80 Z2479 80),Z3694⟩,⟨⟨Z923,Z5579,Z923,Z923⟩,⟨(R Z1761 u97 97),(R Z7021 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R (R Z2679 u120 120) u124 124),Z4294⟩,⟨⟨(R u93 Z1076 93),Z5802,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R Z7530 u64 64),Z1969,Z1969⟩,Z3044,(R Z4754 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4811 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5980,Z1148,Z1148⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7611 u64 64),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z267,Z5139,Z267,Z267⟩,⟨Z1380,Z6516,Z1380,Z1380⟩,(R u45 Z2303 45),Z3452⟩,⟨⟨(R u12 Z568 12),Z5445,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z6810,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2523 49),Z3800⟩,⟨⟨Z970,Z5623,Z970,Z970⟩,⟨(R Z1840 u35 35),(R Z7157 u64 64),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R Z2783 u120 120),Z4479⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1202 24),Z6088,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2173 106),Z7725,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z321 u15 15),(R (R Z5188 u56 56) u120 120),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1407,Z6608,Z1407,Z1407⟩,(R u45 Z2337 45),Z3506⟩,⟨⟨(R Z693 u16 16),(R (R Z5499 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6859,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u113 Z2555 113),Z3875⟩,⟨⟨Z997,Z5693,Z997,Z997⟩,⟨Z1859,(R Z7271 u64 64),Z1859,Z1859⟩,(R u113 Z2921 113),Z4551⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),Z6208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z7758 u64 64),Z2199,Z2199⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z366,Z5352,Z366,Z366⟩,⟨(R u12 Z1427 12),Z6676,(R u12 Z1427 12),(R u12 Z1427 12)⟩,Z2435,Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6948,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),(R Z4015 u72 72)⟩,⟨⟨Z1030,(R (R Z5743 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1943,Z7390,Z1943,Z1943⟩,(R u106 Z2992 106),Z4687⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5103,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1341,Z6372,Z1341,Z1341⟩,⟨(R u12 Z2249 12),(R Z7816 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3352⟩,⟨⟨(R u106 Z495 106),(R (R Z5413 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1473 29),Z6735,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2490 49),Z3724⟩,⟨⟨Z927,Z5586,Z927,Z927⟩,⟨(R u99 Z1799 99),(R Z7067 u64 64),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2713 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z1091,(R (R Z5812 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1975,Z7542,Z1975,Z1975⟩,(R Z3048 u124 124),(R Z4758 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4784 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1111 24),Z5856,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z7556 u64 64),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u1 Z195 1),Z5118,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z6420,Z1349,Z1349⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7829 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3382⟩,⟨⟨(R Z506 u76 76),Z5425,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),(R Z6747 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2507 113),Z3760⟩,⟨⟨Z941,(R (R Z5594 u56 56) u120 120),Z941,Z941⟩,⟨Z1818,(R Z7106 u64 64),Z1818,Z1818⟩,Z2742,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4817 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z6008,Z1167,Z1167⟩,⟨Z2067,Z7625,Z2067,Z2067⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z290,Z5156,Z290,Z290⟩,⟨Z1385,Z6540,Z1385,Z1385⟩,(R u109 Z2314 109),Z3488⟩,⟨⟨(R u12 Z579 12),(R (R Z5460 u56 56) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),Z6831,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2528 49),Z3825⟩,⟨⟨Z982,Z5645,Z982,Z982⟩,⟨(R u99 Z1848 99),Z7180,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R Z2810 u39 39) u56 56),Z4510⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4858 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1209 24),Z6120,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u106 Z2178 106),Z7742,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z5322,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1412,Z6632,Z1412,Z1412⟩,(R u109 Z2358 109),Z3564⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z5508,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6873 u64 64),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2576 49),Z3880⟩,⟨⟨(R u24 Z1006 24),Z5701,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1864,(R Z7331 u64 64),Z1864,Z1864⟩,Z2942,(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z5084 u56 56) u120 120),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1304,Z6244,Z1304,Z1304⟩,⟨(R Z2214 u35 35),Z7799,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u65 Z434 65),Z5368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1441,Z6696,Z1441,Z1441⟩,(R (R Z2460 u16 16) u64 64),Z3639⟩,⟨⟨Z883,(R (R Z5547 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1736 u42 42),Z6994,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2651 u56 56),(R Z4042 u72 72)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5757 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1951,Z7494,Z1951,Z1951⟩,(R u60 Z3009 60),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4799 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R (R Z5865 u56 56) u120 120),Z1131,Z1131⟩,⟨(R (R u103 Z2027 103) u111 111),Z7582,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z244 u77 77),Z5126,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1356 u94 94),Z6440,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u106 Z2279 106),Z7846,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3427⟩,⟨⟨(R u79 Z550 79),Z5432,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1493 93),Z6771,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨Z958,Z5606,Z958,Z958⟩,⟨Z1832,Z7145,Z1832,Z1832⟩,Z2769,Z4446⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4826 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z6024,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7691,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z294 u72 72),Z5163,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,Z6556,Z1395,Z1395⟩,(R u109 Z2323 109),Z3495⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5472,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1555 29),Z6840,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2532 49),Z3861⟩,⟨⟨Z989,Z5654,Z989,Z989⟩,⟨(R u99 Z1852 99),Z7238,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u103 Z2829 103),Z4531⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4866 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1218 24),Z6148,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u106 Z2183 106),Z7746,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z5334,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u60 Z1417 60),Z6648,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u106 Z2362 106) 109),Z3589⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5521,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6890,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2590 49),Z3885⟩,⟨⟨Z1017,(R (R Z5713 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u109 Z1906 109),(R Z7361 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2959 60),(R (R Z4607 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5091,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1327,Z6272,Z1327,Z1327⟩,⟨Z2225,Z7805,Z2225,Z2225⟩,Z3328⟩,⟨⟨(R u65 Z447 65),Z5385,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6712 u64 64),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u80 Z2476 80),Z3672⟩,⟨⟨Z920,Z5572,Z920,Z920⟩,⟨(R u106 Z1753 106),(R Z7015 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2676 u120 120) u124 124),Z4146⟩,⟨⟨Z1042,(R (R Z5779 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1963,Z7516,Z1963,Z1963⟩,Z3041,(R (R Z4718 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4803 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5964,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2045,Z7605,Z2045,Z2045⟩,(R u60 Z3072 60)⟩,⟨⟨Z262,(R (R Z5134 u56 56) u120 120),Z262,Z262⟩,⟨Z1368,Z6504,Z1368,Z1368⟩,(R u45 Z2299 45),Z3437⟩,⟨⟨(R u79 Z557 79),Z5441,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z6799,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2519 113),Z3793⟩,⟨⟨Z967,(R (R Z5613 u56 56) u120 120),Z967,Z967⟩,⟨Z1836,Z7153,Z1836,Z1836⟩,Z2780,Z4466⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4837 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),Z6060,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2170 106),(R Z7711 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3198⟩,⟨⟨Z298,(R (R Z5183 u56 56) u120 120),Z298,Z298⟩,⟨Z1402,(R Z6567 u64 64),Z1402,Z1402⟩,(R u45 Z2331 45),Z3501⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5480,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z6856,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3868⟩,⟨⟨(R u24 Z994 24),Z5675,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1856,(R Z7256 u64 64),Z1856,Z1856⟩,(R u103 Z2833 103),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z6184,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2187 106),Z7751,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3294⟩,⟨⟨(R u24 Z359 24),Z5341,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6664,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u45 Z2383 45),Z3614⟩,⟨⟨(R u80 Z819 80),Z5527,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6906,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u113 Z2605 113),(R Z4003 u72 72)⟩,⟨⟨Z1024,Z5724,Z1024,Z1024⟩,⟨Z1936,Z7381,Z1936,Z1936⟩,(R u106 Z2989 106),Z4675⟩⟩,⟨⟨⟨Z183,Z5100,Z183,Z183⟩,⟨Z1335,Z6288,Z1335,Z1335⟩,⟨(R Z2238 u111 111),Z7810,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3339⟩,⟨⟨(R Z484 u42 42),(R (R Z5404 u56 56) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u29 Z1469 29),Z6724,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u80 Z2480 80),Z3716⟩,⟨⟨Z924,Z5580,Z924,Z924⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z7026 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R (R Z2680 u120 120) u124 124),Z4310⟩,⟨⟨(R u93 Z1077 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z7539,Z1971,Z1971⟩,Z3045,(R Z4755 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4812 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1154 24),Z5988,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2056 u56 56),Z7614,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z270,(R (R Z5144 u56 56) u120 120),Z270,Z270⟩,⟨Z1381,Z6520,Z1381,Z1381⟩,(R u45 Z2304 45),Z3454⟩,⟨⟨(R u12 Z569 12),Z5449,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),Z6811,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z3816⟩,⟨⟨Z971,Z5638,Z971,Z971⟩,⟨(R Z1843 u35 35),Z7165,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R Z2784 u120 120),Z4490⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4847 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1203 24),Z6092,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2174 106),(R Z7726 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z323 u39 39),(R (R Z5189 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1408,Z6616,Z1408,Z1408⟩,(R u45 Z2338 45),Z3545⟩,⟨⟨(R Z694 u16 16),Z5501,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),Z6860,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2556 113),Z3876⟩,⟨⟨Z999,(R (R Z5694 u56 56) u120 120),Z999,Z999⟩,⟨Z1860,(R Z7277 u64 64),Z1860,Z1860⟩,(R u113 Z2927 113),Z4555⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4903 u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1287 93),Z6212,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u35 35),Z7761,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u24 Z369 24),Z5353,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6680,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R Z2456 u64 64),Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5537,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z6951,Z1712,Z1712⟩,(R u113 (R u99 Z2615 99) 113),(R Z4027 u72 72)⟩,⟨⟨Z1031,(R (R Z5748 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1946,(R Z7394 u64 64),Z1946,Z1946⟩,(R Z2994 u124 124),Z4690⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5110,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1342,Z6384,Z1342,Z1342⟩,⟨(R u60 Z2250 60),Z7820,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3353⟩,⟨⟨Z502,(R (R Z5414 u56 56) u120 120),Z502,Z502⟩,⟨(R u29 Z1475 29),Z6740,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2491 49),Z3735⟩,⟨⟨Z932,Z5587,Z932,Z932⟩,⟨(R u103 (R u99 Z1808 99) 103),Z7087,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u113 Z2714 113),(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z1095,(R (R Z5813 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1976,Z7543,Z1976,Z1976⟩,(R Z3049 u124 124),(R Z4759 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4785 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R (R Z5858 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 (R u99 Z2016 99) 103),Z7559,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z221 65),Z5122,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z6424,Z1353,Z1353⟩,⟨(R u106 Z2269 106),(R Z7831 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3385⟩,⟨⟨Z512,(R (R Z5427 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1489 93),Z6753,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2508 113),Z3761⟩,⟨⟨Z953,Z5597,Z953,Z953⟩,⟨Z1829,Z7126,Z1829,Z1829⟩,Z2754,Z4423⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,Z6012,Z1186,Z1186⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7629 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z291,Z5159,Z291,Z291⟩,⟨Z1390,Z6544,Z1390,Z1390⟩,(R u109 Z2315 109),Z3489⟩,⟨⟨(R u12 Z580 12),Z5463,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),Z6832,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨Z985,(R (R Z5648 u56 56) u120 120),Z985,Z985⟩,⟨(R u99 Z1849 99),(R Z7187 u64 64),(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R (R Z2812 u39 39) u56 56),Z4511⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4859 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1212 24),Z6128,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2179 106),Z7743,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u103 Z342 103),(R (R Z5323 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1413,Z6636,Z1413,Z1413⟩,(R u109 Z2359 109),Z3566⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5510,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1594 93),Z6876,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2577 49),Z3881⟩,⟨⟨(R u24 Z1007 24),(R (R Z5703 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1870,Z7345,Z1870,Z1870⟩,Z2946,Z4582⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5087,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1307,Z6252,Z1307,Z1307⟩,⟨(R u99 Z2217 99),Z7800,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),(R (R Z5369 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,(R Z6700 u64 64),Z1444,Z1444⟩,(R (R Z2461 u16 16) u64 64),Z3641⟩,⟨⟨Z906,Z5553,Z906,Z906⟩,⟨(R Z1737 u42 42),(R Z7000 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2664,(R Z4043 u72 72)⟩,⟨⟨Z1039,Z5759,Z1039,Z1039⟩,⟨Z1956,Z7495,Z1956,Z1956⟩,Z3018,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4800 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z5871 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2030,(R Z7587 u64 64),Z2030,Z2030⟩,(R u60 Z3066 60)⟩,⟨⟨Z247,Z5129,Z247,Z247⟩,⟨(R Z1358 u94 94),Z6444,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7850 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3432⟩,⟨⟨(R u79 Z551 79),Z5437,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1495 93),(R Z6778 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2514 113),Z3767⟩,⟨⟨Z959,Z5607,Z959,Z959⟩,⟨Z1833,Z7147,Z1833,Z1833⟩,Z2777,Z4447⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4827 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R Z6028 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7696 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z295 u72 72),Z5178,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1396,Z6560,Z1396,Z1396⟩,(R u109 Z2325 109),Z3496⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5476,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1557 29),Z6841,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2549 113),Z3863⟩,⟨⟨(R u24 Z990 24),(R (R Z5659 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u99 Z1853 99),Z7240,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u103 Z2830 103),Z4534⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u24 Z1224 24) u56 56),Z6160,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u106 Z2184 106),(R Z7747 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z3261 u111 111)⟩,⟨⟨Z354,Z5335,Z354,Z354⟩,⟨(R u12 Z1419 12),(R Z6652 u64 64),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2363 109),Z3591⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z5522,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u80 Z1638 80),Z6893,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2602 113),Z3886⟩,⟨⟨Z1018,Z5719,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7370,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u106 Z2978 106),Z4614⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5092,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1328,Z6276,Z1328,Z1328⟩,⟨(R u99 Z2229 99),(R Z7807 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3331⟩,⟨⟨(R Z455 u77 77),(R (R Z5386 u56 56) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6713,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u80 Z2477 80),Z3675⟩,⟨⟨Z921,(R (R Z5573 u56 56) u120 120),Z921,Z921⟩,⟨(R u106 Z1755 106),Z7017,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2677 u120 120),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R Z7521 u64 64),Z1966,Z1966⟩,Z3042,(R (R Z4719 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4804 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1146 u94 94),Z5968,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2048,Z7607,Z2048,Z2048⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z263,Z5136,Z263,Z263⟩,⟨Z1369,Z6508,Z1369,Z1369⟩,(R u45 Z2301 45),Z3439⟩,⟨⟨(R Z562 u76 76),Z5442,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6805 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 (R Z2521 u97 97) 113),Z3794⟩,⟨⟨Z968,Z5619,Z968,Z968⟩,⟨Z1837,Z7154,Z1837,Z1837⟩,(R Z2781 u120 120),Z4467⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4838 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),Z6080,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2171 106),(R Z7717 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3205⟩,⟨⟨(R Z299 u72 72),Z5185,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1404,(R Z6568 u64 64),Z1404,Z1404⟩,(R u45 Z2332 45),Z3503⟩,⟨⟨Z671,Z5494,Z671,Z671⟩,⟨(R u93 Z1580 93),Z6857,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2553 113),Z3873⟩,⟨⟨(R u24 Z995 24),(R (R Z5676 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1857,Z7265,Z1857,Z1857⟩,(R Z2835 u120 120),Z4546⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1266 29),Z6192,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2188 106),(R Z7753 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3300⟩,⟨⟨(R u24 Z363 24),Z5342,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u12 Z1425 12),Z6668,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2385 45),Z3615⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5528 u56 56) u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6916 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2612 113),(R Z4006 u72 72)⟩,⟨⟨Z1025,(R (R Z5739 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1937,(R Z7382 u64 64),Z1937,Z1937⟩,Z2990,(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5101,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1336,(R Z6292 u64 64),Z1336,Z1336⟩,⟨Z2242,(R Z7811 u64 64),Z2242,Z2242⟩,Z3341⟩,⟨⟨Z491,(R (R Z5408 u56 56) u120 120),Z491,Z491⟩,⟨(R u29 Z1471 29),(R Z6730 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u80 Z2481 80),Z3719⟩,⟨⟨Z925,(R (R Z5582 u56 56) u120 120),Z925,Z925⟩,⟨(R u103 (R u99 Z1797 99) 103),Z7029,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u49 Z2682 49),Z4319⟩,⟨⟨(R u93 Z1082 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z7540,Z1972,Z1972⟩,(R Z3046 u124 124),(R Z4756 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4813 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),Z5992,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2057 103),(R Z7617 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z281,Z5146,Z281,Z281⟩,⟨Z1382,Z6524,Z1382,Z1382⟩,(R u45 Z2305 45),Z3455⟩,⟨⟨(R u12 Z573 12),(R (R Z5450 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),Z6812,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49),Z3818⟩,⟨⟨Z979,(R (R Z5639 u56 56) u120 120),Z979,Z979⟩,⟨(R u99 Z1845 99),(R Z7166 u64 64),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2785,Z4495⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4850 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1204 24),Z6096,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 Z2175 106),Z7728,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z5192,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1409,Z6620,Z1409,Z1409⟩,(R u45 Z2339 45),Z3546⟩,⟨⟨(R Z695 u16 16),Z5502,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R Z6862 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2557 113),Z3877⟩,⟨⟨(R u24 Z1000 24),Z5697,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1861,(R Z7282 u64 64),Z1861,Z1861⟩,(R u113 Z2928 113),Z4567⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5074,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z6216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u35 35),(R Z7765 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u24 Z372 24),Z5354,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6684,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R Z2457 u16 16),Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,Z6984,Z1725,Z1725⟩,(R u113 Z2616 113),(R Z4031 u72 72)⟩,⟨⟨Z1035,(R (R Z5749 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1947,(R Z7397 u64 64),Z1947,Z1947⟩,Z2999,Z4691⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5111 u56 56) u120 120),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1343,(R Z6400 u64 64),Z1343,Z1343⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7822 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3357⟩,⟨⟨(R u106 Z503 106),Z5417,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1476 29),Z6741,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2494 49),Z3756⟩,⟨⟨Z933,Z5589,Z933,Z933⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z7094 u64 64),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R u113 Z2720 113),Z4366⟩,⟨⟨(R u24 Z1096 24),Z5816,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z7544,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,(R Z3050 u124 124),(R (R (R Z4764 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4788 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1127,(R (R Z5859 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u103 Z2019 103),(R Z7563 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z5123 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u94 94),Z6428,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u106 Z2270 106),Z7835,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3395⟩,⟨⟨(R u12 Z522 12),Z5429,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),Z6756,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2510 113),Z3762⟩,⟨⟨Z954,Z5599,Z954,Z954⟩,⟨Z1830,Z7129,Z1830,Z1830⟩,(R Z2757 u56 56),Z4427⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4824 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,Z6016,Z1187,Z1187⟩,⟨Z2083,(R Z7631 u64 64),Z2083,Z2083⟩,Z3158⟩,⟨⟨Z292,Z5160,Z292,Z292⟩,⟨Z1391,Z6548,Z1391,Z1391⟩,(R u109 Z2316 109),Z3491⟩,⟨⟨(R u12 Z581 12),Z5464,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,(R u49 Z2530 49),Z3854⟩,⟨⟨Z986,(R (R Z5649 u56 56) u120 120),Z986,Z986⟩,⟨(R u99 Z1850 99),Z7204,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u103 Z2827 103),Z4515⟩⟩,⟨⟨⟨Z88,(R Z4863 u72 72),Z88,Z88⟩,⟨(R u24 Z1213 24),Z6132,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u106 Z2180 106),Z7744,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z343 79),Z5328,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,Z6640,Z1414,Z1414⟩,(R u109 (R u106 Z2360 106) 109),Z3572⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5512,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6877 u64 64),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u49 Z2579 49),Z3882⟩,⟨⟨(R u24 Z1008 24),(R (R Z5704 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7352 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z2947 60),Z4599⟩⟩,⟨⟨⟨Z141,Z5089,Z141,Z141⟩,⟨Z1321,Z6256,Z1321,Z1321⟩,⟨(R u99 Z2223 99),Z7801,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3320⟩,⟨⟨(R u65 Z441 65),Z5371,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1450,Z6704,Z1450,Z1450⟩,Z2472,Z3656⟩,⟨⟨Z907,(R (R Z5555 u56 56) u120 120),Z907,Z907⟩,⟨(R u106 Z1749 106),Z7009,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2670,(R Z4046 u72 72)⟩,⟨⟨(R Z1040 u88 88),Z5760,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1957,(R Z7500 u64 64),Z1957,Z1957⟩,Z3037,(R (R Z4714 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4801 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5956,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2041,Z7589,Z2041,Z2041⟩,(R u60 Z3067 60)⟩,⟨⟨Z256,Z5132,Z256,Z256⟩,⟨(R Z1359 u94 94),(R Z6448 u64 64),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2297 45),(R Z7851 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3433⟩,⟨⟨(R u79 Z555 79),Z5438,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),Z6795,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2515 113),Z3773⟩,⟨⟨Z960,Z5608,Z960,Z960⟩,⟨Z1834,Z7148,Z1834,Z1834⟩,Z2778,Z4450⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),Z6036,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2164 106),Z7705,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3195⟩,⟨⟨(R Z296 u72 72),(R (R Z5179 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,Z6564,Z1400,Z1400⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3498⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5477 u56 56) u120 120),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1564 29),Z6842,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2550 113),Z3864⟩,⟨⟨Z992,Z5661,Z992,Z992⟩,⟨(R u99 Z1854 99),(R Z7247 u64 64),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2831,Z4535⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4874 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 Z1226 24) u56 56),Z6164,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u106 Z2185 106),Z7748,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u24 Z356 24),(R (R Z5336 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u60 Z1420 60),Z6656,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2364 109),Z3595⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z5523,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u80 Z1642 80),Z6894,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2603 113),(R Z3994 u72 72)⟩,⟨⟨Z1019,(R (R Z5721 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7372,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2979,Z4615⟩⟩,⟨⟨⟨Z164,Z5097,Z164,Z164⟩,⟨Z1329,Z6280,Z1329,Z1329⟩,⟨(R u99 Z2230 99),Z7808,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3333⟩,⟨⟨Z459,Z5388,Z459,Z459⟩,⟨(R (R Z1465 u76 76) u124 124),Z6720,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,Z2478,Z3691⟩,⟨⟨Z922,(R (R Z5577 u56 56) u120 120),Z922,Z922⟩,⟨(R u106 Z1756 106),Z7020,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z2678 u124 124),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,Z7523,Z1967,Z1967⟩,Z3043,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5976,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R (R Z2053 u39 39) u56 56),Z7608,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z265,Z5137,Z265,Z265⟩,⟨Z1370,Z6512,Z1370,Z1370⟩,(R u45 Z2302 45),Z3451⟩,⟨⟨(R u12 Z567 12),Z5443,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z6807,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2522,Z3799⟩,⟨⟨Z969,(R (R Z5621 u56 56) u120 120),Z969,Z969⟩,⟨Z1838,Z7156,Z1838,Z1838⟩,(R Z2782 u120 120),Z4471⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4840 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z6084,Z1200,Z1200⟩,⟨(R u106 Z2172 106),(R Z7722 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3206 u94 94)⟩,⟨⟨Z300,Z5186,Z300,Z300⟩,⟨Z1406,Z6604,Z1406,Z1406⟩,(R u45 Z2333 45),Z3505⟩,⟨⟨(R Z692 u16 16),(R (R Z5495 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z6858,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2554 113),Z3874⟩,⟨⟨(R u24 Z996 24),Z5678,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1858,Z7267,Z1858,Z1858⟩,(R u49 Z2895 49),Z4547⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),Z6196,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z7756,Z2189,Z2189⟩,Z3306⟩,⟨⟨(R u24 Z365 24),Z5347,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1426 60),(R Z6672 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2394 45),Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5530,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6931 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 (R u99 Z2613 99) 113),(R Z4007 u72 72)⟩,⟨⟨Z1029,Z5742,Z1029,Z1029⟩,⟨Z1940,(R Z7387 u64 64),Z1940,Z1940⟩,(R u106 Z2991 106),Z4686⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5102,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1337,Z6360,Z1337,Z1337⟩,⟨(R u60 Z2248 60),(R Z7814 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3351⟩,⟨⟨(R u106 Z492 106),Z5410,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1472 29),Z6734,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2482 u111 111),Z3722⟩,⟨⟨Z926,(R (R Z5583 u56 56) u120 120),Z926,Z926⟩,⟨(R u103 (R u99 Z1798 99) 103),Z7042,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u113 Z2708 113),Z4327⟩,⟨⟨(R u93 Z1083 93),Z5809,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z7541,Z1974,Z1974⟩,(R Z3047 u124 124),(R Z4757 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4814 u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1158 24),Z6000,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2058 103),(R Z7622 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z282,Z5148,Z282,Z282⟩,⟨Z1383,Z6528,Z1383,Z1383⟩,(R u45 Z2306 45),Z3456⟩,⟨⟨(R u12 Z574 12),Z5452,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R Z6817 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z3821⟩,⟨⟨Z980,Z5642,Z980,Z980⟩,⟨(R u99 Z1846 99),(R Z7169 u64 64),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R Z2786 u120 120),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),(R Z6100 u64 64),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2176 106),(R Z7729 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3211⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z5313,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1410,Z6624,Z1410,Z1410⟩,(R u109 (R u106 Z2356 106) 109),Z3547⟩,⟨⟨(R u80 Z708 80),(R (R Z5504 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6863,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2558 113),Z3878⟩,⟨⟨(R u24 Z1001 24),(R (R Z5698 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1862,Z7285,Z1862,Z1862⟩,(R u113 Z2933 113),Z4571⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5079,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1293 93),Z6220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,Z7797,Z2212,Z2212⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z5359 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z6688 u64 64),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R (R Z2458 u16 16) u64 64),Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5540,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1733 u42 42),Z6985,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 (R u99 Z2617 99) 113),(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z1036 u88 88),Z5752,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1948,Z7490,Z1948,Z1948⟩,(R u60 Z3005 60),(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5113,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1347,Z6408,Z1347,Z1347⟩,⟨(R u12 Z2260 12),Z7825,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3359⟩,⟨⟨(R u106 Z504 106),Z5419,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1477 29),Z6743,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3758⟩,⟨⟨Z934,Z5592,Z934,Z934⟩,⟨(R u103 (R u99 Z1810 99) 103),Z7099,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,Z2731,Z4379⟩,⟨⟨(R u24 Z1107 24),(R (R Z5853 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z7545 u64 64),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z3051,(R Z4766 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25168 ok25168)
