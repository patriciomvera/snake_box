import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31369 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 95119098552453) (lf 6198790635077291409424) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 8264925065921484406828) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 7674728321559367811092) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 918813493921644560) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465229) (lf 7896071253637961613364) (lf 5436465229) (lf 5436465229)) (node (lf 7315693645) (lf 127557845188696) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898509) (lf 86866250981406) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819308695) (lf 864774696171208728) (lf 12819308695) (lf 12819308695)) (node (lf 9003002018649834291348) (lf 9298167936022699835476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513849524) (lf 130855843250256) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532423) (lf 954862087988478004) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 123159866671256) (lf 8781587002582412951560) (lf 123159866671256) (lf 123159866671256)) (node (lf 3408145) (lf 8560262136579375169606) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 7084261372214724771856) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 918828887084433452) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 7674674279463350894614) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 918823943845543952) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 9298122862643030704144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223377) (lf 1135006070466002996) (lf 6510223377) (lf 6510223377)) (node (lf 1067481769849749676) (lf 118758262374436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5570207763) (lf 774711505823563816) (lf 5570207763) (lf 5570207763)) (node (lf 1107989973884518550) (lf 954846689524039704) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038389123694614) (lf 1114120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 7674728341350577111096) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573011789929414664) (lf 963875879145463872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564831) (lf 963857187447881758) (lf 1564831) (lf 1564831)) (node (lf 6510321749) (lf 130851279847436) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 9003056057440805912656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 6420241635954756255760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912724082885) (lf 9298167914032467279916) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 1622086) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 878296495538143256) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 756688305114120216) (lf 1466515) (lf 1466515)) (node (lf 8929188018558074372242) (lf 954868679756595264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131407344877742) (lf 7674737338654227218470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840614172431630340) (lf 864785697394393132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526425) (lf 7822176178857304195102) (lf 12953526425) (lf 12953526425)) (node (lf 9076770979996205891734) (lf 7231871349203642138632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980484285) (lf 9003056044246666379320) (lf 16980484285) (lf 16980484285))) (node (node (lf 972878684850667668) (lf 123158389325896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1614019) (lf 7527055300772736909352) (lf 1614019) (lf 1614019)) (node (lf 1135030266232471756) (lf 1163278) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 7895990169053459496976) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1135002771931070510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638249700) (lf 118760409858116) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370723237347941498886) (lf 954870333587488792) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 6641611576436974796824) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1135024762163740744) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 118760409858116) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 918829992434565166) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 783713201413275678) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 7305793433487435923464) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 8560262135479863541828) (lf 3227907) (lf 3227907))) (node (node (lf 122058542669974) (lf 123151745400899) (lf 122058542669974) (lf 122058542669974)) (node (lf 98531217785703672605851654) (lf 8265060171711282511912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 8781623034677966864398) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 7084234350616960499728) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 9003056024455457079316) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 13086818339) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846771849111306380) (lf 1134986279256653840) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523123217) (lf 954862082686779444) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792429645) (lf 135254426697816) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1225023080250851340) (lf 918841536971112478) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16577405079) (lf 7896071238244798824472) (lf 16577405079) (lf 16577405079)) (node (lf 65426915254343) (lf 78074452492296) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 129756868477016) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1008905283517022260) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 9298023791147809767454) (lf 16980091053) (lf 16980091053)) (node (lf 778323) (lf 8707836055084459556872) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 9076770970644182138950) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 7822131135164449013776) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 918828887218683948) (lf 13758980235) (lf 13758980235)) (node (lf 15638241477) (lf 9076734915458884042774) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020038157) (lf 107212048023568) (lf 3020038157) (lf 3020038157)) (node (lf 131403384938639) (lf 6641539518842936737816) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734800) (lf 9298122882434240004148) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449960495) (lf 8560118002699601379364) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 7896161310237346398232) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 114358336749576) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862825528) (lf 8781541992974418231352) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84122774184073) (lf 1135012670153392192) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702584) (lf 9298113863140357341214) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 118756651761676) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9076870055333542608976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 7527046280379342618640) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 810743595673223214) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257831) (lf 1933420) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 864774695634100248) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412501) (lf 8264898033328603856920) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 8265096213702441074752) (lf 64327403610181) (lf 64327403610181)) (node (lf 7315726417) (lf 9076734924254977064998) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516071190661) (lf 107213927071788) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973658265) (lf 6420241643651337650206) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287348821) (lf 8560036922513145774088) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 7674737355146901635140) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 156136825323532) (lf 112163272900684) (lf 156136825323532) (lf 156136825323532)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 130851414065166) (lf 794719) (lf 794719)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 810727102596153360) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 8265060175009817395246) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638233256) (lf 114362497499206) (lf 15638233256) (lf 15638233256))) (node (node (lf 96216999387271) (lf 1008895936929988632) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 783709903281045528) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1008918473160114252) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 134153572876356) (lf 7852679221) (lf 7852679221))) (node (node (lf 10268893331) (lf 954858784151855150) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 7895990176750040891422) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 8707745983091911983112) (lf 6510288969) (lf 6510288969)) (node (lf 3416479) (lf 8707908145663846449220) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 138551552344142) (lf 319523) (lf 319523)) (node (lf 126458200121538) (lf 1134999473396236328) (lf 126458200121538) (lf 126458200121538)) (node (lf 1585320401457315920) (lf 101165002326036) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 7822104113566684741648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 8264952087519248678956) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 108861718052886) (lf 1925315) (lf 1925315))) (node (node (lf 756688309946753158) (lf 756694357259911184) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 918833285265195060) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 135255768875116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 954852741804097566) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577454247) (lf 954846689523990552) (lf 16577454247) (lf 16577454247)) (node (lf 47834326425623) (lf 7305577260705321746440) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928259798) (lf 130857453863016) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301641) (lf 105557948629027) (lf 31337759301641) (lf 31337759301641)) (node (lf 532543) (lf 963857187447832606) (lf 532543) (lf 532543)) (node (lf 1827037) (lf 8781695088973470040072) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 9003083073541012045894) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 6346436645261274316816) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 954857684640317484) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 1359910) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167489029) (lf 1008913528579162128) (lf 5167489029) (lf 5167489029)) (node (lf 1071961176664260750) (lf 711652309242986520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 954868679756546112) (lf 7718215763) (lf 7718215763)) (node (lf 909359) (lf 107763280150566) (lf 909359) (lf 909359))) (node (node (lf 3556941843) (lf 954855490918711336) (lf 3556941843) (lf 3556941843)) (node (lf 35737953443865) (lf 9298122867041077215256) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164807) (lf 130851011411976) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 8707800052675719594040) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507017) (lf 5235081283) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223011896) (lf 7084324435803647606824) (lf 175926223011896) (lf 175926223011896)) (node (lf 761933) (lf 7969876222341210996748) (lf 761933) (lf 761933)) (node (lf 3178789) (lf 9076843038133824847960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 8264916043329066860560) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960629957) (lf 864786790799114286) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 107764488110136) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 83567716098072) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 7084324427007554584600) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 954875276826345544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 202317522337872) (lf 114361557975096) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 810731505810817156) (lf 1008900885470511148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 118756383326216) (lf 53332287348809) (lf 53332287348809)) (node (lf 2064608) (lf 9002902928456405270596) (lf 2064608) (lf 2064608))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 864783492264230952) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 118756785979406) (lf 6376054815) (lf 6376054815)) (lf 3391797))) (node (node (node (lf 22541666164743) (lf 3416479) (lf 22541666164743) (lf 22541666164743)) (node (lf 8633859947400709554314) (lf 7896017190651223769104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465414) (lf 1008901980485697582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 130855172161606) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 1134990677303123992) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 7084360455804573614104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 9298122895628379537484) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 127556637229126) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 1135002771931029550) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389140541) (lf 810734799177547806) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 9003083072441500418116) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 9298122875837170237480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321425) (lf 127553281785876) (lf 15101321425) (lf 15101321425)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 6198817656675055681552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 864785691690139692) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 130851950936086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 9298077846437966217268) (lf 5436448785) (lf 5436448785)) (node (lf 130307497500845) (lf 7969741127546529169444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114358941237388) (lf 1008913529518686238) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107989974287270054) (lf 918817892102406168) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103366625961301253300994070) (lf 6124994647185017716744) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 134156257230956) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945329673) (lf 918839888039215168) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 7896125284738862252062) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 1146892) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 9002983999846767853648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 7822176171160722800656) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 7896161321232462676012) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892455) (lf 118758396592166) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 734173610880778264) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717953587) (lf 9297870665461944008728) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 918839882334961728) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 127554489745446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 1134999476013858856) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 7084306415907579953182) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 7969732104954111623176) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088509751603462204) (lf 8560262128882793775160) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119309428007061) (lf 117653516124195) (lf 119309428007061) (lf 119309428007061)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 7969930265536739541004) (lf 16980386013) (lf 16980386013)) (lf 3211559))) (node (node (node (lf 4764917767) (lf 3539313) (lf 4764917767) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 783705504831881232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8117504253868195217548) (lf 7896071250339426730030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 860263) (lf 130854232637496) (lf 860263) (lf 860263))) (node (node (lf 43432789794827) (lf 83568118751256) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 7822194189957278826520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 117653516173384) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896979) (lf 130854232637496) (lf 7986896979) (lf 7986896979))) (node (node (lf 954862087049461892) (lf 878300895061114926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371881738282) (lf 8264916051025648255006) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 48934106505241) (lf 134149546344456) (lf 48934106505241) (lf 48934106505241)) (node (lf 16913268928) (lf 8707800059272789360708) (lf 16913268928) (lf 16913268928))) (node (node (lf 10551960982613777367054) (lf 116559171977294) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1026937276495052932) (lf 918826688061177896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101321431) (lf 7674674275065304383502) (lf 15101321431) (lf 15101321431)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 7527136352371890192400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644900102929432590) (lf 864790089333997620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 127557308317776) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 878297595452440606) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416606375) (lf 7822230218754297856024) (lf 12416606375) (lf 12416606375)) (node (lf 8117540287063797563540) (lf 1008923970718318670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 135253218738246) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546515) (lf 107214463893556) (lf 10671546515) (lf 10671546515)) (node (lf 499757) (lf 7896017198347805163550) (lf 499757) (lf 499757)) (node (lf 123159866687700) (lf 9076689871766028861448) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178765) (lf 8707800060372300988486) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 1135024762163740739) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 7527055302971760164908) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 134150351650836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539273))))) (node (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 6346364587667236257808) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 9297942734051098345516) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 7674737328758622568468) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 79170072281104) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 9298023803242437673012) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389501005) (lf 129756868477016) (lf 8389501005) (lf 8389501005))) (node (node (lf 44531361898505) (lf 107212987498526) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577454265) (lf 7527136356769936703512) (lf 16577454265) (lf 16577454265)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 134154378182736) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429708439) (lf 954862082686738484) (lf 14429708439) (lf 14429708439)) (node (lf 16980123837) (lf 864777995108745246) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 9002947931467330224136) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 8707836089169320017990) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 711647910793822224) (lf 11745419399) (lf 11745419399)) (node (lf 5302231115) (lf 94563235069996) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 7674737329858134196246) (lf 6778560549) (lf 6778560549))) (node (node (lf 909820592747806859) (lf 918813493921603600) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 96218744414351) (lf 6198817661073102192664) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556881) (lf 8265096207105371308084) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135037413930401964) (lf 127554355527716) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 963853888912998424) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 101164197019656) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 7969876246530466807864) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819226783) (lf 1008893184392675358) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 101164465455116) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 9076843033735778336848) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 6641602564839673528336) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912724082829) (lf 7084360467899201519662) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927463) (lf 1704016) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 783709901133471768) (lf 112711552835717) (lf 112711552835717)) (node (lf 1990835) (lf 7527028270378879615000) (lf 1990835) (lf 1990835)) (node (lf 1744981) (lf 963875879145553984) (lf 1744981) (lf 1744981)) (node (lf 7449976937) (lf 7969930279830390702118) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 107213927022636) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 7895963155152276619294) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 7305658325498614562824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139544861982818492) (lf 9076843020541638803512) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 972878684850667656) (lf 138546787188803) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 8264925063722461151272) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 107761669537806) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 7181033515) (lf 8264925050528321617936) (lf 7181033515) (lf 7181033515)) (node (lf 52232238784583) (lf 918829986730311726) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108541542568) (lf 127556503011396) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365067) (lf 963853888912908312) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1135030259721961544) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371463) (lf 95668451000366) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 7527055295275178770462) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 7674728314962298044424) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 8707836088069808390212) (lf 3260675) (lf 3260675))) (node (node (lf 122058542669966) (lf 123158389325902) (lf 122058542669966) (lf 122058542669966)) (node (lf 98531217821732469624815622) (lf 9298077839840896450600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 8781695092272004923406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 684626313029550096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 810742496161595436) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 9003083046053221351444) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 684626312694005776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 918813494055895056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223439) (lf 963869282075738164) (lf 6510223439) (lf 6510223439)) (node (lf 68726792233005) (lf 129757942218856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851336) (lf 89620801503262) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12013854871) (lf 8265006119719660945432) (lf 12013854871) (lf 12013854871)) (node (lf 48934106488855) (lf 78074452492296) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 130856380121176) (lf 974935) (lf 974935))) (node (node (lf 13745439023113) (lf 1008905279020490804) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 918821190503039006) (lf 1564735) (lf 1564735)) (node (lf 778315) (lf 8781623031379431981064) (lf 778315) (lf 778315)) (node (lf 3211543) (lf 8707908146763358076998) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 7895918111459421437968) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772246155) (lf 7896125292435443646508) (lf 15772246155) (lf 15772246155)) (node (lf 15638241445) (lf 1343524) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167521805) (lf 954842291477438480) (lf 5167521805) (lf 5167521805)) (node (lf 855780147877691534) (lf 7084261376612771282968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034097808) (lf 9298167918430513791028) (lf 15034097808) (lf 15034097808)) (node (lf 909415) (lf 8560181053094384680996) (lf 909415) (lf 909415))) (node (node (lf 945853788350218387) (lf 107213658587176) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339638497305) (lf 8265096191712208519192) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415303) (lf 118756383326216) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 9076689898154307928120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462613) (lf 112155286896675) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702584) (lf 8265105202209998159902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 127552744914956) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 8707908156658962727000) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 774698305979777040) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 7822230230848925761582) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577847527) (lf 1949806) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 864780748853870616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 9297915701458217795608) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 9298113881832055013440) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657385143260479568) (lf 8560262118987189125158) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235077) (lf 954857689941966892) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288604825) (lf 6641602572536254922782) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106603593) (lf 107761266884616) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014103650366) (lf 7969885260326791331908) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 156136825651220) (lf 954875276826345539) (lf 156136825651220) (lf 156136825651220)) (node (lf 46734412161093) (lf 7896017203845363302440) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 101164599672846) (lf 6510338079) (lf 6510338079)) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 7527082309176361648144) (lf 15772000427) (lf 15772000427)) (node (lf 43435743043599) (lf 9298077843139431333934) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 118760544075846) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 1008889885857701912) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 7895990173451506008088) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 1135019264605536332) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 135253084520516) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879251) (lf 1008901980485607470) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 8264925058224903012382) (lf 4362575925) (lf 4362575925)) (node (lf 53332287234073) (lf 9002893888271801679880) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 8781695121958818873412) (lf 3449251) (lf 3449251))) (node (node (lf 352291) (lf 963886874261880899) (lf 352291) (lf 352291)) (node (lf 117661100425350) (lf 8265096200508301541416) (lf 117661100425350) (lf 117661100425350)) (node (lf 1585320401323098192) (lf 107762072190996) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 7895891089861657165840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 9297969755648862617644) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 114359276273686) (lf 1925283) (lf 1925283))) (node (node (lf 756688309946753156) (lf 774698303698001936) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1062952877763625100) (lf 954842291477528592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448841) (lf 7822338320538517733428) (lf 5436448841) (lf 5436448841)) (node (lf 130307900154029) (lf 135256305746036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 954849988058832926) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577454231) (lf 963853888912949272) (lf 16577454231) (lf 16577454231)) (node (lf 65426781003799) (lf 7674512142180183867400) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913385) (lf 134155988795496) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346057) (lf 105564055601216) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 1134993975838048286) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 9076842994153359736840) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 9076897071433748742214) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 7084306408210998558736) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 963864884029276204) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 107763280150566) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167751181) (lf 1134996725959720976) (lf 5167751181) (lf 5167751181)) (node (lf 1071961176664227982) (lf 7822131139562495524888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151123) (lf 963875879145504832) (lf 5839151123) (lf 5839151123)) (node (lf 7449731119) (lf 108862791794726) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677893637) (lf 963862690173468712) (lf 1677893637) (lf 1677893637)) (node (lf 4362543145) (lf 9298167903037351002136) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 6125057697579801018376) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585663037500) (lf 8781587028970692018232) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119309428007063) (lf 13086867528) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559225) (lf 774711499716657192) (lf 12953559225) (lf 12953559225)) (node (lf 1024093) (lf 8560172032700990390284) (lf 1024093) (lf 1024093)) (node (lf 3195173) (lf 9076897081329353392216) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 9297933711458680799248) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793800333) (lf 7527136368864564609070) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 108863999754296) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 107212584845336) (lf 43432789811215) (lf 43432789811215)) (node (lf 93089501971846011145191444) (lf 774702703623634968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 1008918473160097864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 202317388120144) (lf 118759604551736) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 954846693886673028) (lf 1008913530458210348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516147) (lf 774706002561171486) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 127552476479496) (lf 6510288983) (lf 6510288983)) (node (lf 2064576) (lf 9076689904751377694788) (lf 2064576) (lf 2064576))) (node (node (lf 1288081172555022350) (lf 1135019267223158860) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1026937276964839618) (lf 7527136365566029725736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 778319) (lf 127552879132686) (lf 778319) (lf 778319)) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1135002771931119662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 134153707094086) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 1135014318682636312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 810731500642664472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 9298167931624653324364) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 129755660517446) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893319) (lf 1135014320159031342) (lf 10268893319) (lf 10268893319)) (node (lf 4094074925) (lf 7527082316872943042590) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764505) (lf 8560181037701221892104) (lf 119311441764505) (lf 119311441764505)) (node (lf 3383707) (lf 9076897070334237114436) (lf 3383707) (lf 3383707))) (node (node (lf 1400995) (lf 1008923970718318659) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 9298167911833444024360) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305049) (lf 130851816718356) (lf 15101305049) (lf 15101305049)) (lf 3375433)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 6346391609265000529936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 7822284272944942678060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 135249997512726) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 864770297789153296) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 8265096187314162008080) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 954862082686828596) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 8560036937906308562980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114358941237384) (lf 1134996726899245086) (lf 114358941237384) (lf 114358941237384)) (node (lf 1107989974287270038) (lf 7896125281440327368728) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 134156391448686) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846101) (lf 918839882200670272) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575599) (lf 8265060166213724373022) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 114358605185036) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 9076770976141740277840) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 7895963147455695224848) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 9298113870836938735660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 134151559610406) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 878288798956634136) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920812058490978322) (lf 6420223625954293252120) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 7674674288259443916838) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3556941829) (lf 783720904101576748) (lf 3556941829) (lf 3556941829)) (node (lf 12416622761) (lf 756691603649003550) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 8560027915313891016712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549869) (lf 9002983986652628320312) (lf 16980549869) (lf 16980549869))) (node (node (lf 119309428007049) (lf 117653516124227) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 9297933724652820332584) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 8560226075896518934540) (lf 14832804045) (lf 14832804045)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 7527055287578597376016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707800064226900869260) (lf 918829986596061230) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 860233) (lf 134152767569976) (lf 860233) (lf 860233))) (node (node (lf 25840603750407) (lf 107212584894488) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740197) (lf 7895981166252251250712) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 138546787237960) (lf 119311307530437) (lf 119311307530437)) (node (lf 7718199347) (lf 135252279214136) (lf 7718199347) (lf 7718199347))) (node (node (lf 954862087250813060) (lf 864786796906020910) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564861) (lf 9297933719155262193694) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 135249057988616) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 8781587035567761784900) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 116553870327875) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 92364211814440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321375) (lf 7674728318260832927758) (lf 15101321375) (lf 15101321375)) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 864770298527350800) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 129756331606096) (lf 8389501035) (lf 8389501035))) (node (node (lf 783713206178758790) (lf 810737553727979550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416606359) (lf 7896017195049270280216) (lf 12416606359) (lf 12416606359)) (node (lf 9003002018649834406036) (lf 1135024762163740750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 118761215164496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 918841538447507508) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 8264952079822667284510) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638552) (lf 7969930263337716285448) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 8781587036667273412678) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 1135030259721961539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 783720898397323308) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 8781478922788425629716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244363))))) (node (node (node (node (node (lf 548883) (lf 3359055) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 7084360466799689891884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 8560181044298291658772) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884133) (lf 954842291477479440) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 918833285130944564) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 130856380121176) (lf 8389500973) (lf 8389500973))) (node (node (lf 44531361882121) (lf 918823944785068062) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416508055) (lf 864774696573861912) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587207) (lf 76974940848136) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298262528114529304756) (lf 135253889826896) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 963869287243235380) (lf 14429642887) (lf 14429642887)) (node (lf 12685058221) (lf 7822284265248361283614) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 9076734907762302648328) (lf 761939) (lf 761939)) (node (lf 3522833) (lf 8781623065464292442182) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 7526983229984559317008) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 1008900880974020652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906709733) (lf 7969930271034297679894) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 6346391613663047041048) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034097868) (lf 9298113875234985246772) (lf 15034097868) (lf 15034097868)) (node (lf 1135037413527748780) (lf 129753378816036) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161191059) (lf 878297596123529256) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 1008889885857792024) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 107761266884616) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 7674737348549831868472) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573028832560988168) (lf 1008911876090257472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 1134993975838097438) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 107761535320076) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 9003074071839315427408) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3260771) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 7084324422609508073488) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 810743595270570030) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577798375) (lf 1769560) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 878297595049787416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 756688305516773400) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1135012667535769664) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449976913) (lf 8707800042780114944038) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235091) (lf 94568939372588) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703145) (lf 8264898036627138740254) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 7674593206973476683784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652382) (lf 9003083065844430651448) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850651272) (lf 138551552344136) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 7084360464600666636328) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 114358739402766) (lf 6510338135) (lf 6510338135)) (lf 3391789))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 9297942718657935556624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 7822338317239982850094) (lf 61028331806791) (lf 61028331806791)) (node (lf 128108541542568) (lf 129755526299716) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96216999387275) (lf 963877532842246168) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859493557) (lf 783709902878392344) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319253) (lf 954875276826361932) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 129755526299716) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777027746147745798) (lf 95662746656814) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466539) (lf 783713201815928862) (lf 1466539) (lf 1466539)) (node (lf 48933972287513) (lf 7969876220142187741192) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 8781623064364780814404) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552427150) (lf 138549404860494) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98531217821735768159698950) (lf 963862685006020648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457348696) (lf 82473304375316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 7526956208386795044880) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745221) (lf 7822230229749414133804) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 1228822) (lf 1892515) (lf 1892515))) (node (node (lf 756683911430455428) (lf 711647910458277904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 7822338300747308433424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 1008905279020531764) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824868412175078228012) (lf 130857453863016) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1225023080250834952) (lf 86866653634590) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16577355943) (lf 9298023787849274884120) (lf 16577355943) (lf 16577355943)) (node (lf 65426915254295) (lf 81372987424776) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 135254426697816) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 1008913530995081268) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 86866653675550) (lf 4362592303) (lf 4362592303)) (node (lf 680011) (lf 9076770936559321677832) (lf 680011) (lf 680011)) (node (lf 3227927) (lf 9076843028238220197958) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 8264852992934283558928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 8265060173910305767468) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443613413) (lf 101166076067876) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 963877532305375248) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 711652308840333336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 918839882200711232) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 8560262117887677497380) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 918826693899681832) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 9298113859841822457880) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 127552476479496) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338057388088) (lf 7969930289725995352120) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119307280507029) (lf 112155286896707) (lf 119307280507029) (lf 119307280507029)) (node (lf 175926223028284) (lf 9298122870339612098590) (lf 175926223028284) (lf 175926223028284)) (node (lf 761941) (lf 7305793435686459179020) (lf 761941) (lf 761941)) (node (lf 3490079) (lf 8781695132953935151192) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 7822194185559232315408) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724033677) (lf 7896017207143898185774) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911047) (lf 1998964) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 864774695835664408) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864357) (lf 6420241640352802766872) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 9298122889031309770816) (lf 64327403610133) (lf 64327403610133)) (node (lf 202317522370664) (lf 107764488110136) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117110136316053) (lf 954857684640227372) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845361676440) (lf 7084324430306089467934) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973401685) (lf 108860778528776) (lf 5973401685) (lf 5973401685)) (node (lf 1720439936224313406) (lf 8560181070686570725444) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 156136825651212) (lf 963882476215304259) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681115941660810297348) (lf 8264952085320225423400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054863) (lf 107761669537806) (lf 6376054863) (lf 6376054863)) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 810727102998806544) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556239) (lf 954858784151945262) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 127556637229126) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 1008913529116033048) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 8264925054926368129048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 7896161338824648720460) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 114362497499206) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421443301511) (lf 1008913530592428078) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575917) (lf 9297942726354516951070) (lf 4362575917) (lf 4362575917)) (node (lf 6510288921) (lf 9076680864566774104072) (lf 6510288921) (lf 6510288921)) (node (lf 3482023) (lf 9003056050843736145988) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 126457193447558) (lf 9298113868637915480104) (lf 126457193447558) (lf 126457193447558)) (node (lf 123710025179345) (lf 114359142055956) (lf 123710025179345) (lf 123710025179345)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8264825971336519286800) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 864785691287486508) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990851) (lf 118757322850326) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 878297594512916496) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 963849490866487312) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 7896125296833490157620) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 91270471270436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697043081) (lf 963857187447791646) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577257623) (lf 1008889885857742872) (lf 16577257623) (lf 16577257623)) (node (lf 65426780905495) (lf 8559955857719852957704) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 135255500439656) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846103) (lf 105557948653632) (lf 48932092846103) (lf 48932092846103)) (node (lf 516143) (lf 918821190637289502) (lf 516143) (lf 516143)) (node (lf 1810635) (lf 78074720927756) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 8560262142076933308496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7527028265980833103888) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1008900880974069804) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547813) (lf 108862791794726) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 1134986279256612880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 7895918115857467949080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1008911876090298432) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 114360350015526) (lf 7449731119) (lf 7449731119))) (node (node (lf 3556974613) (lf 1008898686447255592) (lf 3556974613) (lf 3556974613)) (node (lf 4362543129) (lf 6346436652957855711262) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164759) (lf 90169080578056) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585662906428) (lf 9002947957855609290808) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094446217) (lf 116553870278723) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304824) (lf 7527046293573482151976) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305045) (lf 7674737324360576057356) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 9076897090125446414440) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 6641611572038928285712) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886822541) (lf 864786791201767470) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 118759604551736) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 918817891968114712) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 7527046284777389129752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1135019264605519944) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 127555697705016) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087250813074) (lf 1135001675037114412) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516139) (lf 7822194193255813709854) (lf 516139) (lf 516139)) (node (lf 53332287348761) (lf 129751499767816) (lf 53332287348761) (lf 53332287348761)) (node (lf 16913268928) (lf 7969930296323065118788) (lf 16913268928) (lf 16913268928))) (node (node (lf 1288081174635470870) (lf 1135019264605519939) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 954875284410613892) (lf 864783492666884136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6375989279) (lf 130851414065166) (lf 6375989279) (lf 6375989279)) (lf 3506485))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 9297969740255699828752) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364581849158054887438) (lf 8265105211006091182126) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15772246187) (lf 135253218738246) (lf 15772246187) (lf 15772246187))) (node (node (lf 783705509597364358) (lf 756694358199435294) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 7527082313574408159256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 963886874261880910) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 130855172161606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879239) (lf 864790095440904244) (lf 118207768879239) (lf 118207768879239)) (node (lf 499765) (lf 810734799580200990) (lf 499765) (lf 499765)) (node (lf 123709622509721) (lf 8707754990291166740488) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 7969930297422576746566) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 6641611587432091074604) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305041) (lf 134150351650836) (lf 15101305041) (lf 15101305041)) (lf 3408201)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 6420178585559972954128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135164195684672269221896) (lf 7896071249239915102252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 7305658333195195957270) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 107212047974416) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 9298113855443775946768) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750363153) (lf 963869282075787316) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135037413930598604) (lf 101166076067876) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358941221000) (lf 1134993975838007326) (lf 114358941221000) (lf 114358941221000)) (node (lf 1107986675349635222) (lf 8265060162915189489688) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511405016791359471638) (lf 7969669054559328321544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986683961) (lf 135255903092846) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846089) (lf 105558351306816) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 9298077834343338311710) (lf 12953575583) (lf 12953575583)) (node (lf 122060556353738) (lf 118756651761676) (lf 122060556353738) (lf 122060556353738)) (node (lf 3440925) (lf 8707908152260916215888) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 8264898028930557345808) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 8265105209906579554348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798663) (lf 1507384) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 774702701744513048) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482931) (lf 6641584554839210524696) (lf 1482931) (lf 1482931)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 16040935598) (lf 8560118003799113007142) (lf 16040935598) (lf 16040935598))) (node (node (lf 5704425477) (lf 810742501865848876) (lf 5704425477) (lf 5704425477)) (node (lf 12416622745) (lf 7527028273677414498334) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 91268592222216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549821) (lf 9076770962947600744504) (lf 16980549821) (lf 16980549821))) (node (node (lf 828746454143238280) (lf 117660831105096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 7084333443002902364200) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 8560262104693537964044) (lf 16980353237) (lf 16980353237)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 783705505234534416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132620) (lf 95662746697774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860201) (lf 108864805060676) (lf 860201) (lf 860201))) (node (node (lf 43432789794823) (lf 954852741401444376) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702591025331) (lf 8264916047727113371672) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 1008922871206674504) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 108864805060676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 864786790463569966) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 6641611579735509680158) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 7674674271766769500168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 9002947964452679057476) (lf 3195139) (lf 3195139))) (node (node (lf 104464276177038) (lf 117653516173347) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630279) (lf 1008898681950765096) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 8707800029585975410702) (lf 14967038111) (lf 14967038111)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865973856059404) (lf 7822284257551779889168) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523156041) (lf 864790089736650804) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742797) (lf 130855843250256) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 864780749256523806) (lf 1187857) (lf 1187857)) (node (lf 16577405107) (lf 8264952076524132401176) (lf 16577405107) (lf 16577405107)) (node (lf 9002984002601856041108) (lf 1135030259721961550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 127557308317776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642899) (lf 98961281540148) (lf 14429642899) (lf 14429642899)) (node (lf 1024061) (lf 9297969747952281223198) (lf 1024061) (lf 1024061)) (node (lf 119311374647448) (lf 8560226073697495678984) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244303) (lf 9002947965552190685254) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 7822203208151649861676) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 3375437))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 810742495758942252) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 8560226080294565445652) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 1008885487811231760) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 98961281581108) (lf 5436465225) (lf 5436465225)) (node (lf 7315497005) (lf 134154915053656) (lf 7315497005) (lf 7315497005))) (node (node (lf 1224988445433233416) (lf 918821190502998046) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16577405095) (lf 7822284261949826400280) (lf 16577405095) (lf 16577405095)) (node (lf 48934106587159) (lf 76974940848136) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041811574325428) (lf 127557845188696) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7895918115861830975622) (lf 963869282075697204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 7896071241543333707806) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 8560262102494514708488) (lf 761931) (lf 761931)) (node (lf 3178773) (lf 9002983994349209714758) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 711647911196475408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 1135001672419442732) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 8560226081394077073430) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489035) (lf 79170072240144) (lf 5167489035) (lf 5167489035)) (node (lf 131404458746023) (lf 6420178589958019465240) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027423888) (lf 8265105214304626065460) (lf 14027423888) (lf 14027423888)) (node (lf 1957999) (lf 130852890460196) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 810740302842593320) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1134990677303214104) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881991) (lf 108860778528776) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825560) (lf 7969885253729721565240) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330573028832560971784) (lf 1008913531800387648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702584) (lf 8265096195010743402526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794717) (lf 108861046964236) (lf 794717) (lf 794717)) (node (lf 3408159) (lf 9003083079038570184784) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 774698305577123856) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 7527082325669036064814) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 1900648) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 810737553325326360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 7895963151853741735960) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 7896161332227578953792) (lf 64327135158293) (lf 64327135158293)) (node (lf 7449944145) (lf 9002947947960004640806) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283283) (lf 94563235029036) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703129) (lf 9297915704756752678942) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 9076897063737167347768) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 156134677839884) (lf 112155421147203) (lf 156134677839884) (lf 156134677839884)) (node (lf 1728707) (lf 810740296735686696) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 118756785979406) (lf 6510338127) (lf 6510338127)) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 7084360451406527102992) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 7896125293534955274286) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638249640) (lf 134153572876356) (lf 15638249640) (lf 15638249640))) (node (node (lf 87420906365063) (lf 1008889885857439768) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 7527055291976643887128) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 963882476215320652) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 107214061289518) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466222563498) (lf 7822203200455068467230) (lf 104466222563498) (lf 104466222563498)) (node (lf 5973385241) (lf 8560172030501967134728) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 9002983993249698086980) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 138546787237955) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 1008898681950814248) (lf 127008023044231) (lf 127008023044231)) (node (lf 1585320401457348688) (lf 1212436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 684626313432203280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 7896017206044386557996) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 101165136543766) (lf 1990891) (lf 1990891))) (node (node (lf 756688309476966532) (lf 878288798419763216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763674252) (lf 8265060158517142978576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465169) (lf 1135006070465953844) (lf 5436465169) (lf 5436465169)) (node (lf 139104127639757) (lf 134155988795496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 107212987547678) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577355927) (lf 83568118792216) (lf 16577355927) (lf 16577355927)) (node (lf 65426781003847) (lf 7231790284410349322248) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 129757942218856) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 1135006073083625524) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 954849988058873886) (lf 4362592287) (lf 4362592287)) (node (lf 1558297154291384394) (lf 8707908112678497615880) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3277079) (lf 9003074066341757288518) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 9297870661063897497616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9298077842039919706156) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 114360215797796) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005381) (lf 1008885487811190800) (lf 3020005381) (lf 3020005381)) (node (lf 1071952929991475342) (lf 7526983234382605828120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 105558351347776) (lf 5839167571) (lf 5839167571)) (node (lf 909391) (lf 101166210285606) (lf 909391) (lf 909391))) (node (node (lf 1677893651) (lf 92369916117032) (lf 1677893651) (lf 1677893651)) (node (lf 3825639449) (lf 8265105198911463276568) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 129751499767816) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 8560226100085774745656) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462601) (lf 112163272884296) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028280) (lf 6641602578033813061672) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 7674728317161321299980) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 9003056061838852423768) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 7895981161854204739600) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 8264952088618760306734) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 2015350) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 83567715835928) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 6641602569237720039448) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 112155421147208) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317522370640) (lf 108863999754296) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 117110136283269) (lf 963864889196724268) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 774706002158518302) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 114358336749576) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980385985) (lf 8707755023276515573828) (lf 16980385985) (lf 16980385985))) (node (node (lf 1279072875734794252) (lf 1008918477656555596) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 125908377247941) (lf 9297969753449839362088) (lf 125908377247941) (lf 125908377247941)) (node (lf 778327) (lf 108861181181966) (lf 778327) (lf 778327)) (lf 3277107))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 7822230214356251344912) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 963865983540903982) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 129755660517446) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 1134996726496591896) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 9297942723055982067736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 8265105227498765598796) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 118760544075846) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 1135002774548742190) (lf 10671562903) (lf 10671562903)) (node (lf 532541) (lf 7084360459103108497438) (lf 532541) (lf 532541)) (node (lf 5973286937) (lf 7674737322161552801800) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 9076843027138708570180) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 1135023665269669972) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321433) (lf 118757188632596) (lf 15101321433) (lf 15101321433)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 56627600613383) (lf 9297843639466133225488) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729796874249) (lf 7527136367765052981292) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 127553416003606) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 864770297587589136) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 1008885487811280912) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 8265060178308352278580) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 6789149506826970382372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 1008893184392585246) (lf 79724123619464) (lf 79724123619464)) (node (lf 855785096216887446) (lf 1134990677303164952) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038939215151174) (lf 82472499068936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 130857722298476) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 107215269199936) (lf 31337759285257) (lf 31337759285257)) (node (lf 516127) (lf 7822338308443889827870) (lf 516127) (lf 516127)) (node (lf 1827027) (lf 91268860657676) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 8781623070961850581072) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 756683907470262288) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 1135001672419491884) (lf 59928820162573) (lf 59928820162573)) (node (lf 15369543845) (lf 114360350015526) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 1135014318145765392) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1135012667535720512) (lf 14430150867) (lf 14430150867)) (node (lf 16040935654) (lf 118758396592166) (lf 16040935654) (lf 16040935654))) (node (node (lf 5704458261) (lf 1008913530189774888) (lf 5704458261) (lf 5704458261)) (node (lf 3825541145) (lf 6641584558137745408030) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 6789140484234552836104) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585126035516) (lf 9076734934150581715000) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280490633) (lf 116561319460936) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 7895981175048344272936) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7969885229540465754124) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3506545) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 7084333429808762830864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132676) (lf 7822284274044454305838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 127555697705016) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 918841536568459288) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 774702704026288152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 116553870327880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679251) (lf 129754720993336) (lf 7852679251) (lf 7852679251))) (node (node (lf 7822230218758660702340) (lf 1135014320024813612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 7895981169550786134046) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 130851011411976) (lf 5973401673) (lf 5973401673)) (node (lf 1835200) (lf 8560226106682844512324) (lf 1835200) (lf 1835200))) (node (node (lf 1288081174635470862) (lf 1135019269370642508) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1026932878448541828) (lf 7896071247040891846696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 778271) (lf 134149948997646) (lf 778271) (lf 778271)) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 864770298124697616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929465358) (lf 9298122879135705120814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1071986469458493610) (lf 118761215164496) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783713206245908618) (lf 774708756708950046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424645268) (lf 810731501045317656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 1135023662652096590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 134153707094086) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429659287) (lf 98960878886964) (lf 14429659287) (lf 14429659287)) (node (lf 8389107765) (lf 7822230222052832739358) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493337) (lf 9002902895471056437256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 8560226107782356140102) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1135024764781297750) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 783720897994670124) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101272273) (lf 127553281785876) (lf 15101272273) (lf 15101272273)) (lf 3457353)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 6641539514444890226704) (lf 11745435815) (lf 11745435815)) (node (lf 99135754527527676485861384) (lf 8265006130714777223212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 7305739397988488773654) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 918813493921341456) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 8265105194513416765456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416017) (lf 1008905279020580916) (lf 5436416017) (lf 5436416017)) (node (lf 1135037413930598572) (lf 108862657576996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287171734) (lf 9298077831044803428376) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215052822) (lf 91268592222216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 7305793459875714990136) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330428896601853558792) (lf 963875884313002048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564847) (lf 954849988058923038) (lf 1564847) (lf 1564847)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 8781695128555888640080) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 9297915697060171284496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100344827939109294114947084) (lf 9298122878036193493036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798631) (lf 1605700) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 774708756306296856) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 7084306412609045069848) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 16040902830) (lf 7674728331454972461094) (lf 16040902830) (lf 16040902830))) (node (node (lf 5704687637) (lf 878300894926897196) (lf 5704687637) (lf 5704687637)) (node (lf 12953526441) (lf 756691604051656734) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002144061571222) (lf 6789149491433807593480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484317) (lf 8781695115361749106744) (lf 16980484317) (lf 16980484317))) (node (node (lf 972861642219094152) (lf 123151745351747) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 680003) (lf 783718698971414568) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 7674521152677973508110) (lf 16980353229) (lf 16980353229)) (lf 3424553))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7822203192758487072784) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 963865983540854830) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047028777) (lf 114362363281476) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863667727) (lf 954846689523949592) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 9297933715856727310360) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 1135023662652096584) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 114362363281476) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 107214061240366) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 6510288981) (lf 8560117987306438590472) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 9076734940747651481668) (lf 3219847) (lf 3219847))) (node (node (lf 122056462221454) (lf 117653516173379) (lf 122056462221454) (lf 122056462221454)) (node (lf 47834058006599) (lf 1134999473396187176) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 8781587005880947834894) (lf 1843297) (lf 1843297)) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532865973856010252) (lf 7896071233846752313360) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750412365) (lf 7822284277342989189172) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478797) (lf 134154378182736) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 864777994370547742) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819308711) (lf 9297969744653746339864) (lf 12819308711) (lf 12819308711)) (node (lf 9003002017000365523092) (lf 8265105231896812109908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980596) (lf 129756331606096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546503) (lf 107214463942708) (lf 10671546503) (lf 10671546503)) (node (lf 12953559221) (lf 864777994706092062) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687640) (lf 8707800026287440527368) (lf 123159866687640) (lf 123159866687640)) (node (lf 3375377) (lf 9076734941847163109446) (lf 3375377) (lf 3375377))) (node (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 7895990184446622285868) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 7305793440084505690132) (lf 1925349) (lf 1925349)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p31369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da441c85e490c321cc395876b8ed62182872ce2b1c8e08bc71850e383ce07ea870c05f011528ce50083351465437e1bb87328f6b190c330477b8ef61ed286ec6df0b39033609181528193032400580cca0230e8480850db8726037c0eb50d98dee1bcc30c50d78e161d12345c37b0d161cda86ac5e7075a434e41f88410fcd056e84c87a882ab0554006815a812707bc01a863505d2092c108409181260024048475f80820f523aec0070ebe1d721f8c06b07e143462f390cf8e963c567ec88368f2b218c3ca43f1878614e432883f09e1b3c1c76a871d1e293b6e76d8ed30e363c3276dc7250e323b6a278c62907a50fbe1e183ee89c31384278859c85870b0c1b350cd8b761172865c2bd0631432600d818687d70f0c1f550c7896e1672862c62f08a20f6a861c267051121ae31b804307ad1ece43587b287d714b41f550c18c8e42f21f7c52d07dd42fe1e183eaa17b0f0c1f650b38c9a195415650b1878642ca3b8c7af0bce1dc442147a5a1621e9285dc6a7056142e623990b78eda1eaa7fdc6310d41202e7fd880aa16b19b435b50b38caa0fb2402c805216321f441b414b828a052c01250af84ce0ac2856c5bb09f142ae1e183f0a15342742f350a7878619541f850a5896e13fa3bdc85b0ef5428e43e88048f1321343c450a18dba1bf23f6c86b0fd9207e43e881ea13f40dc41c476d8eda202a3e2c8710f8942767f48838a137207c43e886c904f210441350998ed6208a84bc5bf08bd42561c09056a1231f4c431879c8213042435e909121271ac4725509198ba1abc725508f8d62423635e8e4aa1170e441ca8c50a1131bb41bb8734a10f19b434f5085909e1b3a841c64b0d6d41d613382aca0df191433050078c4e1bfc30486608cd319a438f87211ca919a672b87231d01199e33385fd0cd11dbe72d8e870e4a3a3a084c1090e9e401c25185f708f641bc83a876f0d5e3914725905921021bfc72687150e3e41ca840c6090c1e1ada82cc5fd0bfe1ada3d0c2b705a91dbe1ba8cdb150616cc81e86ed10ee1dbc3d081cb039a04d40548b0f18460e041da8e4d0696416283fc5d31fe141f67df8876a0eb321c83a8c8ea0f70e0483cc33f076941de0e68737014a19e482b50758d5e419c6038381076a41d432e833f178d41d63578e4b1c8e190c19f8666a0df04241bf900720de0ed2839c6af20ba41c6368884f90f621f4427506f86720422836c6af20cd41ae3218666a0d301cc69050239512336c5c990231fbd419e80f868510ea1b3c429c76d10a5407e1bc901ea0cb1d24831cfd910d9418643f905f9fd240f282ec5d30d5e1d1282dc381076940f61ba903ca0ab0e04828c34b0769409e1a38fcca0070db47e4499786421e6e1b282b4824f07cc0fa836682131d4c80384a30be211ec3cd8a77195e400c81385d30d5e07840f180ed01de049c60a837901523ef408489938b0e1e1423b8771101d049e4cb899307121a6c133828b20ae0d9c01d8127004941262e9903387221abc3e8d05107551e6e23d85b70bee128c803875320920dbc726873d0e7639148298391075a1f843b487d120b21e6c6118267051640cc1b381f7190e0adc82a505997b6197472386270cd1415e133828ea0ab0ca416a479b86de2a0c0548391075a1f843f287690eda1e6c3c181c7021a04b40378199161e0d0c0e2505386de3f22828cfc50e95413e5418fc98d5e3f22824d0490e3e3912824d0491c8d413638b87151ca9412e214859ca0931b9c72287230e2a38f472786450cce198412385ff0c4a1adc3a1904786be0ab2822c3890d361d0a821c65d0da1410638a87131d0140fe02e808d001603ca81ec5b30dda1cd281dc76d0f06042281cc7e1206f21c43cd5035a0320ea2819c38504ce07fc818844f051540c60ff8385051140be09481e0a05b21c43e8502b878a0f1c2ce50298a9a12bc26a5027819e034c0f18b7e9fd73fac369502583961cd409686e709f5408e66d80d317254086342827ca03f16cc3428736a03b0af4133838506cd406e2d981caa0333fa43f0477386f61a14367884f10a21dcc3b4880510de1cdc2c18fd0a02f1dcc40f851aa02b0d0c0e150138b661cd2808c16f03c1403e3138660a01b18cc1ec50098f621ede43487b6a00f128c2fb847b200e0e7c541838b14b21af48048a77073a288c805c0df1fbd401e1d09006a0131abc2e9874b1d0a21ec3b987df109e0ebc39286d0a00f0e7c80346bf9f8a0eba35ec6bd0c0e1afa803c0f7200e2d845c680d51b81401e8008c5d200b03446e05003995e2dfc800c0d31fbd03e66e480f781ee004c07c4fff910e3ff61d487e98ee21fa23e6c7710f993fee42a88829ff31d2c14f8ff791061f2e42a87ca9feb1ac47f9c5d70e953fc6357874a8f9321f43e44fef824600927f6c4b709f53fae4288fe990e221ba7f3c3ad1fcb075c7f1c7df1fc321f43d24fdf8baa1abc1cb874b1fbb075c7edc8850f5b21043d64fd990fa21ea7ebc3b51fab0d7418c4fd390f6220c3b9876d10da202c39b8fd18b0e11da7e7c3451f9b0dfc1da4fcb870a0a2a7e4c3910ba61d2c7e3c3ad1f8b21ec43e87de9f870d5413e4fc186de0eb405487e7039a3efe3b787a09f7b02a40e68fbb82121e063cd88710f013ee624583b18b8e179a1d7c3b1069e0eba7dbc5a706de072a2f5c42708ad17a62f585830bd1) (ReplayFast.packedGroup 6 0x7f2230c3230381116e22d859508c113a6274916ca3630d041da4099850619c404c51af8a1e46b62f287c3107146ae2b68553164546a615e82eca34f194c11351a584de18628d1c70b16454686303869c81330264138519f8c8646763128662a3371f643cc51998b6e115a0a3c1470255465e124808ea1ef43dc0705195806e463631483d6a2eb0e740ee4e9d8c8a452a41ac8351d3943de3be8760a1af13e42cd8458a04316642fc4fbd8f5e163a3aec0950eb913d627a900c932f018c85f483380c620ca43ec429014521c61cf899690d30d9419048638aa615b4589485b8c9a42aa1f0c3e110ab1eec3f7484d8c4a1982424c62f07ad211e82c87b4908b42048bc484190fe3fa480f483f8742448a41acea304663a523c4c789000d20ce32390aa906340ac8ba482f86f23ef2360c64b0d811dbe1bd90208cd319a43b7482b87824632414c71321ed1fae2e790d683fb079c0fe421d83d208721f1c3bb07c508660f4821887cb0eec1f247af8fd61eba3d1c7eb0f451e163f587848f9f21043e7480d908220fa401c84110191f7642088028f2f21043cb47678fba1d9a3b2c8350ec91fc641a87f09003215440047f790aa1fda3e0c8550f811e0e42a87828fa7218c3e947bf90c61efa3e1c8710f850d6643883588fff21c43ff47d990fa1f623b1c84d0ec50aee42682ba884b216c212475b90d21d6a2fdc8490bf5204e42385fa902321142fd458f9066163a3fdc82f0b1d1f66414858e8f9f20c42c747c39056163a25ac81309691d8e40884b4884b1fec21243598fb20d6215dc7cf057509963e18264800f1d8c00347618ec2001a3adc75b000d1d963b280068ecf1d9c00351458e7618b48a251938c1e1a7a0dcc64d07d1055e0dc8156a26715c48995191837644e23f7c05b0fdd0bde1e182f6a25707bc89541fb8c3e07ea87ac3c721e90f8602d83e0a1b7175486d475f87821d7a8c7c39b20b50fae03583eaa18b0f0486244f1878213c21f7c06b07dd09c60f98270844f07c4113442d878a10b2109c1ef042508460f78210841b07bc106420f83de083a1eac3c107a90f6e1e083da89830f1c260420b83de082a809c37d20250f5e1e083d687a70f041e9486b878221aa822c5bf2089463622683d6a3170d941b18318a31300943058226852712dc29d428d851a0d7c149518782a2461600d80c4a307018c8c0c64d2179455e3179156a1e70e7c80e42a783e243cc15282a722f91ef63ee87bca2ff10a422e517d85f20d9a8bdc6170c1a1c428bcc64b0e210c7e01b831ea1a317248684e558ca2395240bc871102d45de81c83a6a2eb43742ce8129098101b603690a6a25304942ce46c18d821c42279c4f3225145460f4829904310f361dc83cc843707a410d482d8c5a4542411c58f1046218c416517380d242aa066c041019945c639d869ca2df047c0c78164862314dc188515b80d6456a8b6c4df0b3945ae2dd84faa2d3191c1f6c3c300c60fb28a4c62909da45223ebc87d0fae0d628b3c64703391406019808a89fb13f42c98500a2cb0e0414443d987820f628b1c62722c31914331515f8cca1804388515d87320c5c1ae83b4a2af0f048ab515b8c8e0fba8acc2fb06cd1eee3dd87f0a2af00f422a83d6a2ab114c223859c862314c42ce430d861a0c441b3514d83d201348a651538cda1a828a4c3c12291150e2a1869ca2a31b7439d86fca29f09bc1b3514d8c7e086a8a5c6dd0e21452602083d88fdf07a4320821a8fdb0f0431483d88c7b0eec31e850907c513be3f687ee82af002400a84ef05d6055a3ddc8350f75451e2cc84568d83183c36045298a5214942ce51458d3e150e30786fc8a8315042cb8542a28701040de50b180da42c28a0c573227f12dc29f513d8c6613ac873500d8782403218fc1b100be023a18ec31d06c20c7a3bec85b0ef944ee004818687d30f0c1f4478f909a1e3a89cc25101210bde03483ec85e70bdc1ae82f2a26f1d2489acfdb03a944ce2da91318bb217e272ac52b07d106763148660832f065c6f481991ca9065e0cb819d1bdd383e0f7803b04151c1e19b833315e106560ca8def1caa063470a41958e0e37a40ca8de48e0f066c0c78e0e8e03048c0a846a58e0e180438046a38d4a17fc35147c790aa1f1a665c6ed0de2332a897c499091e2c62896c261053d44ae31b8212a253138c2ce47738d5e123c3b95127812e0312892c35b2247176c0f151218b721d4a88fc30305fa0d9a88ec39f062d446e0918186a23317f488bc5ff0d711c7e38f8fa11f2a1c8c79741fb83ce00b413a81fa8e3f1c7c7cc87211e591c7e392871f1e693bf677f8f010d863bf288ac69b0ea140be817859ca2270e6c857511181ea09a404b8290a21f0d8c145510d910e1f6e1ac87eb0fb5442e2fe86b8a2130c5429e5107861214f2882c39b0d71440e2ed85f8a203025c0634f0d812e03ca76dcedb1e1943fe0f9826900493ece1cd83b49e8f005c30c43e18c820eec1f04f3d9e8e1c8438f8f3c9e8f3d1c3928fb2a1fb193435b50fb8776016c1f150f9857a0d9a87bc7170e2a3ce2327c1f10c9e186287ac1290a4a1302879c2450c9e018411350f1a1e229d43758a6ea1e31bb43788a9ca1df136c873487b90f621f440a50ed802a006c07950eb84ce0aaa874c4d110e620664318818a1cf0f0401b83d890df190c331476990de)) (q (ReplayFast.packedGroup 6 0xf322a1c62d0a854d9600490bca6c7019407d536181821a729afc02f0c46438a7a3c0191e8d4d7609f8137140d42a68548736a6b705dc0e053598062023a9abc0a912754d5680490e2a6a700e40625351822a4d3e018808ca69b00c4062534b8aea0fa29a4c5d703ad4d1e00480faa68b019c07d525b8b66496a9a1cfe307554d062d987368d7703a435d47898f12050299fc03302b1291e54080b3148d4cf61a48252a677191c33053398b4e4cde7dc929d106d1dee31292350d4102d63bd80b4a2a718bc8a953358c9642d28a9c44b22a5193e336864ea667291c0558c20a663094433352f98b964be2994c60b26514cbe30686130d6d4cb61c783aaa65718343028660a653184435b41d382be074a993c2e904194c9605981cca647087c1a1825aa64319cc2ce531f83e607c4155531d8b4e48da98dc17b0302009298cc5c90b4e1f0a98bc3c1078a115a98ac5a3087d1bd637a86f90c314c4e039810ca607098406a9302a6230e842ee930f83060782986c6090bfa1c0a985c5a725ed4c261d0816f03b94c1e2ee817103bd11ce38583df0a2e11cc3b68824a60b17740b881e0a6070e5435a8ff8a6030e840bf81dca5ff169c97b909f0bc94bf624685c725f7169c97b909f0bcd4be60eb827f8f4a179213dc27f06a209ea97bc3790152073297acf571afa0fe47bb52f3819e0462978c66f08594b2603f811a85670e5c96442138c6a084a157c2b306c60aba950c5d12541437686e84c0a5df042425352ed9dd21c8c77052eb873e4ba610f92e7a3160ab2972c62b04254b8e34392b589024ad2970c70b256d4b7e38584af084616a49108748a5871bb41bd86850e6621cc43a87d30f8e4b0a7e2cfc50e914b762ec85750bf14b6e37686f119bd4b661cd82aca5af1694844412b897e04aa96ac39b20a14b4e2458a82a5a319745ef52cf90fe3fca853c3f1214e0c627f9c3971fe53fd61c98ff485b30dcc0fc832d05b1421624a9084853716cc342829b0e6d1f3614f87cd08ed49860969260a59b0e6c81352cb8b5e1cda370c1250dc21302430c70b10c2404a964cfdb03b142ee06790baa58f18c410652c5a0fa073a961c1f904f20b561ab82d4a583087c156429b84c221b443a87c90f8e214c14d8279045e1b3295fc20d0c6a18c43a152bd84c209f295dcfd920fd1a2e2d7868aa5730d4c16b443f884610fa95bc4af0a9a146a95ac3910d5e4ace2e99084a563088c88e52af81020472956c39124df173c93752ab8e164aa61c88748a54f0e648d852a590f248a2924d0850d9e162c9248850a54717447ec92a1872e49ba832c5d1072e1c2c8329228a53f128c2db85f8a52b02f494a529d9fb23fc62ea83971fe14a6e0ff82eca533192433052978d621d2a94ac0b700494a4e0ff8252a5230af4178528f8946030434d9020a51b0f2422c528b8c5e0f62944d0350e694a1e384815d0639484e2d5872b24261cd2942c68307524a0e80c87368fbb1f7421d5281884610ea93fc42324fb1abc23b527b8c660f5a93cc86d214611da93bc4bb025549d61168eb8a4e7088c07482aaa4e31e8c40e48678fd2219a937c70b0e9149b61448631042149ae32e86d2a4d30df42d986790e6d499e39d828aa4cb07fc1775263896e14f2930c6e705e1497e2118476a043408422e525d8b5e1a0c92dc37d0e6d49660a682f0a4af197439452558d624212929c6eb0dda3222928c05d01f5493e43b880d0bc14936060828ea49716ac8445085a10a1d2a924c7ff087d491e2ed9010a48b0e541cb8b60a42b0e8c90a52438aa617a2920c3971fba1d2291fc65107d148f64058470a477029433c828ea4731ad43a55237826a072a91ac6070cc148ce7f49088a4631d2c4058476a45f0a3c0508675085948b609681caa21f443c1da522b8b561bac39a52298dd6404a913d0630e69489639592238ed62202910c7cf1109487e2ab8f88a43b0e6c15844dd89ba167290dc3df0a3d48662cb84f6a42f484421e521581d6448a407c0eb05611f363e6880ea4271dac439419fa40a067a908c8010f3d483e4138884a41b19441f647dd8fba21da905c377211204d443b8fbf03954826216859ca40f21d4400843ea40b40dc3c95203851209ac34e520189f613dc8ffc041109147de01f91f69f9b0e6419c8fcca3fb00fc1054e1d872e07643a48d4382ba1c2418d4d1b843e0aaa68cc33f0ccd0166315820c809f01ac85f404b8096013c02d80591a31013e0258d4300ae346a025c04b009a013c70e511b8352446a8fdca0f140a037c4ff51f98c5600d41074fef80ca3fba10cc641043147de0928150a3eb01a48c051f38f6e086a8f2c7df075918de31b91e4a3e317740f151ef807a0f528f6c63700860f6a8f5c399204d47a63f083aaa3cf183c2ff8702a3cb010c1ec45278a4e148c2ce51e3888216728f0c4ed0ebd477e314882a89eb010427a482b807a20aa3fdc43f10021fea8eec2e70421476616691d8a3b701ac86051d98c4207f233bc4270ced475e15e831aa3ab191c17b51d38c9219923bcc75b0ef202d28e8c1b121c1473e02b821aa39b18d410851cb857a0e7c18d51c98b2214fa8e3c38520ad4716060845aa38705347f651c182d604aa8dfc05f035e023a8dec39b1f9d46ee2cb85f8a37318dc10851b787020ed41b1828ea36b017c0d78088a36700d4105516d8f66) (ReplayFast.packedGroup 6 0x52a61a78748a94f0e1c9e88742a94b010417654a385e200fc17754a18bae0e5c0ea549f870e1bec2de8742a6930e5c9a4549d8b76117c2cd84fea93700dc22d420f841e00d41764cdda93615bc2b38cdca9372cac2b18b14a9330dfc7d954978b0a146aa4ac5d308d21d2aa49c62b0c4e0bcaa48d1f905e5523e35380cf055d52360f981f105594ac611192b100ca0abaa37c8530d993f767f983970bae3f7298fc0f3263d083e176946f041d522e83f8ba2a5671abc24792b2a913181c34f548782fe05e401253fd857a4ff2863c5bb218d5216005808aa907002407a5481a86600c400980c4a8ff393c38a8e4499ff159c67f5419819e5062a3ed03725ed51ee9078516a8f312fc2ce547786da0eb2a3ac7a928e71e540d149cf939e27440125471a0c6506a6a1c5d7072e3f847ec8d42a8df0bb431a82f0a8db0e8418c47cd872a035435a85d30906108c3e653a7857a4e9a9e8c2ef0c624f429e4d3c906cd51ae0689240a8d30e5c9da54678066054aa32c8850f5a4ddaa31cfd926d551869f2827ca8bf0e441d6545d866e01cc0d3545b8bba0792a2cd019075947ce8f987b0a8af40648094ff9872a3fe214fc3950d620a7aa2ac5bb08ad4f9e24f810c83431e743ca81a0a54b04dc9525027a7ce4e8a13bd3e504ed35261ce90269a7f08e475c47398f461ce2033c067063534ce69f8d3304723522a29d43f289f469c18d53f9866a23b2924c499072a1ac492452758f020432902d205034d3a8e2d6944e9d2b0dbc9fc4d359a6a3a8c93a8d529a6b34d411a823b1d2946d68da943300c20c82918c5d3246151462d6836f289f04dc0e5544d82e64ac216fc36505be0a2aa25cfcd0ead50e63588e8c85b70e1416d94389a6b34d41178d3ca26f1c240ae9136a89302ac0e4544786fa4d9aa1dd43b0f5151163859240a8870df480d5135872e175c89a8ff2a8830fdc6b7541d872e5072a1fc2bd062d50f603a856f034950ee3ca81a4a7e30df49f8473990f21ce2a1cc28106cd50de0f0806503c550d67188dc10532392aa19c0310111081e1c28206a8631bf417748579f7e215aa17c36505113a263858e88909b00c404547478c8a2132329cfd90e8d081e103862705dd019e3298067044d4a961be901b0f464a92a16c05d011a002c078542b8cb61b42a14c7ad110a4daaa13ce831d0a1b0c74054258e423a320cfc37d033e406aa0fc393283d48ee1be923aa84700c4144485982161e16368878510b1507613382ab20ea033c353941d2691508603091a6a83f1ac49df941d9fb63fcaa0dc5cf252d50660ae81e4a82f01d4a0ac56f034d504e384941182ba0c82a07c5af086e1cdaa06c48902154f2e09693caa8170dbc1d6540986ca0bd239ac3710e69501e3849240a80b0cf49ad5401891e5002a01c49919dd50069da80d30f554ffe9ef93668d531974723426384c61aa414f53fd843e4dc29fdc36f26cd4fe62d681cca473174c91c53f78cbe1cb29fac38f27691b4e32d86d29a874dac6a181d4a7e7164c2cd845ea1773fcc85d9348a7e316cc39b93efa0fa4c9a91dcfe9206e0e142d99261264e1cdc1b2923aa7db09ac1b353bf8bae4efa9f5c05d011940ee9ef901a9fcf17447f347aba0761eaa9f4c39303ad4f4e2d9837d27ce072a077c0ef27a5484e375856724254f9e83e9012a7cb1f1c3cf53e383c6025c9dd53e18dfa0bca9efd03907594f767f183aca7b74c6c0f053d988524eea9ebc36506be46929eac36506be0bba9e9c0ed00494f4617782f1007e083a4a8c95112a618629e7c7970fcd30b63428c2ca79b1f8481b93a2a7971b9c17a53c9884e10a413851a5824e46941b353c78076449a9e2d039075d4f0e6cc8e43020237029e0c1051b314efe06881d6a73b4e7417a53bd86ce049c1358618a77707840f1806501e94ee601e83daa76f12a472153b581a617540eb53b3840a0a329d8c2db06cd4ebe241843ea75b12e427b53ab8ba2075a9d4c7e907594e9e1d08366a74b166c22b52cb8d064b2a9d1c5b325ed4e8680f939f8b6641f497b539d86ca0a429cdc1f704f54e66133828aa51f16e49475297872a4a5a964c0e925914c5623f9314a607174c98141d38ba2074a961c32d258549062eb9240a46f0dd491b5265870a4992431c56910c51d8e1df8762896b0efc25a42bb83da0aea132c1eb04c910961de8424a7170de4992536b8bae4e2a993c37d26d5086602d8218a23718d49934f3d80be446a72ac3c31ca93cee1ce91228e373cf4389871b0e323cea8fcc24f23f144ae021912aa72b0e5c7f08fd927294e5e1ce9304a72b175c9c581d50e12057429f53938b4612542f342d585aa09da992c5b126494e462d883ab20724c929c7c5a706ea15b42f2909f26394e36435915705114e2e1cb8748a4c30df42d990371fd2072c9309012a71316ac09b837d03954e1e1c3814d0df60bc29c2c21f22393f162e783910e163f149bc53838b5a4bda9b3c5b126cd4e062e485e4a6ff20dc2f2537d8b8a4dee2d385e4a6f30cd41d74789812a00ac3c453778ba2057c0ea53758b96179c86888370d4e3f8488980cf03ad4dce2f28f150e91346e1cf8d1aa6e305bc1d08316a6df0d941ae81ff05154db61b8922aa6d716cc0e65369815632b29b3c0ab0399143e28787c288a307fc12e4445888a11442ce462d874207821e6c02f0c46))) (q (q (ReplayFast.packedGroup 6 0x42ae06893e8a0cb01ac8554a3f802600240624a19947e28e48328a189a0b1154682455d8aba5572ac7cee307f23bc2021c04307a94ef69dc8d65277a361aac6cd531a960fdc6a6558b8b36165427d5589870e1d0aac3c5c92551561621c8e3eab071c5c781558186c20d6c17750d58b920e4486a557fa1a60ebaabec12502a552be0f794aeaaf70e448685579887226baabbc5692aed051e25d8146aaef15b450542359a42391c11a8e30aaeb10447aa539186f24e42aaed55d141555ce01e83d8aae30294a59c36f03994ee69dc8f6107f23e02a57c1f305154ef61fb8d70a77310142088f4aa7630dc4a2f455d8ad615745084ead897e3ab29b9c177287d470643583d30ebe18cc1794fe58c4e18ac1774043808655c2765c76b0e590b7e1c282de9d7b17249b944578b7e115a15fc0bf0049051e15f81469d5b0afc8e04e9b871e0eb2273d4b3018d137627384dc9d330e149de4e97a06e07326afd0372715351e7ba8f95080a35ea69bc62f07a5341631793b8820b00cc17a4103820a040c6828d9a847b15b411e4d0581fe34a2081c10102063412082cdc51b2a04146844d339b8252bc721427f8b9609fc0ea42e1871e3f9211ec5530abe2ca211dc2e1276108ce6a382331a6e08bc11d8d328467351c11e82331a6534de69b82351d2d351e6a38d5f045608dc6994d5f9d7a08b46af4d479d523a6c1188d3a9a733ab469c822f0476351a69ccd39046a3a62756cead1b0e08b47655571870a00f4020939ca6df0d941af82f4a4cb4dbc1a49264a783390c9e08d20aadf1824260556d845638aaab5c0630235406680c83aeaad30a6478554598c1217f437e543183de07d4a18473586e2516439a533d83fe4cf2a18c6170c0a50c281ad36d06e240d2750cda904ea3a82ab3c5cb071e179c3d281d6aacb4d0c0eb556387264be2ab0c55315b5557e2b6872caabb1584542555b9fb23f8485dc267073e42eaaacc01500120562aabc4930da554969c5903928ed525e1c88fff24dd4af60598687257938b671680591cad51bea4b9088a22f51bc441429b8d620de414d486f90de190c88b534186fa40dc7f4932726820294a9254b78de252daa3ac55b02be51d49bb5555a52e418c9655541a0c61cda17cc36705f20aaa843c625210d549eaa0952719555506376954081e354ac0788618aaa701940c355519b32348407f8dc0a907002ca41554f801600240794089806a02227a3c7130da103c67a3801f01e155363308254aa77174c06a953aa9cf05a4a73554ba4461cb27fbcff7053909f613e8850a7b717749ed42a187020e6c15055498c8643929dfc395277d551e85b8476aa8b177489f54d1873e5342aa1d1fd293955063758ca2aa7f1abc61a553d83f238aa106c20d1c551cce3428732a7b335446a984011a9916662cc93d88e671bb4399553b8d6a11daa32c39728ca49ba89bc39f043e0e5c2eb9385226e0c62885d0870cda442a616cc2d19e61a1c6204c2d8d0630b2a9cc327278a48da98fc01d002e4c7aa9bc38906cd417e1ba905eaa6b1f84a8855338b7612ac22e5531851219b4318869caa5f04d40a88de6a96f0dd4a5b552d9c961b0c72354b7a96e530aa95c01d002e03c2356c6ad0cb21b42425c7bd109554a62dd859d088e13faa93c6f11a01549633c828ca9730dd409a94b9246d52fe1be94beaa4700e40a85521aa2a1e62a8fc3890d364734822551d843e0e7ca0e551b843e0e7c83a47d187221f42a8cc2671a3552361d1860d0c261adca46550baa161d2aa8bc01b001a031aa8acfe11fb242eaa89c5cf0ba633e2a88c36b2a05543e1cc9078a7ff0dbc9ff54eb86de53aa925d4c320fa492aa85c37d2a1554361939177246d542e43f88871ffb0b3c7fe448383de07c412a44778846120c23b54b7827e52daa84c20101860a32a83c6b10d5e31c2828c39d20a15416160831aa41716cc90554d5a9aa1f7aa81c39129d154063ef94ff9fb249baa7ec48f08e153e67f08fd926923fcc06794f8a9f712a46cd421384aa084c12d54f98d4e0ad2a7bc383076953d61cd90788ddf16c49d746e98dd21bbc2fd54f386ba0c6a9f2c4af09a54c961d091f0a57b4af49f29324a9e3087c43854ef873e087c19f94ef0f5a22149b58ff30e121a9c97354ef867e0e5c2eb934903aa033c0ae94ed9a360d949c25473a8e61e72a75c39120bf417c3f094e986520eaa8c3c039230d0b3e1be82cea9cf0b049c254e5855a538e1af83b49faf087c1ce8fd6842700d410954e1826204ec3b34067a61205bc0339370a9bf0a24a6ec63129a50c2e18582aaa9b70b041b354d98d4e1faaa6bc26720ae0a2c01d862b042153567f09348a9a700d410854d19fc23f646a183652175533e1968c108543099c83b887f0f4e42ea14ec2a106aa0a72a66d03d20c649baa65c6270cc6182437f54c98d8a1cdaa63c67908b553163d188792079406e82f87a6859f40dc7f4901b059e404aa61c3750b5a04fc0e5507786fa16cc81b8fe920ed42ee1cb90baa98300cc0a854bfa88e41f496554bd8bfa1bfaa5dd037039546e602191b8a9731e743e982d2a96f424416b54b5801a005404447398b660df439c9326a39b0a3c145803b239952ce01d803905d952c635785d30e163f643a254af82063482a31d4630fbd52b61c8907e84fb1f1413e53fd86924ff2a55c00902a5) (ReplayFast.packedGroup 6 0xe6418b5455a716510684f85e8a81327b409b88eca7d30e54867447788ee428c3cc53b9911e22a486d8894a62f125c2f34f159fb241724d9cf150bc1240e3438d9e896721b47ec94ac88cb4c5c2dc84b31a8226cc35786110c161adc881890308ca39f298bcd410096271294dcdeb1c2947c62ec853c9d3f0e748f84da79de63a7c13a8da6a21f0e0488750eb873643aa6a0cd41262e100494d860b0c060f043308e62a62f0f0494d83c31cb94a6e6a083f5081a0f0c4448e6ca42f012c4fe507d9de2103476e4d418c0641f430583c10cc235028e7c63b239d41f61e18e6a9d273bbc6a0ce8107ee39824f4d3b9080610642078f4c93c70fd42008d6693930f7c4f149bd881a35ca4d7ce611cd60fe46954979809627a24afc3a303c5240e308860b07861adc4d986af1ce111964d9890308ce11947ee492b8bea1672025c04b078238fa025c04b111224ac1fb8e4692570f0c720489d87860f0444e8e5d07fa398a44ec3f3081239b2444c60b0c061982408c41128811f761c281ff281240c21dbc3b728851e1e15e838525351d8eac8938a8eb707ac0f683588e733f6491c46d78b661f7492d468990a61b2a33fc3a303c1170691c89e2899b0dfc265c2bd06724982263c0ab242d12ce2f885f52055118e3ce881909a510d61c883aa842f512c4c6412186fa40dc7f4940f264d01c624584951391012e03889c1009616cc10b89b70242133441c94c70bce11ec39c89af08fe26ca1dbd07d24b5048602583c30782398473583b7107240dc7f48121264e496c2dd9578876f01c44e085b30bd2179423189b2842f01c44e0804b0b661cc41e084c3042e39841db88390bd2179423d85c3262e170481543b7a06e3fa4a2184cf2025085e038855f138101c60258071136e1bac0258071136e1cc430186150782404c43b8fbf28861bf42658e8680e30f041e385b500e213e4373812d27a501c61e083c72b89012e1be854728aa26bc038804b113a4d9c81b883926fa27040a0c5f30bde40aa025c071009626dc28187310c16180c30a86fd0e221bac3858e928097012c03885770b6a234c090887f28ca506c481921512bd04861e083c7206e3fa4a219013025a1b9c27f404b80e2140c2a39455135e563444485b307860edc01180190022007c4e085e5107240dc7f49443264e4e2c809925b025a00ac0528435014e250c37386790f8612bc259857f03121bb44bc8141273a4fa48e38787231206ec0d9804b0eb501c62a39455135e563444485b3076e008c00c80110782007c4de958f1382179441c90371fd2510c993938b2026496c096802b014a10d405389430dce19e421c86890cfe1f0c26386d702421d8c4db8811000e15cc469923712f24e748e3892b2312023c03882171a815636ad789bd2b1e5632ad7c5cd1365563e2ba857111a64a944db5455a8aa4c5c2fb958ca62f4c5c2db958d9382531e2e389b2a8ab51542d983c1262e16dc4e094c70bc95156a2a85f71381515623d83c10bd256bc41c86e7206e3fa4a21932724b604b40528679293a1bac4db5317878a0f0498b845924b319e48bec0a527e11ce61e283c1078e16ec27b945508b21b9c33c80a50e7113367f490370782404ca2186e7025a133427e89b685ff0bfc8be466d8cda19c415840ff8bfa181c350407b81fe01ea73ad58f2b19399e37d92589c370dec34285a50e6d37ae6f58e110a1a39d26f5c50b0a12386a264c4cb1bd613246fa44cb899a132c733527b89f249ec27d55e5892a122c66747219ca61c8473955e39c8a578c73c84011cd1578e20983fb1cd957862da85f8abbf0ed49f1c3830ea1477672382391c79453632e865b17b91b563858be4846300fc8ee421d846245320f4c1e90daa17ec3de821ca7834f8c9e050fb8c561982159c5d70565215642a90faabbb191c12d535f8bfa1c42804d00926bd576e3198fecabb30c1431655d7892a1a0c85455d58d0e1a14548430b86ca0c2aae9c6b121a157461bd86852151573e1c09076ab9b176c1ce81e08a6f14dc91f55cb80ba022a87dc64121f557261668f5cab8f16ec22f55c58b6a13daae1c6af164d57066a583f51a9956fe2ec9262a69f28fc9a74237846e3a92adec5bb09ed56ee24d84a1150156e60308226a9570054a5555b781820a32adac687177556ce84f85e2ab6315b42f453db873a4f6a7f6c5b50ae23fb29cec38503fe4e72ad7c5b30bc2427480954c7907240dc7f4932724b60294a6354d5a9aa0eba92cc2bd067a4962ad6c381254d56ae1b88685250651da432c48b0d5e3ee436788531079209e4138864ab53191c1f446778d1e19daad3c6950dee1d0aa74c36b29d156962ef8756a21b09848869296ab4717142a985e4ab430dd40e541d9872e0762acfc3951d79563eac78411080a3b727ebc33f1fad51262d89448a9cf0d0ca7355138b92544a91cc39524714c761ba931cab3b00a47175375872e4dd2239c5d308e538762eb8e1c85ab0dcc16a50a98b4a42a2853c06b214d564e1b79592ab370e5447c50cf8b92433c2f24d659aca10246c355618ada5582ab4c2ef09ea0bb275bcdd12ad23adaaccc3790399565e1ad831aab2b004c00480caa31307c48c45593a2ee0732756c1431d5955ce3149572aac70344ab15591a0fa1a2aaaec38f26ed4fa681b9327014a0e14147836524c1137627484dd05e1)) (q (ReplayFast.packedGroup 6 0x169c2f3883710723f6481b929708de0d2c1a288f327f911be0088141042e17242d385e7106e3f6494b93290c16180c331846f12ce2494357865d1d1900460a082170022223c45285a311b60f0499485c90bce20dc7ec90a3252e225488980cf24fe22a2447c011111e050410b85a711b6012c45b85bf205617242ee85e7115222b4a588836911f050400888a9042e4ce444748db828234d410b48c5869e073245dc39524a922262d388d28ccb01cc08540118282085c00888891a6a19940a082170b920f0446d856d0b4e2464acf897f21e6259a332c141042e169c0a082170b9234d42f380239e2a20da008c93f0022050410b8889126e169c011856d0cca17921e1c3991a7d008e45d941f1189004644483c3127e0044384839d0032255a00fc8371fb2252200cc339219500461ce83c10702008c00c8011003e41e48c449578282085c25095b1106e20e47ec903712b225262e4929687871c2438583c2928715b495e493f87820e04994839b04ce230417f83b491e70e6c83d83c091af1284469c3952ba523061cd90748ccb20dc7f08fd907824ca400c801f01e6444c9dc8665121e4efc4b34665a8d248e447c46118282169c10b43c58b924c5a1e0c8d30282085c1e2847b111218442d388f3106e20e47ec90370782230498e893f0cca04b44a481cb078f0d3c83f43c18282085c2d388d3078a11ec444861111e620e481b85bd07820f1c1bc95990396029409684ff11ae1cec91948d78c22169c1bc81cb025a56442a3938b12da4af446b48f3878a11ec0a082170bce17a42a38d408c23169c30886030d3e012c4ab88f3128640dc41c95b092874e2cacc89d7014a48ca470c6af0fd5234e0a0888911a623844d389b691a7050444489a711a523860a082170b4e0f1423d85c9111223842f18839206e269c4a18eff86f23a8a69fc33923ad08de76b82371aa920d61cb9376845f51f441c422b906a08bc1158d3e938b0e54886489da112154c9274889abce56ba237c39d265203ac1589175055e0d7c18283b488b311bc6e243c59dfe0f1422c89430282085c02589c51112579c2b688d2911302940a082170b4e0de40e690371072050410b94c70bc91166444889c878b0f141e0845921a6116aa79c39929e64a9aaddc56d0bc93bfe0a0821700e2184430186a11dfe222433c93291df956be0a087508ed30e5435a80d5246111963b4873682830504232559b87fa105c6b0558d8d621abc4b35541a0c61a2a757c5db0c5908be757822f1da9540e1c883352b250a9e1c082a6a88303ac99254099fe6566c3a548e58682463a2a2c5a7219d143e287847087870f0c1e388e50bba060c2a253fd92b223129fcc5c9271d4e1e2e48744a57b510498e5051870241424afc0eb12bd4a26aa08ff2a4e340dcacc50d38c22180c86986a0a4670f141e095c69d2f3a5c41c5207872e433a4b6c6110c061a84a4f896c854f43ac153918ea40b0de495e50d38b7e1a7a6a0c465042e3504a635029871e502a7f1c5a712313aa6aae8fe32659227644e83c3078237ee72f8e6907ee39e26afc15f1c2534d624584a1115125ce025897293fb1254add49d1880a358a4e7cea3026e48124e0c3df08e1269e2c08d40931b434c1d5497b9abe20e2470c56d0abe23824b6c97b271624fa4acd31d12b125469198838926f171c2e5890e9233178c84f931c916316ec27f46d3826a068a30ac4810846481a2e0c5ad0de240a221ac1cb206e1f8421a4579a98649c426a443f890210fa10bc5790c22182c30183c50c2a0f042e089a706de012c4fe89c10da6085c4588329075e1f8481b81cb038e4d9c2cf80a50152274422f869b12a11b4e2e089a7009627f41b785790c22182c30180230032004430a801f12321f84369903712a2072cae285b1139d24661d783ad06660ca41c6838f126e26344b693fd12311b4e2e089a706de15e41e283c10fc21f9481b88530396071c9c5859f0da527062e089a706de15e41e283c127f20ebc3f087e5206e214c0e581c70b3e16c4369c0a513a2117c22c867908f61b4c4e04953899237ba2e0c5c112a63f3469a833f0c06182c2bc89370cc619746fb4d358c06182c0118019002205440da834b126e084411388ed8cc634d22e0c60b0c2217044fe838312a625b47e6898d0af2008c00886b90d624a9c4768151065e37ea2e0cfcd131a16cc4a9896d211221b47ec85c092a73f34944898d126e0cb430180110422182c331865d270e463c75481f912a54e1e32e8579004600441a081511bed4a261cd833f2bbd219e433872ea42f0e44a8145798af223b490b81351319485e2bc812d2812199490b49f586fe56324e4c38705e119961e083c70df616f427f4579939257a44d395af025a27d433281bd138219941e183c12bda0ca44c682bd02ee15e49c392168ccb182c3018087138224dc332865f0666395a4fad5af0376182c30183c3078227041a189370cca197c7318e6d07f234b24e4c9c9068656bc45889c9037624dc30586031382199403b865f1a5927b637592889393085caf489a72b5e0f0c1948e53027e27b42b989c1139227d2af6cd231ca20fe4729550386d65404a8155eb8e1641849b555e98ea2579e1c192a6ab8b0f141e0869b0182425a944c371251156be6a089c0ab230f041e3958f8b7a13e2ac6c2bd06720bc2abcc2bd0672) (q (ReplayFast.packedGroup 6 0x4f4a8dfc0a50511432e19d90ca9fb71b9c3f0925305e5279625189e493af0e441b781f503de16cc9fe93cb086923b61c886170c1a1c440f881f511da0c8c194831d063205744eb835b074227dc47d898524de3f6ca5049f783ea07bca3648ed872223b492a89f691db0e4430b860d0e220dbc30281f1001e07d40f785b3291e4ff421a86e70dda04b44c282f305ea0cec1ad8933064246fc476548f87224952a3ec7df1fc23f649b8546d85da0534a18546ba13a568a90cd5e10b6a4862a2bd4b11b3e521c6cc53fda8ae0eaa8d2c36f23494dc69a4948f1fe516862af85a0a657510c98fc12d1fd940860f881f3074640826e0c0a9038d343e2b085a09303260468788dc930304dc09a898084570e6411543a789b64552115cdc1045607cc0fa83b306cd08ae3068605074e1984115496d8e961b142f3422b83e207bc11543a7874e25b4342893909074cac241517ba8fa38c63768e30a04303ac155496d824e25b4802c2290c1a18140f881ef0cc643924b6c37f0c0a185c4b6892712721bfc3768e4c92db0ecc309848312da3922700c1f303ea0e041b34dff8d360e24a574dc18706049a687c13f118d275e0f88017004207d4a368186935f275c4d749e58b6e40824c4c60d002e42f24a7c3910fbe3f6483f89e4928b25144a78e03081637fa4a7c3f907fe38024a2cd111a1e0fcc689493d8aca273a49dc5a7131123de49e8135117d0e9e9fe8e3c845b08b407e800f003a03146cc422d8152370411680fd1242401419d833f127a25048bd83a7128a4c7a1d3cdc1045a2484802833f12820cec49e836b12760e341d387df1fc223dc4a2d311242e253a47bc94112760e344a288f6a2f70e841cf88f712760344a6a50059c7a3706309860d0c0a185c0fa8323015240146e0839f22f6250434f8329127a0e1c869517b8c2618141da83830d3d3706054832303e207d46e088f726220e848bd83189b8302a449d80d101fa0744a958dc0a00b02a419180fd03e207d4a63937111ee51ac18c839f127654ac802546b81520c8ca63860d0c2e1c4438481f103ea4dc447b8177223a51ac49d54c7815222fc191800f004207d40f794c7065e24f41bf82ed05de04b4373815327a6527c4aa54c7917e0cd44a054b19c92521e13a8e2aa8fb263c37889eea8130d6c18b4e318dd626024a2d3b5128908b607e81f11c6207bc7158229001e005c116808d1a414ff60f881ef2ada38c215ac39f05694fae240925ea7bf02141008252a3871bec8e151738c8e45ca969c49b25a5432e10f90caa7bb5754524868314a53a5e1a78e96a7b712842458a0ea7af122c24a8b188c9f0ac432782aaa773573c41c4d6193c63582115c255045624829c0c0130012031a9a1d34303a94dde15e833d05e14d562d880ab2b25487e08490bf07be487a99cc38d2a4942ae1c793dd21554ca61d1912288ef11dc9b3531b8b9a12241ef84788cef09bc33b531782be155413f52db874603ac0ee50a18c4e42823d2d4690f4a0ec294ac5550bc9135637884d4a50712fc0bd853ea4ff15549be52558d7e49ba008d5cd00223cea857c37125060eb245bc267215e0aac82b88b7051110d61b78434a4a704b481b9442a49f0e441b585b32a193aa619a83711d51409681b8fe9204948ce7f090daa3970dbc19a91a5a2ee3a8a2bcc3911d7901362d6813f0af100a6014822d009a4d5410d428585020a141b343278c8a1b8c30c4011812e00e4008407b826a0c9c9e281c6809301a485f40278092009c03d4781820e1e040e64e9b86e23a6a2d0c5a10bc91e26a218789264d0a4e2ec8292a31305a40b982bea27718cc3a1510d8cde3fbe04d842c802300447f750ff80224f6a74cc0111d314366008948681df004407750d38022469283cc01127ad193e008864ea057004498d414b8022052a37ac0110de93c5600892949a87004487f4d418022436230cc0110c31009600880249a7f42f4303842c8e431c847364231846219a269ac11327d52f16276857c93af570420784031cb911962d285c908c926de08c808a934f00dc1ea47398e7221b24bfd06326d525e6906853c92e71924129866692db189434f496783521c024acc6af0d6231ba4abc6b10d5e317249fc6450e2124de08a884c924b00cc02f81a90115247e96d9253191d0ec624683b092334f7c0e6490f896e15c427b4909826e072247cc36506be0bb213dc1f904f50afe00880b9057d23ce4798abf06522af2479c32f066a2f1246dd5851b3122de00886310c9d22b6006913a892310bc24895e49153071417d81be914b1c5c7d24895867a472a230cfb7075e04b4230488f8a2a39aa407c0eb26111d6615e8d428c2302aca7d44599cfa1164734460b8ada0cd4025c5a7009511be25085e8878303ac1d190ae842f0e8c407414188160fcc69340118022050410b40118bbe00443ab40718bbe1d62025d57f2701004603886110282085c23789370bce20dc7ec83c10022012c48f929726ea25ca008c0710c22050410b846f126e179c41b90a31fb200441e093292b8a182c484929711f2444c067927f121d182e03886110282085c23789370bce20dc30580710c22050410b93750781182e7ec958d2811180e28a8e4080e300441e0814100e2085a237c0110782050410b846f00e301c4ae2848b12f111be0a082170b920e741e08381076a) (ReplayFast.packedGroup 6 0x23dc00b94b12b260b1c49d40178e82005a093c387002f005c09342c786de0eac3f090372b26071c2d3813511d107ce0fa8275018e1d520d5c1f5045a09d406389a30b4e232c0f8856d0b923af49c785e50e1625d441b899f06764c4473388fc818f06ac1638899018e232c1688899018e26a40f981ef221a40c492c8fca85a323b44d442c7858e0b44016838511b90b464d486130c0a07bc4a0869f0d0a52c49f842c7917e120a0d5c00f004207bc0d580171c56049c39e83871c9a05446f3898105a23fb44c28fc5118d09d647781f4845b09d4115822d058d120e115800f0042120c1a1833b119654bc4ba4891826a379a163c39111320e5c1ca88fd2042256a13ac1f5072209d41cb839511fa52344ad4275871641ea0fac8f5125207d444880c712720e4413a41f591ea24a445c902112460e341b78275127222fc490933904c251dc49687df0fc23f643eb903703ea169c2d689351262128c899926f126507d60f788bf1c5624840fa81cd039652c409682c70e821cec17a892684eb23d449481ef0e6216cc0d591bf126a2484a3b8e2b1fb61f8413a927091eb22e41ce8770917323d445c892891eb23d41b7838f03e20eb43ef8fe11fb24dc4491900b125d46fe1b881ef075a46d69a087e0a2cb07cc0f79165045545ee06f911784c20a7a00ec095003944360d5894111324e844d44e679fb23f842eb8e6703a943de25095d093db0ccc4f650e38e16393a83cd36d10da3f649565035a44e4a8280cd0f50b393f6e2d290ae9ccf4a1c9b5453f896e15c429f4e31874654da101c203273138062df87429bff1c2c937855b2a95368612d803504a9365e028809521ed00ee01d91008a871cec2a1412b858204aa6cac24f0ccd27de08f818d02c927be2aa90ce93c74c7484f927e93b30e442e4950a916f04b40e74223873e099c1558223071222dca6d8f14916f0e241cf8267058622da283c5070f85275e2d3838f0b9615b42f2827f107240dc4eb836f1235275e0c68fb685370e5414d49d38ae6470a484c5ad121126662e492aa8b8304fc2e0498f8806278a408c40910210c2e1b0830a864f07d419342938ae20a4a4c6c5dd250500661cc8018921f16d44874989870e399a4b7c5bf2b4d07662eb81d892c70d8c83c4961889244324aac03123690be61cf82f888e7155c23940439a6e010a399c3730e65253ea6887de92974a8c41b491b931a1792488d233106d242e1c4869b24991ce639c903c91f74fc44b748ef8686120a45fc1f303ea22fa476d20b12e922fe1c4801706cd02d6a3e932c805b184c30281f303de0a249b094ae803b00b405a90e2802f0e841cf86130c1a1adc0f88017003a03eca1a86130c1a1adc45f8e4a91bb25d400780212a5e232a45fc6af12c522e61cc87719c0208aa35fc6bf1fe90a462e593bf09421dc2063c0c705221d5a459c5a706de4352450c39b1c011bfe1ba93668dfb0e1c9d343538982482215ac3350652231a063c0c70dfd0a461a980c70e9e005c00e80fd01e64cbc15a81f303de08b41c482910d3619e437e42b583e207cc15a46fd802e007407e80f31142365405586fd1331228699780fd03e222840558d971b420a644b192b512b51bfe0f981ef07060a2411546fd87220dbc1d687df1fc23f64a56890b277e258a1a9c0c701fa4cbc0f9801703de0074a4680f5224a0a240f88d99286a4d5a063c0fd001e00740628dff018d0bb60d781bb0a7d0b961b785b103950b8e88b8ff28357003c01088ed03560b8c2b8815305ca26042b8917b0c0a185c37e8df485cb0b940d588ed05c615c437f86050c2e1bf4010800f02a607d40f788bf05e90b960d588ed05c615c437f832311de0e4417242e385c60bb41a981ef0722258237fc605001e008430b81ef02a64f821a9c2ed035623b4302800f0042185c37f81511fda45ec92942ed85c606ac47681f503de23bc1c8833506a622e4a1882ed0b6a12dc09688b306de07cc0f783ab0fc240dc8df81c691670e442ec836f12aa0eac9c887df0fc2274c81b81c7015222cc2518fda917323b40d582e311de0cd41a9839106de07c40fa835b07561f7ca1f83191fb2060c384936b12350d4e4778605001e008430b86ff02a2263c7f6813522f637f2171c323035623b4302800f0042185c1a988ed03560c8c1b7894b05c623bc45c838f265a40d49fe87e111ba1b9c4fb42e5a34a27ba171c39111da23ec1b7832307561f7c4a587090bb2244425b93951236275c17182e51fd924461b783ab0fbe3f848d281ab0c0a07c400780210c2e07d40f781530dfa244417a94a106b650424a5d31111d923ee47688fb07220c8c1b783ab27fa1f8437390371fd2510c0968fed24520dbc1d587df1fb227642e992a891f70e4447d49058dce4c7a47dc32306de253c1d548bf86460e1417182e51fda406445f92a512950d4e37f81511fda38c44c089ef0b5a10d20d5c8ed120a0cf419186050c2e1bfc0d5917b06de0d4c4f793fd07160e3c982891086a70dbc47d898f298652dc81b835323d123ee1b793fd24960e2c1c7930511f506ae2ba85d91fda06ac4c49262920b241447685750c0a185c37f860d0c0a07c40f7954d0cc619a27edd103272a246a4fbd037265525862d9836f075a3f6c39a490593ee0d6c0f8937311d922864b0890501a2228280cd019203d38c671892539302))))) (q (q (q (ReplayFast.packedGroup 6 0x404c92d8983025a02944a686e70cf24e7404886671a591fe60b88547125a1fcc40d87f702e215d42a387f9138623c4403c49f08391fe63a784c68fe716b426381710aea151c1dc83bf09a604dc3a788f0898f131c0ad8995090e2672263c15b133a056c263815b02e2151c4ca85d507760ef478a87f32146226236bcff308d24d2220dc5d707760ef424388ee82e305c40ad841b098f4c4447f441b82b605c42ec83970836266c0ad84c71339106e0ad85b70bf2267423d84a31246226a0b8c7f90836201c36b841b0bb21d3c32d88d50ac615bc4f888f102e2228a403c74f0ff2106c36b89c28ff3261420d47e7867e0c723d4d4430b66466a20dc74f0bb2106c2db8fbd0bf2128c32d88d50ac615bc3d488b511e2279c9cb900112391ea62ec87a91156222c4538171120a1abc967888c8f531fe41df83bd0b664e843f387cf0b1e21fc40388770f464a5c493925b264e25944a38679014a425220dc74f135a275420d865b11aa26b42b1856f13961ea448285d7072e22e443f815d26d61c2429f48d587720eec46d48a3923a23d44f347f98ba624ec49447a9920e4e5c46a441b82b6106c3a785b11335106e2d985b113a9056e0ad87a90836176447b815b13b644cc2b889c7114e228c47e88d902e2243220dc39111ee23b42dc815b0cb60ee41dd856306de25d446c92dd08f6106c9d487f891ef23dc0ad48ed874a1d4a3d4c39111ee256c4ef451987760ef42438f1508ea428c3f9438d894644ca0adc38d135a056c43f85191f7a176c2ec890113760e3c93745198a8e056c3f0898126f226ec2ba88d082b70e344d6815b1202176c7de854711da260428c89a282b71ea42a3815b11a215d44c089ba8f530e344d683bf077a26c42ea8fbd0bb226ec3d48981242e1f0c468854d12ee16cc4da898913853ef62db81090bf124167f49037288624148094f1587720eec32d8487083514fe2ec853e9ccf049c01083d109f1394e37d904491ef121c47b49c7871a11ec25188f7138d394645c8e1f8a1a4daa4d1c9a3136923de2e983bb077a23da451c189114535061f490bf0bfa00241eb49c987ae243a451c56f1145256e2ab895a9253175c4944171a60e05c48a084b70a7a26a632882f692670efc1de8932914703f41dc83bb00ea34ac73088a31cd5268e4ba88d09247034c491441d87720eec03a841c933f174c4ef48ed8a8e15d4923898112290e362d8838c91b7398474091671cd50e361de83bf071a175c3ec87df2051228e01b80630115056e2a3897502b626d428cc5711375056e2e8851902b65572450c33526f24f3ca1e44c787760ef424085d311da41fa21dc48108e10e364c285b1071a0e4448683bf077a10ea1c6c4c7085e0e9445185b10776485435e88a1071a1ac473848a1877e0ef44b283910877174c450438d86de16c41dc83bd071a0eb43f090370ffe52cc21d80a511b6459ca9649858926261236bc3b9077a1b5a4c2c4811361228e45385d3114526061c8895a898f1264263404d8de201324bac3b9077e118e2d6813708c651424adc3bf0776256a4b6c70b28f649ba4adc70b24de173ca3d4941a0fe202c49348dd8f86237249dd39711b124e61ca8935890248c2499d2390ba64882498c5b30b5a27c2497d037288d24b62d983b9077e48a437590e89253174c48649278ba60eec1de86af29f9131e1dc83bd27f616c4263492387760ef42ea90b903ad24861df83bb0e16148247ec5d7072e0efc1de90290fbe3f847ec87d903aa4dac93785ad02ba1c244ef913f13b523ee357923091eb175c1dd83bd11e9228e1dd83bd114e226c45188f791da52b247ac48111df3fc4476c6af247923a61cb93fe91730efc1de88b88f531744aae855b0f52426428c48dd90fe49ba465c3712659231e2d78683215d22fe33c9094914722fc240848f114522fe4e38499114d22e67de81d49143488483f47af877e0ef42c787af0f46075c08081cc91331abc23846d78d061b5a410c8210f351dc63e187709043426444092a08a330efc1dd815f0a311dc64108770909f1774931476980e60cac0d344d986fe43e226bc4d70b0a136205ac39f043e0ab405a8365064644da309c2bd1391161e30985870ed11816302909f0dfd0f162d783c48fcf0ef41df87c28f3716142c187718e16145a37ac37d21511a3e34780248d571ad491846898da2213c7f9463d9ca2395c1fb8e5289df16e43a143cd80b60fd431e84ef079918662ed81ab03c1185e2258d3684870db41d44241873e0cfc974410b8cba01cc19b926b0da20694085824304821cbc396866b0d56014431081e88c270e54246860d8d6a4342302c5a30789120e28685091c3d0b46a258c8c858f09b405142bf86c21e6a15ac7e7101a1f7c7ec83910b9216944b68fda84eb03ac157422d8d1221d2115d07f091e41c2111c223026a04fc588422395e604dc64441f5821e50ca007c00f044507ce00791888023003c00841f1801e0afa0f7c00f21fd06ae00790d881df003c077414b801e40aa093c00f029503c600786f4818f003c78a402d801e3502012c00f0c310086012800fa00a003a00bc11504ad003e309860d0c0a07c430b800f045645941c088bf014a52bc33c877111420e74016910501e250d447d400f835607d41168275018e07cc00781270569003e45f800f004207bc09381511bce) (ReplayFast.packedGroup 6 0x32cc42cc0750cb6216246dcfbb264d23662d9944701561a0c3cf8801275e330a46acdc911a303440698c6e8f571eac9a448cda002330a45cc5f71cc113461e484d0916b16cc91b48af8ef23272455d0f31901229e1c88fc08b3f167ca9d48a38b8e2c8a20fc0750cb6107a44dcfe924d122669d08c32911b0ddcaeb488b8b92179c41c903711a64c7462648238942208a412cc3317ca07e464e482391a62ffa2c3c48d0b0d1df62d2877c90431f7c7f093b519f520561b78267071e0e7ca8a91e4901315b49bf48078ada4bfa3fcd07710711fd663b900b19f5118619c84608fb71a9c46047cfa00233ea3d7cbad283e31da3d4c33929a220da3cdc2bd00cd1e361d08619012e448a26ac5d50d66037c86d90b727d50ef624d942a827304e426a43bb8776174c54a43bb877a0eec50943bd877a28ac3c69247153d0eee3c68a9f07761d3c53f836f066a1f443578a948b430e447e3929687772a842d08a7f06fa0eea2d0caa10f1a2a7c1de8a2b0bb640447e685a08f1b169c1de8a2b152a3ee43578779091620dc41e90d114fe3f64429839520ba29843848fd7208628ea3c5c47f0d6a55ea3bec37d21a91de624586af2af51d7624595d08e6f014406b858fa06e3fa42c745a19426482c53843bd877a29848058a948b1f00041be85b328860734965811f00561de2230c37f057a498414b441b857a0cec89b43b99fc252841dc9348877b0ef4538837508c2163c54f841b0e9e2a8220dc2a10835163e2d3933715290ad615a93b088c30eec53f441b949e407c4368fd91fe22a521dfc97b27250ef628c8a7f06de0eee7e48a94877300043768051241640f49e98877023e04ec7df8165264e1d743c542978f4e21fc9b5815ba9420386384815d078500162dd81f107a2435a001c63307a500060ad85a7000a000c00083bf077a172498c83b9235a21fc3d388390bce0eec20d818908c2163c2d08ff30fea0e5c9a494a126d611a40ae87090e6e05941cc834113120c6c3c68987056e1df41ba87db0f5e0a5c0704737877e0ef40ad931910fe16843d38ff30b92169c41c85e7269211a4230858f0b7a106c1dd91ad0a8e0ee43d189d312fa5684096834126b5168620d83bb02b6169c1df83bd0b9246b439b93970b411cde0ad85c90b4e0efc1de9319107246b4ad185691375163e230841b0776056c2e485a7077e0ef498c88390bce11ec8d685470f9e21dc1dc87a30b1e1e6c9cb881506fa1ea499390130e6e503c09680a50dce19e4ac590cd2b4627323cdc15b0b92169c1df83bd235a16862b489008b1f056c2e485a7077e0ef498c88390bce1f3c43b87a710fe46b47f9934926d611a44f387152025118620d83bb02b617242d383bf077a4c6441c85e7235a1e9c43f87f9272e201c7f9934908d216844ed441b8836056c2d383bf077a17248d6856911a1106e0ad85c90b4e0efc1de856d23590eee0ad85c90b4e0efc1de91ad0776106c2b688cc87770eec20d815b0b92169c1df83bd263220e42f387a710fe23fc7f9934908d226721ddc15b0b4e0efc1de85c9235a151c1dc87a326321f840b7858f25b611840ad85a70775163e0ad85a7077e0ef498c88390836226c1d8899c8837056c2e485a7077e0ef498c91ad0fc221fc1b783912b0e1c741d543bb92ba24cc4ce43b982b6169c1df83bd0b92163a0adc15b077226941b78fc913c10ee60ad83bb11d60ee49cb8917083627821dcc79b02b627cc1dc8557137d1e6e0ad85b313f6056c1c183bb254e23aa28cc33929310eee0ad89e1077614644f9870b0ab641741dc920f0f35106e20d89be8f530efc1de87a88a33056c4f086af0a32174c1dd83bd20fe220c3b68471090e26fa28cc51902b60e5c1ca8917288225aa28cc15b115e1464475944b131604d419789e1124e20243ca9417137d14660ad882113e64e5c48b83970a3120860ad870b13c2249c405905c903b17740a581e49037253ca3b48158aa627e2403c55f12251fe62a987f88feb0efc1de92210fe91fe62af89ea8feb0e5c728477192a217922cfc76d110648e228cc15b12822782263c47301c60082239c0e7260110762d2946b211105c6385832f0e55056e0ad83bf077605c42e7870b083a26542ab85172132220482e899c883b05c420e84c70e9e11ca263c5cf077e0ef42d983b90f86155c43f84c688e705c41dd89c3123a155c41083b8883b05c42e795cd02ba107449085b3104a42643fb888108e6151c923874f138623c428c88071169146690a941b12e111ce2cf8f3b019e0efc1de91030e9e11ec4e1847313cd05c60b88519122a491c3b847f38946440a3b8c17102b626843a789f911c6482c4c3899f0b660efc1de87cf0b1e21dc3d1901328861b9c09689f48a3305c44dd841b13bd131e9508900883b0efc1de85cf104624821dcc3bf07760ef42e7877082e3107426381710aea15c42a383b9077e1464455888b0b5a04dc269881d0f464e243a788b48a3305c42b887f3136a1464489841b13b514660b88571098e1fcc4da85471e764854067896913b61ad428c47f382e215c4263874f1262151c1df83bd125a1fcc40a87d90ba6279a20ec1710ae21fe44da841d0912276a20ec1710ae21fe4263841d0e9e27c220ec1710ae21fe44da85470aea237c20e87f51fd240dc39889b50cb6237c03a80fd126248dca21932725ee)) (q (ReplayFast.packedGroup 6 0x1abc9f548eb8b26472246fc2bd06411a662bc959f14ad1a4e34c86930049229e97a881113a23d2244acd430145222e69f859c90af006c25f9208904705dc44a416b82ea05aa410c56d0abe2c823f1c2c12a6d1f368008cb88f8b1de45ba435186c650dc6a1416b82d6008216bc6b51fee48e2078c0ed00f60e0c95383bb00f603b43a787c501e230f40548379165e512c6538135038e1e643cf8fd90f061f1c16b8bab06a23fcc5f793130d8a09ea16bc92105ae33e4989905d17de1c247eb47c581da01ecaf383bb00f603c42d387c515b6208cab084a111a656c44a1883d1076303c3c187c110a61e543b58001237a2eda3e2c4a1122d03c603d80ed0e9e1f14133918f0776512c19f951f095203c23e2c07b01da1d3c1dd87c5211e31d23e2d5ad1f9a12842d3888b11a62baa3d5c8f924ce0bca3c2c1ff20620a3439d93d48cef183c303871086a32eaca778c75283e2eaa11ec23d19fe2cba16bc4a1123903c63d58e4280f70b5c1a880ed077601ec1c880f110420dbc42b80a9114e0eb47e088f70f9a3f243ef87e10fca160c7f08fd9122640dc3e081d703aa4aa435381c7019e05743848677025a0e7c43894f1044a085436a802d0cba0ccca8a823f06ca0d7c0fb82f5104903c61c8904506de0eb47e487df0fc22e847f08fd9122640dca50934926d61a9c4ac815d019e1c2433b8871044a03c40168c9d298623da03dc2d707760d443ab80ed11d60dbc3f1885701520dbc1c88fc9075a1f8481b87c5038e04b49238b2300f61e1464e47e386de411437d83911f920eb464e87e30f2a237c09a88fe914f16b445348eb86de23dc7e488cd11bf491c59148cd866a4f14a2848579f9230ca3c2c387293e0af43c247fb8de21cba3e6cba120062d5a3c2c6790e76240216bc3510eae03b41dd88cd19861abc24792471612237c62c83a305ae30740548cb30cb61e1447542d796120e24822826706ce1b9c87982b719020dd409a832f05ae1f543cb941719650d461a883bb0f9a414c67347cd87224ffa1a8c3bb197a0d445c38cc30bab034c2ea94690d5e551a1a8c3bb197a126466186af06a23074343938b10ae1b3a1a8c3510f9a330a3e7c4ad0ff51f363ab83bb197a174c35790f319020dd43e7847686a331641dd8cbd0d62330c2e980d50f9a0d4423b4921924230f248cc36f1231248e74e8e4e924333e49818c74916712844594805900a4faa0b2c1650f1f1e3c003491d891e33e209cc5670271245e2e492fa919b23345c349158d6644b2486c6970d220092472c6b327d51fd642282ac87630e7c960410b86e20b3c99640ed8762042c4728c3f01da0eec0549247175a0e5c3fa43b18216239461f83bb1a06169c1d8930a91eb535c8ce919f0c92230244cc37503990ec681b8839076233ea085c8f507762394085889916ae41b45d049038c02464a47ec5b70be21672472c75311fa239407648fd91ea20861dd80f70d7a20844ac8dd491eb1d4492380ec91b3418c7f848d18aee5782450c33317951a2e2d285e7213a1a2a417c65d065a1cba410c8d116d203545d043c5878a24bc41c47ab8942500a0cfc6830d0a30aa076c3bb01da067c66687ab175a0e44410940a8f5703b41dd875116621eac67d819f199a0dbc1d185db07220eb43f28783114233823e7c0cf2651067e07683bb0ea2067c3e78bac833f33ec79d80cf16621abc0cf8ce08f5f0dbc49e47ab8f5603b463b8b31077633ec06a86b50ba63fe419a83510fa11eae0768ccd01da1eac3d783ba8f571d443d580ed16620eec79d80cf18ee1ac40cf810919f61af42478e7c8feb500467d47ab81da2cc41dd87ab199a33c405585b12a051eae0768cf107762cc44178bad0fea16c405584990f5630fc06486a312051eae3d580cf0736099c88995150d4e1dfc3cc9135021a062c0e447f58fea2eb2417c0ed19e21d441dd839d1e76573406785b1093220bc61f838111ea236463b48f58b3e33ea076c8fd01da0e449d887df1fb223d2480d39b05e923f647e80ed077624349e6937891432404a0c88a0921b0e449bc87df1fb241fc61948fd81da243447e49139fb21d2c7f985d3174124362d9953906e243cc7e48c9c920f174c3e8490180ea503247fccd9066a505a47ec959211923de7e48cf48217127c2478cd88003000408548d58002365a3c4c0010f1107a600081e88dd300043744859800253823b0c0010ec1001e00080068ecf00043b348138002204a2fdc0010bf51d96000876481db1d441dd80ed1612216446a8adb0152407c43688751fb21f1c3b7835511eb41fc59148d591aa0a8455a48d584ce0e041cd88d52b99216607683bb15d60e543588b130cb608ac59140ed90b203b2477d185030d21663a888ef10b123c632d872c91df23bc1dd93a111e222645ab48f1854214649058b7891df57341dd93a111c6482c7e68c0e91c70e6c1c088d984ce23568ac918e9133400444c485987761d4442c80f712b21af446a8b6917222e8406a819e90b30eec2ed839d1e76573406793bb0016027435e895909b21c046f98135193a123c42c8c8a833f127c42c40ed81da2e1c46683ba81db1d441dd88d9197a238c9d08c1d0bb60e8c0f0815d224603b42d98cb300ea43cc6408135246e067c3d1832b10f22f5c92d86190cf25422475c07527cd238e1dd8c591986237e06a848f0d66) (ReplayFast.packedGroup 6 0x66c7f88cf0a16f0e7c87c50a988fe125c678509f84de0ab284ec0e501d20082434c21f10d2346a83dc0cf001d41b692e8cc4a057556c3cc50218b924e4a178c2f12b49276e41b8839214640dc4ed8cfea00b23cc1958706900b1254343926a85e3401424890210b920e6c2d1880520da0e0c2b685e5106e20e441d8fd9206e1dac9c5902b06720bc45d5870920ba2d4a178c2bd0ada2cd419b865d2abe1cbc38486e723ae529c17894a302fa16f40a9506d877e2d6a402c39b0b460e04133851920da003c06780e92a6e0b0c1608209044a2304353856d271e17944028b74a0db4e3c5be502189220e6c2d19021106e20e47f08fd92a2a40dca50936b04ce48dc9c5815d0e120f0c2d19063a66e302a810c5cb204140ae91b938b169540862d195baa00b1cc46cb40cb8232046c01880ca9fef11fc5584fdb8ad217827e5c5c913661d127e0d38b016651822f1c5c70bc53eee04182569f6f40dc77f49fda46e3022409c183078508be4fe8a8b185208bcad847f18fe2204a248c4911f6e2b9c631848b2b6220dc7ec8ff126222d8a7dbc5a7072a3edc35a90d114e24f5a7dbc39516323c563588a709ca348dc6234e318d6a121486841ef81c607ba6eac56d0abe2b62248c4911b2f177c3a84d0f9f9a312267fcb75263a2ac2665c5690ada2ab25f2cb75257a2ac24cfcccb0859251e341868715bd1d66341868716b512462d18491092a234c2b6856915c918361c18cff154e4af45ae8399293e1bec19c82bd050a0bba104c0c7121a0a3c146826b1a8608240124581a2321ed2248c60d0b46177c24884a50b0216f425b894717ca1af446992bd0eb239f4357833918911d661cc85e9106e267c3578b650eb231224cfc5e9106e3f6490393871e662d7438b86fb1f4d251e35e839d0bba167474f81e11cee267c73e809f0a5a255c21689470bfe48d22c0c4910bbe1602369c32f0da533fe2d185c911a60efc5a44cf9a7162b5a678d38b149533361ca8aa6999719d41b34be58b462f925b2c6af16c92f964698aa717af4cdc5744bcb8ada15a42af8b109377126c5c541e9808226ea02bc05703d1276e23f89da8ebb171c3ae44d98732136230cc3a10c312ede19983ae975b066c07841f580ba07d25d5c39f219508ee8c7826707360e0411d4b6d871e4d0a0f4c63f03d129860678ff88c1b18343058a608c1b4f5c3064a718ada433a530c60d13ef122c24a8cb88f1711fc582460d8b4e140c3068a6114e20e3c4fb85cb0bce20dc41c88431fc240dc3f4878b03a927de1c785cb15ce230c2d185e72ace20dc41c88431fc240dc3f481d51f6e52cc1d7811f00a227dc01580a70f1d29c6530860d26222d8c5388aa694c318349888c5316be168c99b8c548f170dbc7db818d265918362d3878b14c218323c5d31111a6168c5c0900b1971183630693110f16234c2d18aa1a0162c623c5caaf0b461e2c5584a9f823e235254ac26904d610b253fc5e710723fa492e4a718b4629862e485e7066a55fa52ec13718fd18365828ae31606168c1ca860c949f00cc08b4a3b872a1ad44d9874a94571ac452e425584aa096c01a808a9427299496b8a5493f7191c29d49f98d6a29b24f9c71b1f5d0f6e01b83da8337066c2ef92d30956390a4f8c3950a8b1ac42b6854492fb168c4be49eb8d624fa24f3c3812a1d2786435938d0515277e13382fe84331eec10c49958e1a1c3c4ca49db8b8e497a4d0cd4305110f9632083e489530e6416142a78696096a0cdd5a51342099c2ef819b231e3f3419f951f0ea1066ead289a1231e0cfc7e693110bbe12a4153954f2202066a01dc267070200ea39fc73f0d224822153d113054e34ca4eac6f1175108ee11d828893a71abc574499585fa26524e8c4b72b1d272e2c891469343177c25595a513a203dc1ce85dd1342272c9e049d1ab4a26844e895ad012127462ef84ab1a6527369f995bc939750b49cb8090934356941c089a107320ed24e3c201284523e60ff88f92061270e25b89b1134a022a4dfc269014526ee42484f50e8526d639d8926936300dc01984f8934b017c03192628f5707fc3d5469da1622692318c28f0c621a724d6d0b1241a0c72095c17d02552696aee89a384b643ec12949a1867e569201dd09500760a2a4cfc39d0bba07840f7809f0a51066e133838124da42520cbc1971a1a348c0cd8d2a92a717f48d044cf92a63a1c2678e6089cf0d9413484e68cdb0e6c1338381212a18c4336869c933b480c146499b81a203545584631851e18c4144469385861a4a4cad3ed0049262e20c840d1ac5261e2d38ea30ac256ca4c2ca7b1307122c4694981960a4004555497d892a234a4bdcd0f213e4e22488c9111f7125de2de89d292eb12a473b494f92ea253c5c1497581a603545af49718b264e92044c05d0111010e1e98633008525ae04f859c92d312dc29d806b227d259632385408b03160473b495da6f2281a48dc3911235256e81b953492a329a42428a6c929f034462a494d84ce38c24a3ce691cf20fdc2028e5f006e34a24a0c037109124f64698a5e927700dc02081be9267070c99f81c092634d74508813514dd24be1c794e8925b1bb4536492990d618a41194927851e0a3401f8d42924318d412b46738ce6247604f842c922f06140be8020922731cc0698b6c9203332c64186eb18fd23fe9ea828891ef))) (q (q (ReplayFast.packedGroup 6 0x250e1c885d70b422bbcaad91e48c1726644a1860b1605250e1b8894308d126664cc8b0b160649743b1886d15a23f644fe8aab242a4c44571941b161127f67ec955b1fea2b8a4ccc39106e2250c58e85b32b562b544cc8aaf242a4c445738b1b13ef173c2d0499986e2175c2d08ae72ab61f7c74d49438722231a34cc15d0a7d182ea5f8a088b0b057c287c60b246d139e2c29016845f04d409b8c9281c308bc07081210b4e143c41b8fd90e16266482e8cb8845f038409080ad197a169c34c40e1928603846cb85a7024227dc2aa83830a1e20dc41e883b1fb21e0c3e088530f2a1dac4a489fd274e139c385905d045d139e19c8383024214642738a5b0f0a12840008bc093fb143c41b8fd9107240dc85c870b094241747e049f78b4e0e0c287883710723f6481b89491f9a39447d989bb25b5250e05681210b4e17242b6938f0bca325441b8fd91292146463340e1824203842d389fd0a1e20dc41c8fd9206e252484f851916c5038609085c9015a169c070493d89161abc470c70b1f951a663bc8ce68c1b17243cc90370f463f6441c88791fe653242f340e197320e5c2b6938f1d7a09fc0708c948c1704d4a39450f8b8a4a52269c33b2521133619c91a885f70bec14244cb84da42da090c60b0241125e3bc8c0a88671de465041218866168c056850f024201ec2aa85c90bca20dc41c8fd9206e23849c58a44886702b4287812100f6168c2e485550bca20dc7ec8839206e10cc4708555246e0e843858a67203a1a62219c5a30b9201ec2aa85e5107240dc41b8fd913fa238451042ef87320be4aef41218a1e048426589430aaa17242d185e5107240dc85489430996183449e85a30b9215542f28839206e0e0c2aa85c91fc64e2c5218339057a4e9c2198a4d0df6527c17786711ff510ce40b90370aaa168c257813712124c6421984d28243143c26589430aaa17242d185e51072133424b903702424e2c52944cd8a1e250c2e485550996133449ec5a30b9215545a685e4899b168c2f28839206e515467884cd14a5132e24a8943099627dc2d1893d0b9215542d185e1106e428c7ec88390a323f8c2528a6c927b17242aa85e1106e3f6441c90371fc6234c52a833911563a8c0e5893d0c2704b437d8612899712544a184cb13ef17242aa85a3169a1782265c5c90aaa168c2f088390702132c28c8a1c899717242aa85a30bc220dc7ec88391fd2284c26589f6969b20dc7ec8839206e238250ecfe320ee29d2509d41b14c927dea0d8a12928702b4078460d815a03c42d185c90aaa179441c9037106e428c7ec89fd1b2e125446984a50c1a146467f460d8b4617242f28839206e287430680ab12122d9a470d36711570d3c937450f9156250c47085a30b8a15542f288391fd220dc8518fd913ee25242528c5520da03ac1df800f1831129621186af0a1e4172065c4a5019523862d185c50aaa179441c9037106e3f641df9237169a4b6c7e688e311c2302a5a6c5a30b8a179441b8fd912923f3453fc8e1189126ee18490e29157168c05685c9137612541df85e711a6307441c8c59206e48dc45549bb928602b42e485a3092a234c9c98839206e168c1df923713764b6c7e688e3181d26ee7e68c4c928702b42e485a3128627dc2f3883710723f648519037271626ec4fe8b4d1706252453f86af16be2e2483d93ea93772e1c7f88cc29287250c2e485550b4627f424a85e1106e428c7ec8fcd17ca108c82e86af235e11c24a1cd97070602b42b685c90b4617944dd883710723ecc81b8fcd092a2da44a18b7896d3556c5b449bb8b92179441b8fd912b2433c7f989ba96d3168c91b938b0672303a4fec397262d26ee1ca8b6890131c2cacf44699f922c62151c6af226902b6ad282a3015a1724234819b141a2b543d4c4a125f512468008b1888d30a8c24894410b4e02b4557933716310a8e2488469015a0a8c2d39441033608bc2e484a10bce20e481b88371fb251040cd905d0e124bec40989fc854702b42488469288217249c782a314d508fe32e823e88d312440568809137611a42b685c90b4e4e3c2f287a91921202624880ad0bbe1d448659021172a56c42d386af10722024868903716a20d3c77f81cb172e433609686fb13e9432e2b685e9106e3f847ec94a126d6057486587090785432e7f88fc1928632421dcd03d077221b2234c5a7072e15b4538846925f120262e48fc1101142e691b8a6aa13f48dc5b9427983f209e2810c94316e53f062e485192ab64e3c5b944d9960a2b5c178c68705e10a8e992818309b20a8cabc4cf1a46e290a4edc673213e10b2056d31101590bc61b6952506aa3f02056ccf105e202b455585a30d171de455840ad99e20bc4345819b13fe2a94056868720411a2e1788cf109221a2c4ed82f119e22a9434380b320432ac424a85c90b461abc98a87fd0ffe3f6441c885120ba178438c86ca93b712542e485a313b6332c2f049db801e146406789db1fef1abc558468b89220bc46788ab90b923fdc2d185e70d1620e4ae78aa499f307e47524cf1a0420bc46788837107240dc7ec8ff119f140861788cf1106e556c2484cf18b96168c9eb85e690cb0e44a3b4611a95a292a178d02105e2066c30880c901563662308c61105e2066c50d8a270d0e168c432461199e2125c178819b0bbe03243084cf1907240dc41b8fd905e2) (ReplayFast.packedGroup 6 0xebcac98b6d086a1f7c058811f1fc223540eb4b6386de1682585c21f29ce54641a18b0a96bf03940104b4d80fa008258ec48125012c2e07480e527be00820a1c1430292008256ac5bd06ea0e24ad081cd025a029427d873b20ad1f5e5ac843717451e8632e87a083db12bc2a6804c83d707ac0f687d69137226c43f499b93362ba40698aa69587173c38592b7213648aa50ec3971999284e82e880b27d527f63579288887f16c421f49c1840a00824c0d54124dd24d621186af126921ee937887b128d10fe059843e9177126445d48e78d624a2246ec6b10846120446e447d8b9a108c23e89c091bb037c91848bd8e162baa42cc5b509f51c66063828c8bf71c6457144d986fa40920b2d41b02c90bfe1438256857322f41f44277895e23720e4d4c3064a45da06dc0b304ee4e2a01dcfff2551005e00b803b142a2c7424c93b6807700ec00b8b1d01b62c9421b8add12722c94357908c81b7005c01d84d907062c7455b81c915ba036c1cd918f04ce0bfca0e40db83922b741cb838315da3fd443f8883110a214c3d6934901b6035c57682b91f9a2bf221bc5b10d0e02cc9c59211087d072634381c8857340dc2d888e706ea568444c8859014a260433c86810cfa10dc14786ad04be17ec15c83589303555c58a49478a9a4f920e4c5b1039124e6075800e91ef0af417a44d98eae005e01d874f002e136245dc8bb0b06492226cc4d916062b4434385b1271602cc3cf8801087e2c12479caa520062ac226cc94320a613620b2d4a12692047c06d81649187392c4378e468f431b3421b90428e33402c58244699302282200bc01716060dbc2344017802e00ea293ce4f20823a1c38c8e8e89231cec33442fb87121d0ca4f91cc849f0b7c8e6422187121a5c3138742802f005c11085270926390a110c0170a4e093c17d865b1c8e08843219092849f17dc2f883890b721af43d086670442192432386070c8a093c4f0886b03d213c41b28a950526138417a90930921093e1c489af022a044c128824f00fe020ca1a87850512350c42b84908f43196c7234527a11e2b92118cf571f2a103c6be422187121984807869709dd080e2eb85a0802f005c3d084a71c85005e2dc9215002e17bc2fb838904ce278411080a5016e23cc2498e5f0406181c2168527046239a4324864307f20abc0878d288a4f149c45e420387121ff410182308ffb42f417b956a8463124c6fd422184ce0e2482b82890232047434880e501d200d439f80210976215c2be42038cce198434b8202802f08c41108231002e48541c4826713c216e43fe80a5118623ce5808aad0b6240aca5948c391e639d432688bd118644c2479c115021e1754af147fd8712099c82b82890a861ff4100800f0e0e4272118c0170712099c11886970d22150c33086b72a361ff2461c111022a0abc8588e748ffb19a43f1d0b7069908c600b838904ce16e43a1828b046242dc8e642318c6a07fc38190812a35005e1c4826713c21ff400b82218cce190ca8d40178ffa17f413383890b721f8c39d84fd09ee165c2fc801704620a24088800e802f099c11088c3050e005a461c289206247da45ec0490ba91f8e13383890b72527c3f187428ffb0e242dc87fd0e86527c13387e3a39a415c3f192c910a31c1c06347e38b721f8a3fec73b275a24323f1c2670712527c3a19057239a044468d47a189261264505470784ce0e7c3f1466da77a27a46b0464f960e04fc578460b881e3daa2eac64d21620aba262c8f3065a1c1a17dcae307220bea248cae315c2485c57542fb95c64ffc502403b80761d420e4c0b327161e7c400843f164900ee30581c900761a8c17d8ad50d0a392217dc60b039200ec35184910d060bea248c68324ba1d8c9f880b110da21dc7f08fd91f7e510c2488acd24722b5a248c8bd01fa0a5490a8aa5087b52849a48ff1153d0bee0648d9f015602cc501403b839210f417d864f09222abc79d8a0d070200ec8c79077225e19e4428926b0ba912462488a0c85f7072421e84c505f619b4a5f89ff06fa5734aaa85cf03060eea336d4bf1409131617d84c50391144635889d2898b52fc26242fb839210f4288918f04ce0e6c3418381297e4fc44ff80a52b9a425417d82888a230a840e4443d839210f4288864fa11e2b9a2eac33f1585144690a82a1155d10f60e4843d0a2249744368fd921461754a0d923915622c8c0c195cc8bab2a9c79d8ae9019e174c47b4511839210f407e84c58bae1a0c1be925d27e2555443688770162230c7f08fd91f7e52849a48ff1153e510a21ec68307020e6c1339215231e0c8c150837d24ba4fc443980a50fa6425411d8289155207dc14286ed0f41072658f81c90d46251c72441c9963e072450b843d15723cec0678499164e570c2e9842324620d3c23b443d963e175450b41c9963e072455c92151e762c9cae18aef019e108c49c41c9963e27f458f8a130736099ca8a87fd0f320e047d985d7163e16c459395c308463fc47ef913510fe220c06787c30eda444c336847120b2420405285110c9e072444c843d16620a2c57f83c9098a0ba44878b2c8bab17545934a1389022c9a1f1c6590cb60f8a4fecaef09aa2c9a3c4c11f0f11232e19188ca93334004593494395aa400c58c460b8c162c7c5868b3307220dbc9ff8a172a4a2b7c4a18ab9242a4c4457789f71661)) (q (ReplayFast.packedGroup 6 0x121463c48078aa628ea2c3c5c7100e161c67f8a672b5a2e222c3cb89100e171c67f8587073a0e048d845878b0e31f25c4c5c7191a201c67f8a67272e0eec2e28a4304c21ac45c48ff8991b32342e38807272e03c425085c525f6161c6054c8d8b8e33fc602930318f927e63ae8a6c900f201c4048bac900f171c4034951949e2bea403c807140e169c1ca89f914e1201e64685c90b0e201c605449da906572a246c951093a12346434c8d9aca281a0a7c14f2351261624d95d090ab215423c45c78b8e019c4c244578dce115a4c2c5c719fe35244c248098b4e20224c2c5a7130a235e2d388d6900720344018fd10bc11b36822869b191a56da2e3c9830d9912162e384851fb51b3667f8d9713e22c141c385df073a3f3c35e86b112922b14441865d10a61b3433c93110032527c2bd91ab1f5939461ca8f149307169c4c14df7872a169c35890ce91c3154c4704c93981e30242a9870b0b46324a404c553101137962e486b10d0e42126bec56d0aa62baa6bdc0830239324e23f8fca80cf0e8415e9309067a05bc03384731925228e2e288a29adf09a443e4d658b0e2bda686c031224d33fe1d295a4949f568ca7f88368e57386c59345e3891a178a380c701007300e452743738dda1cac42e885f103e3fa4a3743578b76399a06dc3730b62036c1ab94b899df383c67f4ce982d25412666c38f18eb16ccad54b9b9736262e63a898b046131d62038413082a359a634c06521924d8a0c9cdef1bca064c6864bef9afa351c2008d6e973735946bd490b80820f5a46ec06b030d0826005934682ff05fc104869b0712030482b8e508acf242c1b18389076907be0f78e9e858702f49d9427ba89e0c5a104d44b02fe159c49c87570ace0e6c0bf8267052a0e2400780e90e0e0b0c104822504f65074666427b84f605fc3ab85670736099c00780e92a6e0adc1c48707018e0a240fb82c304120894a0e8b9b065e16c4a5c47a1831237da2b3c757073205fc13d838911ba4c441da950f0646159c1ca87a1194e0c2c5e6456798ea2f0c638870b0ab619742b347a182fe1d5c46e93110712543c1cc83b504f60e5419187a117c20c2c67747a184f6544c94b837510fe40dc09a85b1039e544c94b888310a61ac43d0827b072a0c8c5f7914d1bfd23766348c4f16f60e5446e4c699f6e31a45cd900b19d13ede13d85b1246e1e647ec8fb716d60e54a454fb784f616c491b87991fb2541c7f94f6b8b3a1cfc9174ea7952a1672747c1c305d606fa530c17302d2031a13dc75714c209ea646c2e92bbd29860bf8389254d09ee0bf8757191a242c12f838901821a6c82b828d208a2c9457685d30d6a48e444188532a1e46dc564809314c209ea646c17f0eae0e24953801691bb325c46e8c9e987b094c94c825c85f716f417d44d1810e537222bc5cf0a9a12bc937827710fe108440b84d108ad307e0de8087041d30061ae940896bf0b040a2927692b7518c1d7480f92b6530a3fdd47903e11e6e09a8de888bb07c422e44e7874211cc0ee8c8d0231068e09a81a309ce143a3c8ce0f2366045a00cc339057a3f9433191d30c8a00622b3d54b20b90bbe2b387fa84f7046c23d904284df021c80a420d8aae486a0bfcce7041a05fc60f8383073a30d41378341101e543c35786bd0f363964a678bb884df05fc1068ce7183e0e0c1378fb328824b6c4dd8c3c84df05fc1068ce7183e2b74600839507064c44a878c3d0f222ee20bfd44b16be09ec2df820d0eae0e0c7288fb3288203ac96d82ef02fe05e4184950f060a09bc0f88e4f257e09d435b94570c861cec2bf914d20823a3a3c8c337061719746ff427b841a1d5c1ce83831ca23ecc4af80eb25b6164418583052a1e453c13a827b257e552435b44e789ce1e42646c17903e108361068b5fabce1d5a16cc6f1027e530c84882d88faf07e4196865d1c5908361068b590fae339c7e68c1e8faf2b74608832f2a7e3fcc1ba813510fe220444290370f2a1eb40e39349014a033c08b806f282a3092106c757041a3a9c64687d70b7e2adc15e833916be2d14a5383370cba1be476a91d322c600625afc339057a2adc5d5821f270a1c245d18b5f20ba2e9c7db887e991b08345bd875707061f5c2df8c8d0eae0e0ca874ea7a8961d5c1068b6b16f648145cd85bf0706543c646cb45257e54f25afc339057a0e0c37d949f13ea528c99a812325622d7c157420d8eae3f343ab8e51041a53bc5e6865d193e1abc344848719193a6e09b8de684f72f8421b8be6841b53bc106838304f616fc95f953d06e60e5c09a8be70d5e41fc7ef887f1106033c81b8853038e0294a43811908f64534365427ba9de08341c188910b7a4afca9e827a91230554448427b84f62f82106c01715fa2b240fc83831d3625bc1064e9b95fa0554595813f1bcd394635e95071c9537de2ad823c8faf1f5c5cd427b8d0e4e2c05984370f3e2f9c3e3827a9ac309bc8414cffa2564b1c22f48f18aae23c222ec45b08ba0f44214802099e301646fb4ce7874a1d5a666cb6b216e2dea434c39f10d1202e405847c997b1c2c912941a9927038c043814303792f9613086b11783404498485c314c12e6605b80c702d601f40e14b9783f23a9a5c4c0cf26112e1e39d93d0923316c448c4b698bae0dbc1c883af0fa21f84357875b16d107261b781c896d3175c1b785b10722) (q (ReplayFast.packedGroup 6 0x3f841cb81eb13892e2699b8c7c970f3f847ec8e1f29412d368948158969329a49858c0695c3485c5224acd8d5e238255dc553127929fe7148f9b0a163dfa538c6af1455295e2a98a0c94ab0cb492b4a0d89161abc7e54a058682577a4f7c56b0aa22c22395c6af0e5527a605c855f01d207c4957802093bb1abc344419f833e30fa4e2d337294223549a449bd86de2db24d9c4db0889050e15e944d0996050a4c7ce4f1c2614547344987956a15445564983a66e2b5a473c5a506fa239a4b1c49b0bcd23ce4798aaa9297177ca2540b984da039421480b90145244672788451d0922ae06794068bd717ac35b4889a1da554a336d3bd0cda27a44c789bc90fb0bc456d455d87fe3e020facd8d1a3a14546b8418183ea526a082c035020905ee07583a328b606040bd881d03e21572410c6af1981202671285151ee9072e1bc85a70395159e0368567055d1e2624a84a11419171e85882548acf0aac84090590c9a258a2aec26d10f910be2ae8dd525fa2082148d45922960f0a090c99b23f5035e06b8ba8803f007c404815a81af386c5aa401f82b6019cad2801f052247ac09085670b4e24445d680fd10c633ec4ee80d68243159c2e3842f0242135459145c78d9a22ac4ac85a727d10a46033815b2b4a007c2b385c70522169c3c44291868e0dfc2d3829107760de42d385cb0d6225244e2913510fe0adc0ae9037245a307a2e3c15b003e171a3c4c9111865171e2d3886313d5159e2d389eb0ad22e4200fc01f12fa056a2afc11b023201f40f8401fab4a007c3c4815b0abe365c4bb85670b4e24442e38ce48acf0d1c2b383470b4e24444f585470d623fd4469913510fe126c0ae9037038204b40e5837918451aae24281d48abf177c3a88789003e056c4bb85a71112157c14889111525007e3c4815b015a1aac2d2801f0a8e402c41084b70b76252426c887e91cf18340e5401f8b4a172c00f85e48d5702b44738df70d5622ae72988aa91cf239c06f8df70d56151c0568949115621fc25b86fb0b4e40dc8b5812d03960de47288ad691cf0e4c2e581d70f5a22144a446ab8ada1aaa455d00b104122261c9956325f2037c5159206902702045a648078e621d42401c6b5091643423c4c15b00ce0d3c44446cd81c22c6a355d00b164d195608e81190bc70174047437b8232494408e42e38d620b8a13fc68506f6239a06bc5a70726172c13f92f90bca014406b88391fd2178a309c0e11611178e80f858e8b8f157c4f5434f8916126c5c6415b8b4e056c033834f16b9161e04392928a8b252cad1448580a21e240e540718e6201c20adc15b23d65692218c4310f8511be19e81770e1e0c7432a854082b7056c0338b5d0b4e0d3e99b8c4884c326cc950415b80ce56940ad8aa70337169c5eb415b81c2066c2e5856d02b5066e2ef87510b4e15b42e485e5107240dc0cd8b671ca61bec5a489f506f248b20cdc5a71d460d3c5b28a7082b74dec1cb85cb106e3f847ec815b0e91059e4a78a5680cf33fc0b3819b04c2019c6219397189a1c2c2a98c490d5e122c2d38fca84c3059c67f819b04c2310cad68cff02ce066c1308c43272e313452a8bf50b4e4c2c81b88390aa6178c62442619a9256920cdc167033609845708c49091656c441b8fd902ce066c1308c490d5e1fac9888c4c84c30984ad285df0ea20e747e7846f15d22aec245865d20e61c2440988bc88df0e742ef86cd08de0e747e7837f293e0af419c8b8688df1af41ce8fcf06fe177c2b693110af60af419c8019170e509a0cdc16703362b8452a84a12b6220dc7ec856d0b924bfc5fa8a7f1759066ead281670336098605680e115ce2bac2d184950aa61c2c2888fca8337066c50285c90942169c97d85e7159a20dc5d68fd90a221faa0cdc37f033635f41308bad08de169c93f8a4f10720af419c834f206e49847518a651ca6297a237cd7d08de2eb42ef84851ca61d42242c839206e20dc7ec870b24de0d3c751905d18d90986130819b06fe29041dd85a724fe0de441c82bd067240dc9308eff039629948668a5e84c3066c1bf846f106e20e47ec903704c2169c9858bff057a0ce49379261069e300c30981ca84c320dc41c8fd9206e4c2c5fe8bff11563a8a0cdc37f033617741ce856d04c229042d385c906f2179415e8839279240dc8638ea314bd09862ee839d04c2166486342618ada066c2e485a725fe17945fe88370942204c4c38fd90e1252a20b6c6092979059e24285450b8e059cad6939702da1ad464986b504c105b61ca8c0b1bca32420b3c5c7090a15141ca93970b0e0e742ef81670702414406083b506461d4488a90452b6e1b9c04991b9022e047484b80cf08f610843558c9d0aa632f20b3c5c70b0e12142a288030b924e5c91c88830f96122c2d38a3b02ce154c6074167873a177c88b80cf22ea059c0b681f12bbe06bc08b480397ca302a130c261178115162e385c90a8a02b40708af527ae2bec57b85a3100d15161ca85c9090a171c2c3898307020e741da85df0182151491c86b5110a1d4488a90452b6e024c08b811d019e11ec918880310c62f2c21085dd218d15161ca854515ed260e5c4898313dd2e262e48e9f019e2e2491c86b5110622143e5848b222e200c646c56d159d27be1ca8af7193a1ac42d389ee9713302c35882611ff112162e38cff0b4e2524442880d18fa) (ReplayFast.packedGroup 6 0x20e481b931d009a0e440258579096a433c19183250e121a9c9758aca809b169c2e485e5107240dc98e8fe90046422458640238b92013462195a50b4e0dd42f28839206e4c7444c95a1005604c401186050b924bfc1c185c509422b4c32d80050bbe53d465e45c58b4e00145d682cf0f1223843578b18804717242f28837214616f40028295138a27fc01183bb096e1774992859d27b6283c252c0cf084249f2167c3830b95013602685a7000a17242f28839108640dc3f48375263a2264ad094c3014a310c2e2893108ca0b3c9d18679075e2b6484a864e809b17240268bad1886169c2f28839206e4c74ad094c312624bfc56c404da42e17242528c4313c601345088b0725fe2b642f4c383000a172e133950f2a3d129662180e1015a177c2bd878912e90ad68008ca084eb266455c426d8ef22bda0f7c4a515ed056e15a8b1680cf4cdc50740238e16283c9ed8023248500162e48067000a07bc621815b26222baa0f7c0051886169c13a419b8d5e3152002c0050b92019e0ad938f00cd001646b819b188609b42e585c9129221fc4429037101a169c0ad801f00ce179c2f2847b0a8e5684096800503de218a2e5c3950b4e283c35a93db21a109b60ad806718861af413645c5a9862cb2136c949110a2034162815504da1ac473e8df309161712136c47b0bd1066e0ad806703361724136419b98862c142d386d71601056e621819b0b96056c9fc8aa68b9727c40cd83951886169c4018ab0833722340ad85cb271e2234621819a911b22342d383931e29223680585a71886234c43ec49b161d132e1c2833d0996050c15e91a9289a2702402c5a71f7233023ecc5a518863ee458745e9979617a23c7cc43154902b662180ac8f17252c607875d19391d9e2458ca08e73290c4fc8a748e57310c56f92fd164d1a4e13383810d264252366cfb919e90c3648980d501a22e9215fc30d057d1a2e4a58a068c27192418e45fb947e21322f0c05f030d171609a813f1641168e1ae95968b1b0cbc0d1404d895e154c0264545826a29720eed0bf009e01a40ee44e7932e42fc24ac069022d11fe2c68470883b1a6c8e243bf9886032c4a585a715762bda065c41d019509d6281876684c3030434d838920ad032e2a982610b4e032a130c5531886485c58285a71279032e62180cb0e1609845068b2684c31c2c1c185c5003e310ca8782610a2228343a28ac5110219741968eca84c303ac27340cb8b8a310c23d85e1106e20e47ec8fe91292032c1c0838315be1cac3f540cb8fd61a9c4e992db1f660c1413a40518bf62aaa00fc05104c2007c2e58c43015a038406586cd0b464e4c24a8837107a4dd47f08fd910a62b6c9b88805043e2b1a130cc430fb20efc00f8c4301c209821dfc01f0b4633fa065c545003d014606580e1188601444a58af5015a485c58d42f9a66e2bda028c5a3003e0e5c621894b015a03844a8801f072e0142136c36b0b4109865508ae68197007c62180e11606168c309878b04c1007e62180e1003e2abc0568ab50b8a4e4c41c883721463f6424a85a304d9007e17c80cb1886038400f873905f3310c07085a705f21a2c55542f99886169c4a580e10f1e0be45788af5092a0bc456783c10d4e55ea17cc0eb1886038417c8b030c26171444683bf161a003c56842f9988602b407082f908fe21f4366447f98860be407089431886169c05680e12b4620e481b938b08fd0be662183c10d4e24e417c478f81c2310c3c78b0312fa2b8a3ecc0ad01c22bac4be86cc8f1f310c2d380e11a3a1444abd447fa42e2b6a17cc5a701c255ec17c847f13b22c7a17cc9d9164d09b62528ab08197177c3a8839b0bbe577c075800f07060be413680ca8e73310c0708d1d0e72169c0708d1d015a0e0c3ec86b10f1e252444188532086543c563478f8b4e1e3a3ecc0ad01c22bac3b3cae9117a295a39cc5a7015a038445187670f1e2c8c39c8b308f1f154c1ca80ad01c2228c2f088371fb228ec8d187488ecf02b40708aef113a2baa00fc01f00ce2aa236cc1c1038601f4093451384ce0e7c007953701ca03a409388a8896b0dd441c8ffd108511b62de84fb03d213da058c46d11a9029e630900b19b501462d38a4f06de172419495112b2610d45b6956512361f7c05380b1026201448b781eb0f1d11b623680dd01b21f643b385130db212d26b7c3712509050e19e81428c2702b4309445d8b761172106c5cd04190bbe19782ee9acb0e7c973401986fe0062127c365049d001600480048f131e2400b46cd815a1b322c3c3490b0d35262e792e09317151c4c54d1da7ae005a66ecbcb19b9313e0ad8c4e803f0b1400f40bb817635ba070c18901c12656281921e86070c0c4ca47ab870a1eaa186c36506190016006800484571abc1154cff892a09822a2c5a70a892e1e70d8b87023d33ee81e8c86997b199c2558e7899270e64aef4c438bbe1d44af395a4983f44ac88d92c71c1e550a601d0f7194909862e5855304c12ffe3578a9296cb1ac45b24bfd9d423c225c3cb8710d90b5619681f905a92fd6a68886c97cb05dc80a491b8b92246a109c21f04252f5e95187de9783102c6bb4b5f872e23ea4f5c48b181505a60b48b5e816b3fcc35380b48daf0e5471841cb9fc23f6436b411f8b96169c2f289eb015f20dc7f094a1107240dc2d3837903965664057811f138b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bac3788bce81c332bc628859f1959035e5a5898116e5032e5b98b7716e20e441e585a910f502c68b584fd0b2e11342fc40af8d5e2e5a056c391103501c600280d301a231c2033c5d1215501362e686b301aa123c48a88e50d9e0a7482186d104c611e4356861d0d1a016c425821a805b035466040238d62066a00fc17110ba217c7ec902d25721d22002c94b000a00b4033804d015a51040388023003e1e2a056c8e325b5007e038837d004600b40338005009a51042d3801f0196119433c8685064a035a026c067005a001402694410b4e008c058404d80e20df40268067005a0014065927f08ca20dc3428fd9015a53641e04071805a019c00294410b4e008c0388ca90ece2b346504071800a00b403380af25b60574a20807101d6169c00f8c43004609841c18fb30646035c1bc80e11f7220e441d90370f2a0734052811700de218c0d240e1804626ec64e40d7981627ac5668c0e815f169c01180af0866320a057c067005a0014a2080710b4e008c0578555016322bc64040af8b920014016801f04c202b42d380230bca210c3f4886518fa2aec64040ad8b4e008c24b8c0480e3019c0168c43004600141df944115f5019e01180670b4e2dd43578fb9107a214c1de8b7080cf01c40338005015a0a842e4897b06fa169c01680fd0046001414a88e70c1a04cc0979327016220dc43685e51c3615ac60340ad80e215b405685a7005a03f4011811f20c502b62d39337005a007c011800504c23282038cc4300462aa462180230b4e0be2033c0230b4e013403387c516dd019e2d3802313ae2e22026c0231886169c1368af0805b019c0268071078a172462185a5005a008c25093a10bce1bd45678c09107220f433c90371fd21fdca219327202604b405286e7293a0f245a4856b083d019e02680711886019c5d680ef096901c66218067009a1cc4011868b0e722eb42aa84b480cf01c4026c023000a169cad28c430b92019c53a8aff09421ea42f38c13107a2eb49ba87830aaa2df40268ca121d6283406787090cca3f5c5e740678b92310c0118067015a02bc3d48c8c815f310cad2838300ce02b42e485a70046001414a92ff0bca2b3c41e883b09421e0c3e088530f2a1dac00094f5175d02b603395a50706172462185a7000a2eb4056869b0aa61c2c82b85e51d7a029474b40ad8b4e008c07095a315ea20e405580ac80cf569401685bd0b92310c2d38023000a1a2c070856d0bca0b3c41b80672146287c06b80af096e4c942ee859d091a129453640d780461c2c5068a6c815b40dc4628a4e805b008c00285c9005a1cc42d2813b026229bc06b8c03094202b4606413b805a16942e480230bca20e481b9443027612d4621893125fe30344bd8ace827700b42d285c90bca20e47f490130046123409d87311166240209dc02d00461df4533402d8b92008c016813114de1ea46068553175904c601185610a92310c5d6868b0f522b3a06bca6f116631fa016c5a70b92008c00285e5106e20e47ec9037005a0384ad28131059e169c2e485e5107240dc41b8fd9004604ec97f8c0d01ae302a09dca431dfe29ba098cca51942035e1e38ea2815f0eec97f8c0e80cf008c0028295015e290a016cc430b4e17242f2883721463f6441c802315fe1a2c25087a911662b3c5788bad0bd207bc57a40238276169c033801f0046151c00281310aaa15ac98e8135206e4f4c41c86e7005a16ec06b84b709f613dc020817b0b92179c473834e81af4c7481b88390b4e3ee466c402d827604c4011806724964c7481b883902b6493c3d1887924b619e409a801f005a00144029441064a239c06b415ba63a40dc41c85552496169c36641318276169c033801f005a008c2a381310b76056c25b84d910721f642e4896282b7007c62180051146056c2a8849b130a1bd43be8adb0cf20c944f7415b988603f40028b130196261c0ad8b8716020a8456941318276492c0338c431642310c2e485a7003e0014245875d0ef21bd456c8131160d04ee033802d004615b42d38c43000a2c5c2a88b31164e4cdca208ab8826319e419240ef8aa215542d385c9000a22cc2508b01015b4ee42f34067805a008c621856d0aa615a45d680670dda55dc8138ad280cf1cac50b402d804615b4011802d003e169c00282611886019ca2085c9015a332c2d38c4301fa001414a80af266e21f42f340ad93061e3a033cc4310c6008a016cc432b4a00141cd80230aa62eb4217856d0b922eb409884b7015a16fc2d38547000a019c2ee859d27b6109c21485e7107240dcad0812d13a213ec1e8802d103a03bc0a5898d0ca2498a033c5c9175a169c0338ccb0f4a4f6c97d8ad680cf019c4ff413187761ea4ab040ad81c202b43c483bb25f62b6a065c555077d008e6cb8023003e16fc002829501fa17242d383750bca20dc41c90371132530cad0813b026202c4052931d107a214c05c8c430bbe15e406580eb2882257c59492db022e165c2bf89b1035515e66218ab1155a1abc1de40b19fb23f841cb934929423fcc9b581eb01610c960609094809715ec6f740238046012c6218324896b00145d683810ff24df2192c5a7064a169c002839f0b92179441b88391fb240dc98e8899142e029405480ab15be2c7c5d686930fd608943ed43258b921dc2026c38113be463a025c0050046172462185a70bca) (ReplayFast.packedGroup 6 0x121c32d8fcd1f3e313480386ed1f4d1b5638586f520ba318443f8fe9207a3f3462245cd98e631bc62e865b0b9a40f468745cd8e161c6a0adc1cb073a07743a78f3b019e5734923921503a2005c36a85cd02b631bc62e870b24ba156c32d871b90e61dac39386ed1a1d17362e68c6712b2497424084230ba649e22e6c6bd0ab6173438d8c5b12ae1a0c240837d1fa61faa38dc3df0d5e1bd42fb8f848dab31cc6308c770e161c6c63541efa62215f20e5d24703964c4490a83910daa2bac57481ef15c91b561c883350daa52b444387e926f11b5663786d518b9072e90a8c512622316438581cb18a6315438dc6af101641720e5d21518a24c4462c84a30d7a008c62a81cb03de0e2c0ee46f58d5e1af402781ca8db3514400b43b78d060eda36bc38f1fcd0dce2e7870b0ab60dca36ac65b1bfd1b469078d488d9b3e5c4228f9a83df1c2c0f746b58bae0e5ca1d81d48d671bb43758c0c84fb1b3c1aa827c8d5b3fac92d46ab9bd2348c34cd4b529811a362fe94888d171a143418bf88ceb389c797818d1c0d17ae85a85ea8ccb1d645a886851739193e9ee874f0b4e1a1c252461d8d0a3fac80f46178b760d5c98185ca8c1f15342bc460da0160ef21dbc37d24ba0edc9f8886d00563f840f581d5153e075a302c40b07f23b02022c0c700420a3430b80448bd30d74a17422780fa021c11345e7870e4e9c1d085db0b720af430786070ce219d43889589293e167441884c10636237c00a833b044d1176251845c800b0014a83417f800a05fa00bc005002d0b4600282d08bcb0014a9345df800a30b22eec005156d172e0028adc8b93001453145c5800a2daa2ddc00515d916a60028cf28b4f001454745a5800a2a6a2bdc005174d15e60028b2a8adb0014664456b800a34022b4c00516f515860028a2c8abf001465f4555800a32d22a9c005182115460028c968a9300145394517800a2bf2289c0051945141e0028ca689f7001465544f7800a2cba26cc005166512d60028b14894b001452844a1800a310224dc00516b1125e0028c34891b0014564448b800a2f3223ec005178511960028bb888b300145a24433800a2fca217c00517d5107e0028be0878f001451e43c5800a2f721e0c00519f90efe0028be6877b001454b436b800a28521abc00516490d3e0028ba2864b001464f42f9800a338a14ec00519a509de0028a8684db0014612426386f2370211fc3970bae241443f87a726d607543848698824f33a40ac40b18b6a15dc4f28127016108c6a2c900e841b053437d84fa83df1abc1ef8557090e0692072c0e5122e21120e7d08102ee45e2095c155025615f20e6c2672a62415a0e5c3df090e3dea0d5c3970d5e1c2c0d2c5cd0e9a220444190990eda11fc28b419b9a8640c20b8c9a30ccd056e6319215172904ce251816911a21b642cb817306ad047e043811529bd035e2db87f28197001406580d702fe329ca758d0281af491c06581330722035c194815b023e2e820adc32906da0ebc9c887df0fc23f8481b94c302b6066c67685d712b61f44a50934909461c24353815d019e33d443881cb02e1066e2bb83af0fca1f043ef895b1fc24d2406794a102ba0db42eb87d10d4e1c24139826f10e2085408f86d5104a08fa0adcfd912b23fca06bd0031939032e00280cb02fe1d52065d247242e04cc1b6827302b60e442e7926f01ae525c43f888116fa0c8c1999037102e42642dc8b37010e066c5bb85ad1a9209dc0ae8421037a04b406581cf128e128c052928c83370db4a4b8333166e0e44937888121321c2c2bb826f16ea05741068b7082b70e3c5eb947681af16cc398818907221c2c2e7926f20f221fc44290371fd21d6c3d6901324b6056c37381310cf2035c2bb85b513ca029445b80b082f737ac4478e4e826704cc3a9415b86fa16cc1c8815a82e301b422c415b8d56490209dc55727ed04ce0998005027605fc0b88577251e491c0bd8b79193a325426a815b189905ee002817f02e215dc947815b0d7a173c1b7817b0b4231220bdc39124de21fc2e786af02f62d7462391350b62108c2838e8482f70e4493788850f5a220c42990db02f505c6002817f248e05c45bc836f0bae1684626819b161622820b8c00502fe491c0b8417b96ba2dcc5b886b1092650aa0b8c17104c21c2c1c881a502f62dd20d2d07b248105ee2e78b7725be2dca0b8c39124de220484c85cf0e1605c46258c4916ba12bc2a685ad04ee4904235851682e30dbc4fb415b800a05fc2bb816902e104ee09d836b0652485c0bd85d702b6066e1d7955b0fbd05ee194836b20922e820b8c00f213a0204289415b92b21f4209dc005248e05fa099c133181e0e4438585cf24de220484c813b181a12bc2a6851718160f7c603413b800a0e4493788850f5a220c3b6817f0b7215dc60586af02763024251910316964d2406781690abd04ee605847d180d04ce09d815b101e04ca0adc00502fe128c2bb95e10b860dac1949217206630ca09dc00502fe491c1c8813b16ae1c2c937832911021dac4788b4e827703f409d8329242e30cc26a8b688277485c6154133a42e30e2098c13116ee1bac5be41318dda2752097c12f13e61c6c7a0871d1f6904be37388290e363ec43918f42823f41fc44387e9048503be5cd898b01de08c42058f6081df105caba40eb81d62fb43768bc881d7)) (q (ReplayFast.packedGroup 6 0x4ec1338acf056208e209dc0b301620c1c1cd88ab055502c637a839b0e9e485405987091f9a463c1da835d06d20d7c425813b03a6073c1c68c1326d621fc7f492cb2026496c60486e70d6619e405c80b0871b1c249b588410719073e9c281cf25810e363848bcf0cba32848398487191d04ee7e686f5231e1d3c90a80b30e1204ec0e9cb7d1696407c4368fd920ba2dd209dcfcd0dea463c3a780b30e12074c57f813b159d074e7e686f507360ed41af8369231e1d3c0e982b12a2a0b663cc886d27163a8c80f8c99071a3292158cc13047e4a9460641d39f9a463c0e98239a8ca303a0e9cfcd0dea0e6c1da835f0e9e02cc38494290472074c0678845056108e66548685047104ee4bf901e81b7036c197832d0919036e24583370a2d02ce09d817f100e02cc1a084d9067e10cc7e6839b01b612841c0886281b710cc27d832304e607e416c80db0ad616a460f953c90fb1c2c654420b841632a2433c20b187d085e3518b7d042e2d6a431c9df20ea41ac82c90e529a608d242fc6a502aa04c4704413b81660cfc3a7813b0566217a430c135026e329242fc0b3067e1e6e3338e468567196c968413b9f9a02cc19f8341056604ec90586671c8e1c0632d865d178d177e78786c51e2104ee00b84a32266485419185df157a2aa457d870b254222043b5813b15e5177e00b84a3226616cc1be92150bbe1c045918397207a4aec43647018dda40d22efd13321c62ad22a6c5b902fd0c6e9f7901285671cc43a880b31f9a1cc435282a50bee346429342a5a42a3f3439886a5068205542d9833f06460a941598fcd063621b443b8fd91f7e153445a8b768a9b22d47f88c9a863740f480f8b7705423032159d21515662be484488d916410a9690a86eb245221b44398fd90ed60a9400b85b70566197439785470a9a17e42ec8ab51fe22c8a159caa31fe22b12152c6eb026e37e210bc66519f1082e1cb830a83e7082c707803502390766456808e81670a940f98fb306be4874067839f06ba0c6c0ae821707060da48c782411f9a0acc059901b03b102ce0598279967e4b0c5a940b38d5e02cc22c849b172e1a149638f1681671abc0598b350cba1bb41968f3f29963d12059c6af0d0a407c059886d10ea3f643e3907f06aa09e459e84a30dda1fac5a1817722662a8c3338b3b0d4a0cbc32d8f4085670cac35782b3168e0cb476c432b986e1f5c5f442a583e63ecc1af921d019e0e7c1ae831b02ba085c1c18fcd054a2df41598ca0854b3f340f98fb306be085c8c78d65044a09041528b3716962dd4357865d0d0a3c448ce8f16854b3f340f98fb306be4874067839f06ba0c6c0ae918f054a302c159c2b31fe10a960f98fb306be4874067839f06ba407c4368fe11fb2387211ccbf524b508de34284fa83e70a94425839f1f9a3ecc1ae838307020c6418d821f05521e4411b80b9047207cc38085df10be0cac27d85530d0a3924715908723b90cae195879a90bf145ca9e85ca8bbf10cc245920b091907ce0f98ce91026045a11cc4a30236046401881f3011d08de7e6839f1f660d7418c82a90702087c3c8838306d21a9c35182370bbe217c835823890bf3ecc1ae838307020e7c11b921506361994353815d2269177e1cf8319043e177c42ec8432b6a2f8a421c6850d062ed22efd215073e0c6410f85df17761e2c59a45dfa42a0e7c18c821f0bbe2d1c59e80b3167d177e7f9887f0ffe3fa492d843f97c610fc5f44237873e3ecc1ae8319043e0e041c18237108508e676b8ea504723c3a11bcfcd073e3ecc1ae831905520e0410f83830d460c6c33387910bbe08dc76b83371db606c400b484b873e49ca421c43308ca1d8c20f42a5854a462a41ec3af253a1f7a41dc2730152291a41cc829139120de31d9150906333543438c269053243c0208fec904b02ac523481d950a3344a5f8cde90370f4c69b913a90231a940aa893121e237f23c3c57105260c3c9314695826e144a347c6950d1d1856055841e84fb09f495943b786761e1a059c5b301661852116c22d24b5064e1be8193076d203637d84ec8d7f1afc5b4480b8cba219c5db47378d623fd489a8fdd0e6e21fa1dbc5d70b621a0c1be89fd076d20163588ae890071fe41fe8d868f5f0cd43d747f98fee157420983fb1ae5157620b84150ab91fde5f78d470832100c7bb47f38b2646ea3f2c33516722ef48058bd489db0e1447b40cd89da03323edd13307b1120e2418f2a8f1f44f482242058f1e229c408959a8327175caaa414f870a08140a7418f8326063c0c581991c29063e695818f1a2d1856341861524b91f662d589ec8f8b0dc481d47c18c6613ba3d4c6b10d5e318a3d2c637294a1df23c7c8a70f1e102c1f98d728f1f359c1ff8f4c8f1716cc94447898612149a3bed28b07aa4034700463191d64b72215c269016e028c21586308ef301f40408115022622544094771919a005a3b3c33300750ee6af583b88da31b44937450f8a9a12bc4b6403b872200ea0d1c1a30b06143a3aecfc507751d6e98883ba8eb3156c4304373865e0dca3a6d3d90e9a3bbc20c8ef08e9b100c2028f068e73121c2498cb88e5749bc66145cd8b9a1bd238dd1210bf11bd60bf87508dab336c66c94cd190d17360ad86b1242a42320e5c03d0239056e98881cb242a1af43a795cd02b6128c06b85470b9a1b5463b8c5f12b2) (ReplayFast.packedGroup 6 0x339ca3b90030fbe3f6493783a905e216dc2518b8d19b2176496e9395161e12dc1c642f185e2400c66743a985e2400c667839128ee1f7c7ec926f2006339c2db84a319b24b742b88b0f071b472c66b436d8fbe3f6483f8a8286d74cb4a88836d180d0da62eb83971fc23f64a50874925420574384853f00f50d9e3b182f886b3318465b805915110d4e43f87a721750d462db95cd073a00440d680cd212a166422f434f86de0eb43ef8fe127ea321a195d3fb06170dbc7e48cce8343153c09b81a11d450c1e85f8013002a0d4a164c18f002d0aee0ca8016854b0a9428b813f0af10a9609a869484cb20ec9994163854a41f474941618c6e55a2033c0c90d4620946cf4007999a16cc2e8838f06e21b5c46383ad0f8a42bc39a87df0fc219ec7f081eb206e0754993816302c2025401580070b1e1d943b0806701a6099421283590f861b6c16482ba86073f245c642fd8ae23ef2171c3d72bb60f5216cc2232886323a158c11b1a660602155d2150de90a961ee8e9307ea1004771423988660cb427d41f1870223d20c0c75704720a942e48fcd0a920aac1dd85610ea253bc1e3865d03020dac09a81f1094a54f48fe8cf083031524a7783c70cba0cb43a8834129a21e64a6185a5096e15cc0c0826705f62b5488a85b10b4d06061e381810a910aae2b0839903da16943a894ef25421c2ca3283830b7a0f1c440888524820dac196865d0ed61eb406783410e5a1ca4a50850b0dce057415587428303060425242ab8a060ef42b386af09064cd479442a5847218342b0423984721d5a13cc37f099908e61ce8239140a0daa11ccfcd0a920cbc11c83bd20ba22043b593110776156c396865d039e0f1a11cc70b0eb508d62d9827f0e6d08961be91b5075101c603885c501aa0d3a050c0a106cd085e1d280ca83e7348434c8de681130cfc1a080fd262203c43858e4f06120c1c059917522c208d404490e483e31d3c0c483830cba07cc0f88743042e16f40aa8e9b0a2507c634b865d03e61d3c0c480db02fe08943a7817f0d2e07c42b086791c8e0b8c8cf91d311821722112c65d00e634847238e3d1c9a46448b0947e842f0e0c0c487430b7a22420f9c74f02fe0e0c39d818901b607cc12791cd00e60d8c6908e471c7a024c8b18955051907ce1e3865d239a099c2e486b1118507c60bf83892a1e0f1c1cc83b50a920cbc98880f10e160c2c727839505fa25342e441d3826a02a46f391871b31073e9f1950e839b0cfc9c2419f87424e9c0f0817906a105a62ea83ec816302c400b41339cfa39c41ff8d308257345c70983ff1c2104463fb87f90aba200c6b840b981724b240f88d7b004103967488f1d0d8a3c12059c60126bd02c60aa8196815f05b48a5405981621bd41cd874f242a02cc3848fcd0256016425180e502220c1c17e820b019e089446081f3026649045a380af174904ce9208b5a8223016407286f5094602e409580b10e9e485405987091f9a463c195905d10fe220440b876b02222d6c5dd865d065a295439686f10a8e30ec899813310ce2b7a088c7d702d204445654169894616dc4f492dd02d22fc42e08bec80b30e6c37a8059076a0d7c1ae918f025602c43a7921501661c240888017039e067c5a3885d17764dac43f87ff087d067e7e6839b0dea1d3c058812b00b2463c0598709242a044400b83b506ba0d7c0e7865d065a06045ad8c2f0bae0e5c9b585b110fe2204441876b0eda214c396854706561abc2118481126a1f0c23886cb019e12b41ee8505033e0aac2ec9108830307e47164111865e38f202cc12b01621bd43a7921501661c2419f8341002e01645a38be306ea04d42d8818080b304ac1a0801701660c1c19f80b107361bd43a787091f9a0dd409a805926d6060443f9241283a16c481b80cf0d4630bc0e387912961016632e833f0dea1d3c90a8fcd02221a8c10b866500b23c3a088c34101660c1c19f86f507361d3c90a8fcd070241d487581cd108a41ac088913310bd06069b5813ba97621fa095c0b10dda1bd43a780b31f9a04ec25180e502560c1c17e8225118208e40e9864502da1a340c042398dea02c4376813b0256128c89982a4844b0e6c325905921020ecc869420b85563584157412b87361bd41da835f231e0394251874f016604ac42282ad044a074e8a587110c02240c33181819dfa3c4c3638f1a82570e6c37a83b506be212c1ae918f094616dc05c80b1242a02cc3848fcd25ba1764899929f025600840f8811d0232033c0c0867921be21b47f08fd91c3a082a072c0b30736039209dc39b016604ec072c21f067e543c8ae835f1a364b0407290590f6a368209dc0b30736074c1c08267231e0c1c156813b20b20c0a0e9c0b10dda1bd490a80b30e12074c196884321be21b47ec823883a71bd40598709242a02c40e98239a6d6082e82e827883a71bb41bb887f11023fa43b592cb0e66495c5da413b87360ab4254917881633f3409d86f5242a02c41a08aa906460e6c3a78b7d01661c2419f8b3705fa0c1c1d981d3169641d482c90810c96434a0e9c65d06fa484c5bb901f0d0a21cc356876b08f61cb4899855b16f104ee05980b106821bd43a787091f9a04ec9b5887f1fd2074c80f8afe83a702cc3848fcd0dea1d3c058833f02764dac43f8fe91fb20de4191901f05b2082c5e7413b81620d0437a874f1f9a))) (q (q (ReplayFast.packedGroup 6 0x1d3c08585cd0296176c7de81ef073a0dfc1a291bd0b320af426e414b9512052c58b410b84da053c3a7839d0022019c00b810b19aa16c491b8c8f1f9e2f7c15986670b9a04b4544410b80ce005c136874f002222d499380a503ee0994076810b14d22a0411d925d28e22962085c011029e019c00b88b5073a511c6428fcf02162f620fbc5cd029d07be136814f0bb6004403381f703de4e24111857d1f7a3344a2385cd1509088e988814e83df09b40a785db00ce005c0f78fbc83ef07dc136814f0e9e0e747e782b30f3507de136874f00ce1a94111815505a1053e136874f046a0044136814f06ea22d491b94c3026a0cbc2d88cdf038e3354052829b04c6309c1c0829718c20e6c1339095051207dc14282b705a61f543cb82f90d2617648598786852f0a6ca0f8296853708d4008814f116a48dc2d88cd52986337c1978135052e09b405683590726081ca3a8ce0829f053c14b801104da019c16c8c8f05b629a402c8c45190e037c14d42db829e0044647806705b20a5c1368c8701a60a6e920870b047e322a11ac29700ce08d4505806720022c3a11ac067119e09b407e805915ca08d43a78b16829f0a5c0a780670536118458b429b852e053c14d801107320ce4230905b19be3bfc613429b852e0ce41cc846104da1d3c16d829b19a90b6e136874f00224e2c82d8c26853709b43a78067162e51941038ce0852f053c5c98067155a004445a8b7106fe4c9c052829716c20e6c02c8a2327422d3ca4c8267212a0b6c144429780ce2ab4008814f172622d45b8837f07320ce4a87905b16760a6c5a740118022053e3a7826c80230bc43cc8fd90022053c185829716e22e3483f851924890a5e17e82f10f323f8481b826d106a08fc14b8c8a8617004417e82f1206e053c9528b8f052e32220a7c01105e240dc64782971725004698885cd0f32207c13680a72b9a05746a480110b6a16dc40e401184da1e6417882fd014e1c2cae6815d0ab6207c2e7851b095a393c18a830901663f64a0d81790656176c1ce94371e761e8c43c91030b3a0c2c04f8021029e166421383d1231e1a7c22d8011278e22c413c80ae829f176c1ce94372b9a05e479d809f0042276c6228c61029e1a2c92d432b84da1734977430b80ce07ba181c5cd094d0bf617887a310f209b40338017162e2bcc17e85db1f7a173480f901324b62b4c373867906a227d217ec37d00ce1e8c43c87991fb209b4556922b16223fc4950823f19b10bc6178826d0f3a1e54a62874f05f309b40338b1719c2156c369815d02be57345c942f18f4621e43cc8fd904da1d3c81e931117263fc466d42d1923e37d214ec0ab0ddd09dea8b952284db09b437a827684db019c25a82d104da482c17c426d870603f403384b52a1e0f14085c09120d1029e2e680ec80cf029c136874f248e042c033829d2b5a309a14ec29d2b5a2d3a14ec397297e064a085c9ab19aa2e2c1dc84611909019e139810b0ec6019c902805918c109b6053829d2b5a09b4af38366814f57a41a085b70e9e042492392dd05e203f402c80a718be26e45c8823519c1029e922870b24de393c43f80b320de1b0417e80a717250bf67f4901312ae509472c42f18b6e042496e92470e9e0d041cc80f10e16393c059906f20460bc451193a1169e415459d865d231e2d84360943885e31c2c23083972bd6490453480d30da9081e2ec82fc839343cc63c414b97be199c159812d812201cc696410b90621a0c3428c208187123c1f040ad815a0e44061814b02160dbc1d687e1206e1f7c7ec8fc903a2339c2db812d208a1b9c08483331016151c881410b86de02b41c883ad0fbe3f643f08fc919b6052c0858ce7074a16cc1b281c900f6506c62e924721e62c3ca9c8c868393339c48287d919ad052e085814b06de413a0a5c0ad07220dbc7e483ad0fbe1f8481b83030656052c66b938303920bc4879834e8297042c67383a506d1030e056810b0722030c1b68bb681870e449ff830a815b02b48298bda815b0e4410380ad06a61f7c3f08fd9206e41fc061812d86de042c1c88ce7074a2e345418c2327064bdc0548cd70b06071c3a4812d0e12052c1b5c70b00f5052e2ed90c7096e15c429f8429215a0f440a543658722336c63a8c228187030c1c883530fbe3f6483f87e11fd240dc66d93272886496c80980a5025a19e4373939d19f5030e1c883530fbe3f6483f87e1206e02b408583a507121a6c937807b06ca00240618201218644449928b8c86cb339c084869b07122e341b28cd70efa16b4ab8845a86cb17648228389218e25bc3798429084e00940a5870f0a7d0d4e1b7945e815b0dbc056832b8bae16847e48c5c85e33f246114207840e042c1d282f1002e3f1403d832b2622288a195c20705e2005c9bc87e1206e0caa178c10b0722339c9238a2327fe2e2a103c10b0bae02b45b18a5911d2316a056d51d0bae0e441cf841b043e02b41b587df1fc23f64a7c81d526d60d94a0940ad86460ca40568c06821703f4178810b06a6081c1c68c210d7e0ccc1948bb30836301a1c6c207102a0d4a103c36f06a6175c2d0810b05e203f462d8bf70d7e0c8c199833506522efc00b8c45010e0af40ff8451040e30f21a9c5cd06070dbc181410b86de3f24178836f0b9a308c5c685d70b423174130955b21e60d4c66d87df0216321a178c5cd0722) (ReplayFast.packedGroup 6 0x2562023c223083a05fc2a68389046e082411c804702964d8c07d806902ae1d0c34885ef085a04742ce82832a6e1b9426092dd002e054c0a0801082af15341118237029603ec034810b04424d149b1841d03fe042c00886672526161c0ab8017028325140958141031634a2023c047029702dc08e4047846e08e4104936301f64d1402380690296088c085822f04964cf4333424b82a60edc333422f8a9a088c085822103ff4c34330414b8a9a088c085822106c210740bf838904e61d3c3a185ef023a1cfc14381ff047655f417a814a83ff094c8b0831c8297042c11d8017069a08a408580110cc2052c4a28639045e124c0ff423b8686199a11cc01b002a03ea11bc17f01c6047405e8618846b02f411a422384460472100c201046b430c104422384460e242a691570e85088e319811d018202f41eb40ef81de004210dc0110cce03ba103c493002108167248e4b0d8a390a0a7c6c91c8505060a0814e83ff38bc31081ff1d7e18146a241ff8052086c8048d6283ef12ec27f41ef90921f041eb41ed8b72512a096c59b097e26fc010408d806a018c906899722d217640f6812d070a07fc046808f02324a7c75680210ef2350c215859b051e0bb439d812e83db17dc2ba89b6825b0fb42fe80350422092c30489970bb2018c8b4920d025a17e40f781f703da17f43048705025d04b62ca85f511d626fc08c816b025907de2da84b70a7e259c27c41ef90d618dc22090c683db0e2401a821103da1cec381828f0a7e27440918d4283db092c09741c99cea00420d1c3df0021041e1cf94e48003512c1928001091e0e5c2b493110a0e1c2c83980d58cb60042000d44b020e0c942e9848f20fe1abc44187cb0eda214c00080d505ae410c026942b10a90006a258757064a41fc44188530f0622043b587bf0f2a123c0d185692622141c2ad8001039e122a083d44b0312041c627944b297e154435880fd064a123c83f80d52566236c918887f0cf2029421090372a660a94a214107a8961d5c083838120ee21fc83f8324820f512c2a993a30f3e1e0c3cc8fd90152072424580732626041ca4a83248393512c2a993a30f323f643ab83250ba61d2c3a486a70e1209020d1d44b20020c920a7cd2507fe39720a5c14f029635ac1ff8f5c829f3df45e08f5082970fcc1fc8d82825b43042e3407980f20042088c1110021042e102801081c319b400840ad87960042053c51f0b12147204ed44b2b5a029c04e8552814f0cb4a2580db289656b4232809d81524a9c1c18379047202749cf81f9046e496a04ec5b309160b2c962903c80cf15bc008c0ad002232bc00880ad014e31e404e806714ee04b460a810b01c2394c3a9412d802202b40338a77091e1abc0538c79013a0de40549067196e527c33c827c8217004405680a7039104269a9952881b3136c4b840c39c861b1c72540a7815a00442aa809d014e151c2bb8571160232cc2e7870b0b1a05740af8eaf16fd029e06186e7013a0044056806714ee15540848cb7014e32bc2e986af091e042c60a8389208a13bc2368cad26d219e406c410b84c61e643cf8fd910a63d1c3a240d98b62108c3e740a7814e0044056813501b22c02084c6ed018700440568555013a029c061857101bb060c992884f1352551200fc32f0ab61c2c2e7801e818700440568cb3014e0364580855b0e16173c0618c7906ea04d4197801e81b302b400892470aa9030e00880ad01b232dc04e86fb1d0e004405680d9196e32cc38585cf0aaa029c2ed809d00ce29dc2a38577160217dc72783a103c205741f883150612163463c86fb1ce6396c73f8e3b066e030a053c0ad0022019c0538b7e81b3036405680110aaa027406e820719650376008901310da3f642d9837d015a019c53b8555206a506c5bf8c51248e2c04813920b0392305206cc0ad0022019c53b93690635027600880ad01ba00440568cb1021632cc25785cf01b22dfc2d6806714ee15549238b01026e07b463c809d182a43cc628908b02124a5c43d8cad26d221fc21888ba8213411434d810908ad027600880ad01b22dfc65880670aaa491c0858cb303da31e41c393a7057a2c042a781370742176c2d68a7704e64bdc3cc879d103e1e546a4945d02ba2f440f2833b270a02742f38270821702b400880d926222dfa06eccb7002202b406c8b7f1962155495292471601036600880ad00ce029e53b9001195d019e056801101fa17340538067196d029e05680110aaa029c58085cd01b216e496e8cb30e16393c5bf8caf247e21143578fdf1cfa119c73840a7802202b42e68b7f014e519465940a7802202b406e8cad014e32ba06ec011015a155406c85cd16fe0e5c657907f201621fc628903704c2305477f91331961029e00880ad0b9a2dfc1cb84d5014e24d206cc011015a17345bf855508f6128c6578cad09aa108c5af80a7886e3144067800f1829019e2d9837d002202b45bf8991195e3fc47ef86af10fe037406c913525121a142c7401184da053c0f78011040e0c0c89940119f9a029c08581f70022019c5798a692746301c4f38667178e1c04096410b8022029ca21826d029e176c0858fbd0a8e019c09a86ed0b9a40f450593a110e62b4c3b58381105e543c56040a784da053c2ed810b1f7a151c3a780a72b9a05740338b170296323c197870b0345052e033826d029e)) (q (ReplayFast.packedGroup 6 0x3654749409382fe00d425180bd002e00e42a680930bb20454089819500be032c041812d016e14ec18783132a6d032e0bf8035094602f400b8039071202640898141002204ac333863c817b05fc01a80390a9a024c2ec83890946044c08a8087010201f4333812d1d4e14f414781af0921024e0bf80350072044c049883f0072017c0bf80350be2045408984a30a9a0e2405e8045115a006c09480b7029502f601c805f02fe00d42f88115094615341c48081016e0a3c39d80bc818f017c0ec40bd80be020405b9377023d02de75381291a85024e0bf803500720e2425181150282004405b8017010e199c049828d05121cec133936f0d7a032c011865b1d19024e0e0854d01261d0c9bb84d0816f00e400881952662196c2b78e80816300d401c811502fe128c2a6838909de0a3c54a90dd1d4d026601b81ee808b017c41f8186807300e402280992162013c91f831c813315341c4817f006a128c02281ff008e07a40714047838a065c00b403982fe00d42fb817f0bb2011401a84a30a9a0e2401c84b708da3a9c11c86fb13c2011c34e873b2399011e008853b20de19b201cc54d02fe00d41c484a31036176400880390036005442b94790bfe181c69f86610cd900e60bf85d90a9a01141c48099262207140e18047007205ac5cc896b022d0266022817f006a128c1c480170162065c0a980bd007e0b0c39d88fe808f05fc2a680350712128c40d804500224c440e281c3007214cc0ac8b990cda1e14333404582fe00d400884a30a9a0e2402287430d221a5c2f885f703ee1674023881b013202dc25e890d041a4c4410881bf0a6605d433680c70cce045c126820113410846008803902b20d2417386670cda0f9c108420d8bee128c04c80b70be2004400b822f02a6088c05e803905120d8c10681e0845f0044106818e816f55bc1174099824a04a411b404782fe00d41c4854d008a17c43a184a30d2207dc2ce85f70d2e050441c84bb0132278427e8047044602dc144422385ce47da05bc0bd02a20cec88f86670a4d011e4f08011029a032c05b95a90572008c32d8046813315341c480450e8605fc01a84a30d2e20e413380990502045c27382231092173411a42238bee038a022c17f006a17c40224039807e08d401c40b7802208ec33640458e7601142a681ff0472088c0bf803509460e2475389e109f21bec00882fb051e0a2c12680b7017a19b412590bf009e005413781508497092c30383e710ae0082125d0bd002a2f940a8423982fe00d4251854d07121a5c31a828b0be23a9a111c54d02fe00d41c484a3103607fc11185d9045e4c34175823901c508be008866107d219b2111c54d02fe00d425180451d4e16740bf803509460e2439d828f051602dc17491e7085901160bf80350946165c2cd804509c2000a022c04503fe038a022c045006a05fc2a683890e761b7c0ff8141094642c4125870323ce08bc111424b896e139411cc04f046f06fc164422f8a9a08844904223a1621b7c2cb834d049e47341b18223060e013c27281be8447166c18885330641011601a817f0a9a0e2439d86df0b2e07fc00884a30df6010c16e82eb05d21be4145836304d209ac74c83b70cce19b418383e710ae0112106c533135d07fe0bf85f7006907de4b0842d013e045a023c6bd1b22182c740403583ee011c01a808702fe199c2a692dd132e08341c482231036004432d86bd1bf63c4424987a883ef011c01a807d010208ba0edd5e3002100d6111817f008e0e2401a814103ee08dc13382fb0fc61cec0ed9219232a19a20edc03503ee08dc13382fb0e7605041c487e302fe44cc1118017008e076c00889970cce27840ff90050c7908de35e81f70cce030a0fbc17f006a44cc11180470712020c008899703de07dc90c86f70e7608dc0b1d33102c508de4cb80112bc63654837824923160a2a0fbc047010601fc0fb822f8e0e08da0fbc047006a08bc0bf86bd04960e24111808303de01fc2a6873b03b607dc06382390511092e0238389051608e66ca80c2845f011c03f8083044615340bf8d43097617bc75341418e9e05fa01ac17f0e9e011c1118017006a05040084035844605fc023854d071215f42ec822f01861af415582670472092c05e8035046a0462125c84b011d08e6041807f046e215c25f9320846f031c84e8118845f05fc2ec8223008e15341c482210cce3654330808300fe181c42b82108187030c7234211818e2682106c223008e15340bf838911a215dc043808100fa165c0f7846d041a13e437b873b0422051438c4223808e05fc947878f083907fe2a683890e86011c11181ff006a2032111c28709d907fe08c87dd0bc5076e0bf85ef09be13a439f896102af027c08c414b8e7e0a3a0a0c56f00de3bec39c8493090e1ebc672413382aa55f4753903082570cc400787e481f715341c4801b09763daa074c21f073e1fd2073d1730235011e023854d044603bc110933b0446011c071c9af0021011e08d804701d2214408e4047844610740bf854d008e15dc2b8804902160884330860701ce019463485db01c6076c08e842d205e031a073c54d0446042c110817f008e1984303841d01ce03ec2ed80e303c204742168361018e13a493b40fb802215dc00b857101f5039e111817f008e004420e8577002e15c407380fb8d7a04cc0958b6502be) (q (ReplayFast.packedGroup 6 0xd2c06582a685eb35b40f48d7885e33d7c7bf82011b0907ee04d81fa85db39e413e8e5e849f35dc0f48d828197097403680ca848f1b8c38841fb888610b201ac035049e04146a540359a9e004476f40279c56009c333822904a2091c0f382ed03f608bc0088ef9006a3acc76e86270c7e477c807860705e23bcc6d3861f005107ee0f382691a7a35346ad83cd0e2a352c6ac862923be403c683860703f63554178c44b22e107ee320805b03f50bb60f38e2b0e8e0bb469e8d4d1aaa016c32081ef1a96477c68381fba3e607ea176c645045e00440ce8edc83cf079c6a7822f1dd9079e106824f1a9900d677b87151df1009e33386471c5608a41288247004e34f48b38d4b005e188c8ea8d0b0cc217fc31286271aaa356401a90fd1aad00d60f3863b00a619ac3dc87bd0dd245b2013c2470022009c8b38eb0804f08a4008824f0c8e019c71591671dbe47546e686610bfe189401a8da521fa009a01ac647201e3ba438a8eeb04d2019c12580350686005c66e8b29088614c447e40358a6e00d41a18016806b00d4ad44027804e1ddc3ba87b30f6e07ec0298f1685d7176486342e9806e0f5c2fe83ec826304c48e9406581ee03d403295cc85cf021c33342dd8dea12aa165c00907b10ae673182b91d0109164cb80490235075e0eb835283eb0da43ef41d78fbe3f64a568c288323396469881911c31035e12681f480a301441cb824520be035a028c37d00a2075c7e48af683af005c1cb85d70182128c16592f303ad0b2e3d38fe124761f7c46540518b660df412281d1002e03040288af1160a471c33c89fc848b005c06084a300b2046406785111fb9035e0078b0d207a492c4368b071fb2035c2b88b092542506c55582ab15c5035e00b800f161a232406b83b9155507c64b490bc826309141238110811b22b451f88ee80330b2c5c2808d16aa279c00c408d85962e142bd808d05d50066173857b00320baa046c2dd274228a200ccb410cba0234559833724162ddc19c80191cad02365a0808d16aa197416e8a290af61d3c5d486850d5a123c5cf408d9682197416e8a290af61d3c0988b67072a02345cf4131a59a04c435281f11e250b761768ba905ba2d5434282cb170a0ba402c8b670d6204c43528f1b22163c6216ec00f05ba2e1402c8b6705e22d0435882e902621a9432e8f1310de3c6a178c00f05ba279c5c242ed8af61d3c17342eb8e9e2ea2174cfcd05cf2e14165c36f05950b765d4837105950b6e333826b034603547bb41ab849606aa16cc1810bb20eec53d85db14420b642a381ab834609ac0d542d9830229ec35785d907761c2c16c826b05ad0b660c085d904960eea16bc5d90be21b320d2c6af03490b4e2ba821685a3199c06a8e4685973f245cf42c98992133a161c36b1c9d0a1615b828485770aec13082711ced0aee730819b1cbd0ae60828e78856f0adc11582711cb90ade73581ff1cc10ace2c988eb241a47c214dc5af1add0a5e14b829b1eba07bc7cc429b841a07a47b342979f0e3d440828f7c851f16d493d428b9eda04147d742898bb21fcc4bc817a850f035474042859dc63bc40f78f0685070d043ab428186821d4a008c40f002109f6208801084e31034008407780ee0042136c489002109ae243801084d3158c0084265893e0042131c40b002109862048010849f1054008424d8ab20042125c557002108e62a58010846b1014008422f88060042115c4010021088e1ff801084230ff4008420d87f60042100c3f9002107fe1fb801083df0fd400841e987e600420ecc419002106be20b80108337104c00841958cbe00420bdc5750c6105ae1c387a482c70e44287415b83da529a0a9c5d90f0d05361c886d08297043c686405380a620da066c1ad0199051e31490e6828b056c37a414183da5622099c9952bc104b61be848482571a6c39f4125932e56a4077411f802226bc278874c820b101c00840fb88f2162c23a40cb8c6e042a05eced11dae1b2476a40b78aca0042058c17b2535026600b857709e1024e02e8936811f267c2ce407580ea0042046c65d045500e698d8010806b110c863401b9dfa177c77e86c70d923c5a007c38902fe153401a84a3028200e408a8113001e265c03183ed0bb2181c42b81ff011a0a342f482890e7609a47538d430036204c2998033020a0d3415d400f83fe003a00dc08300fe0082007c0350072044c0bf883f0072003c0bf80350712128c04c8011003602c400b808f00fe199c05b408f871200d401c800f003602c40498f3d0066045404780bd028e066a05ec17f006a128c1c48039001e006c05880170132024c79e8011298212ec23680bd266202da05ec0b71d3a092418e40b78ade3a4a058c033022a01f40a68145124e350c08f401b82fe00d42f88039001e00cc00d81530072024c007801b01621cec04381b50cce19a200dc035007204540bf84a30a9a0e2400d81251ed5024e01c800f006600d4089811502fe128c2a685d9012602dca558133011d02de019807d035204b429e409382fe00d401c85d90712128c04c8115134a243c07d89b4801f05fc01a84a30282004405e8017012615bc00786bd00463a12049c17f006a128c05e801700720e2404c8113022a0044049856f016d024e0bf803500720e2425180990022058c049400f806a00e4089800e816f004489183630512) (ReplayFast.packedGroup 6 0x15d401a420584d6081c65c83351dca3b5c13182511aa9075e0f0814b021209ac103847b0c5618a431286270d0a075c65c8221040a005a110c08724ca0b4c01a4205866a0e4411241d783ae305a0f0c14b08f618942ff85fd00b21ae4102414b84d6081c1328a8b02121cc43a9826504d61894314847b030216dc4e581090c56189c2fc90590296090c0f091db216239543f341e188f6099422d826b03c20884426824903d201741578a2b1ee1090e3768a6d068a56047e742219f1e1b147c8414b830211ec2fc87310bfa180446892dd26962a4c07687110dd61c2c7c981e91ee5042613582650212052c0c0874f1531052e103814b044205fc2d442218296042413582070e9e33aa0a5c10904d611ec31586290c4a17f422d95b704421d3c3fe9059076e09240a582af286a31ca084c26b04ca04240c0822182fe0f02084c26b040e099423d86290c4a189c2fe835f14f608844e589712332116c2148a99208a05040628a3f021229b401890bd15261bc40f042218c5218943138a910b7208840a08a4914d60ca490b8391048603c43f0890f25ba40dc36c8a8c86bf0ea43a9847b0c52189431385fd09de0d7c82c87fd07620edc043825104d60e5440286c5066a3b5a1dbc3930d8a3b9c1318d56875311ec31486250c4e17f43a984ef06be41643fe83b100460e5677381e91de90e4e1c981e9044635a21c9cf4f04c635d21c6c2750bee0a121c2ce451c86083472040b59fb202d21b8c90b09e60db62fe82b3002642f2176c21305da34941308d2c85db06bc17643679a2a08446884365815a3d5a1b1c20104c63dea1b0cd8b1f2e06bc13182231f5a3d948b38f8485db398c13182ec858f02cc837420f81c2212418541f983f230745d8824b1a7107e610782c71a7206540fc8eab045e34ea163c68717a5083e3438c7a83c307847be8d8304023d72051c33d057a028c163836306be083c0d4945286b33e741318d8e86ab098413e8d7e86a31c2c93792230e4d0d2e39d920086170c2c1a5822b046a36221a5cd7503b23e0a185cd8f1f5608bc7c542e185c236246b482711b1d0b861708f6303b23da2170c27d00223eaa050c0a10b39093e717959d005e358a0f0c1e11ea2088c6b541e184c6093a0bcc5db253e0e84239924703c215f40bc845c85ab08d469442b38bfe0f3c216421385da34a20f6cd2b0456349a0b8d44b0be6512c2db82bb002e16d40b884f107a61d7c4d391c10c661e240c741979a5a0c3c6954171a89609fc0b8833b0ccd05c60f6944b0b6e0aec00b85b50b22164c0cb94ab218247c429d870f062a05c20f6c2bb289616d40f682bd0b22164c159916902fa14ec109946706261c3c38690a129263a64a4842cfa3de269c08e4035806a3b8477d82631aa10aeea25857502ee0cf415981c284ff17d415d82b8842716442c9821284eb017c13a8e6303d239b213ac26104223972109d1070a7504d606a824b0e5903a617083ae818304d400040a783460934053405f9cd2397c0ff8e78809b0c540974039809a005c2db805f2b9a00e4558821315ae1d3c593837d0b6609d450784a300b20304288837b01d24a2213ad41f05422ba2109c039033e084c593901f0b6621dc7df92f700b2283a0cfc511211900e60268039033e017cae682750d0a0df4357827f091e419a13fc78b13fd09d6026819f00be57343a78274833f00e4357819f1fe621fc4418fe90f9645ec1098059203e2bba109c74f0099067e026803900be57340cf874f1571067e80f886d00b23f6491c8aa68073013402f95cd002e16dc01c84a3033e2a943a7805901822ae450e837b20fe226c8bf419f809a005c01c86af0946017cae685b71fe621fc7f481ab15b61d3c02c80c116620dec92d80e98cf245fa01cc04d00be5734074874f01da00e40d589fe8073013402f95cd0e9e03b41c086af20022ae43f5887f11061db401c9077024103a65019001154901367e68517009a03a426c85cb06ae1bb483092390b7601640c080a9202621cc43a87d30f8e0b540e7848c81d301341ab84f7002e512c2df817f0706060424786170e161abc82e90731106195c32e8853091a1b3c33c8743067e084a026c35709ee201c00b84d90d5e1fac44188530eda1f2c0bf818128960b3c2dd83950099017e02f84f706960d5a02fc01700be03a43a780ed0b9a128c02c835081d3067c02c874f01d1067e3a780ec81d303b456d8b3115d617342d9827f1569017e1ac834b141e017c0748ad7033e21b47ec88e328362ba20cfc74f164e0e042d985db1e76422457b88e32906067a074c74f164e407c054874f164e21b443a8fd90f8e1dbc1aa926e80bf0d2c1ac8a0f1112005c02f8d332aa2013c22680e90615017e1ac805e81d32ac4507941f29de2ba202fc05f01160244456833f073a3cec1da948306be03a47eb43598696173402c8fcd0e9e287459394cd15ed0d460608c6902310d3e80080188697092c0d1804f1dde15fc13585f71dd909d613a8a16861702441854331888213ca196c26504d6283a195c48d0a2e005c2e58cef2a790a7620f83bf09160a7437f432599ce157a190d5010759041e19f821f020d0a76908829c863729fc404850d0a12388a187c2711a490c2e33381c8860f349c0f78d24860736bc6dd82711b710bf68268e5b0e3a3a1a17cd05907b10a9e80084968197))))) (q (q (q (ReplayFast.packedGroup 6 0x4b698883bb049e29ac13b8017030204b453c95cd02ba1d3c1b98a90849f04b410dcfcd14f104b60c0812d248e005a096cfc50eb5036e06d83bb025a291410d8a0306de093c52682771436175c4078a4304f61684520427b84ee286c2eb841b104628c4384876684ef491c0c0424f81b60eec0968a450436280c1278977148654443ef8fd90c21093e0968752843704b45228335149607d62e986af06de1f420e3c1f52a2104b609681cf14a504b606d83bb038e4c4450d8461030229349888a1b072e175c2d5812d10da3f643a487090732290c9058a030aea05dc1a08ce9126504b6844812c838f036c1dd81c72622286a10ac5710bb205dc1a095bf227e48340e141c7847e060206dc0db148a071c096cfcd1485036e09680db143504b695688850f5a21fc81b821b14a641e41c8870b0b9e08544498ea90b66075409692408437085452185cf255a21fc44287ad01b6286caae8a031312293425781630b5a51143e1846b1495036e0c0924701b5085657081c78302071c50181cf14a657ac9238a1a839f1d3c0c041c78302071c0e7832f0eb1073e0c086ed038f1d3c52940db9f8a280a044c0ab015230a2025c0670d69007e3ab83a1140a022437a87570302012c3a883830b7a1d0c37380db000203041ba9311003e03c206dc2150ead02263ab875107064a9c0e786f5030209dca2587570096036c0e380a908ca093c039808901821aaa0e3d44b03021d442de873b0cf23664a4080c908aa11248c3844f04360cac8528547000203040788375038e1e643cf879d1fb21f1c3ca876908ca3f0c9374277839e1bd4a258757030209ccad6824f0182445413d8d9904ee379a13dc7570dea0604060944b01b6185403980890d55093e00b91150b95073e0e78756847b0d7413d421d8b9e0e447e392a880971d5c1d08a050095085698880388097512c0aa82a52622012c3d0860f047902867708d411ddd01c60c080f700e2375a047c0a1011d07f6a5686af20e104066d18ed10202372a07ac22f045607bc6908e47232a38fa02ec5b722fd015e333801d0cc1014e7328e8b03fe39ba01ac4530ff5009e01380351f1607a47ce403584c207fc7bc40279ed23d3c1088f58803b00d4314801d004e09248588064805f0b4c6c040278c5600d400e8e2f004e18a431286270bfa08a402b8f311eb23e94762802f23b21ec43db805d07da0bdc6ee905900a501760138035003a189402b8f310c4e3e943158e2f045218a47ac802f23b21ec43db82dc80af41643158035003a38bc01386290c4e17f430d822900ba0fb417b91db049e015c07a81fd00a6377c8e78dbe83fb3aec7638d4500223b0c72a821480a7014c6c08f33043a00447d48e551f2d03d675f8f5b00a6376a02bc7b90f6607f407a87b90f6607f41668f351d7635747998dd91c420044335829900ae3cb472a8f36859b0b3473f405d8c5600d471780270c52189c114830d0f721ecc02e8ede861b00d411482dd9d6a1fbc77642158e2e3b2207ad5c91e4101961108ede80bb00bc76891d91e05007602e801d0302129c2fe80f507da0924013862b0c52189431385f7042a0d8c0c082dd00ca211c1af910f0302292c5208a1b03563adc0788269121e293210ac05d003a06042fb84a7042a17f407a83ed0492009c31486250c4e1a1418683930e9e0b7403288471d6e29921c9c1810bee09241b1c181108e0c9453883bc861b0604134824b01e2243c4238bff0779007610a85fd01ea0fb402e862b0c52189430d8229022604540438e2b0dea128c2fb801728ae0d8c0338da91dc210e400e430780ce3a1210ac6250c52017407a85fd07da06442fb8ee51de607bc78440f580ba03d40c8c6f5030103d62fb83b1216218a418340bb80ce0482032c2dd00c9017602e80fd095618a42fe85f7017609241f68e391c6a07bc71940bb8bee02ec71c8d1f002238ca05dc5f721620c1a02ec0bb0322189431480fd094e12ac2db83a9042a189c186805d064a03d2186c62901fa12ac2fb85fd05ee0c1e1838d2b117208061008e6a860f0c1c008822f1cb9064607e84ab0bee18a42fe8191061a370c68480111b8d0c361f683628323189c31280fd09560d7c0c880bb042a0c920c8c0bb01fa12ac2fb80270c5618a431385fd0c3608a488c894f0322014c3dc87b3061a38ac1c9832903fa00bc97643b1804e17f44d1430d87da1a720c8c3bd07da476c0e18190817703f425585f7042a129c01380350c52189431386570bfa1d3c42382dd00ca0d7c1d88013017642f41b1830d07720ef677a8ee703de3c2a1dcc2990d5e18745fd43b18c4a18a407e8027042a0b74032874f076106460c8899a8763009c31586290c4a189c2fe825307da0d8c1c9830d2a1e03f41c0837f269a2734726872317fa1aca032c5b700ca0ea604f809708bd0e560d888ad23a10e4e7668ecf03de3b4a1b1cdd11b9a07bc6e7435f9e7644942778752864b211c3a984ef06b6411a16ec39b076a211c823405b80b60f92169c3631eb5009e01a8e43055e18ac0138e44855f17dc16e4243862248fa112c5fd0ff9088669482011cd1081604381e19a4a088c72e414ba7de48a2084ce6503d239ba01ac1090296189423d8629006a116c2fe87fd20b245f40ebc6c5072900d610381e1064a07840a5847b0c5218940eb8205002e021c08d839322e6) (ReplayFast.packedGroup 6 0x67c15581950d0a3f240008aab00a22b420cac6af06fa16cc944925b09662aaa05cc059033d02d60cf8059033e0aac05a88f3001e2ae205ac0b9033e085405a819520a61aa45624195960a2afc13586af032a1a2205ac0b5160a0a8c7ef815d019e0e7c434821f041502d61b7821d15ae219405a87de843b175c35782a31fbe1f440ae80cf064653b210ac00f0ea5053e724814f1c8d0676385821c8173000405c801709464a7c2ec95a9070902e6000819d033e005c2518e4b1c861b1472485ef00ae199c32380b91c8200340f482271c7d067600080170946190c0ce8214806b00042ec84a3023a02fc08d810b0fb6115422385fd0bfe006c35d8034844f26cc9454215800216dc32185ea840f081c10a8d8504c2364a10ac27d04c63e8a103cf6f1ada06bc7af41f3842208d46c241e584ca081c01d41d38c9a073e85e81cb80c612520c8c64900ad05c61cc8fd5254d0006000819081fb191c3fe40f983ce35441118eee81a3009413a40c18fda009601b81ca803f020c0e5400583b23bc2000c001004a0d5c00f90010bb90006a258001003e1d5c0c480fd0ea203041c1950f08b201cc0f940018eae512c0e8818901fa00143a880c10706543c00081f301a201cc33c911505390346060944b031203f46f381f302aa01cc17d826708f90006a258001031203f40e98170800b074407e829501a21af400280f88303211415f417f8ab6385201fc25304b600fc9724171854e126a093c62f07b5028e0078a7d19820d3c05181271975028e0518b071042411434d817102fe1af416f894c82ff15b40078a7d1982123c41080a3160e39f42fb830682e305542a291e7261a1adc6f94127801e29f40518b070ada176c66085d31042167c2d88c570746049c63f923706ea1e6423b8fd9019e1fac0f28183198d049e660800f14fa167c62b826707124e9a016c1270ada05fc9948a7d024e028c583807504ca315c016817082ff29f409380a3160e01d413280cf02e3330441085d306f202a43c089930219049e53e8019072e02a4a008cc08147491c2b64071895e153c23140339f423d741388f988027004c012c28319261d5a009c071004a05dc2ec85750bea004c0b689ad26b6498c8f880330146049a075c19501d5004e03885f50aea00940bb81c317ca06fc19e8667002655640b890bd0e1e149a0b8c575037e17648f880e10b3624ec5a640138aea05dc03881bf0bb2009425b853f2b7e20a4487870f217a004c220892a8027004c09641278b362d3204ec1710ccd01c60bb81270aea0a0c0bf8757073201c403e808700b208f49534071804a049c2ba8573050605fc0db801f0eae27d41cc817729ee17948ae809d043e01c20bfc1270aea1d5c0bf81270ae605dc0e78227042a0602113c1cf024e56b40bf857302ee089c10ad0b10216450c1ec41cf824e56b40bf857302ee073c10a8227aaf2096418e912b043714ac0854215a162042c31b825c839f049c0bf81812162042c3178193a0b2006a0c0c575003e15cc2a381772af20c74384852b02160f2431b8233085e1164245936b0de221fc40b813f09ad05fe333817702e30d0c0b7c01d02cb03a43098660827b45240de412782ee049c2a0813d01d2044209ec17702030a240808087030205b409381770a82009407482650e3d04060bb81270a8204f40b2816d013a01f402c91a722b902760b695ad003e060481f934f289604048d9809d1c5505963ab813d82ee0a22093c177024e05b44d6412782ee42c4093831d068205ec3ab412d8ebe0f5c15984f2824f1c3c85e812705ee0ac2093c17725ba44cc0df82bb2ab103a6333801d20dd009609380250e9e08540744025804a1d4a074c1270aea05dc3528e8f280a13d40744025827a049c2ba85d902ee16e439d873d0bf2129c012816502e204b40b7930d07da47c20b8c0370ef905be25f81270aea04b49f9803102b24d6c0b6c34305a10596093857502ee06fc5f28e8f0cce13d4aac930d217a0382012c127027a15d42ec85b90bf2129c0bb84b70a7e1bcc37b870f004a109c2ce415ba17a045c0a4c753001e565209ec1270aea05dc13782d0825b049c2ba817701d23a3a093c12702fe04b435291eb0ea904b60bf81770ae61d548f58059068245740e1816d044d049e0c084ab04ca390a051c1771d5a15d42ec833d135a14f42cd817125ba4d6c0a480a30a821c342378127010e129c09691eb0ea504b63478140824f0af4adc95790ea60504486815a81470cf415e944d270a132c01093511a6a028a074c1770aea11bc19e89ad201e0a1204ac03b01d2049c04a8a26824f0604ae6815d26220eec7e6816f14da0dcc00b40e986fa4b2c43a8853100221b485186830b62108c24086af0ba64a0436581ff08e102561cb81928077049c535821b025a28942eb836f024e29ac01d8333146a106c2d08a5a807704b4512812714d6175c1b7838f074a227c0c0803b292e4cb4074870907761f7c3f08fe11fb20da481b8a8d0b5a3a8c21a9593002e04f404a882302ca296a093c12714f2073c4078a8c839f06040968a25024e071c53c4127824e005c90581cf1521049e0968a250302049c1dd95eb0e9e2a42093c181024e0854546412783021d3c5488377068248ac439881910da3f641cc84c3058a04b451285c1077615d40bb935b03864dac0198709024d)) (q (ReplayFast.packedGroup 6 0x3a035c27b105647bc2ff829503f601ac15884db0b3901ae08a827b23be47bc41585fd0bfe07ec03540a1857612dc1d4406b852a02846a98f07045e01ac77840a1852a0f240508d5104563534035d0bd1a8201ac15d8311227d028614a81d9046a028477782bb062207c2019c6a7284e1b0c778822f1aa5000e13d82a5000500a61db8064801f003c157825b056600cc01488490256065410583ef021602e40d8859d0a5204a407f412b8066003c1f580290066003c8e881e510920abc03240298066003c1578029041e065410583ef04e900a6019800f07d6003c157803303ca04ac0148941012209d4312906f0ef6015c324933112a61d048c589c6805339a46948221046a397c73c886b1a6e13ac3bd80570c9238bc73f82730c7238dc310802882570a940d88d370426397c8ad822081ff011426385e0818b09140854099848a09d2026ceed03fe3b7a019c04d03ca00cc00782af1c2602644a082750c4a41bc02b864926620c7204cce69044234a472f823523c239e46f6818b013102e64b0815725e101361058033001e0abc10782748067003c15783b9001e3954157803301e235044cb95a90e16081a019c00f03ca0abc1538d370066018c1f38057042500ce00782a71a6e0a7429181e505660abc86090bd12a603fc10994850255003e0cf80330506254c02b804d001e0fb4077400f894e0134019828312a6015c35187fd07da02e4007404d80660a0c4a98057039500ce0cf803300ae065c3238214806703142a181cb009a056c0f2819f043a03bc031920d006508760ad84a6818b072c0ad84a70189072e0cf838c809b056c0cf84a7071a0134092415b833e0654105815b07da0e320adc20b032a067c07082f702b5067e43591ff109218bc8ab8941033e08dc11e81cb043a003c10583051f7508f614183b3133a1a8a10ec4a7039507b6783821d1aa1072e69b82950ea60d7c1a5419fa3fe25040234199915a43820cbc20b094d0526033828681730bdc85882ff022d003e15782590cce0a2c0cb84a7032a000c05c90bd07d20ea403581cb096e003c0e18347029100460cf8ee31e0e00446a941978332005c0cb84a68333005c1458667055e34b47408199047a47fc6f84197855e0a2c0f68667032a0bdc08b915700ce09f40cb428b8cce0abc4a084a7032a0a061f6828484ff065c11e81d904fb09f4195423d9d02004473141ed83da076410ec2351cd5085e7468e8503b234c2107c025109102166d882611b7900ce048808b0066021400b80671f361c4c7ca420b832a015a0bac1f91a8212dc15d82950b3a0db41eb890b001205d20fcc4f107a6269c1ea85fd26ca04420e3c0ad016e3d520dac2bb052a270a073c83301cd031615f8d410249026e06280c901360e0a0d4c48f170505ee314836282eb0a54147800b111504be127904a825b04b401d848f197104b624c848114f5049e15d805701d227ea015c02b087900ce019828b033609847b3409f80ae03a44b2404d85a6094c127809f05a60afc093804d053a03bc0da81a902f620b414e8668824f0b4c1278253013e049c14e82bf025a05d44168eda824f04b40ba829d03820b4c12782bf024e094c04f812f043a071c3918296825f14e4097417585a6093c15f8127053a0b44128827e825b04b4169829d049e094c351862f057e34148f68175070226720bac2bb06ad04b614e82d3049e094c077809f8c4a254c330404d80824312007c29d02ea5564105400383ee0384435800306860972001c04d2bce01340fb80e1001e0444001820f0616002c49d803d008218bc8a98117038a0c143508671059a0c041569362800707dc070804d001e044433c809f04160714096949f00060502096c0e110d6004c182821703f1027e129875f0082138c12c812d0b3a027c04d8116809b07dc070886b0502011c0e1890b09ea47fc185823d10ba0134494423d83ee070c530828c843b0ec410e820d0479087679081ef1e49085610a821c877f092c14340b584e202d21decdd304e237321dcc1950ff90ec67938f2d03d23c8a10eceef043a3bea0e3c1c71eaa3d2c1088f60838f071c7ba81ff1f29071e0f482611f0100060e3800080bb0174000417982f200021d4c92b00010c961928000871b0e34000427f84fe000216bc2d700010e4eadf8000851f0a3c00042eb85d6000204cc09900010116022800086d30da40004383a33200021bbc85900010b8e171800082a7054c0004375907200020bdc17b00010d8e3ed800086bf1fcc00043578e3600021a7c8d1000108fe11f8000867b4a7c000432b91720002187c78d00010c3630c8000860f13bc000429385260002099c13300010bee994800085d3573400042df9e76000216ed34b00010b4e96e8000859b491c00042bfa266000215dc5d900010ace2f78000856317b400042a78ae20002152c57700010a762ba8000852b16d400042898bb60002141c74f000109ee251800084ef17e4000426f8bea000212dc5f3000109662f8800084a716e4000424f8b6e000211ec1051e3d08760f48e60842b085473481ef1cbd085610681051cb9082e0df81f7810e0b420cfc19f1dc209f46a8419f83b20c3a0cac0ff001e254a05cc66f03ed02d600084a323060ba477286c31dcd0146000819f055602d405c819515622c140288ccd15ad065605c80b506fa) (q (ReplayFast.packedGroup 6 0x9c066804703060a74062863702ba02e403c807713fe175c498827914120ccc4de40b9818a009c05c8075026e28e205cc0bd007a060c0c2829d018a009c5008aa301ce2b1413680d31b89011e07a80471c0a088c703403d818a02f418f815d004e0fac06882cd02e60acc12d80f10172579c072803d23dd039607280e781ce553c1ea40e582060b6c549814d14f502e6062825b056603440b981b3059a009c05e83eb063e18dc07280e7017200f601e844707b2180480c40b981e20b340818a1904660c5405c40e7aa9e3c34079928b00b9039606280f1004e02f41f5831f07a602cc05cc70b01710346013857c808f03d402381af1c0502e605c8fa31b26088c7c640c5817a0c7c013811d017f00f41ec860121ea47bc1599154817b0fac13a409991ba0b048534081866e28ca013c0d50cce0abc01382651cf1009e04080270cce0abc1528e7904d628dc03c8a0e8103009c33382a501220354696404d9a5200d669682111a4d009e0018081004e01341598119074e00d2041c0031c8639040f48e3e804f01340018081054a199c04180d1004d020e1598003021e0e9c0854081800601f61538244809b000c1538245009901ae001811b0232018c9ac404d8cce000c13a8003054a009401382950566136c1eb85ff1fde167201ac0030cce09d2014c1e103d200a2013c0030ca9002e001829d0016039c15280c1006a0814333400b809a0a9401381b7010201ac31b900d2516002a035c29d00060262013c003053a03141528003004a4a2c0134051800600941ec400b85e6002a026c2a50006013416781bb053a014433380c480a30a94001804d059e06ec14e8349018a0a940268057032a002a026c003037604740d9829d009a455c04e80c4809b000c0dd811d017e0a9402687ed004d01360dd8003006a0a7412281e0806b0a7407c826103d239b40f4829d01f20b9c014c2631a4d009e00486c90006006c6a9826304463b8c77880290371002e0058003004e006c08d91f5006a042a014c003005100d600180270036009417c402982360b3c8fa8034804f002c001884700ae191c06080288017000c005804d00a2009c99880e900ae3cc4748930d1149009e001802680a30134005800300a2009e013918300350146026800b00ae191c084404d80060132005c003001601360a3801b006e0be2005c00300161a94026801b00a21b2477181e923063bc2028c00b0d4a0134001801b23060142026c003266203a4423805701ca191c0eb95831da1002e141807d053a002c041804d266201ac0748057261a0c1c1ae835b06310136141807d053a002c03f8003003602f43649181009902f6001801b050601f414e800b00fe02f477181e923023bc205ec0031cf1002e0018667001501f6001857d00fa021c333801b10b609d2005c34d098a02f2004c009001634bc1118e7a8013002473740d9807a46343f680d922a9045e15980c1023a009426d91552319002e6978009055e39bc1178e82801300241e480ff05c20abc07f800906aa0d62004c0d51e1e045c00595a9218200243f682eb08820afa08bc0d501fe3da2005ce651a820aec08b82e30016002485e8d3f0bfa0f4c2708374823f14dc08f8651247e045c85e800905c5047e12784410485045e1b8875e822742fc08983e8822b0a7415282dd217e044e2fe82ca81fb42fc1f480152add03e6001824481eb0d9c68940b983e635e40d78f7e80bf0bc417a826304463d4a028c00300bd011e11a82111a2500ce0198047132e014205ac5b306fa44d47f9818d027501460018384808f00cc02382bb00a20cf44d3405180060afa019c003008e04740288033016a03e405c40b58006079a028c295049e47ba023c04700a2000c05a80ee80a3000c0288efa8173000c77d40b583ee056a050cdb91b6207a46db406b80c2465a029cdb503de36ba028c003057209847704047800603f410a4033800609dc15d8244800b00140f6400380a601ac13d8003017245a408a84e72306004c0ca82a702b6509a006c4b7024d000e0358117000604a4029806b04f604542738607123a0282001c003001a17f4314862f022a0abc019400d800601ac08b805304f6242c1eb800b0012003448e8d3f25e2181c157958b201e00ca006c27b1216014c0508d4100a2011c05a823b04f6242c02983d70012014400680a1046e000c0c39093028902d613d8003001e00ce10b80330615014615884db0751000e035811700a609ec0ab8673016a199c001805101ea416448583d701421af415588ad055e063a07ac157016a199c15780e0816b211c0ab806b022e09ec05a82a904ae21ac0e440b582ae01ac08b827b2232072443583d702560822029c053016a02e6157827b1c8203d472240b580d645a48ea811680a70abc05a90b10172014c13d811f07a601ac7878dab1dc604540088eb91e0e10e43268113132e004c1de8f1102d2014414c80b718c902d613d811f07a60abc142405384f6047c1e9800f00a60abc0ab82b680a7014c36182af1dce09c4a134053855e014c17080b5284d047e2fe827b055e045408f80570509047e4d3811e82b7019c028415780d6074a002c157045e00120abcd4d0456354a095c28904ae576412e411580d6073a07fc64700ad01ae07f806b022a015c3238129855e038a07fc2af00d6045413f40b984f6) (ReplayFast.packedGroup 6 0x92c16b409d800603343ef809d05b200f41cb802f0b860ebc19180d726d622143d680b103a9033600182bb254601ea04ec003057601ec0508003057600f4800807b072e00bc2e1872b110a1eb40ea815d013a0efa058c15d010300fc0e1403d8006020415d807b28ca000c06c80df01ae02c40408397007a0a242e1936b08d2221444387ad0fd207545db815d019a087c50080d31589037e0018081057601ec14494650241036604080d72852000c040839705764eac03d40cd85760402058c0030576033c040944500f5023604693c28103000c04082bb00f61c2c14480a115562e0c0d4855b0d5e0acc16b408180060aec03d82d900060a247e289fe807b096400182bb007a15f4144807b010208540ed87ed0c5222b483780b081030aec0898124807b096404082b3057600f409440818566020406640d780060aec1b540cd80060aec161408181020aec12c923f0221020612c800301020aec03d80d722e602c400182bb01ae45cc07182892a9e43b415d80cd0c52458419d815081af0aec163800301020aec03d80d701fe0cb418d40d780060aec03d808101fe000c07186290262035c126884706c201d44388a708103000c15d80808187000c01d82cd0f9a2e02060c02f0af9020e0018a7d1f8a2842040c309058501fe328824680fb000c040406b8006037c0b3405b800603da02cc1bf12760562028c003094e03e201ec003227100ce00184b7054e062403a806701aa04140938d86804b108c21d401f8732168c1da401b8432016a001c0030036009400f807f23024304061401b8036000c17680250006475408d40258036020a00fc6670006006c01e838d00d647d4061401b8036007c0018025041e064c1eb401b806601640018025044e007c00d807d0066014482c90ee80fb007c02c84450006053a028c00300a2007c01a4059856600ca028c033000601f4001822500a1007e00180c10066000c15984db003e0164012918d025e455400185cd06f5007e333800301b2007c8c640d98066015c15984db025613ac1538649000604bc19280d902f20dea095c445032900e60058038823b248c74040af81d602ba08cc03301220e3400e82510332059208bc7ef0f76016a08ad1351441043e7408e850d8e39da080c31d223a30040c040f581fe0042068c02f01a103ae0018a7501d60ad45be40af81960afc05740eb85d203ac727818310f903ae0058aff01d2019c06a82af1d0102be0758a7500162bfc654887d28ca2df41748e4f015e0c2407a80e9055e19a207ac0d504ca03a473c40eb8196002c57f80030b9a0afc5be94651951032e0058aff02aa21846f340c5a956140205fd02920723a5204bc02f012e04540b68e3c812f00f40058097017b004c03d4097849600bc0748e88807b00cc017c2a5007a00bc04b8003023a02fc0144097807a00bc04b82af07d600d204bc00b053a01ec043c70b00ef03a4727402f813a0abc017803d836200f202fc499015649d4a24403f807e004c4cb403f807a07dc005803f04b209bc253801300f601dc058838d00be05b40e0407783ee004c005807b007a03a4058405f8882167419886e0807f00f4080803f01d204a201fc00b03ee00f408080b100f500f60fb829d132e0abc01e827501d2002c14e80bd00f500f614e899703ee0abc0dd82a5028e439c89e8077132e051c005807b007a02cc727403d8a2a1c82005c341007e0a9400982af00be18dc089800b036200d44b980568017004c01f82a5055e017c089800b01e2021c87380b30079021e009803f054a0d04157805f022604f401a405f807e0abc0098029132e00fc15780290362004c00580f104ea03a401ec0eb131d00a601480ff05d900be07a803480170d0401f8003001600f41528013012e021c065811b022e45cc0748581005e046402f4097812e00fc0018667018a45740de803d284253ca04bc003007a00fc0db81ad023a046c1748097268a457201ec283007e0abc01e805901d709ac132810e807b04ac01f8341007a4c8c96a821f0362300201ec12b007e0a94009803d01d60a4435240eb807e04ac15280eb06fe050c4fa40eb9cf203ac73f412b8736015c33388470c92411c96a4129932e076a091c24f04ed043e009810f0775038602b88470c924b6201fc013007e07dc07880418496391201fc03f00260d040e1804104b204441f8806d02e101060708341038a3f3402081c3024605642718173004200cc09784a7069d038601f80e1002601b41a0915d07e205c201fc03f068206440b8403f8c8a004c1a092a7038a070c1c0831522be3f3401f41198e16256208ace450e4a391a087c2831532043c7e68a6c821f57ac1668a2682170cd41978c7c808b000c25340158512572c04581df002a0112084c9a7020b0a9c0da40f981de05d4088404d896e049c02640e58f5a5572050c39106de0c82029c0a100a608340828dac810b0c0c042819b020a36ca05ec0bd1c9d0336072893e80cb0a040084035806a0332014c02900c903d614e81152b520bb2079c5b30b6233aa073c0951531039625c86dd06ed00d601a8223035e39b2066ce6905aa39e205ec6031c1902e6144862c80bb0c34187805c80ef384470b82111c25018e0488063106601b412a404d854e0042023c0951539009e01380bd063e00f4296804c804f02f418f803d0a5a)))) (q (q (ReplayFast.packedGroup 6 0x1ffc0968b1d03fe1b2a038c003007a01ac03d907f07164c3c039406d8ea6000c003802b00da29f453d86af025a0e1c00180070076011406a80ad018e3d5c4238f5a80db000c035807b000e0122035c003000e00ac01d85cf0e1629ec357905d11061db40d1802480bb000c003803b0d5e284a028c007008a00f40178356809f000c2ad8007007629d451785b1065e1612024c045057d00ae028802b00d60e44027402b80060144003803b009200ac06d92e3152500ae00180510092001c0158017066a0e9401d808300f616c435f9379086a00643ef8931264a1f2437e90f3019e097c14f8a5e80a3000c003802b002e017400180070056005c3ae8003096e001c0158105024e0142035c00300922a72027c003000e00ac00b8335053600ea024c04900570b34001836f074a01cc003803b12320eb43ef87e1206e0b940278fd91fc207ac015404f800601fa024c0070ee1008600180d8803f00f4091400d8092013c0ef40078042003400f806b019e00f400383a103c501ae001826b07220e9403580dd00f6108417540218006001c00f82cd141e000c00683a51f8a033403d40078006007c00683a50042289c003836900021f7c536886500ed001e0018a27153208fc00383ba8043007c0388003001a52b444387e91106214c357826b004203543658679293e544450f402180060034a5688870fd20084036900301b6394c4ae406d80da003203bce5300f901b600183a5035602f2010c003001a0e94000401f803e01b403b808d000600341b780210026283a010c00d0d5e0a8c483815d06460204010408d8006003403fd053144d01f600180da80ef01f4006839103ea01da03ec335001901de00191a5152501c6476800c80db4c4400f4021800600347e48a0e803f000c03683bb0346003400f802101860062010c021295901b6001800d003e0eec5138a9300da4a84001887f110e40dc3f494c310ca29b48798a4a80db000c5388ff30043221c3f49028803f000c1dd801f001a00841c88a710d7a173c3a588830eda01b454982391e1501b601e80030776173c00f824f04d6068c23884210b3a03f41258f84804300f400183a303ba0eec00f800d049e09dc33f82fb08f60574067806b059a0082035c1a3295a1abc441876d01f50086001800d06de007c5078a93049a01c410081a0803f0084988801e8043000c1dd8021003e00341d280b902ba053401780828043000c006802100bb0a9c3ae402180060a9c1dd802f001a283c19681a30a8e1c2c1c881a4803f000c01080d5005e007c19689dd141d007e0018021001a0cd41d2801f00f60a9c039883d23962a4a010c003001a0e9400f807b054e01cc01789ff2396006200fc003001a0e94039802f01aa007c4ff83351bfd007e006802f00064ab40d5888501ca283a006c003001a007c1dd870b0b9e29ec357905d035622044418a2121321db401080b8806b03a41f8838c8043057406b401f803e0abc001800d14f61abc0098a090042027c0a4401f807a093c00f82768043000c0ae81830229007e001800d054e151c0098a0926221d4c5108003001a035453e8a7b0d5e3fc4135888111061dac42982ef0d96299c33c82bd02821b9c3978727064601f4384816b17560e0c035842116bd003601e8003073200341dd80390e16156c00f828301aa3f3401a8021017250dc0ee815d00ba2a64057832f014d0176001803d01aa156c385837306fa2b0c5368a6f034604cc0748f80806b000c06a839703560d444968a988043000c1dd855b0e1628bc50f86ed023a3a1a00fc2af000600341dd870b01a20cfc01080b9006a007c00180d500720eec074838d013a19d4135808c806b0e64036831700fe0c72010c0c1004200d402e899701fe4194328820680bb01dc1c64035807a0f4426d844500b9008600180d1067e0e640058099033201dc01a400d801a035414182af004202d605a833f02de0a9c7e68026816b000c153800b0cce0244013837f057a0ce41e181610435009e001800b1262037a010c03d055e0a9c0be81850a5e14940978021016a199c01340b580060a0c00589e701d624c405a80de81d70cfc1cc837f057a2eaca518161279245141c140df8006002c87886a502aa382205ac0030506002c42382311f9a0904878815514e2382a006c0032622002c141800d142e27fc2d98a0f1fe221fc7f490891f9a281a006c03d05064c44127827701aa019c7e680b5001a3464740400d8006002c79c800d102102d6001832f143e03ac53686af0169029e05388270269037613588fa81b3041402640bb800603dc7d680bb1bc5035e13581a308fe1482015cff5005501ae0e8806a80fb062403e40d3807e3a3a066c2a701b9031e129881a8187173c0b140b38016030a058c2a7072502060178080813b00bc5e24073872e000c1c88a2080bf01cc02f403d80060aec01e80f0811b5194513403d85660aec01e803928ca000c04682bb007a00e41448a270d5e1c2c2ad8910811b0964159803d011a0aec01c815f02ba0a243858e4f108a02cc058855b1d0a043c5b29161064e0732046c003007a002c15d8289013a22246998003007a002c15d82891112031c4f3808c81630aec33b409d85660aec01e817f007100f6001803d06de0aec0ce807a807b000c01e8289013a0aec017807b05b22e0c0d4870b0d5e) (ReplayFast.packedGroup 6 0x2419f806322ba062402780610492014401b838c80070024141800100ce006c00c801d0312000c0088323000a015c6ca945905e64a945be4011803a06240018001003600640c4804f00ce01bc0048137139e00441be83790f26032c5ad9037068a242405288f8803b00040c4800300360064162832f027e1bc43528dfd26620354704401b80120b7c0c48067014e00141ce80e12662538a004c00900f6156c0028009010e01ea004c0750156006c00480451a51002601980670156006c0c48003003a04dc002801b006602ac3a993310012011419a8ed0803b01146f6401b8156019c03a80070002006c019802323f206240278147003a4cc400180af00ce1d4c01082f31c7a0cd41978b6f03060592011c0670009008639d800527e6116c157812680371d4c0c490450156019c03a80050066001c33380572662000c3d5930c8023019c011400181520002004c0a30059001e69482af1a55001606a8e81055e006a000c009000200140058007164d00060008005001600440048007800e00cca328090802301ac56b400780120014005800100220084003806c804701d40d3402195ae4a9461b4011986201ac67b40078f3e1e8c3c18879000e0df4915901f1861001e5938007186d00261418004800f01d40558049007500160008007008a001403e844d001224dc1578024801300bc009804100f50016002802f00123674125800f802601ea004c00101820dbc009819d00f50016003804500020abc0028441001e019c0048d9d05d6012406088cd1861003e0038045000a110400082af15ae2c1402480bf1b3a2c8412582eb16450016003804500020abc00293f301aa003c56b80491b31003e0338009024e3a02003c00500020744007802f000e004415f801b02f655cc0a3809900e5001e01480af08b60224003400f800a0004007802108b601f404d803100bd0086021808900a603fc042400f8056093c14a81f8800b000404a80230056000404a800f08960014346805700c900160e88095001e112c012873b004e00144cb8118800b008404a800f013e0012010c1d1012a003c22580250e76009c027874100de057405c808d00420b242698b210216012a013c03f02da0bf401a8e4e8047093c12986a2803703540558e7880230abc03d80a10035001e0558d9b002e01d403382af1b3a34ac0408936800300440008017000e0e941c7836f066a01fc8e583ab19ca02b43ef400780e2074400382830046009a003c0110002005c03880b5050632e4023951d17aa197403c80070d1200ec09b8821015a1dfa038c0110002005c079807101860e6c13382a12a2a1e6428c9237194101c665c807719890006038838f00160044000808321e60dbc1c7808f0406318a041c08f192100061c7892f06521f8403f903729860004672407180160044059807118aa099c879839f18fa548404140118022025615780598156390a00dc503005e074458280ab00ea357c05e8d288023006c002c287049e00ac033824b04d20254062802508820bac127802b018a0094220809d000a2c8408f80110a4e034c02c40c5802602dc590401b8cce211c07480ff00ae192400d8067049609a404a82930a8205dc590401b9c9e08a47428e6b1c721ac4385801a818701c46399465254a31bc11f8c6c8183012460c402d805a306a02fc0e3218203ba003c05f000d00f601e859c806700cc00340038006031205ec003072902e60018198816f000c082409b8006026a031c00300c502d600181e48003000c00040898112001a016c003005902c601e83a8815f000c2fd40ad80060da2055c265000d01d603a80068153400400340a78006127204ec03d28f10266001954e812b000c078407b800601ea048c00301d9023e9ff8006811b000c492408b8ee6001a041c6ff000d0206001938080ff4d54003407d800628fa03bd4bf000d01ce081800680e3507c003406da706001a035d3a1000d0176001812080ab000c78640518006022a027c003012101260548006808f02ac00340438006032201dc10d000d00ae01e8276802b000c01e824f04ee00141c68441006e1674ae580150a6a077a004c00300f6093400440278006001c07b86bd129e3722006c03d0019004601e824f04ee0014008853323c5009607a80e28013001c001807503a2057c69581991c29001e0128283000600241dd80251f9a000c0038025012a000c38585cf004a001c0058017009e0b7c067805d01cd00260018009054e140c00381e5004a00ec06a800f055e00ac01380570cce13c442386490452010c056804680873d6c7a48ebf0d5e045a013c003000e0794012803b1f3a1a0c3278a9d004e0d92015c009055e0354012852d016900260018025000e002c007802b0086002408280468087000c003803b0d06012454e402b8006001c00781e5004a002c00b803b098600ac32780d5004e01140e34027804a001c2788043004d00ae0018007007602b4012800b002e02dc00481091ec500960018007007616c401e8003000e00ec0158a7b0d5e174c03888830eda4fac012805507ba22043b5887f102e014400b806d00d601ec3a9825314ce225c03986870d0219f4522838900ee29f425b8153052602c4189808e80ef04e417784b107c619643f840738006001c01d802b14f61abc2e9807111061db4012885310fe)) (q (ReplayFast.packedGroup 3 0x151c0048847000900260558f00800f0004001800905be002c01c8ab1000e049c3338847096e006413486af1bc2041c02e400780060004005800905be2ac406a80ab000e0a0c55c86af20ce08b45528679212a1af405d4009800600e498880030002002c06a80ab019e001c558805b05062ae4357808b045a22fc55240078006001c00580170012024c22680e30006001c0058017001200e4221806900aa0ba429980b08013000c005801f002d001e00082df014a001c00c80010006002c141814b1571001e0018039096e002c00b824f016e0134223803c800701d403380030156001a001c1890036000c05b80b9009e) (q (ReplayFast.packedGroup 2 0x1e02c847b01aa001a000c003000a0004005800900262aaa005c003000a000403d8009155600bc06a824b17063a040d180ff01d23e22004c001000600247fb8353000a1f7c7ec92ad001d00261a983910ca61f7a003c0050006000455581fd1561001600180392622001c15780010006002c55886af000e) (ReplayFast.packedGroup 1 0x4b80010006005a000c059055e00041668005000e01ec3858e4f0002001c00680e90029001e9888001800a001c000870b001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31369 : (runProg 6 (evenMask 217) (s31369,get4 s31369 0) p31369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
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
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s31369 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z4735,Z921,Z921⟩,⟨Z1826,Z5426,Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z7249,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1128,(R Z4859 u100 100),Z1128,Z1128⟩,⟨(R u56 Z2033 56),Z5602,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2746 56),(R (R Z7468 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z357,(R Z4215 u100 100),Z357,Z357⟩,⟨(R u91 Z1392 91),(R Z5002 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2188,Z5845,Z2188,Z2188⟩,⟨(R Z2995 u124 124),(R (R Z7663 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z556,Z4442,Z556,Z556⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6859,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3393,Z7776,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z4773,Z969,Z969⟩,⟨Z1871,(R Z5464 u100 100),Z1871,Z1871⟩,⟨(R u49 Z2531 49),Z7345,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1173 u24 24),Z4892,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2050 56),(R Z5630 u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2783 u120 120),(R (R Z7505 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4254,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1412 91),(R Z5029 u103 103),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2215,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2215,Z2215⟩,⟨(R u60 Z3067 60),Z7689,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4531,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5286 u103 103),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u45 Z2330 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,Z7805,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1014 u24 24),Z4799,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z4064,Z289,Z289⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4942 u100 100),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2133,(R Z5725 u103 103),Z2133,Z2133⟩,⟨(R (R Z2839 u103 103) u127 127),Z7597,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4326,Z483,Z483⟩,⟨(R u91 Z1445 91),Z5201,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,⟨(R u128 Z3199 128),Z7720,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4572 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5331,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2381 u78 78),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4820,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,(R Z5549 u100 100),Z1976,Z1976⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7446 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z323,Z4096,Z323,Z323⟩,⟨Z1344,Z4966,Z1344,Z1344⟩,⟨Z2170,(R Z5777 u100 100),Z2170,Z2170⟩,⟨(R u113 Z2933 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4386,Z525,Z525⟩,⟨(R u93 Z1489 93),(R Z5225 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2255,Z6839,Z2255,Z2255⟩,⟨Z3321,Z7748,Z3321,Z3321⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4631 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1788,Z5385,Z1788,Z1788⟩,⟨(R Z2456 u64 64),Z7154,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,Z4740,Z928,Z928⟩,⟨Z1830,Z5434,Z1830,Z1830⟩,⟨(R u113 Z2512 113),Z7280,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,(R Z3934 u100 100),Z188,Z188⟩,⟨(R Z1142 u88 88),(R Z4866 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2037,(R Z5610 u100 100),Z2037,Z2037⟩,⟨Z2751,(R (R Z7472 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4220,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u91 Z1396 91),Z5006,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2197,(R (R Z6733 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2999,(R (R Z7668 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨(R u93 Z1535 93),Z5266,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2302 45),Z6864,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,Z7780,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z4777,Z989,Z989⟩,⟨(R u109 Z1906 109),(R Z5473 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2551 113),Z7375,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4020 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1193,Z4924,Z1193,Z1193⟩,⟨(R (R Z2080 u103 103) u120 120),Z5641,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2791 56),Z7516,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),Z5036,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2222,(R (R Z6785 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R u60 Z3074 60) u64 64),Z7701,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z593,Z4546,Z593,Z593⟩,⟨(R (R Z1628 u24 24) u64 64),Z5296,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7813,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z4804,Z1025,Z1025⟩,⟨Z1960,(R Z5513 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4077,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1317,Z4947,Z1317,Z1317⟩,⟨Z2150,Z5733,Z2150,Z2150⟩,⟨(R u56 Z2852 56),Z7610,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z499,(R Z4340 u103 103),Z499,Z499⟩,⟨Z1453,Z5208,Z1453,Z1453⟩,⟨Z2243,Z6812,Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7733,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4592 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7078 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z4828 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,Z5554,Z1987,Z1987⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7453 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z332,Z4102,Z332,Z332⟩,⟨Z1348,(R Z4971 u103 103),Z1348,Z1348⟩,⟨Z2175,(R Z5791 u103 103),Z2175,Z2175⟩,⟨(R u60 Z2950 60),(R (R Z7649 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u91 Z541 91),Z4395,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,Z5229,Z1500,Z1500⟩,⟨(R u60 Z2259 60),Z6843,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3331,Z7754,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5395 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7191 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4744,Z933,Z933⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨(R u113 Z2516 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3986,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1146,Z4874,Z1146,Z1146⟩,⟨Z2041,(R Z5617 u103 103),Z2041,Z2041⟩,⟨Z2769,(R (R Z7481 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z383,Z4226,Z383,Z383⟩,⟨(R u91 Z1404 91),(R Z5014 u100 100),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2204,Z6755,Z2204,Z2204⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7674 u24 24) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z573,(R Z4513 u100 100),Z573,Z573⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5271 u100 100),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2313 109),Z6870,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3432,Z7791,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z4784,Z997,Z997⟩,⟨Z1930,(R Z5481 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4032,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1198 u88 88),(R Z4929 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5710 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7568 u24 24) u88 88),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u14 Z465 14),Z4286,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1430,Z5045,Z1430,Z1430⟩,⟨Z2229,(R (R Z6789 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3158,Z7707,Z3158,Z3158⟩⟩,⟨⟨Z600,(R (R Z4559 u100 100) u103 103),Z600,Z600⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5316,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6994,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3488,Z7821,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z4808,Z1035,Z1035⟩,⟨Z1967,(R Z5532 u100 100),Z1967,Z1967⟩,⟨(R u113 Z2615 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,(R Z4083 u100 100),Z308,Z308⟩,⟨Z1327,Z4955,Z1327,Z1327⟩,⟨Z2157,(R Z5754 u100 100),Z2157,Z2157⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7635 u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4350,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,(R (R Z6822 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),Z7738,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨Z1756,(R Z5363 u100 100),Z1756,Z1756⟩,⟨(R u45 Z2395 45),(R (R Z7111 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3564⟩⟩,⟨⟨⟨Z149,Z3875,Z149,Z149⟩,⟨Z1091,Z4832,Z1091,Z1091⟩,⟨Z1998,(R Z5561 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2714 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4115,Z347,Z347⟩,⟨Z1356,Z4980,Z1356,Z1356⟩,⟨Z2179,Z5805,Z2179,Z2179⟩,⟨(R u60 Z2962 60),(R (R Z7654 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z545,Z4415,Z545,Z545⟩,⟨(R u29 Z1504 29),(R Z5237 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,⟨Z3339,Z7763,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z5406,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u128 Z2469 128),(R (R Z7196 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z4768,Z959,Z959⟩,⟨Z1838,(R Z5456 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2521 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨(R u56 Z2046 56),Z5623,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2779,Z7494,Z2779,Z2779⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4236,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1408 91),(R Z5021 u103 103),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2211,Z6766,Z2211,Z2211⟩,⟨(R u60 Z3060 60),(R (R Z7679 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z580,Z4518,Z580,Z580⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5279,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2319 109),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,Z7800,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z4792,Z1004,Z1004⟩,⟨Z1943,Z5488,Z1943,Z1943⟩,⟨Z2575,(R (R Z7416 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z277,Z4054,Z277,Z277⟩,⟨(R u29 Z1261 29),Z4935,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),(R Z5717 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7572 u24 24) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z475,Z4306,Z475,Z475⟩,⟨(R u91 Z1440 91),Z5197,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2235,Z6799,Z2235,Z2235⟩,⟨(R Z3183 u61 61),Z7712,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z607,(R Z4565 u100 100),Z607,Z607⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z7009,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3832,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1039,(R Z4816 u100 100),Z1039,Z1039⟩,⟨Z1972,Z5536,Z1972,Z1972⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7440 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z315,(R Z4091 u103 103),Z315,Z315⟩,⟨Z1333,Z4959,Z1333,Z1333⟩,⟨Z2162,(R (R Z5762 u100 100) u103 103),Z2162,Z2162⟩,⟨(R u49 Z2907 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4372,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5217,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2251,(R (R Z6826 u24 24) u88 88),Z2251,Z2251⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7743,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4622 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1762 u100 100),(R Z5373 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u109 Z2409 109),Z7120,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R Z1117 u24 24),Z4850,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2002,(R Z5598 u100 100),Z2002,Z2002⟩,⟨Z2734,(R (R Z7462 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u103 103),Z4200,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1388 91),Z4984,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2184,(R Z5823 u103 103),Z2184,Z2184⟩,⟨Z2990,(R (R Z7658 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u91 Z550 91),(R Z4432 u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5241,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6854,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3372,Z7771,Z3372,Z3372⟩⟩,⟨⟨Z894,Z4687,Z894,Z894⟩,⟨Z1822,Z5422,Z1822,Z1822⟩,⟨(R Z2483 u80 80),(R (R Z7235 u24 24) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,Z4736,Z922,Z922⟩,⟨Z1827,Z5429,Z1827,Z1827⟩,⟨(R u113 Z2509 113),Z7257,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨Z1131,(R (R Z4860 u100 100) u103 103),Z1131,Z1131⟩,⟨Z2034,Z5606,Z2034,Z2034⟩,⟨(R u56 Z2748 56),(R (R Z7469 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z360,(R Z4216 u100 100),Z360,Z360⟩,⟨(R u91 Z1393 91),Z5003,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R Z2996 u124 124),(R (R Z7664 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4443,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1530 93),(R Z5260 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),Z6860,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,Z7777,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),(R Z4774 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u45 Z1873 45),(R (R Z5465 u100 100) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2532 49),Z7362,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u77 77),Z4015,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1186,Z4921,Z1186,Z1186⟩,⟨Z2071,Z5633,Z2071,Z2071⟩,⟨(R Z2784 u120 120),(R (R Z7506 u24 24) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4258,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5030 u103 103),Z1413,Z1413⟩,⟨Z2217,(R (R Z6782 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u60 Z3068 60),Z7690,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4534,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5287 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),(R (R Z6971 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z7806,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),Z4800,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1954,Z5510,Z1954,Z1954⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z4065,Z292,Z292⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4943,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2136,(R Z5726 u103 103),Z2136,Z2136⟩,⟨(R u56 Z2841 56),Z7605,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z488,(R Z4332 u100 100),Z488,Z488⟩,⟨(R u91 Z1447 91),Z5202,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2240,Z6809,Z2240,Z2240⟩,⟨(R Z3209 u125 125),Z7721,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4583 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5335,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,(R (R Z7072 u16 16) u80 80),Z2382,Z2382⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),Z4821,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1982,(R Z5551 u103 103),Z1982,Z1982⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7447 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨Z2171,(R Z5781 u100 100),Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z530,(R Z4390 u103 103),Z530,Z530⟩,⟨(R u93 Z1490 93),Z5226,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2256 60),Z6840,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3323,Z7749,Z3323,Z3323⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4632 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨(R Z2457 u16 16),Z7159,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,(R Z4741 u100 100),Z930,Z930⟩,⟨Z1831,(R Z5435 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2513 113),Z7287,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3975,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1143 u88 88),(R Z4868 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2038 56),(R Z5611 u100 100),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2754,(R (R Z7474 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4222 u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u91 Z1400 91),Z5007,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2198,(R (R Z6736 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7669 u24 24) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z567,Z4451,Z567,Z567⟩,⟨Z1553,(R Z5268 u100 100),Z1553,Z1553⟩,⟨(R u45 Z2303 45),Z6865,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3424,Z7782,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z4778,Z991,Z991⟩,⟨(R u109 Z1917 109),Z5475,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4023,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1195 u88 88),Z4926,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5645,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7533,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4276 u100 100),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1427,Z5037,Z1427,Z1427⟩,⟨Z2223,(R (R Z6786 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),Z7703,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z594,(R Z4553 u100 100),Z594,Z594⟩,⟨(R (R Z1629 u16 16) u64 64),Z5298,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z6976 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z7818,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,(R Z4805 u103 103),Z1029,Z1029⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4078,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1321,Z4950,Z1321,Z1321⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨(R (R u56 Z2861 56) u64 64),Z7612,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z500,Z4342,Z500,Z500⟩,⟨Z1456,Z5209,Z1456,Z1456⟩,⟨Z2244,(R (R Z6819 u24 24) u88 88),Z2244,Z2244⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7734,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4595,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1723,Z5346,Z1723,Z1723⟩,⟨(R u45 Z2386 45),(R (R Z7107 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z4829,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1990,Z5557,Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,⟨Z1349,Z4973,Z1349,Z1349⟩,⟨Z2176,(R Z5794 u103 103),Z2176,Z2176⟩,⟨(R u60 Z2958 60),(R (R Z7650 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z542,Z4403,Z542,Z542⟩,⟨(R u29 Z1501 29),Z5230,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2260,Z6845,Z2260,Z2260⟩,⟨Z3333,Z7755,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4651,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5398,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7192 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z4745,Z934,Z934⟩,⟨Z1835,Z5441,Z1835,Z1835⟩,⟨(R u113 Z2517 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3989,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1147 u88 88),(R Z4876 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2042 56),Z5618,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2770,(R (R Z7486 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨(R u91 Z1405 91),(R Z5015 u100 100),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2205,Z6756,Z2205,Z2205⟩,⟨(R u60 Z3054 60),(R (R Z7675 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z574,(R Z4514 u100 100),Z574,Z574⟩,⟨(R u29 Z1567 29),(R Z5275 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z6872,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,Z7794,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z4788,Z998,Z998⟩,⟨Z1931,(R Z5482 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2556 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4042,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1199 u88 88),Z4930,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5711 u100 100),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u56 Z2797 56),(R (R Z7569 u24 24) u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u14 Z470 14),Z4290,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u60 Z1431 60),Z5049,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,⟨(R (R Z3180 u61 61) u64 64),Z7708,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z601,(R (R Z4560 u100 100) u103 103),Z601,Z601⟩,⟨(R u128 Z1645 128),(R Z5317 u100 100),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6995,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3489,Z7830,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z4811,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1968,Z5533,Z1968,Z1968⟩,⟨(R u113 Z2616 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,(R Z4084 u100 100),Z309,Z309⟩,⟨Z1328,(R Z4956 u100 100),Z1328,Z1328⟩,⟨Z2158,(R Z5756 u100 100),Z2158,Z2158⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7636 u24 24) u88 88),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4352,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1473 29),(R Z5214 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R (R Z6823 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),Z7739,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4614,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1759 u100 100),Z5364,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7112 u24 24) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3566⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨Z1095,Z4833,Z1095,Z1095⟩,⟨Z1999,(R Z5564 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2719 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4116,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1357,(R Z4981 u100 100),Z1357,Z1357⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨Z2978,(R (R Z7655 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u91 Z546 91),Z4416,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1505 29),Z5238,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2272,Z6850,Z2272,Z2272⟩,⟨Z3341,Z7766,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4675,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5410,Z1819,Z1819⟩,⟨(R u128 Z2473 128),(R (R Z7198 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u27 27),Z4769,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1839,Z5457,Z1839,Z1839⟩,⟨Z2522,(R (R Z7305 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),Z4884,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2047 56),(R Z5625 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2780,Z7495,Z2780,Z2780⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4246,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1409 91),Z5023,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2212,Z6770,Z2212,Z2212⟩,⟨(R u60 Z3061 60),(R (R Z7682 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z581,Z4519,Z581,Z581⟩,⟨(R u93 Z1581 93),Z5280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7801,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z4793,Z1005,Z1005⟩,⟨Z1945,Z5492,Z1945,Z1945⟩,⟨(R u49 Z2588 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z4056,Z283,Z283⟩,⟨(R Z1278 u27 27),Z4938,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2116 109),Z5718,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7580,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4314,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u91 Z1441 91),(R Z5198 u100 100),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2236,Z6800,Z2236,Z2236⟩,⟨(R u128 Z3195 128),Z7715,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z611,(R Z4567 u100 100),Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5325,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),Z7010,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z4817,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1973,(R Z5542 u100 100),Z1973,Z1973⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7441 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z317,(R Z4092 u103 103),Z317,Z317⟩,⟨Z1335,Z4960,Z1335,Z1335⟩,⟨Z2164,(R (R Z5766 u100 100) u103 103),Z2164,Z2164⟩,⟨(R u49 Z2913 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4378,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1484 93),Z5220,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),(R (R Z6827 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,Z7744,Z3317,Z3317⟩⟩,⟨⟨Z767,(R Z4623 u103 103),Z767,Z767⟩,⟨Z1763,(R (R Z5374 u100 100) u103 103),Z1763,Z1763⟩,⟨(R u109 Z2412 109),Z7129,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3596⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,⟨(R Z1118 u24 24),(R Z4851 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2030,Z5599,Z2030,Z2030⟩,⟨(R u56 Z2736 56),(R (R Z7463 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4202,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1389 91),Z4985,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2185,(R Z5826 u103 103),Z2185,Z2185⟩,⟨Z2991,(R (R Z7660 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4436,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5242,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2291 u124 124),Z6856,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨Z906,Z4703,Z906,Z906⟩,⟨Z1823,(R Z5423 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2505 49),Z7244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨(R u113 Z2510 113),Z7259,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z1139,(R Z4861 u100 100),Z1139,Z1139⟩,⟨Z2035,(R Z5608 u100 100),Z2035,Z2035⟩,⟨(R u56 Z2749 56),(R (R Z7470 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z366,Z4218,Z366,Z366⟩,⟨(R u91 Z1394 91),(R Z5004 u103 103),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2191,(R (R Z6716 u16 16) u80 80),Z2191,Z2191⟩,⟨Z2997,(R (R Z7665 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u91 Z558 91),Z4446,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1531 93),Z5261,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),Z6861,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3399,Z7778,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z980 91),Z4775,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1894,(R Z5468 u100 100),Z1894,Z1894⟩,⟨(R u113 Z2549 113),Z7370,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨Z1187,Z4922,Z1187,Z1187⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5636,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z2786 u120 120),(R (R Z7507 u24 24) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4260,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R Z5031 u103 103),Z1424,Z1424⟩,⟨Z2219,(R (R Z6783 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3072 60),Z7697,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4535,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1606,(R Z5290 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2332 45),(R (R Z6972 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7809,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3771,Z87,Z87⟩,⟨Z1023,Z4802,Z1023,Z1023⟩,⟨Z1956,(R Z5511 u100 100),Z1956,Z1956⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4068,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R Z4944 u103 103),Z1307,Z1307⟩,⟨Z2145,(R Z5730 u103 103),Z2145,Z2145⟩,⟨(R u56 Z2843 56),Z7607,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z489,(R Z4338 u103 103),Z489,Z489⟩,⟨Z1450,Z5203,Z1450,Z1450⟩,⟨Z2241,Z6810,Z2241,Z2241⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7727,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4584 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5341,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1065,Z4824,Z1065,Z1065⟩,⟨Z1983,Z5552,Z1983,Z1983⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7448 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z329,Z4100,Z329,Z329⟩,⟨Z1346,(R Z4969 u100 100),Z1346,Z1346⟩,⟨Z2172,(R Z5789 u103 103),Z2172,Z2172⟩,⟨(R u113 Z2939 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4391 u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1493 93),(R Z5227 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2257,Z6841,Z2257,Z2257⟩,⟨Z3325,Z7750,Z3325,Z3325⟩⟩,⟨⟨(R Z776 u77 77),(R Z4642 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1791,(R Z5391 u103 103),Z1791,Z1791⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4742,Z931,Z931⟩,⟨Z1832,Z5436,Z1832,Z1832⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3983,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1144 u88 88),Z4869,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2039,(R Z5612 u100 100),Z2039,Z2039⟩,⟨Z2759,(R (R Z7475 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4223 u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u91 Z1401 91),Z5010,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2199,(R (R Z6749 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u91 Z3041 91),(R (R Z7671 u24 24) u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z568,Z4452,Z568,Z568⟩,⟨(R u29 Z1555 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2306 45),Z6867,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3425,Z7785,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z4779,Z992,Z992⟩,⟨(R Z1920 u103 103),Z5476,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4028,Z263,Z263⟩,⟨(R Z1196 u88 88),(R Z4927 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,(R Z5708 u100 100),Z2083,Z2083⟩,⟨(R u56 Z2794 56),Z7546,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨(R u60 Z1428 60),Z5040,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2224,(R (R Z6787 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R u60 Z3077 60) u64 64),Z7705,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z595,(R Z4555 u100 100),Z595,Z595⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5301,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6992,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3465,Z7819,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z4806,Z1030,Z1030⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4079,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1322,Z4952,Z1322,Z1322⟩,⟨Z2152,Z5741,Z2152,Z2152⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7633 u24 24) u88 88),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z501,Z4343,Z501,Z501⟩,⟨(R Z1465 u124 124),Z5211,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2245 60),(R (R Z6820 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7735,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4599,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1736,Z5347,Z1736,Z1736⟩,⟨(R u45 Z2393 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R Z4830 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1993,(R Z5559 u103 103),Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z4104,Z340,Z340⟩,⟨Z1354,Z4974,Z1354,Z1354⟩,⟨Z2177,Z5796,Z2177,Z2177⟩,⟨(R u60 Z2959 60),(R (R Z7652 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z543,Z4404,Z543,Z543⟩,⟨(R u29 Z1502 29),Z5233,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2261 60),Z6846,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3335,Z7756,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5401,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2466,(R (R Z7194 u16 16) u80 80),Z2466,Z2466⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4746,Z936,Z936⟩,⟨Z1836,(R Z5454 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2518 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3996,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R Z4877 u103 103),Z1148,Z1148⟩,⟨(R u56 Z2044 56),Z5619,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2777,(R (R Z7489 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z392,Z4231,Z392,Z392⟩,⟨(R u91 Z1406 91),(R Z5016 u100 100),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2209,Z6758,Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R (R Z7676 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z575,(R Z4515 u100 100),Z575,Z575⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5277 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2315 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,Z7797,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z4790,Z999,Z999⟩,⟨Z1934,(R Z5483 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2557 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z4043,Z270,Z270⟩,⟨Z1200,Z4931,Z1200,Z1200⟩,⟨Z2107,(R Z5712 u100 100),Z2107,Z2107⟩,⟨(R u63 Z2807 63),(R (R Z7570 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z471 14),Z4294,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1432 60),Z5193,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2231,(R (R Z6794 u24 24) u88 88),Z2231,Z2231⟩,⟨(R (R Z3181 u61 61) u64 64),Z7709,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z605,(R Z4563 u100 100),Z605,Z605⟩,⟨(R (R Z1653 u80 80) u88 88),Z5318,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2356 109),Z7001,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,Z7840,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z4813,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1969,(R Z5534 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2617 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z4087,Z310,Z310⟩,⟨Z1329,Z4957,Z1329,Z1329⟩,⟨Z2159,(R Z5759 u100 100),Z2159,Z2159⟩,⟨(R u49 Z2895 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4362,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1474 29),Z5215,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2249,(R (R Z6824 u24 24) u88 88),Z2249,Z2249⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7741,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4615,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1760 u100 100),(R Z5365 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u45 Z2397 45),(R (R Z7114 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3569⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨Z1114,Z4836,Z1114,Z1114⟩,⟨Z2000,Z5572,Z2000,Z2000⟩,⟨(R u113 Z2726 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4190,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,Z4982,Z1358,Z1358⟩,⟨Z2182,(R Z5817 u103 103),Z2182,Z2182⟩,⟨Z2979,(R (R Z7656 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z547,Z4426,Z547,Z547⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5239 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2275,Z6851,Z2275,Z2275⟩,⟨Z3351,Z7769,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5418,Z1820,Z1820⟩,⟨(R u128 Z2475 128),(R (R Z7199 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z962 u27 27),Z4770,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1840,Z5458,Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z7323,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),Z4887,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2048,(R Z5626 u103 103),Z2048,Z2048⟩,⟨(R Z2781 u120 120),(R (R Z7501 u24 24) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4247,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1410 91),Z5024,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2213,Z6772,Z2213,Z2213⟩,⟨(R u60 Z3062 60),(R (R Z7683 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z585,(R Z4523 u103 103),Z585,Z585⟩,⟨(R u93 Z1582 93),Z5283,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6939 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3454,Z7803,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z4794,Z1009,Z1009⟩,⟨Z1946,Z5494,Z1946,Z1946⟩,⟨(R u49 Z2589 49),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4061,Z285,Z285⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4939,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7582,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4318,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u91 Z1442 91),Z5199,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2237,(R (R Z6806 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u128 Z3197 128),Z7716,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4568 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5329,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),Z7016,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),(R Z4818 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1974,(R (R Z5543 u100 100) u103 103),Z1974,Z1974⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7444 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z318,Z4094,Z318,Z318⟩,⟨Z1337,Z4961,Z1337,Z1337⟩,⟨Z2165,(R Z5769 u100 100),Z2165,Z2165⟩,⟨(R u113 Z2921 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨(R u93 Z1485 93),Z5222,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6831,Z2253,Z2253⟩,⟨Z3319,Z7745,Z3319,Z3319⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4625 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1765,(R Z5377 u100 100),Z1765,Z1765⟩,⟨(R u109 Z2421 109),Z7147,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3613⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R Z1119 u24 24),Z4852,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2031,(R Z5600 u103 103),Z2031,Z2031⟩,⟨(R u56 Z2737 56),(R (R Z7464 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z353,Z4210,Z353,Z353⟩,⟨(R u91 Z1390 91),Z4986,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2186,(R Z5830 u103 103),Z2186,Z2186⟩,⟨(R Z2993 u124 124),(R (R Z7661 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4439 u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5245,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6857,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3385,Z7773,Z3385,Z3385⟩⟩,⟨⟨Z907,Z4704,Z907,Z907⟩,⟨Z1824,Z5424,Z1824,Z1824⟩,⟨(R u113 Z2506 113),Z7245,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨Z1829,(R Z5433 u100 100),Z1829,Z1829⟩,⟨(R u113 Z2511 113),Z7266,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,⟨Z1140,(R Z4863 u100 100),Z1140,Z1140⟩,⟨(R u56 Z2036 56),(R (R Z5609 u100 100) u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2750 56),(R (R Z7471 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4219,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u91 Z1395 91),Z5005,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2193,(R (R Z6719 u24 24) u88 88),Z2193,Z2193⟩,⟨(R Z2998 u124 124),(R (R Z7667 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z560,Z4447,Z560,Z560⟩,⟨(R u93 Z1533 93),Z5262,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),Z6863,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3412,Z7779,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R Z4776 u103 103),Z985,Z985⟩,⟨(R u109 Z1905 109),(R Z5471 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2550 113),Z7371,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4019 u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1192,Z4923,Z1192,Z1192⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5638,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2787,(R (R Z7508 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R Z5034 u103 103),Z1425,Z1425⟩,⟨Z2220,(R (R Z6784 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u60 Z3073 60) u64 64),Z7698,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4536,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5293,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6973 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3462,Z7812,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z1024,(R Z4803 u100 100),Z1024,Z1024⟩,⟨Z1957,Z5512,Z1957,Z1957⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4070,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1315,Z4946,Z1315,Z1315⟩,⟨Z2146,Z5732,Z2146,Z2146⟩,⟨(R u56 Z2846 56),Z7609,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z495,(R Z4339 u103 103),Z495,Z495⟩,⟨Z1451,Z5206,Z1451,Z1451⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7730,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4591 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5342 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4827,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,Z5553,Z1984,Z1984⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7450 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z331,Z4101,Z331,Z331⟩,⟨Z1347,Z4970,Z1347,Z1347⟩,⟨Z2174,(R Z5790 u103 103),Z2174,Z2174⟩,⟨Z2946,(R (R Z7648 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z539,(R Z4392 u103 103),Z539,Z539⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5228,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u60 Z2258 60),Z6842,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3327,Z7751,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,(R Z5392 u103 103),Z1811,Z1811⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z4743 u103 103),Z932,Z932⟩,⟨Z1833,Z5437,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3984,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1145 u88 88),Z4871,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2040 56),(R Z5615 u100 100),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2768,(R (R Z7476 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z380,(R Z4224 u103 103),Z380,Z380⟩,⟨(R u91 Z1402 91),(R (R Z5013 u100 100) u103 103),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2203,Z6754,Z2203,Z2203⟩,⟨(R u91 Z3045 91),(R (R Z7673 u24 24) u88 88),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z569,Z4462,Z569,Z569⟩,⟨(R u29 Z1556 29),(R Z5270 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6869,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3427,Z7788,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,Z4782,Z993,Z993⟩,⟨Z1924,Z5479,Z1924,Z1924⟩,⟨(R u113 Z2554 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4031,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1197 u88 88),Z4928,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5709 u100 100) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (R Z7567 u24 24) u88 88),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4282 u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1429 60),Z5042,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2225,(R (R Z6788 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),Z7706,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z599,(R Z4556 u100 100),Z599,Z599⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5314,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),Z6993,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,Z7820,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z4807,Z1031,Z1031⟩,⟨Z1966,Z5516,Z1966,Z1966⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R Z4081 u100 100),Z300,Z300⟩,⟨Z1323,Z4953,Z1323,Z1323⟩,⟨Z2156,(R (R Z5753 u100 100) u103 103),Z2156,Z2156⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7634 u24 24) u88 88),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z505,Z4346,Z505,Z505⟩,⟨(R u29 Z1468 29),(R Z5212 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,(R (R Z6821 u24 24) u88 88),Z2246,Z2246⟩,⟨(R u128 Z3306 128),Z7736,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4602,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1755,Z5350,Z1755,Z1755⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7109 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3559⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u93 Z1083 93),Z4831,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,(R Z5560 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,Z4114,Z343,Z343⟩,⟨Z1355,Z4977,Z1355,Z1355⟩,⟨Z2178,Z5802,Z2178,Z2178⟩,⟨(R u60 Z2961 60),(R (R Z7653 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u91 Z544 91),Z4414,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5236,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u60 Z2262 60),Z6848,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3337,Z7757,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1815 u100 100),Z5403,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u128 Z2467 128),(R (R Z7195 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z946,Z4749,Z946,Z946⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R Z4878 u103 103),Z1164,Z1164⟩,⟨Z2045,Z5620,Z2045,Z2045⟩,⟨Z2778,Z7490,Z2778,Z2778⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4235,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1407 91),(R Z5019 u100 100),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2210,(R (R Z6764 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3056 60),(R (R Z7678 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,(R Z4516 u100 100),Z579,Z579⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5278,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2318 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,Z7799,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R Z4791 u103 103),Z1003,Z1003⟩,⟨Z1940,(R Z5486 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2558 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4044,Z276,Z276⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R Z5715 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7571 u24 24) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4296,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1433 60),Z5195,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2232,Z6795,Z2232,Z2232⟩,⟨(R (R Z3182 u61 61) u64 64),Z7710,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R Z4564 u100 100),Z606,Z606⟩,⟨Z1659,Z5321,Z1659,Z1659⟩,⟨(R u109 Z2357 109),Z7002,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3831,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),Z4815,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1971,Z5535,Z1971,Z1971⟩,⟨Z2628,(R (R Z7438 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z314,Z4088,Z314,Z314⟩,⟨Z1330,(R Z4958 u103 103),Z1330,Z1330⟩,⟨Z2160,(R (R Z5761 u100 100) u103 103),Z2160,Z2160⟩,⟨(R u49 Z2901 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z509,Z4364,Z509,Z509⟩,⟨(R u29 Z1477 29),Z5216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),(R (R Z6825 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),Z7742,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4616,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1761 u100 100),Z5367,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7115 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3589⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨(R Z1116 u24 24),(R Z4849 u100 100),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2001,Z5575,Z2001,Z2001⟩,⟨(R Z2731 u125 125),(R (R Z7461 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z350 u103 103),Z4194,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1359,(R Z4983 u103 103),Z1359,Z1359⟩,⟨Z2183,(R Z5821 u103 103),Z2183,Z2183⟩,⟨Z2989,(R (R Z7657 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u91 Z548 91),(R Z4431 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1507 29),Z5240,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2281,Z6853,Z2281,Z2281⟩,⟨Z3352,Z7770,Z3352,Z3352⟩⟩,⟨⟨Z883,Z4686,Z883,Z883⟩,⟨Z1821,(R Z5421 u100 100),Z1821,Z1821⟩,⟨(R u128 Z2478 128),(R (R Z7232 u24 24) u88 88),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z4771,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1844,Z5459,Z1844,Z1844⟩,⟨(R u49 Z2529 49),Z7344,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4013,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),Z4889,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2049 56),(R Z5627 u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2782 u120 120),(R (R Z7503 u24 24) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4248,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1411 91),Z5027,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2214,(R (R Z6780 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u60 Z3066 60),Z7688,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4530,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5285 u103 103),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2329,(R (R Z6941 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3455,Z7804,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u24 24),Z4797,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1948,Z5497,Z1948,Z1948⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z4062,Z286,Z286⟩,⟨(R u93 Z1286 93),Z4941,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7589,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),Z4320,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u91 Z1444 91),(R Z5200 u103 103),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,⟨(R u128 Z3198 128),Z7719,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4571 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5330 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2363 109),Z7060,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z4819,Z1042,Z1042⟩,⟨Z1975,(R Z5545 u100 100),Z1975,Z1975⟩,⟨(R u60 Z2648 60),(R (R Z7445 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z320,Z4095,Z320,Z320⟩,⟨Z1342,Z4964,Z1342,Z1342⟩,⟨Z2166,(R Z5772 u100 100),Z2166,Z2166⟩,⟨(R u113 Z2927 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R Z4384 u100 100),Z519,Z519⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),Z6833,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,Z7746,Z3320,Z3320⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4627 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1770,(R Z5380 u100 100),Z1770,Z1770⟩,⟨Z2435,Z7148,Z2435,Z2435⟩,Z3614⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R Z1121 u24 24),Z4853,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2032,Z5601,Z2032,Z2032⟩,⟨Z2742,(R (R Z7465 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z354,Z4211,Z354,Z354⟩,⟨(R u91 Z1391 91),Z4989,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2187,Z5838,Z2187,Z2187⟩,⟨(R Z2994 u124 124),(R (R Z7662 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4440 u103 103),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1527 93),(R Z5258 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6858,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3392,Z7774,Z3392,Z3392⟩⟩,⟨⟨Z920,Z4734,Z920,Z920⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨(R u113 Z2507 113),Z7248,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31369 ok31369)
