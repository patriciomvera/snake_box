import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162487) (lf 96766955749396) (lf 57349)) (node (lf 101715094462613) (lf 6420241640352802766872) (lf 101715094462613) (lf 101715094462613)) (node (lf 1040449) (lf 139650057355316) (lf 1040449) (lf 1040449)) (node (lf 7315693605) (lf 137999715991588) (lf 7315693605) (lf 7315693605))) (node (node (lf 13355901063) (lf 1144003926019784732) (lf 107763280150566) (lf 13355901063)) (node (lf 15503646887) (lf 7527046286976412385308) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936173) (lf 1130517868833275972) (lf 17248936173) (lf 17248936173))) (node (node (lf 7527046286980976582794) (lf 13423370312) (lf 135255768875116) (lf 7527046286980976582794)) (node (lf 1071953480082866342) (lf 9371756724247253647390) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1008921229187940496) (lf 1130533258238197772) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056435) (lf 78074452492296) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190675) (lf 95667175669776) (lf 1107982273275953200) (lf 99516071190675)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 16845553686) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 6789140486433576091660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 1335363) (lf 6789194534027151147028) (lf 1597575)) (node (lf 19059154956) (lf 7084360455804573614104) (lf 19059154956) (lf 19059154956)) (node (lf 614467) (lf 9371864823832450269238) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 936839992360697894) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004103) (lf 783720897659125804) (lf 129754184122416) (lf 13490004103)) (node (lf 101166882275492) (lf 100066027552796) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699776136) (lf 1130493675550572552) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577896691) (lf 1130517868967493702) (lf 16577896691) (lf 16577896691))) (node (node (lf 6420178585566483398790) (lf 1144030864524427348) (lf 792723701350400036) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 7527172388865490616350) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623812) (lf 1130494775464869902) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249067233) (lf 9127657480) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822122132367603810436) (lf 8264961079325340647440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107986125593821334) (lf 7379517380278345973806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 137998776467478) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 792710506137124876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 135249997512726) (lf 4630683653)) (node (lf 319523) (lf 7527136356769936703512) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919140266056) (lf 1130511270421233712) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 11476787339) (lf 918829992434565166) (lf 13154189380) (lf 11476787339)) (node (lf 59926403915789) (lf 8265060165114212745244) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1062934733338279944) (lf 114912724082829) (lf 114912724082829)) (node (lf 134705544077493) (lf 138002668781648) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44533509398537) (lf 9371630615761105649680) (lf 1153029267752779812) (lf 44533509398537)) (node (lf 12148170899) (lf 9371954882630858309662) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1130534357884059662) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 936823495189987336) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 9371864802941729341456) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 7822338317239982850094) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474257) (lf 16845930564) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391829) (lf 6051207674188580175886) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617319431) (lf 774708756574732316) (lf 82470352125974) (lf 2617319431)) (node (lf 15369281669) (lf 139648178307096) (lf 15369281669) (lf 15369281669)) (node (lf 1035937878814244998) (lf 116561655005256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307900154029) (lf 1130538758212337712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049483) (lf 1144013272338382900) (lf 134154378182736) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 8264916051025648255006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 747682759690207244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204310421687) (lf 130852286480488) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 936845489248239752) (lf 7526983229984559317008) (lf 1153051257985663012) (lf 936845489248239752)) (node (lf 134702322573477) (lf 7896017206044386557996) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603545) (lf 891797948303196180) (lf 48934106603545) (lf 48934106603545)) (node (lf 3391773) (lf 1153003977374351372) (lf 3391773) (lf 3391773))) (node (node (lf 7896026205551489900678) (lf 85772107743256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 8264961099116549947444) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 16846340214) (lf 1990887) (lf 1990887)) (node (lf 3178857) (lf 7231862345302922264590) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 9932832788) (lf 155655)) (node (lf 84122707067016) (lf 94568200896536) (lf 84122707067016) (lf 84122707067016)) (node (lf 385055) (lf 7527136373262611120182) (lf 385055) (lf 385055)) (node (lf 16443613413) (lf 1130534359360454692) (lf 16443613413) (lf 16443613413))) (node (node (lf 13745036271623) (lf 810737553727979550) (lf 11140923430) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 8265105231896812109908) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248936113) (lf 138001863475268) (lf 17248936113) (lf 17248936113))) (node (node (lf 25840603766799) (lf 13691543628) (lf 135256305746036) (lf 25840603766799)) (node (lf 1450033) (lf 100066161770526) (lf 1450033) (lf 1450033)) (node (lf 16309199059) (lf 1130537656284774412) (lf 16309199059) (lf 16309199059)) (node (lf 2089087) (lf 6493920521460625080328) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283283) (lf 9371729694952907980816) (lf 891813888269008952) (lf 117110136283283)) (node (lf 7986405415) (lf 9371864818334892130348) (lf 7986405415) (lf 7986405415)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 3178801) (lf 738667311682322444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 878285499884830736) (lf 891794095985967124) (lf 1335443)) (node (lf 990895282651873428) (lf 7822230218754297856024) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 139650191573046) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 91269867831334) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268778629) (lf 900814494413422636) (lf 17181311024) (lf 10268778629)) (node (lf 101166882259080) (lf 7527136358968959959068) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758980235) (lf 1130500272620437512) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 138001997692998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908614) (lf 5756068777307456864272) (lf 7305739405685070168100) (lf 783713206245908614)) (node (lf 11879702673) (lf 112160789856286) (lf 11879702673) (lf 11879702673)) (node (lf 117112149942421) (lf 1130511268139532302) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105537) (lf 135249057988616) (lf 2105537) (lf 2105537))) (node (node (lf 7822230220957885309060) (lf 105562780467216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 7896026214343152943150) (lf 35737953558553) (lf 35737953558553)) (node (lf 17114603743) (lf 1130537656955863062) (lf 17114603743) (lf 17114603743)) (node (lf 3227973) (lf 882782498684698636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 1144021517400522768) (lf 6789140491931134230550) (lf 11074084997)) (node (lf 1466531) (lf 8265006119719660945432) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 117660629778496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545496281162) (lf 1130517867491098672) (lf 1630363545496281162) (lf 1630363545496281162))) (node (node (lf 15944059559947) (lf 1008901984982138926) (lf 17181474884) (lf 15944059559947)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1098963530357309448) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975031351) (lf 1130534362313244752) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015053) (lf 7084252365015470014480) (lf 9002902910864219226148) (lf 97316511015053)) (node (lf 16308920467) (lf 7527055302971760164908) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419557713788950) (lf 698140415546802196) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293449) (lf 140746616012808) (lf 3293449) (lf 3293449))) (node (node (lf 118209782161559) (lf 139647641436176) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 117659421818926) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668560) (lf 16846028880) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211609) (lf 101164599672846) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764852231) (lf 810737553593761820) (lf 101166076067876) (lf 4764852231)) (node (lf 125906229436549) (lf 9371909843336049639448) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 7896161336625625464904) (lf 44535120453701) (lf 44535120453701)) (node (lf 1067481769849749676) (lf 1130512370469748792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95117487743109) (lf 954863187500105782) (lf 15838576728) (lf 95117487743109)) (node (lf 61026184060967) (lf 7527055295275178770462) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395921) (lf 1130504670935449612) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372058511608756486326) (lf 135250333057128) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013707411) (lf 6641602564839673528336) (lf 7231952435987167510576) (lf 12013707411)) (node (lf 134702591025317) (lf 100067101294636) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 85222083985428) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 101164465455116) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301653) (lf 9371648634557661675544) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 105565196386356) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 1130494776941264932) (lf 1925315) (lf 1925315)) (node (lf 3309929) (lf 9076536752677232869390) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 135249863294996) (lf 1106053)) (node (lf 101165338624136) (lf 6715398552731947221016) (lf 101165338624136) (lf 101165338624136)) (node (lf 175926222979120) (lf 8265006136212335362102) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443547813) (lf 1130538757407031332) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760533807327459983364) (lf 918823944785068062) (lf 135251071254566) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 6715425576528734748700) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614661) (lf 698136016694919176) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906513073) (lf 1130534361507938372) (lf 15906513073) (lf 15906513073))) (node (node (lf 9961448981879765196806) (lf 1144026468625399884) (lf 747687704002871332) (lf 9961448981879765196806)) (node (lf 35737416605713) (lf 9371765731446508404766) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 1130484879860072462) (lf 16309182611) (lf 16309182611)) (node (lf 9445881521099734106334) (lf 90169080578056) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516071190661) (lf 7822230214356251344912) (lf 107759119564868) (lf 99516071190661)) (node (lf 135802102669479) (lf 9371900847131911159852) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 882790749182656534) (lf 1728667) (lf 1728667)) (node (lf 3424565) (lf 9076536751577721241612) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 774708755769425936) (lf 90170020102166) (lf 872488965)) (node (lf 157232243326990) (lf 7379517368183718068248) (lf 157232243326990) (lf 157232243326990)) (node (lf 97926090784102505085681668) (lf 9371909859828724056118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1071947981182058534) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 11544059948) (lf 12348751928) (lf 110511187435657)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852433461) (lf 1130534361642156102) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175854093) (lf 6641512492847125954576) (lf 9002839860469435924516) (lf 26939175854093)) (node (lf 106114751766673) (lf 116558836432926) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 1130517865209397262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 7674638242969750470664) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 7527172381168909221904) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 105564793733166) (lf 12416639157) (lf 12416639157)) (node (lf 17114587295) (lf 16845668388) (lf 17114587295) (lf 17114587295)) (node (lf 3211591) (lf 8707754992490189996044) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 738672809240461334) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 9371846792941266337816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736550504451858498) (lf 8265096213702441074752) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9224444023324234301610) (lf 138000521297968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 864790095440904244) (lf 129755660517446) (lf 42333143965709)) (node (lf 130304007577741) (lf 9371954881531346681884) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 698136016963354636) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880247) (lf 16845176920) (lf 16577880247) (lf 16577880247))) (node (node (lf 114910844559503) (lf 7822122127965194256400) (lf 1062939679261392932) (lf 114910844559503)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 747682760227078164) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 7674485122781442850828) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488007) (lf 5829873772398985314328) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581241) (lf 8265096203806836424750) (lf 1581241) (lf 1581241)) (node (lf 843843) (lf 2056296) (lf 843843) (lf 843843)) (node (lf 3375457) (lf 9530310670) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 878307490923020316) (lf 11006574628) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 6715326497336932417564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718443) (lf 1130533261190987832) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 918839888039215168) (lf 2097240) (lf 112711552868493)) (node (lf 97318524510351) (lf 8264925058224903012382) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 1130512367516958732) (lf 14027432137) (lf 14027432137)) (node (lf 17248985273) (lf 1130537662727225452) (lf 17248985273) (lf 17248985273))) (node (node (lf 1220629) (lf 7527046280379342618640) (lf 1153022671488221232) (lf 1220629)) (node (lf 134702859460757) (lf 7527136367765052981292) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691760790363645214744) (lf 1062934734143586324) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227941) (lf 9395961868) (lf 3227941) (lf 3227941))) (node (node (lf 48932092846103) (lf 6715326495137909162008) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559197) (lf 7822320306140008218676) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 1130504672546062372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195245) (lf 792711605648752654) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 6789140490831622602772) (lf 1597573)) (node (lf 1269899) (lf 95667712540696) (lf 1269899) (lf 1269899)) (node (lf 140750441906352) (lf 112162400469046) (lf 140750441906352) (lf 140750441906352)) (node (lf 7449944167) (lf 882796796832153638) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205143287027277828) (lf 954852741804097566) (lf 108863462883376) (lf 9740205143287027277828)) (node (lf 11879620745) (lf 9371756723147742019612) (lf 11879620745) (lf 11879620745)) (node (lf 114362699792580) (lf 1130485978969063432) (lf 114362699792580) (lf 114362699792580)) (node (lf 1153052362329948336) (lf 1130538759554515012) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 96216999387271) (lf 17047249022) (lf 1153012775078117412) (lf 96216999387271)) (node (lf 106114751783085) (lf 7822284265248361283614) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610181) (lf 16845488142) (lf 64327403610181) (lf 64327403610181)) (node (lf 1148555360443678942) (lf 107761266884616) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117108525670533) (lf 7379517363785671557136) (lf 108858631192646) (lf 117108525670533)) (node (lf 828762948696850582) (lf 7527082325669036064814) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305045) (lf 1130517865746268182) (lf 15101305045) (lf 15101305045)) (node (lf 3277113) (lf 8707610877302113878028) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 810737552788455440) (lf 108861718052886) (lf 1409392645)) (node (lf 122056462254222) (lf 7896026202248525037592) (lf 122056462254222) (lf 122056462254222)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 1107976778201088038) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 1144021519279570988) (lf 17181376568) (lf 1138699)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1130517864806744072) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706483601589) (lf 140754334302278) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44533509398543) (lf 7526956208386795044880) (lf 882795692824231972) (lf 44533509398543)) (node (lf 1581233) (lf 7896161313535881281566) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 137998239596558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 882780300735184904) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301523) (lf 9371846788543219826704) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719513) (lf 109962840309806) (lf 106115288719513) (lf 106115288719513)) (node (lf 23623114840) (lf 16845766704) (lf 23623114840) (lf 23623114840)) (node (lf 3342663) (lf 140746884317196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 1144003925751349272) (lf 1153022669743390742) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 9371864807339775852568) (lf 11611185285) (lf 11611185285)) (node (lf 118210990497927) (lf 9371954901322555981888) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315497005) (lf 1130534360165761072) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 954862087988478004) (lf 13959364688) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 7084324430306089467934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 10403020812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781975) (lf 138005084799064) (lf 16577781975) (lf 16577781975))) (node (node (lf 936828446616682632) (lf 6420178585559972954128) (lf 1107975676206317604) (lf 936828446616682632)) (node (lf 1387172460461588500) (lf 7379508371979579588652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108003719927611542) (lf 828747553519894548) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157))) (node (node (lf 6715326495144419672198) (lf 6715317487938654404632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 7084369478396991160372) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 135250937036836) (lf 10134610055)) (node (lf 12282355879) (lf 9371657643955939688476) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 9371900864724097204300) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 1130538758749208632) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 1144021520621748288) (lf 16509747304) (lf 112711552966797)) (node (lf 96218744414351) (lf 7527082316872943042590) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 137998105247756) (lf 15101206729) (lf 15101206729)) (node (lf 16510779576) (lf 5239505895649074839560) (lf 16510779576) (lf 16510779576))) (node (node (lf 46732801155093) (lf 6715398548333900709904) (lf 1153029268558086192) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8265006130714777223212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 23220338762) (lf 1130537656821645332) (lf 23220338762) (lf 23220338762)) (node (lf 3162407) (lf 134149814779916) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846089) (lf 7822131139562495524888) (lf 48932092846089) (lf 48932092846089)) (node (lf 864795044384964764) (lf 7896125296833490157620) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258181) (lf 1130512369127571492) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 82473304375316) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 101165002326036) (lf 90117)) (node (lf 101715094462601) (lf 6715389545532692463640) (lf 101715094462601) (lf 101715094462601)) (node (lf 450607) (lf 7896161325630509187124) (lf 450607) (lf 450607)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549))) (node (node (lf 13356032135) (lf 1144021518205829148) (lf 108862791794726) (lf 13356032135)) (node (lf 15503515783) (lf 94568469331996) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 123159664394326) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960209) (lf 107762542116932) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046286980775231620) (lf 954873083104755784) (lf 17181802604) (lf 7527046286980775231620)) (node (lf 1071953480082866318) (lf 7084369466302363254814) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728595) (lf 1071941932861472780) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 6493893499862860808200) (lf 2056427) (lf 2056427))) (node (node (lf 117108257235091) (lf 7822203192758487072784) (lf 140749300236336) (lf 117108257235091)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 3326247) (lf 7231862344203410636812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 684626310546522128) (lf 792714904183635988) (lf 1204363)) (node (lf 103914386137229) (lf 7379508360984463310872) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1130517866820010022) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 810742501865848876) (lf 130853695766576) (lf 84122371432581)) (node (lf 96768164659336) (lf 7822239228152575868956) (lf 96768164659336) (lf 96768164659336)) (node (lf 7181279307) (lf 747682759421771784) (lf 7181279307) (lf 7181279307)) (node (lf 16443662515) (lf 108862053744710) (lf 16443662515) (lf 16443662515))) (node (node (lf 711647915559436422) (lf 1144030866671910996) (lf 9076590807967389319204) (lf 711647915559436422)) (node (lf 1450159) (lf 109961766567966) (lf 1450159) (lf 1450159)) (node (lf 12544182333624451366932) (lf 792718756098211854) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249067201) (lf 129751499767816) (lf 17249067201) (lf 17249067201))) (node (node (lf 7822230220957885309074) (lf 9371765723749927010320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 7527091332868290822190) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 1130533258909286422) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 792710507210866700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 954870333050617872) (lf 17181098006) (lf 4630814725)) (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 197919140249672) (lf 891809493645049904) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 13624270987) (lf 918841538044854318) (lf 129755526299716) (lf 13624270987)) (node (lf 1351106279510409228) (lf 9371864809538799108124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871749) (lf 1130533257969762312) (lf 130305886871749) (lf 130305886871749)) (node (lf 1103514964915290292) (lf 1062963871671484496) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10035389090457605750796) (lf 5829873768000938803216) (lf 891802892078989348) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 6715398563727063498796) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 1098963530759962638) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178761) (lf 1153035862943596552) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 116557896908816) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 7896125293534955274286) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564942032) (lf 13288824902) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424597) (lf 90169483231246) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764803079) (lf 878296495806578716) (lf 140747555405846) (lf 4764803079)) (node (lf 99517413499013) (lf 7896161310237346398232) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 117661166649416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 882806692436803640) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093899) (lf 1144021519816441908) (lf 135253889826896) (lf 112710479093899)) (node (lf 1433647) (lf 9371720695450234617886) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1130494775330652172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140204310323415) (lf 138004682096744) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1204243) (lf 86871082516496) (lf 1153018272770555942) (lf 1204243)) (node (lf 103916265447589) (lf 8264952087519248678956) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 1130512368053829652) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 90169349013516) (lf 3440925) (lf 3440925))) (node (node (lf 7896026205551422750854) (lf 7822122132363240767512) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 9371765743541136310324) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 2097307) (lf 1892547) (lf 1892547)) (node (lf 3211625) (lf 7305649321597894688782) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286727) (lf 3187075) (lf 9932963860) (lf 286727)) (node (lf 101165338640532) (lf 7822194189957278826520) (lf 101165338640532) (lf 101165338640532)) (node (lf 1040431) (lf 105565330604086) (lf 1040431) (lf 1040431)) (node (lf 15906676933) (lf 1098968479434702884) (lf 15906676933) (lf 15906676933))) (node (node (lf 40133315338247) (lf 819744752982736926) (lf 129753513033766) (lf 40133315338247)) (node (lf 11879637157) (lf 7527055294175667142684) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 9371909876321398472788) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040730801) (lf 1062957274601717828) (lf 16040730801) (lf 16040730801))) (node (node (lf 81604190059559036492267526) (lf 13691805772) (lf 6789149506826970382372) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 7822239229252087496734) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1107970729880502284) (lf 14295916691) (lf 14295916691)) (node (lf 8523800687) (lf 82472499068936) (lf 8523800687) (lf 8523800687))) (node (node (lf 86321931657349) (lf 7084360451406527102992) (lf 891820484265033796) (lf 86321931657349)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 792718756635082774) (lf 1826971) (lf 1826971)) (node (lf 3211569) (lf 8707601870102859120652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 734172510832263184) (lf 891794097059708948) (lf 1597587)) (node (lf 990895282651873420) (lf 8264952076524132401176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 137999850209318) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370117) (lf 900827139401121836) (lf 107764488110136) (lf 110511187370117)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 828747552714588168) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 1062958374113345606) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 5829855753602429288464) (lf 828752497295687716) (lf 783713206178758790)) (node (lf 12953460909) (lf 7822338308443889827870) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206597) (lf 891797947900542990) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248821441) (lf 17180983304) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 7822284257551779889168) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 8264961095818015064110) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321375) (lf 1130538756467507222) (lf 15101321375) (lf 15101321375)) (node (lf 3293509) (lf 882782499758440460) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 734172511369134104) (lf 7231862349700968775702) (lf 13221568645)) (node (lf 1351717) (lf 9371810764144247308312) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 96767425839152) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 1144009973803499566) (lf 114362497499206) (lf 42333143932939)) (node (lf 97318390243469) (lf 139648446742556) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1130537656016338952) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798700558169410289718) (lf 1130537660848177232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114908697059469) (lf 7379400270195359711248) (lf 9076689887159191650340) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 95669054717996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 16845537300) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 78074720927756) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488019) (lf 8265096187314162008080) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515701) (lf 123156980039726) (lf 1515701) (lf 1515701)) (node (lf 140752589652176) (lf 1269848) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277145) (lf 107761669537806) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617434119) (lf 878300893853155356) (lf 107763145932836) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 6346391615862070296604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 936849887965347896) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 1144014371850010678) (lf 15972810840) (lf 112709673787525)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750363153) (lf 882790748511567884) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001717) (lf 138005219033192) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013723795) (lf 6715389541134645952528) (lf 828759094365454384) (lf 12013723795)) (node (lf 134702591025301) (lf 7822239236948668891180) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 137998642118676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3359007) (lf 107761535320076) (lf 3359007) (lf 3359007))) (node (node (lf 48929945346069) (lf 6346391613663047041048) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126003272882405530) (lf 8265006135112823734324) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1925283) (lf 792723704772952100) (lf 1925283) (lf 1925283)) (node (lf 3342697) (lf 1153011674090078222) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 17181081620) (lf 1138821)) (node (lf 1286299) (lf 7084333434206809341976) (lf 1286299) (lf 1286299)) (node (lf 106115490054320) (lf 9371810780636921724982) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369543845) (lf 792724804284579878) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205138888510980100) (lf 918841536971112478) (lf 17181229094) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 7084360458003596869660) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 1130481580922486792) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248690353) (lf 1098986071620747332) (lf 17248690353) (lf 17248690353))) (node (node (lf 87420906365067) (lf 14228676692) (lf 747687705076613156) (lf 87420906365067)) (node (lf 1369129474381430828) (lf 7379562407478526738462) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8929188018558074372242) (lf 698140415144149006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153061709118619886) (lf 91268592222216) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117108257235077) (lf 8264952072126085890064) (lf 140750642544708) (lf 117108257235077)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1130511268676403222) (lf 2056395) (lf 2056395)) (node (lf 3522869) (lf 6494001588452941152268) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 774698305241579536) (lf 91269531746326) (lf 1409359877)) (node (lf 122606218043535) (lf 7527091320773662916632) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490069641) (lf 13087637548) (lf 12348883000) (lf 13490069641)) (node (lf 15772016811) (lf 9371810766343270563868) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 891797947497889800) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724904574675183108148) (lf 1130537660177088582) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898509) (lf 6715299469142098378768) (lf 9076626836764408348708) (lf 44531361898509)) (node (lf 12953460909) (lf 117658348077086) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 85221681332238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 792708307113869320) (lf 3195139) (lf 3195139))) (node (node (lf 30238650327059) (lf 109960827043856) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 7822284274044454305838) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 11141341222) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1153030365653811212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 900809545872900120) (lf 9076536757075279380502) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 112160387203096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 9371900858127027437632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 1062946279485440048) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 900818892459933748) (lf 130855172161606) (lf 42334217707533)) (node (lf 103915460010125) (lf 6420241643651337650206) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 698139315498287116) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783975) (lf 138004547862616) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697043081) (lf 8264843985735028801552) (lf 1107975676206186532) (lf 114908697043081)) (node (lf 64325255864341) (lf 9371729710346070769708) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 1130494775867523092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244303) (lf 639588118806249484) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532423) (lf 6346382606463792283672) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 9371900848231422787630) (lf 12953526425) (lf 12953526425)) (node (lf 106994141370981130044981282) (lf 15838961772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408225) (lf 129751902421006) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134560903) (lf 900827138327379996) (lf 11006705700) (lf 10134560903)) (node (lf 10847144912193109418018) (lf 7084261378811794538524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874311) (lf 117661435084876) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 1071957876786708536) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 12886237248) (lf 15838576744) (lf 95118293049477)) (node (lf 97318524477583) (lf 9371729702649489375262) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724066449) (lf 936833944040112140) (lf 114912724066449) (lf 114912724066449)) (node (lf 17181884660) (lf 1130537662861443182) (lf 17181884660) (lf 17181884660))) (node (node (lf 15944596496403) (lf 94567664025616) (lf 7305793455477668479024) (lf 15944596496403)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438467608) (lf 1130533258775068692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260709) (lf 9396092940) (lf 3260709) (lf 3260709))) (node (node (lf 31337759285257) (lf 7084261376612771282968) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 882795697320525860) (lf 1876069) (lf 1876069)) (node (lf 3244397) (lf 1153018271159943182) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 7305649324896429572116) (lf 1138823)) (node (lf 1286173) (lf 7822203197156533583896) (lf 1286173) (lf 1286173)) (node (lf 140750441873584) (lf 7822338321638029361206) (lf 140750441873584) (lf 140750441873584)) (node (lf 7986815079) (lf 1130511269750145062) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907719) (lf 1144003926154002462) (lf 114361021104176) (lf 9731907719)) (node (lf 12416491657) (lf 7084369465202851627036) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 10402988040) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140753461969072) (lf 140750642962500) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 96217938927759) (lf 963886879429279828) (lf 7231916400593078714404) (lf 96217938927759)) (node (lf 97318524526737) (lf 7896071241543333707806) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105599) (lf 108860778528776) (lf 2105599) (lf 2105599))) (node (node (lf 117110136348821) (lf 100065222246416) (lf 140750776762438) (lf 117110136348821)) (node (lf 1107986675685277862) (lf 98967723868206) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 85222218203158) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1153012773467504652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 819744752043212816) (lf 114359276273686) (lf 2483134469)) (node (lf 999886538786652302) (lf 8264961083723387158552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 7896107289032050409536) (lf 112713432342661) (lf 112713432342661)) (node (lf 197919140266084) (lf 1130538757541249062) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1006739467) (lf 810743601377476654) (lf 108864805060676) (lf 1006739467)) (node (lf 26941055082509) (lf 9371846795140289593372) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 85221278679048) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547861) (lf 114359611883600) (lf 16443547861) (lf 16443547861))) (node (node (lf 26939175837705) (lf 83572547584016) (lf 882795693897973796) (lf 26939175837705)) (node (lf 1450129) (lf 9371900839435329765406) (lf 1450129) (lf 1450129)) (node (lf 1098999269653250196) (lf 1062934733740933134) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 1153029265873731592) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 112159850332176) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 7896107279136445759534) (lf 12953526455) (lf 12953526455)) (node (lf 23623114832) (lf 12349300792) (lf 23623114832) (lf 23623114832)) (node (lf 3162443) (lf 1153051256375050252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 1144021517937393688) (lf 882787996242837526) (lf 1105927)) (node (lf 15369347237) (lf 116558433779736) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044231) (lf 112163608428616) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429720636300764741676) (lf 1098975076504469552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321394720907) (lf 963869287243235380) (lf 13959495760) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 7379472335485979164702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 16845471756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781943) (lf 138005219033176) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674638247921714299016) (lf 6715326490739862650896) (lf 140748495061028) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553853078) (lf 1130504671472320532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3277079) (lf 1153002877862707212) (lf 3277079) (lf 3277079))) (node (node (lf 7895918115861830975622) (lf 7084252369413516525592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 7379517383576880857140) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 16375832692) (lf 1876163) (lf 1876163)) (node (lf 3539297) (lf 17181032462) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 17181212708) (lf 11208351879)) (node (lf 11745419399) (lf 6641602571436743295004) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 9371909871923351961676) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 891820488761327684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6346382602072256233604) (lf 918844286085726280) (lf 2097256) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 98966650126366) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085524113) (lf 85221547245580) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181884600) (lf 76974940848136) (lf 17181884600) (lf 17181884600))) (node (node (lf 46732801187861) (lf 7084333429808762830864) (lf 891809489148756016) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 9371810775139363586092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 135249326424076) (lf 3211559) (lf 3211559))) (node (node (lf 10330573028832560988180) (lf 7895918115857467949080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532535) (lf 9371864822732938641460) (lf 532535) (lf 532535)) (node (lf 7047258149) (lf 90170356072484) (lf 7047258149) (lf 7047258149)) (node (lf 3342703) (lf 6789077440436839301140) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3277175) (lf 107762072190996) (lf 155653)) (node (lf 101715094446217) (lf 7084324427007554584600) (lf 101715094446217) (lf 101715094446217)) (node (lf 450591) (lf 9371900851529957670964) (lf 450591) (lf 450591)) (node (lf 7852564517) (lf 1130533259848810532) (lf 7852564517) (lf 7852564517))) (node (node (lf 7305658333200028598407) (lf 878296495940796446) (lf 114360350015526) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 8264916049926136627228) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 139652339056726) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960177) (lf 138001863344196) (lf 16040960177) (lf 16040960177))) (node (node (lf 7527046286980976582788) (lf 1144024267454660680) (lf 135255903092846) (lf 7527046286980976582788)) (node (lf 1071953480082833550) (lf 7379517371482252951582) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 3113076) (lf 7674485120582419595272) (lf 3113076) (lf 3113076))) (node (node (lf 99516339626131) (lf 7895990169053459496976) (lf 140749300367408) (lf 99516339626131)) (node (lf 65424767508519) (lf 7822338316140471222316) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 1130493676490096662) (lf 1827027) (lf 1827027)) (node (lf 3391789) (lf 7305649320498383061004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 734170311808974864) (lf 1153018271562596372) (lf 1335435)) (node (lf 846763051944411276) (lf 7527082313574408159256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 91269867700262) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 819749701120606252) (lf 134152230699056) (lf 9731907717)) (node (lf 101166211170440) (lf 9371765730346996776988) (lf 101166211170440) (lf 101166211170440)) (node (lf 12175328511995280900106) (lf 1130494775062216712) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577880275) (lf 138001997561926) (lf 16577880275) (lf 16577880275))) (node (node (lf 783705509597364358) (lf 1144031964036055126) (lf 1153018272636338212) (lf 783705509597364358)) (node (lf 106114751783057) (lf 7896107270340352737310) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308436063486623764) (lf 1130504671069667342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304358772929) (lf 130851011411976) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7822230218758660702340) (lf 7379562399781945344016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008927826794610844) (lf 1130534358420930582) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178821) (lf 8707655913298387664908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 1008913528579162128) (lf 6125057705276382412822) (lf 9463472261)) (node (lf 1368227) (lf 7822284261949826400280) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 9371864829330008408128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 1130512369932877872) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 130855037943876) (lf 7453250302387237781643)) (node (lf 1351139265060642828) (lf 116558702215196) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 112713566560397) (lf 1071941932593037320) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 1130533262801600592) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750792) (lf 6346382602065745772560) (lf 891802893152731172) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 7084333445201925619756) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 1107970730014720014) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211529) (lf 74773770731528) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834823) (lf 117657408552976) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 9371864819434403758126) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668572) (lf 16845946950) (lf 140752589668572) (lf 140752589668572)) (node (lf 3539285) (lf 91268994875406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543626759) (lf 783715955829489692) (lf 91270471270436) (lf 1543626759)) (node (lf 125906229502117) (lf 8265096191712208519192) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 123158724870216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 1130511270958104632) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 864791194952532022) (lf 17181573200) (lf 112711552835723)) (node (lf 3288719399) (lf 6715398556030482104350) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 792718755963994124) (lf 1712209) (lf 1712209)) (node (lf 140204310323383) (lf 134150821412968) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675923) (lf 7822131135164449013776) (lf 1153035864956862502) (lf 1543675923)) (node (lf 103916265447573) (lf 9371756731943835041836) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 936833944576983060) (lf 53332287348761) (lf 53332287348761)) (node (lf 3473693) (lf 91268860657676) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 7895909108658213191704) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 7379562419573154644020) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 2097403) (lf 1892515) (lf 1892515)) (node (lf 3228009) (lf 738668410120208398) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 129752305074196) (lf 548871)) (node (lf 828746454143238280) (lf 7895981166252251250712) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1040415) (lf 7822284278442500816950) (lf 1040415) (lf 1040415)) (node (lf 15906676901) (lf 1130537657895387172) (lf 15906676901) (lf 15906676901))) (node (node (lf 40133852274697) (lf 878301993499017246) (lf 130853024677926) (lf 40133852274697)) (node (lf 12416508069) (lf 95667980976156) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248919761) (lf 1130533261996294212) (lf 17248919761) (lf 17248919761))) (node (node (lf 9961376916589078724614) (lf 954875282128011340) (lf 7231871364596804927524) (lf 9961376916589078724614)) (node (lf 26941189365777) (lf 7896026205547059920926) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 210015244697710) (lf 6124994647185017716744) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 99516339658901) (lf 7527082309176361648144) (lf 1153030369411907652) (lf 99516339658901)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 1130500273559961622) (lf 1728715) (lf 1728715)) (node (lf 3244337) (lf 8781388846397831544844) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 734173610343907344) (lf 81370840498196) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 9371756720948718764056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 9371900852629469298742) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1062940781927301158) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 918828892922937388) (lf 108863999754296) (lf 13490004101)) (node (lf 11611234443) (lf 7822284264148849655836) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 1130504670667014152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852679253) (lf 1130533262130511942) (lf 7852679253) (lf 7852679253))) (node (node (lf 1187857) (lf 6346364587667236257808) (lf 828752498369429540) (lf 1187857)) (node (lf 11879686289) (lf 7896125284738862252062) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 1130512367651176462) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 7305658325498614562824) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 8265006115321614434320) (lf 30238650343447) (lf 30238650343447)) (node (lf 1405154423445291032) (lf 9371765740242601426990) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 17114587351) (lf 140754333909014) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 8707745985290935238668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 734173610880778264) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 29140078338053) (lf 109961363914776) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 139650862661696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 138000521166896) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582149) (lf 1144021519413788718) (lf 13288276038) (lf 24740152582149)) (node (lf 130304007577765) (lf 8265096193911231774748) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 1107970729612066824) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783987) (lf 1130538760359821392) (lf 17114783987) (lf 17114783987))) (node (node (lf 97316511015049) (lf 7526974222785304559632) (lf 1153030367264423972) (lf 97316511015049)) (node (lf 1482805) (lf 7822203208151649861676) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 738675560972320788) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195149) (lf 6493893502061884063756) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 9371900831738748370960) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 139649654702126) (lf 12416622745) (lf 12416622745)) (node (lf 843877) (lf 2056280) (lf 843877) (lf 843877)) (node (lf 3359067) (lf 108861181181966) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 819744752848519196) (lf 108862657576996) (lf 4764917767)) (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9371900862525073948744) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538450182190) (lf 138001058037816) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 95118293082253) (lf 1144021519950659638) (lf 16375513176) (lf 95118293082253)) (node (lf 3154436111) (lf 7822203200455068467230) (lf 3154436111) (lf 3154436111)) (node (lf 1513254010118275088) (lf 1130511268005314572) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577896633) (lf 1130534364192292972) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161207443) (lf 7084324422609508073488) (lf 828759095439196208) (lf 14161207443)) (node (lf 103915996881045) (lf 8264961094718503436332) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972287513) (lf 85222084116500) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178789) (lf 108861046964236) (lf 3178789) (lf 3178789))) (node (node (lf 31337759301641) (lf 6420178589958019465240) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 9371810779537410097204) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 1130500274499485732) (lf 1990851) (lf 1990851)) (node (lf 3506539) (lf 1153012773601722382) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 6125057704176870785044) (lf 1204357)) (node (lf 1302683) (lf 7379481339386699038744) (lf 1302683) (lf 1302683)) (node (lf 1153027620096901296) (lf 109963377180726) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1099008066820014244) (lf 1130500274633703462) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205143286557491204) (lf 10940039198) (lf 101166881374256) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 7379508363183486566428) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 698139315229851656) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753462198448) (lf 1130537660042870852) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 96216999387275) (lf 15033983072) (lf 9002758795676143108132) (lf 96216999387275)) (node (lf 1369121227842879504) (lf 7527136360068471586846) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1130485979371716622) (lf 1744981) (lf 1744981)) (node (lf 1153061709118619870) (lf 96766150443016) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 117110136316053) (lf 9371756716550672252944) (lf 936857580050448454) (lf 117110136316053)) (node (lf 135801968418967) (lf 9371954890327439704108) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 891797948437413910) (lf 1663131) (lf 1663131)) (node (lf 3178809) (lf 7305658327697637818380) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483101701) (lf 878296495001272336) (lf 96767089967126) (lf 2483101701)) (node (lf 87421510402190) (lf 100065759117336) (lf 87421510402190) (lf 87421510402190)) (node (lf 97926681115941660810297348) (lf 7527172407557188288576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1098969578946330662) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490135177) (lf 1008900885470511148) (lf 134152767569976) (lf 13490135177)) (node (lf 15771984011) (lf 109961632350236) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 1130512367248523272) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662549) (lf 1107994370387132486) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854089) (lf 7084234350616960499728) (lf 1153022670682914852) (lf 26939175854089)) (node (lf 11879686289) (lf 123155906297886) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 137998239465486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 7305793433487435923464) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 7822320286348798918672) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 8265006131814288850990) (lf 12416639157) (lf 12416639157)) (node (lf 193520556769360) (lf 16845684774) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260743) (lf 936825694213242892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 7305658333195195957270) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 7822338305145354944536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 8265105220901695832128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742797) (lf 1130533260654116912) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 918833290969448500) (lf 135253218738246) (lf 42334217805837)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130484879725854732) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783959) (lf 130852286480472) (lf 17114783959) (lf 17114783959))) (node (node (lf 114910844559501) (lf 9371648630159615164432) (lf 140748494929956) (lf 114910844559501)) (node (lf 64324987297813) (lf 6715425585324827770924) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 792718756500865044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408145) (lf 8707502790911056789516) (lf 3408145) (lf 3408145))) (node (node (lf 118209782210711) (lf 6420169582758764707864) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515673) (lf 9371909855430677545006) (lf 1515673) (lf 1515673)) (node (lf 1892581) (lf 16846258284) (lf 1892581) (lf 1892581)) (node (lf 3440993) (lf 130851414065166) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 918823944650850332) (lf 129753378816036) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 7526983236581629083676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 123158993305676) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 1130534360702631992) (lf 17114718439) (lf 17114718439))) (node (node (lf 112710479093893) (lf 13087801408) (lf 15972810856) (lf 112710479093893)) (node (lf 131403519221927) (lf 6715425577628246376478) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206733) (lf 1130517865075179532) (lf 15101206733) (lf 15101206733)) (node (lf 140753999134904) (lf 1130538762373087342) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 29139004497941) (lf 8264916043329066860560) (lf 882802289893998640) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7822284272944942678060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210304249880) (lf 1071941933398343700) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309861) (lf 129751768203276) (lf 3309861) (lf 3309861))) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 9371846808334429126708) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 1130511269615927332) (lf 7315726437) (lf 7315726437)) (node (lf 3309933) (lf 882783598196326414) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 738671709728833556) (lf 1204359)) (node (lf 156132597465100) (lf 7895990173451506008088) (lf 156132597465100) (lf 156132597465100)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 891803996086911014) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 1144021518340046878) (lf 11811881008) (lf 10268778631)) (node (lf 12416589961) (lf 7379517370382741323804) (lf 12416589961) (lf 12416589961)) (node (lf 110514207752328) (lf 16845438984) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753327751344) (lf 140754334285892) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 96217938911371) (lf 1008922875703066708) (lf 7305703376888051138596) (lf 96217938911371)) (node (lf 11879702701) (lf 8265006123018195828766) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610133) (lf 1130493675953225742) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249067233) (lf 114358336749576) (lf 17249067233) (lf 17249067233))) (node (node (lf 117110136283269) (lf 7822239221555506102288) (lf 114356189331536) (lf 117110136283269)) (node (lf 1107986675685277846) (lf 8264952088618760306734) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101304989) (lf 137998776336406) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 7305703363693911605260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 864780748316999696) (lf 10067050518) (lf 4630618117)) (node (lf 1335331) (lf 9371765728147973521432) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 9371846814931498893376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 1130504673351368752) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 819750800632234030) (lf 114362363281476) (lf 9597722763)) (node (lf 59926672416805) (lf 112160655638556) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531386380) (lf 137997836812296) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443547829) (lf 138002668650576) (lf 16443547829) (lf 16443547829))) (node (node (lf 44531361882121) (lf 7822104113566684741648) (lf 9002893903664964468772) (lf 44531361882121)) (node (lf 12953460881) (lf 8265105202209998159902) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 7674737322161552801800) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 7822338300747308433424) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 9371846805035894243374) (lf 12416639129) (lf 12416639129)) (node (lf 193520556769360) (lf 16845832248) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490125) (lf 6051198666989325418510) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006706695) (lf 734173611149213724) (lf 891795195497594902) (lf 1006706695)) (node (lf 12148056197) (lf 117657945423896) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 7896125307828606435400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726093) (lf 1130537658700693552) (lf 15906726093) (lf 15906726093))) (node (node (lf 95117487743115) (lf 1008905283517022260) (lf 129756331606096) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 7527046288075924013086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 738675560435449868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577650871) (lf 129752774836328) (lf 16577650871) (lf 16577650871))) (node (node (lf 936845489248256140) (lf 7084261372214724771856) (lf 9003074047650059616292) (lf 936845489248256140)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 882790749048438804) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424537) (lf 6493929530858903093260) (lf 3424537) (lf 3424537))) (node (node (lf 7896026205551489900690) (lf 7379400274593406222360) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 7527091336166825705524) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131)) (node (lf 3162467) (lf 6125057700878335901710) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 954852741669879836) (lf 96768163708966) (lf 13355835527)) (node (lf 15503581351) (lf 6715389547731715719196) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 9371954907919625748556) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452463) (lf 1130512371275055172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 918844288233209928) (lf 130857722298476) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 7822230222052832739358) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 137998105378828) (lf 14027399313) (lf 14027399313)) (node (lf 17181868216) (lf 6493884492663606050824) (lf 17181868216) (lf 17181868216))) (node (node (lf 83418980732527781374738436) (lf 7379481334988652527632) (lf 891809490222497840) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 7527172396562072010796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 140754333892628) (lf 1810643) (lf 1810643)) (node (lf 3227943) (lf 17181016076) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832560988168) (lf 8264852997332330070040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532527) (lf 117659824472116) (lf 532527) (lf 532527)) (node (lf 7852630117) (lf 137999715860516) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 90169885884436) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3342711) (lf 114359142055956) (lf 90119)) (node (lf 828746454143238280) (lf 7527046284777389129752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1040439) (lf 7379562420672666271798) (lf 1040439) (lf 1040439)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122313) (lf 878297595452440606) (lf 11140792358) (lf 1122313)) (node (lf 127005875364007) (lf 9371720694350722990108) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936145) (lf 107762542248004) (lf 17248936145) (lf 17248936145))) (node (node (lf 1171471) (lf 1144024269602144328) (lf 17181818990) (lf 1171471)) (node (lf 1071952929991475342) (lf 7527091324072197799966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 1098963530625744908) (lf 14430150867) (lf 14430150867)) (node (lf 3113068) (lf 81372987424776) (lf 3113068) (lf 3113068))) (node (node (lf 117108525670547) (lf 8264925050528321617936) (lf 1153052358302613552) (lf 117108525670547)) (node (lf 65424767508503) (lf 8265060173910305767468) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 738667310608580620) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 684626312694005776) (lf 882786896731209748) (lf 1597579)) (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 137999850078246) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 864785697394393132) (lf 135251742343216) (lf 110510650499205)) (node (lf 101166882275464) (lf 7379562406379015110684) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772262603) (lf 792718755695558664) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 108862053875782) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206245908618) (lf 1144031966183538774) (lf 7231952429390097743908) (lf 783713206245908618)) (node (lf 12953460911) (lf 9371846796239801221150) (lf 12953460911) (lf 12953460911)) (node (lf 134704470319301) (lf 882790748645785614) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105569) (lf 134149546344456) (lf 2105569) (lf 2105569))) (node (node (lf 7822230220957683957892) (lf 7527136352371890192400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 7822239238048180518958) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 1098963531296833558) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 7305793435686459179020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 1144003925214478352) (lf 6493992586751244533782) (lf 10000343173)) (node (lf 1400995) (lf 7896071238244798824472) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742795) (lf 936845489918836784) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 13087653934) (lf 135253084520516) (lf 1155085)) (node (lf 97318390292621) (lf 117658213859356) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1130534357481406472) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826975260727) (lf 1071971070926241872) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 79724190736521) (lf 6641530507245635469328) (lf 8707755005684329529380) (lf 79724190736521)) (node (lf 16308953267) (lf 7379481350381815316524) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1130538755930636302) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 140746615881736) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879239) (lf 123154966773776) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526453) (lf 116559910174766) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564942032) (lf 13959913552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359063) (lf 96766553096206) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 878297595318222876) (lf 96768029491236) (lf 2617368583)) (node (lf 125905692565637) (lf 9371900836136794882072) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 139651399532616) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 891813891691561016) (lf 15906480301) (lf 15906480301))) (node (node (lf 86321394720901) (lf 900819991971561526) (lf 852056) (lf 86321394720901)) (node (lf 26941189316623) (lf 7084333437505344225310) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 828747552983023628) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310192311) (lf 138005084799080) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10134659219) (lf 9371657637358869921808) (lf 1153052357631524902) (lf 10134659219)) (node (lf 101716973625493) (lf 7084369473998944649260) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 1130517865612050452) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490077) (lf 96766418878476) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 8264843990133075312664) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 7527136372163099492404) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3260777) (lf 738668411193950222) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 101165338640520) (lf 9371720692151699734552) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1107975678689460260) (lf 16443547845) (lf 16443547845))) (node (node (lf 9739988966106397196292) (lf 864780749256523806) (lf 134151559610406) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9371729701549977747484) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 1130480481410842632) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248919729) (lf 1071964473856475204) (lf 17248919729) (lf 17248919729))) (node (node (lf 9961448974183116652550) (lf 954875284275494988) (lf 7305658340891777351716) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 8264961087021922041886) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134419) (lf 698139315632504846) (lf 14430134419) (lf 14430134419)) (node (lf 141304358953199) (lf 7305586267904576503816) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117108525703317) (lf 98965710602256) (lf 1153035866970128452) (lf 117108525703317)) (node (lf 101717107859607) (lf 139649520484396) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1130504671606538262) (lf 2056403) (lf 2056403)) (node (lf 3309873) (lf 9002749775282748817420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 878288798419763216) (lf 140747421188116) (lf 1089541)) (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904130) (lf 8265105215404137693238) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 1130533259983028262) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268844169) (lf 918841537910636588) (lf 114361557975096) (lf 10268844169)) (node (lf 15772000427) (lf 7896071240443822080028) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 882790748243132424) (lf 1679437) (lf 1679437)) (node (lf 7852679221) (lf 1071965573368102982) (lf 7852679221) (lf 7852679221))) (node (node (lf 9346855575561) (lf 6420151563962208682000) (lf 8707691955289546227748) (lf 9346855575561)) (node (lf 1450157) (lf 9371864810638310735902) (lf 1450157) (lf 1450157)) (node (lf 134704470204565) (lf 936833944174329870) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 6789194527430081380360) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 9371810759746200797200) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 7527136368864564609070) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 11007123492) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 1153029266142167052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 738672808166719510) (lf 11074117765)) (node (lf 55528894341157) (lf 7822320290746845429784) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 96767425970224) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 819754099167117364) (lf 13288407110) (lf 24740957921293)) (node (lf 103915728511117) (lf 9371900838335818137628) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1130538755527983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880279) (lf 10402725976) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059465) (lf 85771570872336) (lf 90166933520420) (lf 114908697059465)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1130493676355878932) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 7305550241306580729868) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 9371954874934276915216) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 7896161322331974303790) (lf 12953526425) (lf 12953526425)) (node (lf 942181) (lf 1269864) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 114358739402766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 114360215797796) (lf 4765048839)) (node (lf 56628540203047) (lf 6641539521041959993372) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 9371954905720602493000) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627318318) (lf 138001058168888) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112710479126669) (lf 900827140743299136) (lf 16509747288) (lf 112710479126669)) (node (lf 61026049777679) (lf 7895990176750040891422) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 891797947766325260) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249001657) (lf 1099008061853302892) (lf 17249001657) (lf 17249001657))) (node (node (lf 7748434236364146507923) (lf 7379472327789397770256) (lf 8781478938181588418608) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 9371765739143089799212) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287234073) (lf 137998642249748) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 114358605185036) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346057) (lf 6641539518842936737816) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 109963242962996) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819)) (node (lf 3178861) (lf 7674638246268285353998) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 6493992585651732906004) (lf 1335429)) (node (lf 1269907) (lf 7527055291976643887128) (lf 1269907) (lf 1269907)) (node (lf 140750441906360) (lf 9371846809433940754486) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143287027277830) (lf 13087522846) (lf 107763951239216) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 98966515908636) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 1130484879457419272) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723101360) (lf 1107993270875504708) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 87420906365063) (lf 17046986878) (lf 9076545771971115532324) (lf 87420906365063)) (node (lf 11879702701) (lf 105563719991326) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 10403037198) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153061709118554334) (lf 101164197019656) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 99516339626117) (lf 7084369458605781860368) (lf 1153035867104346182) (lf 99516339626117)) (node (lf 135801968320663) (lf 7084360467899201519662) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211577) (lf 747674509863337996) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 101165136543766) (lf 4630585349)) (node (lf 122056462254230) (lf 7822239225953552613400) (lf 122056462254230) (lf 122056462254230)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 1008913530458210348) (lf 135252279214136) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 7822320292945868685340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 936833943771676680) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662517) (lf 1130538759688732742) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361898505) (lf 7379382255796850196496) (lf 7305793448880598712356) (lf 44531361898505)) (node (lf 12953460881) (lf 139648580960286) (lf 12953460881) (lf 12953460881)) (node (lf 1098995421161226388) (lf 85221681463310) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 882780299661443080) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546404981246148614) (lf 7896107262643771342864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 9371810776238875213870) (lf 12953526455) (lf 12953526455)) (node (lf 193520556769360) (lf 11812429872) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293511) (lf 76972793987084) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 954852741401444376) (lf 792716003695263766) (lf 13221798021)) (node (lf 12148121765) (lf 7896125281440327368728) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 9371909865326282195008) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742765) (lf 1071953478740197424) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 12080930868) (lf 17181491270) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 6715389548831227346974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 698140415009931276) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783927) (lf 138004682096728) (lf 17114783927) (lf 17114783927))) (node (node (lf 792713258540826760) (lf 6346391609265000529936) (lf 1098968476817358884) (lf 792713258540826760)) (node (lf 1387172460663054356) (lf 7084360466799689891884) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1108007568553951382) (lf 1130500273425743892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490065) (lf 81373255860236) (lf 3490065) (lf 3490065))) (node (node (lf 118209782145159) (lf 6641530511643681980440) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 9371954891426951331886) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 15973179502) (lf 1925349) (lf 1925349)) (node (lf 3490145) (lf 134149948997646) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 918841536836894748) (lf 134151425392676) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 86871887822876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 139651667968076) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 1130537659237564472) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 1144019869408149568) (lf 16375513192) (lf 112711552835717)) (node (lf 131403519221903) (lf 7084360459103108497438) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 85221547114508) (lf 14027432081) (lf 14027432081)) (node (lf 140753999134904) (lf 1130538762775740532) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 46731190542357) (lf 9371720687753653223440) (lf 882802290967740464) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7896071249239915102252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 1130534358286712852) (lf 680011) (lf 680011)) (node (lf 3326245) (lf 130851279847436) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846101) (lf 86871619387416) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 112162266251316) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349)) (node (lf 3162479) (lf 1153052356020912142) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 9076536755975767752724) (lf 1335431)) (node (lf 19059154964) (lf 9371729699350954491928) (lf 19059154964) (lf 19059154964)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 783720904101576748) (lf 11812012080) (lf 110511187370119)) (node (lf 828759099600830600) (lf 7527091322972686172188) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362699792520) (lf 738675560167014408) (lf 114362699792520) (lf 114362699792520)) (node (lf 7986913395) (lf 936857584546742342) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 1008922877850550356) (lf 792723700276658212) (lf 96217938911367)) (node (lf 12953460911) (lf 9371810767442782191646) (lf 12953460911) (lf 12953460911)) (node (lf 64327135043605) (lf 747682759824424974) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249067201) (lf 9127526408) (lf 17249067201) (lf 17249067201))) (node (node (lf 6641530511650192507012) (lf 7896026197850478526480) (lf 140751447851088) (lf 6641530511650192507012)) (node (lf 1107986675685179542) (lf 7084369475098456277038) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804045) (lf 85222218334230) (lf 14832804045) (lf 14832804045)) (node (lf 3506497) (lf 7674638245168773726220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 918841536031588368) (lf 10067181590) (lf 2483200005)) (node (lf 303139) (lf 7379562404179991855128) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760200) (lf 882802294390292528) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13154058308) (lf 13624254603)) (node (lf 59926672416781) (lf 7896125283639350624284) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 137997836943368) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443416757) (lf 114359612014672) (lf 16443416757) (lf 16443416757))) (node (node (lf 44533509398541) (lf 7895891089861657165840) (lf 9076680879959936892964) (lf 44533509398541)) (node (lf 12282405043) (lf 9371909846634584522782) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 1071941932995690510) (lf 65426915254343) (lf 65426915254343)) (node (lf 3514795) (lf 1153030365385375752) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301511) (lf 8265060158517142978576) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515703) (lf 112161863598126) (lf 1515703) (lf 1515703)) (node (lf 141302345490641) (lf 13154607172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244369) (lf 82472901722126) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 878288799225069596) (lf 891795196571336726) (lf 1543577607)) (node (lf 15369412773) (lf 123155503644696) (lf 15369412773) (lf 15369412773)) (node (lf 963880284776317062) (lf 9371864833728054919240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726061) (lf 1107982275759226928) (lf 15906726061) (lf 15906726061))) (node (node (lf 112709673787531) (lf 1008913530995081268) (lf 130855843250256) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1130493675819008012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140204310421719) (lf 138004547862632) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936845489248256136) (lf 7379409277394614468624) (lf 9076861023945032040484) (lf 936845489248256136)) (node (lf 99517816152213) (lf 7822230229749414133804) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 1130511268542185492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375389) (lf 675616915825278988) (lf 3375389) (lf 3375389))) (node (node (lf 7896026202252887867526) (lf 7526974227183351070744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 16510050422) (lf 1925351) (lf 1925351)) (node (lf 3195235) (lf 6789140487533087719438) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 954870333855924252) (lf 101166210285606) (lf 11208417415)) (node (lf 12282290311) (lf 7084324429206577840156) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 117661971955796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983726) (lf 936856485035114564) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046280383705464964) (lf 13423108168) (lf 134156257230956) (lf 7527046280383705464964)) (node (lf 792729753094504590) (lf 8264952079822667284510) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15101206673) (lf 1062934733606715404) (lf 15101206673) (lf 15101206673)) (node (lf 2089211) (lf 7674476113383164837896) (lf 2089211) (lf 2089211))) (node (node (lf 86321931657363) (lf 7527055287578597376016) (lf 96764003287088) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 109962706092076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 10403102742) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 6125057699778824273932) (lf 3260711) (lf 3260711))) (node (node (lf 84122774184073) (lf 9371657641756916432920) (lf 84122774184073) (lf 84122774184073)) (node (lf 532511) (lf 123157382692916) (lf 532511) (lf 532511)) (node (lf 7315693637) (lf 90170356203556) (lf 7315693637) (lf 7315693637)) (node (lf 3277173) (lf 91269397528596) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p35813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c31f4795875a1de44058794a497492c09f81311f9d492e7a581391edd49260b381a0a48f070c2d7823a820b16c438b41018202004c082523b8b3e10e426d52278dfe16b43738714a44b1c4c1c88304a42313c434e51df8dfe1b3438f8714a1a319643834237842a08da844c2ab06320c0a819c5690b6908e62c1857b047106a619386948347068c00a81a89f7f015422347358a1e00ac00e85570aaa18cc2304733801e1cd43994d7f8c9a12b2045c08101151dde37f86cd0e2a1614354475d8632477a310c7d5025320243ae408b884a1544319846480171864320400980be0184031805d011604f409d800921963f3481c909921060bcc0948617001514ae2fd82528017433c005800105164892094c05b219e0914005800105120a2c1cb906d21aa17ec30d90d0801304ec096805f00c2017402d8425001235fc7df9033206a0bcc31b812908ca16bc11b4009884a04ec09e812d00c2017402d80090a56426c7e790850c4218dc90892048a57002409d808b025a018402e805b0a5618843bb908d0c5e489c917849121011dde02d923b0d163f52310c6211f8a0bdc846462185ea0bcc7ea452b9f8e41f485182fd2475002609d813d0116018402e805b00160004004909b1f9e4214179920521b60e3c1cb828b0c3241bc2fd863f0fc61cd43b7825305824374044c68f0df50026096806100ba016c0048089211214ac91d8fd08a570bcc7e84089801210943108089011604b4030805d00b61ddc2958fc5244e04a4840849108be07540e18a308a5704b402d86370a5648ee9028637084a484609481d508c91dde004808b00c201743bb869321251dde179863700b614ae91784911f961ddc1458fc28013109409d808901160184031805b20fa18dc232922f213e427429e84910c32425c3bb800d0012419c28a8519200242940b3805306e6069491d81c9242110c6293852b0b2d00360068001086149161a383eaa487167c26f52418d7e1be291fc33f07351e5e91b87968f97202c3f047378e6e1f2c2b8523d82ce077a38cc6ff0e311e663fc87988c4304ec02f806100ba016c1c0923d0c423efc819903505e6481291ec381027604f4045806100c6017402d800b0002432c7e6909921060bcc12282890c2e0a2c8679225a0da17ec868c63f0fc61cd43b7825305821a448684621827604f4045812d00c2017402d8425247a42146d98fc520fa36d43108129024a08cc00980c3244e4204248922f08be17542a58449098e165a310d23d00c2016c09e908500ba3f14844813b20fa022c17182f7211a489c9128491245e1a44319908b0c424242913c05b2112109491f84650c66489a91fd0890aa2489e848922709761a44845523d870204ec09e805d00b6481491e909b05e63f3a91ec05b0702481431b813b00c2017491e9225092248ba91ec38100b64814045805d24760bd4179828b1faa3f443bb8fc2a47718dc212813b0116017402d8fc705fa1194851909f0aa2429c91384bb0eee4284833828d0d1a1bea91cc4230486015c01652358a0e165a3fbd2350ae11f7628a85708f571b1c31f47319a8234fc2cb46c7a46e1f8a336c61300ae1122310c621001a002c2fa86450c7e1f8439887dd0fee174c363866c82fb1f3c3d540098a360024000817ca46f20343b751f782d20faa3e4c05306e606923bbc6190bf2002c00091f70c7e034c3f582530e771cec3bb4759805a031610c80c4886317e431f91ed086905f62b884310f922034068875902f948d63f392338ff21f2a918c42508bd48be2128460a45b18bc31b8300a4431094910522ba3d6348a1b0c3610c221a8c361522985f20faa913c61b23e148967e5909705e64202911c6ff051218c431a8718a44318dc230521f848a0a2290ec16703b11d9e2ce8766a4370aac18b8302a4330fdc11452178332061c01652158306064c016521385560c0a908d099240a41f2114c5a10451483e2cf8532a41b062c016520b8c6648262128464a40f109431b8464a3f3084c8fc5205848a18dc144520387e210623d4c7a90e9f200c3a751f78c3247c23f9c21323ed1e4e40187f28e831d043c95201901a1e9a8ffc00d000217fc32d84330fe6200c3d447c7903e1f1a8fec7570fa51e164098784a3f746bc3e951f98b4647de1f8822aa3eb1eac3e78774a3e70fbc8ea4431801a000421885710f4e20343e451a58b464692389c6ff0e2547c600680010bf210cc8f7c63f23db1e9c40687e2a3d7085410c8122a3bb0c7c8ee51e98f22202440a51e785560c028f2c7551031478e063865323a947860ce84430a75477e1f78412a3bb0f3c20951db878a46a28ecc0f50455475e123824907d5475615582dc8ec31e743abc8130ec11cfe39f8756a3a7095c1f982d6a3a305b411b51cf884e10a42cb45498a0a15228e6c1710d5614d28e5c4250c5e020423051c9867e471e15583f307d547161fa818d2345470e115822707ea06928e0c3fd07f62e828dfc3bd041d46f610a81c1046d46ee307844aa3731db48dbc80b0ef1049e093801b02511e863a087a0a36b059c01651b3842a08e28d8c5070a6946be40988108ed7207c3b5481d903e20728d6c0c705b946ae1e191a987da104a8d3c3f305b1469610980f90ecf0fdc11547558e7e1d9a0a1c1430ec2204c3aa42298426063c11451a3842608a28d0c0b50421) (ReplayFast.packedGroup 6 0x1aa215bc247056d1c4637f87108e2b1bfc38a47178dfe1c5a256c427095908961098224844f084c113422d842608b2135c24304d5111e2118446889b108c22646518e061942231c42508c50d2e124834a8a2710a4289423b842a08ea11ac215046911262118448888b108c222533d8c664cf2082c6ff0209481604192048cdb108c33653878c3e4d929c2c06900de3f729c1c4cb08914bbe1ef839a88a3187420f92ef08a14e060dc802ca6ff044c016536589064d929bec6a10dd14bee2fc82778c3e09049b0827685c3059c97d42db85b60f64170537b8dba1be29bcc493245d4dde03b9208a377120c8dd445f884a14f422f4465884a11929bac0bb021d4dce02091baa6e301dc9b7c62f245d4bf630d936125c51f2e97e84528ef318743bc87cb25790d963058364a6db059c9b647af869a06923c1c79b0f051de6120841f0ef21ebc13b8455070214f40ef536d872e077a1c6c38d07d51d4e4018753021910ce01e80d3086549c6120800b05d249c2939c24105d249ca9b5c1df26d3008c09253678b5a1c629b2c041249a47b48dd536381324d86937863ea6bf004c09252bf8bf2187495448138b464afa3e0c8130f8146ee20e85f923754d7612282a4a6b7018431f933f26994d2e20f934aa573020c903452d8a5a4ae29acc54118c510d620e8434a6af090413b44d38482187c26953558c3a114a980c241262e0bbc980535385c64c4a9a8c61d25e14d3e0978092851301fc122839705114d3601981f501294d2e2a08454a5d7090497553498c3e4c129a3c07d24114d162fc86190c794d0e09d8092a68317dc95e52ad8e964ab431e533fa55a1d2a99ec42501021544231416580d6059299dc59f0a691186212807708c11f7e03086290fbd1fc640687f08f2b0e143ca80988ea3202c3a85339857e17fc25d9320a66f1e2418a47fb804604aa337c66f0f061e6c3fd53358e4216a42e353338e461062982c24126094cb62a0841f0c564cb4998c383260d1f7e04c869f0d961f7c3c1453b8dba0e7a29bc5370afa14ea992c06f26494cbe36e85588897108c225532da5f21152995c4532653043c96b87b2a64f168411347898f121de2269c38304ed0d96211805109a50d761b2835d07d54c9631392f901314c8e031930fa61e025204cc24101314c86322865aa63f0dac0d1531d8bc61794016531b85c6049298cc41f07164b8498392f9a5f21eda269c4d50891131626984c50b2d4c5e31184528f4f20343d39260a62b1b342f8480780c6189a3efc79b100d174e40687df0ba52006405880088cb1b742325313817a052409252858482018404cc6292509025e04b800101314c4620e803708694c3e3a5879b0f724a02986c20124794c2e15983eaa4eb49d43d35309806e4982983c2410c5609da93dc24103da0e0c93d8096a60b0b9c13a530385c604aa980c7b725f209d297fc04d2491189e20f86270a7e1152968c5b1046d1fae3f58782859f187c1c192d124de4bca163c2cf058e0faa97ed2010f614bee1b581a4a5f31f3c3c052f78b0e136297ac2d109aa03fa979c5f50c7d4bc63a5879b0f72114a2f3c62d0dd2179c33f52ef8c7e4bb692c87e0a5d70ba413a5261883a180c28c84348ab7109424992608ab315642c2855aa5d3020c91052e78a0e155a972c6a10c1e17c28ddc51b086906de21191ba800b017c0db800501294b8e1c592d08fd71e6c3f5863aa5c3189c2a38454a5bf4af403187e9012a1d263e78748a5bb01140a3929aa49f08fc92752d184824b4296dc241070a09dc9378640a5b31df496bc8030ea54b5600a801103b14b4e00881daa5a3187c035827688bb109422e4165848205940f4838304ee06dc3bf875b8ff21d6a967c07d08c14b3636a86d703b90dfe12e819d06f70dfc1eb837aa597070c2d78556a593063c2d08534a58f16042bd871483c3078480181f5216107860f981f9201107760f0801d03b94b1636b8712a587059c0cf52c189f24ac295fc02301c6470a3fec0d321a2196416288170f0f1ff43c352bd8c3a18fa95dc61304d54ae62948596a56f02f407d52b58cfe1a5a959c4230c2609ac0c2819b005a038c22652b18e4e1722957c16703b54ab63cd87eaa557187c03792a98c7e4a9e3f0880b0f5e114a129c23f00760b0412952a582ce0692951c7290d394a860cd8378a53f02f4092529d817a048294dc0bd01fd474610a91d10b2d4a5e0c39296a5330914144c6350511172e1e8841a8b93172c2bd85c8a52f16848d1529585b20b8415680fc8457084c115529387a2104a948c29b0df14a3e05e80fca51b086410980fca51714243545289817a048a943c247055a00b2936c06324d94a161c28276a507007c2f852818c56114e20f84528fff107c03784548ee71dcc3fc87fea4ff0cfc1f5527d848a18c42f8527b84ee49e68db8742a4ef024c3b7c76f24eb20343a247e58fca1e36401878ca4e718f4938c27524df46dc3f0478990161e22936c41f08a6024c935c7af10161d0a934c01d0046048a933c48d08e632d2932c2ab05fd498e73b834f1af1148629088150f8720243e152618096112a408c5f10e021a942cb473d90221cf43e985b8a4bf1074219525d883e114292dc76d24b3202c3d752578b06165426d5255847e094a929c41d0bf211fc21952518e9e1dc2927c34f0bf600fc12a524d8bf2)) (q (ReplayFast.packedGroup 6 0x41448228163209a4a0492c8f838fc23e0623385cc82c70a7405084670926482c824410da062058c08684989eff4a0492c87e125b11ce62d891b2821b058c086903120e60a7405080b5016602b423387392252442c30e928125f249641c087e103be008c97a92f3225d1ce623387391eb34dcc8874641a4b2190239cc0a1016a02cc0568467275e1ce48a1928125f249641c087e103be008c97a92f322a11ce605080b508ce209c1c0873903bd209e03393570eb346dc3204739816602b4233802325ea1ce41c2906d250249643f092f3100a457c8ae86eb22c11ce6033827726ae17d43c091470f6e4a020b1c29d2062028405a84670926058c885912d224e019c2fc873902ce077c3a9c38104ed1ce6896861f2031058e839906500ce058c89c85f923c2022c8a941638c3e019c83585f925f64d948f0838103be059c045901e821b0a7481880a1016a119c83787590e72209c0b18f59021a443c825910c821b09040868753083a44da7accf851efe3e0c94085f924b2208e3f092bc8ea702ec03393af021a44dc01e939c82c7119c05a8739014202cc056882302c607dc3a98f851efe3d640b3901d25f11d4e09980bb1f02443c80a80690c3a114c95787b3045e1d4a7c0c10d20d9209e894910b021a3e02411d143222204347c34739a28a444c0868f8882c7058c7c28f7f00d24c9430e928123b24be47c892591f1a0e0431687e103be201497980291f1e3e2c399c64b0fd9058e0998827127e208c3998067275e04340b1816703be0e0413b93570bee1dfc8a487990a5e1ebc1d64733a21e01a429f861d08a6445c92c91190fc21bac402911482c702ec03393af021a406c01c873307020e140ef914b02c61ce43f4863f0bee453437591488e6700e49d78067017604cc9ab877b0e66058c0ed822f2719043603380bb02664a0497c87b307024b5c0ee822f02191d6614e9031014202d405980ad20de124c3ac53a1a4021f8c926539da72a1e948db800f26ae058c80ec38103bd1d66212901d273a059c95781df2412022c8d985e525de161c3ac539d9ffa41a49acc1f720e140769ce8425104a40740ed81df005a022c8d992ef0b0e031280ec823104e058c0b3816d20d64e8480a8f59203a019c05d803d26b14e868358823104e01049d091111f0e453c03393b2a74341ac28d893d0a66167c9d08938a77706240b753b98bee18fa9cac03d2729180e3018434a76f06c422a53b58a823f92972c7e1236e4d5a276c4ed0c7a12bc97253b381764d629d8c5f924e54ebe30f862b2289267e49981af133d043e173810e822304e408853ad87e2468a972c5f3089140c69d392e520614ea69d4906ca033449c80c912d26ca44aa9d5c34102dd4b969d392e520dd4e961a2816ea6db168c1135359a74a4e52829c5330b1a136a825c61d00d200f43e59394a0634db4818906d26b241c2824d0512092412c82990450bf2019c8f046438892111c30785348c831f842e6c6430b9a19029d4d0710a8240c20dbc52f036d4e9e03b9230a74716c411d539f895203129c7cdf71bf2165a9b6d39f00e64db400a81db20de012c022938f27454e9600787a4a74741bc8d9857b0b0e136c62d906b274312dc7b1539fa0de4db40258045271e028c4d9939d9f8604cc7b1538f80e64e3a9cdd1ed25b14e4693792d8a71f48c49c7914508fe44da9c6c067021a4b5c3be9357260e187c8a2536da0de4db49c8938ca7334b642fc80410fc6480421a538d80e648c49cd80b7025a4e649c682951fbe44b489480690c3a114c3d992590e9a1f84276863d25b212bc2f98449224d4e36918938ca737080c8345399853a41a29c8c073272241ba9a4c06726914e5e30f8274a5b317e431e411180ce0b9c13a92d902214be694092f9260d4db69b6906ea72b12dc92953938dfa1a8437d536da6da01cc9c8d23125c94e3e239846922754e367e1906d20ca419c9c5c0690f054e0e3058448a6db4db47e1907320da4dce03493018c3a4c029b6c073267a4b847e1907320ca41e403392daa6c71ca420d534181b600b2998c5ab23654cb6395841aa6331674113410f821e4b6413a52e5a5ca450c239914e8f73161429a4783a50218ac17387b90f0609d2980c45324b21f8432052e5891211c48a252e18c6e118a96dc61f25b54b7e23d92dea567090c95951c38426470a939c61f24e510ce20e8432a447187c93851e18c3e4d8a8ecc62326011e560308794903f01bc996480d848a488a405c4232705202603f936c900b11dc9a0480380ba4d223efc3850fbd1fe603093048fdb108c97247d980de4c623ebc41f25c11f3e03793308a5708fc29547cd8b3e47823dfc5a323b1094611f825084ab08fc12a442f883a10ba21bc41d086d09c6120827088ab107c22a4275848209d2139c24104e51e8e24193728ed31e8c3b447bd8fb21f5a3cdc7d90f791d2e3cd874a8e731f3c39c47b78f9e1eda3c8c8090f2115e640f85788f771fe4402474d90061efa397c80d0e99129640584a4801f202c00746498fda19222bcc7cd0af112963dd84a4801f1cbc00747398e72003a993c213264d4e26317845ca62f01a498b530780de4c1a403c479100d4b3e21292cea577090c95d528b8e024a2a129c60104a54a060379280a48f08549234d7f884e35fa7dfc4231f7d1d9e109876682df085c0b746a98e02) (q (ReplayFast.packedGroup 6 0x50e60788160a86f065429a54358b3a1d9c8d1804d01c205fc01651e9a3d21c12a19c60f089150c633c830100f60c0aa15c3f7285550be285816ea85b1da43e2542b8b3a4f8aa14c3cf284f027410754258ca61c1aa11c18d06f1508612b8376a83f141c2aa541d8d560de2a0dc0ed0449506619994178e52503aa0ac4ff0b91504e03d802ca8230274154540f87a6106aa06c8190f7a16d2a05c3d126c550261dd8412a80f16ac8de54058776105aa01c63308b950060ba821ea3d347a41ab53ff86fa4ff61ef82d8a7f7141c29853f98336468a9fbc3c708354fd62d385c4a7e703540bd821ca7e3046c99853ef8b3217129f6c3cf066f0cdc20d53eb866e4fa639585caa7cf046c18153e58c6611829f1c0ed045546a61d791a8a7c309e417f50558b3a08aa796c08124613c3e1dc84169e1b4154787806f00da3c32787d0551e5a01ac787505580be01840319054a7bf018423c862b012a49ac22a53dd8c0e44aa9edd14106a21e5a9ecc05d026a023a894c1f322521dbc04b53d7808645048fa9260a36b01e48da53d582ce48e29e9c62b04e94f46895813b24ed4f3e0b4834aa02b01ec80a47fb80f21fec0f153cd8e864f168db93c4a79700d409d927725f14f262d78236a78f02540048096a78b187c030939708064d5a9e1c61f278317ec31e53bf80fa4dba9dec033269a49d48dd46038a3e180a9dac03725bd4ece30f863ea75f187c926539d8a7a1172176c05d0e8646dc1769396a72300cc242910ea71b12342e6515b8c26456a3d7c6070f5d4dfe2d791b2a6e7057c08046a38d460d2a9afc04d084614bc016844d01c6069a9a7c79907594d2e0288446a65300cc0f992dea603153c90452fd80624aca97cc5fb22554bae3098057089902fe05f8d7ea5af444c04b52b38126444e3a49112a55f187423d8035241717ec8ac5207806249b2327c64f056d478601b8094a2c317ec30c87ab2255457e018805d269d45760b383670349456e02b844aa2b34ab404942f385e64c4a8abc2ef272d454e0fc8096a2a34acc07d514f8922202a8a6c1e70129452e30c92a8836f01540db480b80a2202a8a4c6052255451e31292eaa28b18943fc514186a245028a1c60724bd44de3128031025e44da8a0c60504a9188e3118031027a49b289fc4a70ca11e5e3cb83aca27b01e43d9504d8a36413289dc62504e944e63128061026e44de1779135812649e413a409180ba4c5c9358090a2674d7c05b513188e618f2897d1ef24bd44b60388147017a1eca895c03b05764952894c041069e0952893c06b07064d5a891c06f0c3e17e423692a8a22f010c236911704a9448681887e2a23f0cfc1ce47e5862a1f942e6511d8af6155a88dc3f323a944660de816ea22f48dc3f192bca22b18dc9bc51138fd21732888c0430c0e443c1a787ad0e760952887c51b0869443602185fb23de10d2885c6bf0a6d4146241904d8c0e49548fa8434a09726dc49b81af12bd1cde7f085410e6e1ed2824c61f208f493c822c5fb0f5540c691b8254a03f0e0c97d501d831a406e1fa85a32345406602185fb0c7a1f8c900923724be495425782b925b91ebe021843504aa14543d74f898c3e3e22271c0612699137626e857f09c5405e8db87b3260e008c80e47b38c5601bc8db931b04e91d36333869689db187423984530f6649643a687e109d9405617e8feb8c62487a7f4c16726fe4aba7f3c02d039604827f2d39b27293f8e30e92a687170e2c92e4fe180da4d2a032c0651f853f7e1dc84129fbb01a498b82eb26513f0619f83749f7b0acc2f84f91a3da17327c7c16f00593d66297844c80cb41cc03280692062119c9804065a0da019403a9206933f1afc29847a98bfe02ec01e82bf01b21ea492f48278a6206923c1c4b524a5134e0d68c24871748cc3da411187b208aa087c06b09a50436317920880cb40c4837810d00ca119c7f3911322424e2c8a284932276453c15080b501661e0c828810f0c524564377915a821f04e403393050222043c3bd8003240249848ab838b0dda45621c5c38b077e267a3c1c0a1016a209c7f3911322420a84088822f077e0772032c10d054240c47ac84671f2201947ee8fe300d6187c2e687e124b24ed422a406580ca1e0c980910e8f071d6488e87d91f1e1e0a7c8c46709263e447ee8fe10bf24bf47f486ef1fd53e468328759223617e497e91231f1f1bbc8924f59821a3d64818478380ce452c3c191229f134e449a44f598542119c7c48f591fba3e347f14f599eb21d6488e8f8d8c824a027c4c0a1016a02b423384931f123f047ee8fe51fc2187c2fc93651f7a059c9868381076209dc0d2851500193e268328759223e3e2488d47598eb24d227c4c61f00ce17e4926936504ee1f841c091b72692411c9869016821b043483948278c2e4822086c10d053a40c423388271fba3f7c035861f09a60e0c3c087b704ee119c2fc8fe109263f949a58fe2904f04348189065053a209c7c4829d224e17e430f80a108ce18fc97e87e122664964940920b22513e2630f8065016a119c2698383236e1f847c681ab03e249347c4839f227e150c51c4f8da5f644e27c4c63f0bee17e489e86eb2281209e14e84670926209c894912b0fb24a0489992590fc2201489886eb2269209e30f8383104d04360868fc29f0f1f840b1d259250104368188467021a) (ReplayFast.packedGroup 6 0x39ca5a4c06308ce38b47018b491d5d38b62338b4919dd380e15f83150f161fc499c8e7b169318dc9674793805e16542c585830b22329c66e8e0702761e4c18a878b0f1e1fc43a493391be601546a68cc1278e023c23380631691330610b821503ca07cc0f38def1b061e261c781d88cdf19bc3c48dae96934b3c9c747938c2e18dc6fb8dff00c617d423d91588f131e243378dd7194e094c3b8878d0fea086410a812b1a2d1e263c488350cde375c6538c8d19ba18040179255246e1f8c67d86190c7a123c67b478999b2160c2ca8835009613841ed83e505ba19bc6eb8645194e086410a87890c02094c3b887930f1a4ce432d8e8b0fea330469347f585d604c418a47898096086410a8df309762d2417580a50242346a337cdd70b06165410c82172472138441a83db07ca0b7402980490432085c91c802f04ba19bc15f87f5195e357409d8e031c320ba43128061062a1e2413a4e038432085c91c828d1cc63a1c0f986191c064bcc99f93c69c07123c74147f5857e084c25d85ff26722a045ad87f502fa497c21b817b192a121c6b6466f8c8a012410c8217247233ac64685ff0cde338467d861929b519be174862500c219bc13a4cffa67e4b62653cca729be33fa653c2bb057e380a461c8c305d60b9c71848c38b2a162c2c185911a3e0ba439848af84320854095483587b60f9416e8595042e160c10c88351ca633944578deb0582230c71684e0918737ac160821704323aac25c84bb1c8e38fc211802d048a17742248497054522be6728e5307b60f9416e8595042e084c2c18219048648e401684e11c7e109425d85ff007a390c4578877019e20fc46188fd24be02cc3d68ca70e96539a461c46d1c9d22ae70c82e71a4d20d645583db07ca0b7441a8595042e160c10c8ec3057a0afc66e8243247200b427088c31d16242a981c0b30935230e15f842519de086410b82bd19ba48e467585830b2a138467083e526060bfc66882e70cb2230a981c06f0c5635c4646803708de3bbe10c8215025647ac171812d22693b7693c80929d870f6c1f282dd11653aae10b8219115a22bc0164e8b9d1612e425a8cea9d1733cc25d8e7e9167085c10c88b1116600b2716c423116200b26b8c14f23d522ae1ed83e505ba085c10c8cff115600b41218e03057622c269dc493054522ae1ed83e505ba20d47168cff0432085421184251d163aac01e862b00de22ac70182bb0c0e495469d876c9157176c13588ab1db934ee8db930504ea4c0c69d48ab9c5a1094755806f0c56108c745846d0bf222ac6b887b708a535c6037862b043208543c087e9269209d48988d3b05c63b0c660c14f024122ae2118e8b084a3aac2368e2d00de00f466082a702760d9c1b480931ae23bbc3a292010c0520d62ca82170b060864122802d0846109427094e119fe3a2c755803d106a380c1478cc11dba04ec24380630c3a218e2fc9158906b108c745803d04260aec457886301a23b7441a84251d56108c745846d0a5622ac3ba80b30e923304a73c063012553862c185950846138421294e1057a180445794e719d633bc0218cfb0c3a11b4a74c7ab0a55539e211803b09763a1c15e8425084639ec300861d29cb14aca71d2370fc618eaa70c4250846084ca7082bf115e218c25d84b901a239fc6f98e7b106a0a3c6578e8708f613f445554e1842e084c6758cef19ba17fc146828f19ce323467d8037090e018c30e863d0fc61fa49008749086a025428a81e503e6068466954df857a3372a6ec12d23d5536e10c8217247233ac017804900a6323466984870c7a1fa43a494d903e60a3467354d98432085404b93d9025a048c66854d789fa47aa118c1af0461535613d827d2411534e06a8220a9a309e41de82a6a99f0f5410680530551533632e86630be1532e30586090a6153262d786dd03aa155aa63c7030c9a165aa62c5a1018602f42cb83dd0455442e0ce910a887713c421d84a0a98707340e9802ca9830dcca4e54bf85620c0aa5ec423084e1362a5dc5af03aa08daa5cc1c1046952de2d781c3046d52d60e88234a967529ca58d1fd0b7152bea5394ada3fa16eaa55c457093152a607a822ca94b0c8ca5254a7819e0882a52c2790609528e28285610a495166057833b28b1528618582c4a93f02bc19d8160a93b184413545778daa1bea258c5770962148aa4dc6d50b5a1c52a4cc18f264d51de1fa9476a92f5034868549584f20e7aa49c721292319e438b548f831e14caa46c1c7041d47162ce91c4a91703bc113430786060a4418354898e4e1712a43c30d0ff9521619c932ca9070f3ca3f54818e524fb2a3fc33926c551f61e99468a8f70c7c2095453a8a62052a3cc5a90b8951de0c68224a83b05c4a0e5475871e01fc90e43c7878e105aa39c3d1066d51c636b8714a8df1ca4a02533589ea166c99a546d8b324fd2a35c279060151a61f88416a8cf03bc8fc5465864e1062a31c32523b551862d4871d0b89517e35891e8a8bb184437c520d815e0f5410781570422059c03c81152419516e38d8679258951661ea82a8a8af02bca2ac3c90421514e3e18524a8a30a141cc544f8cca197c2f8544d8d621c12a25c25706820dd2a24c333266551160749444a88f095c1ba544581ba00b2a21c32d04ae0a7aa20c33f06f150fe2c384dea87b182c225543b84fe0e62a0ac7272829)))) (q (q (ReplayFast.packedGroup 6 0x48e42ca858309b6090c02c8049005a35a46db8cd90432085c1218049005a48e46df813f096e11a441f88fd816623f26b4c4251b85356639780d899bb35a40fc8d58998b024c93c914680b301646e74cbb860222ba65bd25101b132ce1da8378993f00d40188cdc9923014ca6047f58a7a0e4202cc0cb0fea1a0c02c4c8d891e121c741405981961fd4325805908ce36dc1f2821707b60864657860b24720b5c65d8c8d193e32dc15d803b25f211cc3b88cb30e9e4efc6488d6d095e19a265dceab00b11fd602c8217043232ec3fa9239195f32bc243848d1cfd32be65b847f195d1fd665d80591b6e086410a8eab191a331464f8cb705764be409f87710f1a1fd418a8c9105c605840904eab891e123475d4cbb80b2119c6db8cbb1d56123c23d8cf71b963a6e2ca858b0b0616449c78e9b1d5d3aae65d8db7191a331464f8e9b8c3217eca7192f89977016410b821924723a6c657848319753a6e10c82172472032c243868d1d353a2e76a93451d0537be02e8d329b9748841514dbb871e0aa26d3ce7b199a37ca669c61d24d9333603192ae9993024c0318dc280b301646e54c9580de49ca3c4c0bb02623f7202ccdb7042e086402c8789191a32bc91c8c95193d1e266df8db7042e084c10c92390f1233742fd80350b9a1f8c3f492370e920954a6c834d03ca07bc0fa8cd719a632ae02a92c28f13325409d8219042e48e48898031042e08549e3809303ca07e40f780611bde360c3c48de699471b1c5c24c95a5f248dc8dd405980b236da1c8c06308a9016688983911d163e4401b85f908561e8c21a92610a2a36ec651813b278e024c0f2805900c2084c71a931f1aa10166651813b0126018c9e381ef03ca085c10c8245051a32546b080591d55325610982151929328e1098cd31a0e0dac0d181e50402025402f8cd6992b51d40d1836b1b4d0e467458c8d1956325430b86190c36187c6628ccd19460e4490f9015051a0b8c6488c9f02620aec3f24c95807a17e410b82130c7e4d943f18c95240248dc21a926127ba14546648c9f06d6014c0d34e8b8bf2085c1098ec30c7e4d943f187e9240248dc3a48e8b191a325401e93dd086a498464f85151992014c8ffc373034d3b0e76191bb8fc61732761c61f0c3a085c10c9201246e1e8c2e687e90e923a2c6468cb3194632549ee8245193e014c755c42500593a2e01b81f9278e5362701c243048a0a826b8c60b12e1329e2fc85fb1c7e015c6f54b858c3618fa5a4c26305ad25c62648448906b018c419c1f901291eae10b821926391d1e2ef86688cdf20cc12940cb819636da06bc13f096e25c2065c0cb1ba5023e02f81e7011d032e41a83db07ca0b742ca85830b2219bc06580d7057e1d1c025804709c214cc65380a7170a2d2474187ab1cfe3a2c09f89708f57125474387ab1cf52e1615f84bb170a25c47558131027e343c6b88d64994f16442c1804b008e14cc2ca84e101ae0afc70184bb170a3aac6b48ca726de3582755c51b1b95380e0258dbe8f57180430e84770f5535b605d813101b1329e2ca8583085611ac2708b7c8f571eac12947478196326a20fcdc308da373a11fc0a512e204fc6e340d7805e32340258049008e33ac6538cdd19a633ec295877502fa46ec67b40cb99b219bc41a802f07b60f9416e813b0196380c03180d702e634dc45782e305fa38a431582751dde1dec23792371d0e094c02b8dfe82e7018c2fa847b0c3a456206bc063083e04ec15f802f01763aac3a38e8700ae01546ff8d6d047e094c3b687710eea003c3a7874901ae05cc0474747827611bc3a34eab8bea11ec30e92ad22bd380e0178e0302760afc7538eab0e8a1dec3c5831505c63b0c02a8d61115e34ac9a493d91c3a079c0f98631243e36541c78e669d8716542c184e11cf612ec243897109fa2df2755c5f50b2a085c2c585830b220864900923704a64e3c91c8e7b1ce712ec243925e9c0704ec2ca85830c5e48bc233849109c2380ca6b82bf1a4e12ec27e89709c0704ec3a38e870f53444c8af40cb82760afc0438835005e0f6c1f282dd0b2a160c26f87a909723a2c75f805720de08fc97c876d0ee21dd43c68749062a0b8c457815b1a5e017406593d88f5316542c184df02760afc04383db07ca0b743d448338eea1d249e347a982c225c2065c02f042625c44a2883309723a2c0658055001e05cc6b24793a4be49d4049478f8432085417e812a8e8f12ec3d4466f87ca19bc18182e3106a0f6c16e8219042a1d1c3c7802f0f26380c646804b009233ac6538cdd0bfe0c5492a8e2da46e1e2a701c2bf062a1e2c3f892372672094c5a4cb4900ae012c64f4b49995e01246f947938b2a160c6818cc5057e012c2708e8f097602944b8474787ca19bc180830305c620d40178747194e1e4c30092550ee21e3418a83e529ba0c0a3a3c3e50cde0c041818835043208543a3878f825a048a3a3c0530432085c91c82e3005e08545a48e030e8e38b415f83150f161e3c3f887492672023c6ae81e503ce07cc6c88e631ca70e3c96a4e2d99d611bc71647478432085c91c87470125380e1718d031d1e0afc77084870fc92d2610c821724722d2470180970e8f1d143a392010f1a0c5415f8ceb19a617fc9c88cf69c07086410b92391c060a3472981f303f235a2729c64519ce398c15f84bb23fd380e6ba81f3051a) (ReplayFast.packedGroup 6 0x38a46cf87d91dd1327e23d92b2921333ec66b8ce11a1611ec3ec47a9810a374c3418087042a2422141cea719de3a7c018848d256502160078dd3050602147538d2b19de1ea4418c48d1d3e119c2438d831cf5021602c805b02fa021423d861d240e187423d8cd125e2397a3c4c5f924bd021602c805b02fa393c67d8d3700623aac0498743236e02146cf807f1c521cce31587f8810b374c7278d3719f6016475587891dc2192c0be805b0062024c3a19259050618340078021010e06ac3eb80851dd218c493e873305c61b3433f47339d56016c01880930e861d449ba4283801e016402d817d1ba6327c47e80930e8a48dc1418ea71c8620c42958df6850705f464f8dd3001e23f46698059010e0a8c141807f02fa016c64f8dd3001e23f4049874324b21d1491b801f1c9e37fc67d8d371b3e4f749e887890fae3a1c3028ee11dd21ccc77248fd91fa3aac7538cef091a3a7c3418e9a9d5711ec23c8ece9ae323f47218e4f1cae1864936400f80b2021c041800f054534fe2488d70991b393c2438e3e801f016403e808300b6374c00786831a86323472b8e3f1c26348c7278ce5090e44da646cc8d1d5634fc69b8d1f2762349a755ce5f0e861d248db87e91cb6200c8a28ee09cb738a471893451c31350e2488d82991b374c2338d83191a231e74384851d9d003e0438059010601f41f282ff02fa056c72d800f1d563afc2458ece801f01f4040808300b6231c67d8d9f1a6e38a476a800e918f020c03e88c7003e374c325860d004218bc2f8807d0102020c02d91391a3e344c668861f0062024c3a18749236e1fa4971863d1a8a17dc3508d42a273020c72f8743236e4d246d94e5fa2be336272dc05900fa020c040801f1ba6384c6918e4f19ca362c723861f0062123489c915f1cae1d143a187490c9618bc90091b70fd24e549718e3f1cbe1fb49dc8e5a9b07132433647dd9c420b9c69747b58c16108c6fd848f048a165410b858b0b06164410c80551b3600b49c7807f0c3a360c0f785411fc21ed491987dd287a1134264849ea3770724105512b899e4a32822c7ad0e96025a7f2c52f23fd3dfe0fa92de801f00c48af80bb001e1d0a761c05109964a32735c3e507b6084c10c80fd0202013c16c4e2d88de114a6cdc21704320914041802c9adb181c0218cf3a4ee4952675c2f7024d29ee0f6809692e3018404945d18c4a06ce23f8fe4801f09043a891b704ea09c408585d10366003a4b7c48d0c3e482a457c07d115d252e03d812a90c732bc4318e7e9213058409348fd9c9e11ec72148c791862602455c567035e366a41fd2f91c5a0c52311c4750c45107e1749337228d0f860f7854127bd05f602c8db719b204c409d8d1700e2326a065c0430c0e231c9ee4059819601643468de281af182c025849712e1029e20f8dbe80b3035c75f8059014e09144b780d71cfe17e467985950b06136c6db83e5042e0f6c10c8295051e0b5c41f906f225648dc3f1817d005a109474f823f88da187496c417da0de39ac1ed821307c2011c0528d6506ea08fc1a78a7b01a225a206bc5950b060164053824512de136c6db83e5042e0f6c10983e10432336409f8295051e0b5c4558425005a011c05280ad01520dd44a580d708fe05f46ae8945125a05d44b440d79d0e37fc15d80d6915722ac7438dff1d4e12dc01e82bb0c0e495423488c7a3ea497a455c5950b16160c2c888ab118e4e547f287ad0c3a1cec97c938e918f39ec6f9861d1167411497c48ab88e611fc73d483f99e60aec837417d9d8633aa053c17d11fa05f405391ea8e9f124c9df40a782fa36dc02c883f07b60f9416b80a70e9e20c405993be906316542c585830b2233bc15d938e8e9f0294459417d814e0f6c1f2883f05ae371c02c8db70196231c4848d6900760aec76a92f90ee21dd43a7817d10624e544554831827e182c025896f106202cc22484af1ada34ac02587ab26f13b5669b82e71c5135a66f382e71a3524266db88c707ca0bfc05383db107e0b5c02c82131212179444f8865057603546fb88c126f2495a65dcde7269237fa484cdc71b6e231c09f83e505fe029c02c8217043235a4484496f842e0864211804b0059231e1f282ff014e371c02c8db719de3384668813905ce109410b8219118e1eac016922f016620da463c0a51301029e6e380591b6e0f9410b8219118e25bc17f80a719c2334409c82e7118a24264c080a50059029e1f2896f05fe165446383db107e0b5c6e380591b6e160c65d8f7f09b63b5425b890923760aec5be80a701ad46ee09f8de7270a346c31580bb05ce4caa484c217043224240164f7f997604fc10b8219009600b447f80b310813b566f98d271c320aec1738b4a92df231c1ed83e5107e0b5c6e380591b6e16542c18cd91efe136c4b7847308d23a1a4b7c13f04263b5405680a5129726c44a580d512dd3b5610b82191daa00b27bfc2170432012c0168cbb1dab3b5405991ea9dab22a415d8dae997711cc2388ece91fb0f9465d48c79b8e108c4638ceb19c211a43158f7f19f5231e46383db07ca20fc16b85950b06108c26d80191b8e01646db8219042a048c45988fd1d870aec6f948fd896e11a447e48c787ca108c6e38db705fe3b0c4638ed51c52386430e84731fc93b5631582e71a4e11a47f28d369d87338466882e7118d20fe6e38219042e)) (q (ReplayFast.packedGroup 6 0x1cc43768ec68d43000c007873b0eb20044028804d009e1ec43da86a10f1e1d2c2fc85cd0f97004410a87e30fd2480491b8749086a024c04b805f03ca1eb46a48e5319b91eb63ec8cc08e9708546f98d5d0bf63a3c30c863d0fc61fa491b8749249e025c0478e6303ca394c6c846a1802201443da804f009a10946e9874b1be6357469385fb00ba024c3a28749246e1fa412a863d06aa186c30c8e931d2e1a84747474b80221ed4027804d09ca10940438dd304261d2c92984af02be040415c87ad0e8a1d2491b87e90a564d1496c8d4d0c36180c3e547ad8126017468b474b842a1eb4900874b0fc6024c04b92d900ba017c0f2861b1a2635141cb92d48fb305e412a47cb9c0e383c70586a18c961a84304927c8f6b08540968141026e4a2469147b18eb200443d8812d028204dc91547b1801e1d64026873b0f62024c04b80611aa207d471247b1801e1d64027804d00a2005c39d80030e921fa43d887b500c225ba3dac7490fd21d1490084251ba6386472d8d510c9618bc30192d91c6a186c3048e390d4217c23d8cdf31bce1ea62fc93b28eb31cec0018425001e374c10b82191b361d6425784d50f521ec43da80930e8a1d0c90091b71062494c6f98e190486200c016807d11f91ed610b821900b6018401682431bcd1ec600184251b36021c12582a28f53374c1098219025a050407d87cb23ea20c23acc003084a366c00780871ba6084c10c810305aa0a8a39dc003084a003c0438dd3042608640178037006a00cc3d48d9b02820a0c26a810305720b546f387590fca23f417188ae850737cc6ae860d05aa09ac1b382a68007003c0438dd300060a0c39d802f006e00d401987d90f6213943da84d51b7d1ed6109821902060b546538df28f63021c6e982130432021464f810305aa37cc6a6860b089a14bc6fd87b51c1632ec93788048e77374c10982190f623314664812d01fa44ac07d8ce105720b543d6873b20dd332666287b119a63322670c4af0f120212664cdd30426086474f84cf2256052c0818d2b05720b5402e8df701261dbc2954cc58f6205046628745199133160a08dd30b2a084c2c585830b2208649009237198a36fc92984af02060ae416a852b19a64e3a662c4e5010e374c653c49f06c91ec66e9801100a201340278cc5194e12bc07587b124021e2473d80851be6335e0a08ccc998b013c0268011057203a43d892370a5636ba3d8ccc5042e08543a287b10126025409a81e51b86187422a853d23d6076c68781e71a25331610c821500c6018402e8e1d1a560bf40904ca7809e01340288213042a04040968ca70e8a024c04b806300c2017c0f28e7b1ac237dc70e8d950bf244a47298e66994f369c9008cd31ac21e8c75142839ba6084c10c8e4300c60a0c3d480930e8a1d2490092370fd21f2c4188103194e4af2418c4af099e135472392531c7d1f2e6e982b905aa14ac6f547a9842608643d4428380c6374c1098219025a0a0c017803701fa135471f4283825a374c1098219050603f489580fb095e135472382b905aa38fc9298deb0f5a1cee39d852a850704b430e8213009e37ac41880511c7e329c30e84af0f96497a001c00f1ba6000c09682831c86395c0318cc519a3084c10c80fd0cce03ea662cca7229520c608082b919890a0e0968dd30b2a162c2c18591026a050414188310e623b1c895801123d53316295925b08a520c630e8dd3042620c4042928d020200bc028804f057237cc2fd94e89063187403192a726890a0e6e982131d5e3a7c267912b1d860404017804f1cf60ae46fb93450d8e14aa001c00f042e084c10a8283048a20c40018cd31d5e186466293450bf21f8c3f492010e9210d404980970a2a016c02f81e51b2a07641c78e6703e64bfc6b04cc59ba6085c10c8e7b0846014401687d900b6482a64fc0850426086447e80fd0206052c484c2d520dd021626784d51cfd000e1228dd3042e0864000802f000600dc01a803312121f647ee88fd00f600b42118da71aba0b54a6080851d251f662ca82130b16160c2c88219271e1f6473d49098426086474787d91c0d23f610982191a4e1f6468d4831801e374c10982191ae21ea601788308ddb052c8f54283801e374c10982190506018430f86ed1c86395c8ec8d230f5249b4418c037006a38fc6f587d989aa0b5408147a980c200440178eee8ddb0a0c6eb861f00c249c2141c00f010e374c70e8e3100c633346f3860d05aa013c153826b06d238d4042c5f72295003e6e9805902fa016c007808500f601e414187a90fb21bb46708e1d1b0e00c430e80930e8649647f08e248ddb0164042807b0506374c00787a90fb201e402d817d0c3e20c40188ce519de335c4848d03192a49ec2fb8ce70dda341a418c61f00b2016c0be80930e8646dc9cb883105d249b472148318c3e05f49368eae8fb3016402d817d1c9e33ec7148ee1006233123d4c8fd1d5620c475342839ba6192c02c808500f201ec007805b02fa1a0c3ec8c9f05061ea41718eab02fa016402d800f010a01ec03c828319a233ec67089090c3a4e5c35091b71a0e1f849dc4cd180b2016c0be803101261d0c8db8059010a01ec02d8dcf272e36ca64fc059010a01ec00f8021010e374c2f8860d05451f666e986830c5a1f647538cef1c3a365474f8eb50062123476e92e28fb324240188c9f1d56) (q (ReplayFast.packedGroup 6 0x42526fdc25f055123f619788fc9bef0c8c6e186949be710e429b4def8be21b44143839a9bd70f7c16f46ad8d5a174a368c6d10db617c2162c0d30589375e1978dd69bcf0fd48d14dd7816a373e12b82a89b970fcc18e826505560b626e1c6730cee17c26d9c60f26bd369e02b915099a70c8c66947f988da1fe23dac48f0f691cc623987309b3f187c9794d9b84265312419c061106520d623c88348cdf00ec3374d9589064ef26c8c04320a1362e239914a9b0f181c88b4d758c3a44c26b8c47f1f1135b624192fa9ad311b495f48138026204a659c6bf196533862d08ce0998b0c7466247dd81061f726b2c61925e535862fb8b848e9718143a54d5d80c638b26aac507291d023e019808e9aa30fd4a114d4d80624f1a6a4c3f32841138e24784e29a8b01848ab40418082443a69fc05125e912960339304884310842524d0f862e343a179c07b05e533ae0a88cea9a6f010c8a14d3380de4f4a697c4852611180e02086029a5718bc9804d27840251d2691c3f727c5347e2d093f88faf01b43eb47bf84261efa68dc3f10451134630684d08f57183c3d54d1781064b82689c0572575343e33e827d23cd342e336836505ad341e8d1822b017a485a0ccc199045932ce19f819b1965340e3ab91af043e50743824cef82ee087a673c2790731087626c84dd0b1a031c29c8171043933962d487148b87166c27a85c299c3066c35f853499bb0fdca1a4cd384f60a82668ccc50be21c041a191c6999303b4a3b4cc584fa19dc8f34cc18e461c5a418c335106132ee33c8caf8e360412653ccf919ee165a64fc5650b79326e1988418991b16ac39685c68a9315742a449858b621c524b7c6bf286d251e0e08398925f095c16c490986020c0c05e941291fb0fcc1e5825727fa5082463c5a30455230e0688220915f19e438948ab8da64c52431c5b1020a1c5433a9314906303b41fb82570796474c15483df013602941ba8185250d200e03a80b689a3013c16a826a8987130c26885968ff300dc2fc92df0c3a17e495e80370fc61f849009259086a15841c847dd8c6e4f2490447d9806a17ec96f47cb80c24e5a3dac5f923de4c223d6d201246e1eba3d5c0551eb11d66039816703fe077a141c21704320a0a3a5c35504a91cc6037914a8d434d8413a4591870609da2c5c07903c505f62fc848324e5000e0018c9b02fa374c2c5809b08ce1d2c02c87ab0d420d9491785911d463a7c23e8e7a8b23164474184711cfd164623584691d75162e0be874b013602cc3ac417d9ba61d2c0be8cd100b105f60508dd307ca162c2c887ad00b205f403b807500e201cc17f85550f6a1f2c7278e431b16392c3988541136d1f2e3d6805902fa01d41f2807105fe1ed403b858b0b2201cc2aa8dd3042a3b5439887cb013a412a3e5cd8705ce344a398c0a701ae1cc423984891d451ed603b858b0b2201cc2aa821512fa26144ac809d115624ba042c60701091eb63a58cd11ba51d6610b821911fe2404016474b8022011402c40858086021239dc06f23b11cc63ee8e468ddb1f8c91b85948d43054c89545958086181c92a45838cce03f2176c0212505021692f91f524a9003e007893102ee251a007c17b02f224a2001c0871ba6003c001846706ca3234176847b091a121c65780851cf6160c008804f1b95160e2128dd3042608646cd912b020638640a582b905aa187c6938df30ff200d48dc852a85db000c0078dd308ce0d9446342838486013c01640039b9e003c0438dd30426086400184250d420bb40178037006a00cc6cd80850506040c3ac890885db1a84001800f1ba6160c17685950e76374c2128d9b00a21a0c73f4595801e000c350858305da10942ca8d9b00a201340278e3f0e9604b409a91eb1a4d165600780030d42160c1768dd3042e08642ca92390eb241bc7638e471c4217ec39845959c321bb40308e3f1a4e04d42ca80928eb3182c8a745959c7e230c3ac42ed9ba60214008805b010601f494687ad025a34fc0498e1905da349a2c1c6a10006003c6e98213043210ac2ca85830022016c03e87ad099e1a0c8958103025a0ae416a80931ada37ac6b487588f5b391c3da8e208b0716543508dd30b061cee3418e2100c21eb430f873b1dde1ed669781351dba200a3d6cdd30d06391a2c1c5950bf210ac3508003084a003c04385831c26391c03087ad0f63013c15147ad9ba6133c10b8213043244ac0168103025a090c15c8d6d1bd5160e37688c30b0601743ac878f826a024a3acc7430e9246dc3f493971cb5160e68f85830e63018493946ed810e041c8f58583025a052c30c8e2100c2218a2cac6a10006109400780831b360134376812d1b6e04d42ca91eb1a1d1656398812d084a366c02780830bf204d42c185950c321f8c3f49399246e1d2428d87ad012a47ac6f74731884a366c027804d01061e3c39887591c8e04d46974759825a374c10984cf02020ae43ac805d026a4ef472547599a36413469947319aaa04d468746ed801e000c2128d9b009e01342fc86a11ba61f2c3768d65268a1a0c6ba46ed800610946cd800f009a013c2fc87cb01061a840438dd304261bb43a29201246e33843d187310f1e1cec837852b05724dca39dc6831ba51cc62158e8a8ddb10946cd804d009e17e43e580830126025c02e81f51bde1e3c2cad3450b0716542c585830b22) (ReplayFast.packedGroup 6 0xc7ca28838105c604b413c907d213e0a84153861f04e6097405b91b71f05395ea3d8c4a9bff0bdc08249fd8ffa395c5c6864f064651ec4fe947b212a0c4462549fd984e312c1d48a5e8ffb51ec3fe431f8c9e27f4a2d831f235237fc5a051a9881a321a6ffc40d08022c7218fc9fd0c9e0c7c8d449fd879627f2570c3ed272d27f63278e5729b651eca6e8b0f15c22c744fe8311075237faa6ec405184d51ee32783ed28f5536e3fe864f064e476aa6cc2b101c64e7a59ec1b1035a2cf2a6bc507241f10e4907545183a25142134c19704d20deaa62c247048a0c02a60c28528a201e418254a980e24a22a50c27d060951d619f86bd0d6e37ba985c7032615511e283859f087214c2a1fc1d1039600b2a1dc07f05fd3a3e3808e8ea5070134027837aa46b013494151d18b3e48d27cfc5b122ad3c0e00881248c9f0f2ca1d40c18182193a77ecefd1e0604bc09b8f9e9c97392c05b4de78b460fd48e847bf8a1e165a3cfcd1f07ea084c2d1901d0f7e204c3cf8de6a87b1aac0b894a29d5f0dd4308837896f33abc5bc8bb48f370a841548075243d12f63cd84bc96f30c3c1868b78a877492ca3f8c4aa86f01e40ec54358e3e4c7aa11c5af0475508625a8d36a83b167c26c54138b5e075411d53fd9cae2e328dcd1b9294d4fe639184148cbb19c432e4ee185563b823fec7fd18954f8e038807505fd4f7e0e29450a7a71134975805105ad4dae1f9826326d54f1e2c380e10189395e72b91ab18953ba628686cf0d6e3ba29dec33f0731392e0398e4aa703031c9c045838b060b5a94fc23700f246ca7f7c3f3032e03cc1124f4da0fa3f1c17790a29e634a7c11a4f039e063d3409e8fee9dfb3c0c77e81331e614ec602280b6a72f1c7c20b53858a26165a1afc35f07d54e063aa8220a6ef0fcc131819706e94dd6980937380e6077a9b5c04505ad4d9e00a81dea6bf0a1c18051ab865646aa99cc4670c7d4a6615482a100ea4a627f5c0751fd54cde023837aa6570744a1d531f8dae2612291c42b0a45372e3328dcaa63b03cc16b53158dba07541ce4e5788021ff41a6812d1cad38e62d08e38a61312e438352f5867e1cfc8e4870125e94c1612b83b104f20a823b9c0c70ca649d2372c21f0e0a05c437246b38ee61aca406c5b110194c061a0816706e94bfe1918f66a5eb0cfc8e487031bdd4b860e1820a8cbb197489f52bf8d7e06541bd52bb8c5a1ba2957c257065e0b6a950c6bd04be0dea946c66705b5218e082867110c54a0e12e8374a0a302d428047fd879a1ff272fc0510a653546038807904111ff620087fc916b1adc6a847fda496414445a8c87031a0fd419186791cbe2e343fe8c750b4608b438d869b099e1a5245ac4011169397e1888b8c950b456c45bc57d0b1a138245ad24b116a0cfc13c8ce7128e071445b8679190d22de13c8323025a529418082b1024522d645a83fb186522d6925832320a219e472f8311150a22d43b4881b0e0e194c38d8694916b0c4445a88b70cf20c8c4618b870e361ddc45786950da6533272fd24b0646397a93dc2491db949de33c8104a0a3100482852758e0e47941105271a35e1d5c1108707018e194c88d526f8af650fa828cc8724960c740969050a4b70634a23525782e21aac8f542af8e060abc1f5473f87e6099435e8376828b1cfc0a25251837e4e02925c3fd179548ae38d92c4a44306e4a175213865e095c150520b8d56481e28392c8a3eb085c1a091c6a3d746e410f51d98d7a1be27acc11f1eb147460cb94a8a3734794382511789e21d3273fc263251d395e88b8c871cae39fc755c1270e363f6a72bcc871d56445c89b8e56a2af46cc05e8e7a85bf0b7c34782d69caf1c6c72b515187e6199413282dea29716c48de51458b4a165a8a1c0c11cf544e60c28197005944de38d91318dae1bea895c57b045938c61918e30a2530fd49505117990e1c6c33c8cbb258a3ad2887d2eb0551414633c8cbb0556484ca18928923a541361fe83ff15e12036406807b0e71412e06382209fbb261436b8e569f7b0f7c1ec83e51d753e261ef83d906ed3d6608e802c9ddf08dc8e881de985f28ec61781af161d3ba61a186a88eef0d0c35b87769dcb1b549b34ee1862e0b6276ec341005924be1f9892e9dab12d48724ecf87e6471c8eb83430be1382e2cf84391c1614c2763d4a71d87479438346e58d560df2370c6e50dc13afe13d811f06091e7e0c2802c8e7f1cfc3cf4ea7a3463a9c1154ebba3ae3ef41f54eb587fe0fec5874eaf861e0c445a84e9787fa3a5a755c3cb17fd3a9e02680fe9d4708ac8d1804d25351d863b084109d3f0c443fe4e9ba4963d9c84d81331f8d3a5e1fd8baa9d2704f47b34e8f86860faa745c423084a12626f5cdeb06f93a1e1f591d7055e17c273fcbcb02122cd273dc2372366399e03c81249cc70a3416c4e5f8e3642a272dc0510899395e2d88985046e46cc36a807926d5394e01181de9c9f1f8c91b82509c9701c49d14e4789424ddc24c4e43887213621adc35b07d538fe2d887189c73066c1164e358cfa17c2370c6e10be1341e2d08d069c6309e405a82a6858b19641624e2d855e44fa6f9c1710d5637ca714c70502e2389635585369c431d5c46140f987ee03e416e4e1d8cf644fa70cc6791c270c7434a4e0f8f0e528268fc3f51a3d382e2c684d89c0f065429b4dff8646))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca437e5453a89a1ac4a2954f187aa1bf2a47c31d260944de1da9136a4270f2c90952218b42523a718c3bd1c6120d601a88349027084c4094e1d877a53c2695c183244132ce1598e1c99370fd4659474b807e1d2a288c3ef19350d261a4851087cb020469543db87ca000c32983db05b94bc603792f08ef301bc3bc510d8c3e443280bc079202d2426a6289089fd301e47f44fe780f23f9aa67c0a9299d547e1fa913924f60df251fd51f187215ac51f551f8ade15a45224f45880e2e7a7a0c2172a3d31a62b2856f0ad631a25d6c40107fa0fec5d64f37a3163d0479b847f1e89569e0db8374a65f0724997558585121be2ab1cb03080e2c7a95fc3cd257d479600d8011020544660c09118a35b47948684fcf9a0608841ef91ac9e3b43444b64eff9dfa04d409881391dfd3c063e985ba9df3050409f8ef89cb718dc2f84e35aac65614780813b1e9526de0288448927f135472d4937927e24dc2b289b6936b569c4da46519c6a3c7478081411f9d0ad615a8650ab6f1af41328614ab6b063410855b38046005407f55b189763dbaad7c6bf0a7156ae12195aa9cff0fcc16c8e7f05b94a0e941928e927f15bc49f4e3987ea38e29ddc50b277556b604681fca333085493f49b5936a24da8c8d1392345462e8c5919108de4662ad5c24705b1462e23d8487231556a68ad84dcab4f15bc2b4893cab4b270427389b8ab47018c6b455a1a5064a6a49fc563127d567e3298002a233143c88c559d8cda11147df860f06f5408e7528cf9197a3b4c8118ed0aaff2acc62280d1135d313eabf8a450aca313aabfc56b0aba291a6f5d1fb0e09259602b8dea925724ac2b589649d2755fc749559b8de20df2accc3f524f60de41bb82432271565e2d184d8a6bb090c9ae559581a229aaac9c449002e17c2ac8cad929a629ca075c0eb00594eee1a093baa2330d0488c47478baa1d1aabec3672af9563e91a80fc9e3b38d409a81391e3956363608376ab17532c334558989d230d28cec3f306f13a1e1f98e86a32b02cc0af4f41a32a467423d8f40a7ff0fcc9ff55878c16111272dc60b1cb5561609a81311df5560eac195852b0e3dba7c7c20504063e3aac3c12f1e39561609981371df5560e7e78f4b027a3c0284dd0eb1ee2439c8b0909c9c6b3f1c71a909a86c7034c0678a7486b70d8c1ad558180d616426f5c3f300a201546f5557faafe3dbc09d8f1caaff04fc0a08efa9d27426c7498f14a77b01e403d93bcaafb19b41b48536aaf70fd41098edda3ae3b741f5508d85d60b9c84648c781de231aabcc0bd008a03fa811c031027605ca442c89321a22212799cf2f1e6607cc8114f2fa2d63cbc0fa9020936b15ac4da4145828a1042729c01b1ca555de2d08d22aaeb007400881a6a6cf1ad49b3557388020ffc5a05571842a162c11d556fa42a0842a94c757235e088438380c72a510b1e1639202aadb0714142839eaad70fc4a804c2f831e08b259ecb3d185d35562d08d548edf02543b7925487871684115434b876e0f0c1a552ef877e09e497793e0aad3183413555679a2609ac30684d88b170e4c1f541218242162a950c3cb25414c7612c931caacb03cc0c58224aab34c7ca4d81de872b54b4aab4393872a5562163c98507e2105c2d8823707264a7c39c810504261bfcaac83eb01820b1c112949b2619558e7b38f15025e3f1a781c0131e0555861018236aabf004c0088122aabb16b438b412180460074090555b849200a400f81db074155660b595578d4e0d2aaaac3d5041d554e30486c2aa9b168c0c5954ca9e306eca785551838e01c4107554f808a081a0ccc5a107ee03cc0cc4acd82ea2b328b1c2ef22c5551e3559546aa9b03d4113554b868a339aaa4c1c10415551e36286f2aa871b3caa155458d9e1b64a2755438db25332408c633102155060bc94a281f3199c07c553f8672172aa9ec5d50c1a1e6a673c3bf19cd2cf659e8a5eaa77096c16b5539877a251aa9bc25b05b554d612d82a0aa67096ca6fc6bb29bd54c61ea82a6aa5f009400f8120aa5b008c00e8124aa571b54973544987de5122a94c65305b5549e026819eaa4b0d1c1cd46a9862e09e48f345118a221aa2a91cf69215e04fc84a53298bea4ca29bec6fb26fa1bf2a90c5330a6a1aec224551f8e020d241f5551d8046005407e51e98d6205e48f4551b8cd61c32a7ec21f0e0a05c4a7e4acd82f22b32a8cd47b23ca5132a8bc5af25cd545612c951381520aa2a88c25b0d85543e36e86faaa1b096407b82daaa17011407e550987de4a4a1cec345073930ce1fd84011865541e1df839aaa0b05ec7ab54ed854253b415342f7820a0bdc39c550386724ccaa80c3b7082953dea7b93e0a9ff1c7c38a54fd8d5646c2a7dc7230b9553e619c940aa9ef0f7c67354f586724d8e1db9362a9e71c6c98f54f1868a339a060c2fb018153be18083d9082553b6024949ca9d70a1417f528b8d6a4a2aa73d20f0b1a48eaa70c757235e087c1a98704a9bf110430a54db8d761bf2a3dc17b043d478e3ab91af0442478c38353fd8eae087a9b3c6bb0be146a621484230a6138d609b8f148cf719ec71a49fd93fa4d9c07f4f8386f2014c1bb4e57808e0a7a6ffc303060201ec94449fd8036004407f47fd8e7237fc20c431f87960c7a327c59f09c2163429c431f8c9e0c8c9fe87fd1cae0c4432789fd067e) (ReplayFast.packedGroup 6 0x35c405853505ba1afc135427188ee3732085c0d71de102e605c810b04e23aa2085c0b91f3246dc1478e2b0532394492c86ff00de34cc98387ff228e0b8c1c0810b0a7a179c771427181723e648db829b1cde0a3c71582991ca2114c6d087010dfe183469c82e700ce129413880990c2e0e043a88eea8c1b0a3c14c829b017239442128f99236e39bc71584531b42012438183e70b260fa42c485810486209c1808ee31f3a189417482730c1a0e144088eea8c1b183434b482781163e92229c7030dfe01ac8938383228e185c1388f851dc502e67cc91b705360a6414787030dfe0f8c7cd85cd0fc6480405c839908a6187c9a488270e02162437f858f1b1e34546ce8071174236ac6cc8d970aaa01bc37491470c5a36926ccc7030b260fa42c485810486109431988111f1618343088d931b4636a42178d99092a4b3a5d0cd9d0b12163c3628385264a155c1398d9705d204346d2482780d6449c9718275228e39d473c82e31f29114e1478db481730a3c2e687e3240202e430b861f104e3d8205cc28f05320a6c7cc8f9b236e1c0437f8ba101724d5c1c0810b08a63e9e31987518aa21ba2229d259236e451c9ab838104ea0b8c38086ff08a61ba431692811d61114e38186ff0a7a11547d4410b853636f47cc91b70132378205ccba1051e3e6492c80b908a6387a05cc28f0536385c5d082991f323e6c2e687e724661f8c900875100920f8c1218fa70736209c2ea80b91aa6042c70d84930ab61454796853d1c4e07dc2b8410ba6ca389a05cc62f1c661094039875903fe4874a618457045e02e405b812d02263484175810a904f0a3c21280490e061c042c0858f04863e2c2f88e1b0c22097c71b86031aa607fc0b388269f4f1094381859307d216242c082430c664cf44088f8b1c4e125430686111c36388c717842f1c6d2e865d0808b1f4d3ea67ca8eb09f4f0a3c7d14ba1851e2e847d1cdc500de36d25d0c28f05362e847d18db49f4b0a6c21287030e02090c317945d0be13e8e6de83851bc13e76039814f092a049c05b94b71e592e861f1828f05360e6c14c8f991f3646dc38183e70dfe3e7417f8ba11f464d241748fa11a813e8e38186ff1a420bac7d08e32974309cc5d08d21092a02cc711813912f13e761478f99236e3e741398db49f3b0a3c14c829b1f323e6c38186ff05c63e7471d82e91dea3e86317867e9f3b0a3c6da828f05320a6c7cc8f9b05d20b8c1f1839b00e620047ce80b50166109438187010dfe090c0928e530a7a115c36585f10cfe1a7c3088ef29f3b0a3c14d83e3073630527cdd1b707c6385471e861f021e36342e687e324023e6c1cd8e61070a02649838e451c9a3e74720849318293e76000804926ca00349308d570a2a39741b981ff25493e6e8db8e3d0b9a1f8c900810f1b1a4964381859307d216242c082431c9a4a0472284250c664cf44088f8b092a18343088e411c9239542178e5c9f331f847cbc5cd1ba13e56316867e9f171c0c38082430846184c2f8442f8bfa146425a842e9f0b0b8c33f4f618c3a187c70f4f5b9d5a035c7504efb9da6035c75e4d7f9c4e39349a48d3499f73aa4744846f197d15ce2fc85f71d2908166bf857309fe13d408082051df533de03786a0840b13fc27a81010d061a2c34384f926e233dc67d8fbb02023e1403882050bea3ecc7cd8faf0c3a01bc350863d05c61f8c3f081252402496400980b71f7201047f08f5b03fe3d827c2c071040a3e127aac04905413d3e2fa87ea9e970af492a42058cda012c2248447016e183c2cc82a1040a56f429a4cfb99ee13e49b884ff09ea040467d86831e963d3c7c2804b08923d542f98fb11f3218747a94f859eda11b47b54f558bea4dc47aa8f950c3e3d4a7aac61d08ee3e5c7a9c7eb26913d3e7a784771ea53d2e27f84f5020213e47a585fb1f0a3d747c38f549f0b3e1c7cc4f4b89ea13e47a58f991eaa3e2c7ae866d0bf23eb27a5c5f51e963e547a78f5d80ce3d727a5cf4b0bea01a47b28f5d85ce1a8267bc4f926e213fc27a810119f61a0c3438cf7051e3d747c28f630c3a04042fd863d0fc249645bf82bd1eaa3e4e03493549f0b0a3c7d88f851f0f0af45bf4f5d9f0e11dc2418f5d1f4d3e1e7b6846d1f523d7602584490c1e0a5437e4cfb8d163d9a67bc075202a0bf40939407226515ce27f84f502021a0c34584f9255233dc7d18f931f4a15cc2478fa08ae716cc6cf87e7246633ec7ce862f26de1174040853d1eba3e840f7857299f73e1c6cf4cf7a55213fc27a81010d0613e467b806319f635fc4d98f751eca17d4350830d16fd35fe27a84ff02023dca67dc47b1ee533de27f84f5020213e4aef8f6d0c5e4dbc22e801b0022169c6bf8cf719fa33ec7db84852bc63eaa67bc487091e169c7d48cf919ee578e22384490a5a578630795baabbf13fc27a810109f226cc09a8f6d277e3d2a954c4ff09ea040427c92e91eda13d427f868302023dcc23d861d00c63dd42fa92a8abbb1ca41e355db87e20892aecc63105451a8630f86a088330fbc1998418abaf0fbc8f155d58b5608da3b7c2bd0edd574e07784dcaba301c405b534380624d0aae7c0350125573602f80948fff18ac3ff55cb8aba16e2ae4c5990a61571e1f883c2ab8b16342bf8530ab87169ca0f55c18b3e14c2adfd1fd0b6d56f62c285c4ab7716648d855b987a6)) (q (ReplayFast.packedGroup 6 0x12946b58d6706ca4c946b98d7b0bea18b43988d768c531dfc23d8f8b00ae18a401984a51ad6055416584cb264a4a6c6bd8d110c5a1cec6bb4795889e184c02b80b9089a456c278849e8eff07e40f98d6a8eb7389c71781f90bea4b7a314c47b26451296018803319a9117e04480b9194a02e465e84771f190e1e02b8fe48113184c21180b9054e36f4381859307d216242c082430112329465a8811199e0e141c38cbd0df23e2c30b80b9065e1a3c6898c9119860d3464b8d9903ee0eb69a787e6870f1624309824308461604381859307d2204437d40899f1602e415383870112387c7568061059a1d1c34884d51d4233c4246813d25f902261c38dbd01720a9c30984230e06164c1f485890b02090c40880891c5e44047698061091e4b6a1c3cdbd01720a9c00283ad1f1618bc2c486130486108c2c087030b260fa440880810bea185c22f83871b69117e2fa8f8b0c2e38ec77a8edb00c2123c0fc92f30d421fa417787491a8e138c6a680971af6117c68643ad8bea36f405c82a71f16185c0028e1f070e3adc3168eb1075a1f843f491b70e92351469680791d4a123c0fc84e31a9a025c6b18cf108bf04b416580bd1b4d0eb67c586171b310e1e3f5928484e3123c4194005817212940028cad1c2e39bc6c780610c3e09c473c8387075a399496c87e90e9216440f78e6c875b02e46568e6f070e0184381859307d216242c082430846184c4088e691fc602e46568e6f070e187c1f08e77075a0b349798e7087c3187c9dc43ad8b12090c21185810e06164c1f48613102239a46488d5b00660f847364387890e11ec7328e690c663e2a138c0b9000a32b470b80611b1e39bc9718781236e1d243f08271070e123c73643879ac239dc6488d5b00664532138c4a5000a39bc70b8d8f25c646dc3f0861f059a3664738426b806217d473941658976497a002c4a50172001413883871c5636840308629250a07b43c08749075a3a2401b809508ce33ec3ca834d02ca0cbca4e826b1dce17549ce87de82cb00440298d6f08be05921d6ce2b03da0cbc689834d0f290e1e25280050c3609c419783870b9a18ec246848708f617d41d6875b1d021a4c74e475b9a260d343ca81ed1a290eb67118e1b1c3e350c71743878fc21f9c3f491b70f321d249428d8900be0e1c0f683ad0b220d346898e1a8b9f3a947428ed70c5e3e2a138c0b9197e329464c92e3236e1f843bf87bb070a187c05c863b0b9e1b2c2a18cbc800b129405c800504e232fc6528c99199e187c0878633236e3e2c3f08cb1249a32f2138c4250e06164c1f485890b02090c1388e2b1b1238ec02f81ed0c6620447c586111c3638dc2c88e270eb61d12138c06104e2185c3198eeb1b56043c0f68781236e1d243f08ba1091e3b6a2c8c48723c109c603084250e061c041218f8b0be217cc30882710f9e187c03085910c7e364c6d48d9d0eb61f8a3e7c2711b423a2477381ed006e02543a28ed10eb74804697427184e23a242428ed084e3123c2438e84800b0f8c1cc80b9104e3e2c1388f0d0eb6001465f8ca5203e32c2002c75b000a36b23adc7010dfe36846d58d971b263d84374853d08aa4bb411f4005870607b400287cf021e3aa2002c7010dfe1dfc3c0875b0e92001404a853d006e1ba474c4dad9c56362470f8e1b03da17e49da482781723c342528617104e38ac6528d891c3e11ec73a8dad0e8539d60f6847b1a9a025467180330596354c6488e3727721f846d6d2591fc2389a413c61701723c3425288270c5a3bac6678dab1d6e11ec08781ed0f0246dc3a487e11743353404a93b91a1a00cc77b82cb192235ea413c61701723c34252863917420e0c64c8da11b2e11ec7f188269a2b07e46ce4ba18c2e4d5c8db87e1174234526ccc5f50c75345630b80b91d5234549dc8eb90dd63aca68accb5091e3a925d0c61726ae46dc3f087810e921dfc3cc85d50172209c1978ba11a2a32fc23b86da9a2b02e40f6847b075a33ec1a68d12974302e42e68cbf03da0eb404a834d005e09aa413cc991b4211ec9dc8dad0dd636a236dced108f632f2252c0b9054d09c61388cbd1d4a11bc742427184e232c423c8e7c84e311ac2428cb481730a3c14c829b0172119c6e88271094a4f9436d460d8c1a3a1423f8ebc8db70f8c1cc846700920f9c38085890dfe163c7b0855508a61ba430984490c5a0c043a886db1c8a387c6cb8eb11d4a0e0c174848917523a8427a856317551b6e23b84731c4e3bec7a786da8ea339b423b8e688db701bc3e78d8d228e3692252c2711ba202e414d828f0db63d842338453094a3a948ad8e691c3e365c75b854302ca358c29786f88db709c405c84670b12163c2ab93a68c1b120c2448e808bcf37342448dc884e3179c05c846704e24cf42128dd105360a6414787030e02090c37c86110be2185c317860d09063702306ce271c9a39b476d8ed71d0a0e1417485f90fd609ca2f3c3e7053209c47c5862f0172119c02486130892156c14d933d07ba183406b880b05ba179a306c74d0bcf4904135427185320a3c14d80b91ba209c42298f8b0b12163c36c855284e309c47b084531b8a129623b84731c4e39b476d8efb00de3d3c04c427188a609c47c5445388a611b423b8e8488a73a942418e7c84e3119c02483e707ba16042c785d504e23a9424184890db639f4750875922b6) (q (ReplayFast.packedGroup 6 0x1f8a05cc243000a129412f82610c2212f405c8271051a0a2c2c0858f0946394471e86290a62180a251c243000a129412f826104b6184425e80b904e20a342e78dd10c52363c02f84a30b9918a62e687e90e9229ec6c045cf8b02163c2988603006e39bc7738ed10b9e41149304603806e180c73b8e6d1f224982301d2d70b9f0794952877e897b370405cc0b9000a090c25e45738172371225ec6131b8a12963818701084a396a05cc0b9193a374423d85cd08f6187403192a6894700dc3f187e924021d243c48093095e04b409d813519d24a6c69243e986e613421c2c7010dfe18d41cb86e886d3014c8ae40059b6a0014138c0b9193909ae65c8489197900166e8826b236e1f84002847b1f2d001613591b70fc21e043a4877b2402374430f80050e0209c41c2842b0c260fa41b486c30a5e1bc42518ebd0b9e123400544a389c635f21f4c63b271a0fa2138c271070b0e1438083690c221b0c28a86f11d3a10762fc8487262109c613885f50b9a119c2478d831da50e1630f85730c7509ae0308dd1000a0a5c135848f090e11ec1c243e98bea17dc7788ecb1a863aca1c2ce4d228e173a135cdd1000a09ac1f486f11d3a00dc1c243e99ba209ac1f484a3083a3772251c061000a0a5c6e8826b1b721fa43a493430fc249648a393490c3e4d5c1c087cb05c63a446948ced017a128c9718d9300f2129473e87ff0f6614f4096930d012600cc6af44a58e061bfc7d044a39d221c0c37f8f951d3110766e8826b07d21f8c90085730c3e090420e93110d5a001414b8dd104d636e41f487e90e9200dc4b881410fc6480403087892686451c32a84a3097a19221f4c57327650e162fc870106d218443618515086a47b49d9426b800a0a5c6dc80611ba2187c002914704d60e14764814107d20da41b38ef31aee17dc019845f8c7a4cfc4b843e980c2451c9a48d410c26108c30f93570e06164c1f485890b02090c2528ef510223ac48899343012e34142688eed1b3e1f8492c87ff0362369403c845e894b01848a393491a823e2c36292e30c72369403e845f1a0a444c9a1445f80c2134405e8eed2472367c0b387e91aee1d240198092870b37442e68dd1000a187c0309357269209ac7c5862d08be1f2c1719113094a4b8c1c087e124b21ffc1c2853d1ba2001414b8d9d1afe0a5c05c858900f21fec9868603025a455c7494603812600cc6b544a580c24d0c1c08d471d9a34340a08093012e00cc0f28d7b06ce13448808d9f0fc249643ff853d036236ac03c923c88bf3e2c316862f269234b475b8ea125c605046cb911300f201849a1809319e200cc05e93d51ac509ae03091471ba24d247c587cb05c6187c7cb87e10fd21d249a1826b0c5e18b422f8d2d1d6e33c4971814b017a399c6cb445f9f16374430f934900c2451c7cb87e10fd21d249a1826b0c5a18bc92c93570702001405c8683070a4d2476d90231a6a4b8c0a580bd227a36721c2c7ff0a7a187c7f084e3100e36ac6bd8d4700f24c32135d2590c263504682914f029602f476b8eb10f663f8403c8da4813318bc75440898e060f9c37f862f277e0bfc33f40059ba236f400280b907c60a9c044826b194a32c430f85f9224632d404c800100ce324c045839b199e0e1431d80b9199e17e430f87010fc61f8490091b7100209cc171845f0a7a1b2c65e869f09064d946658435192e1844252445f810217e405c83dd0b02117c65c81511e5a4c4c115812508ce1be400980231ca610d4108851523fd117e05c81b324a6323c257844f809e0b2c166c1492535026605c9123196a187c38086ff059a1f848db809926ae333c1c08fa6859b17e4138c61f0c7509ae044826b00c635a46e0426b811236f4002824304d6386c030827125b6123c74242719cfa1c0437f8e99059a1544319933d0be61ba4233875284d736f400285f9090e09ac22f827124021f8c31f93b31ec2022c71d42719b7a09ac24385f904e21d243f493b3089d09c66de826b090e09c43148e370c06354a314c0610efe1642138c5f9006e121c9888515000a36f4135845f0486014c0b3844f00c209c42c881e5034a097c6e287030b260fa42c48581084a204476d445f890e17e430d863f0fc61f8490091b7250a113e71b8d2f1c4d09ae24385f9006e1c0c3808611089e186c31f87e30fc21fa490091b70e924c4492f92850a2a12bc361825d04ae0dcc3348d531c5e07cc1358095012e338c02e812d25363482227c611090e17e438185930e020fa42c485810486117c21285f11022185c31f87e30fd248043a49311089e129628a83730d85117e24385f9006e387c9d987e90e9209c4752444f9c7635ec03081f30b210b36381859307d216242c08e991cfa109440840899b7a02e4153808908be18a4002844f02ce11ec16684a500621cec2fb8ed9222620ca39dc03108f64ecc96f87e903ca07e43a4877922be01e469a4629889e14bc3ca44a581720a9c2528f8b0bea17dc6848ef1059613543a344a59b7a02e4153808908be113c166847b25550b3623d80631f16389c0fc82cd0062338c1658d13192238dc2fb88050fc21fa492c8749100e025c71d812d0c5a38cc98b8d8b1a42388c26595a0859b389c0fc875b25be0b342fb8c911c6d113e23d8063089e389c6a991132699113e3bf847b00c6113c7c580b90c52127c987847b0066) (ReplayFast.packedGroup 6 0x8433585e90bc621bc47c867f28ca0fc4488486f8b761f443e9881d235e1c34aa3870490cf56fca004755804217a42f1867e8c9f1a2c34385ca89df16cc280442789de12bc01085e90bc6109421384230eaa193cacb8681231e465c8cf8d7d0c3a17e428f906f225e00dc7a1828f0cfe45941718cf68c9f1d5427886870bc617a4010867f0e761a1c01088670c9e241a433c4010c9e23ba3aac21b10e6008448884ef084e108c2dd84010816101c3e9887110ce21bc8d783270e0e194ca0e887f0e520eec3aa48738d0e13c410d864f10e5364e79d8d931e7d021615e80848a3f17e4021912e89df109c21184e50a3e565c2774da5823646ca43dc0211231147e28f887b0d021a149018da18042246420088f49b2711b47a44d8fa17a56c486e4d89800a0b626bec4250846463c8cb846d233d35de93282950eb935be15f82209223086c44148858fa646bc442840d1221224e00283e707ba0c6416c485f86324992417c5bb081a1f4c417885f1c42224a6b3c5a12351357e1f884129aa7046c39c4d45877e52526a0c21b10bd34d6adf947a8c9f108c32790c89a5f1c7c9f640218a3a225c0104d21aab208da44bc71b2935008638d802b004234bca3881df1a4208dc44b4d2187fe3482697cd210b620ffc44b453989fa02c4194815e885315ec29c419b833610a2692c3d927f13486690833911e93486a7d88f49a2b0fb4a814d118382447a67dc6bf1c0d33e619a82da8a4b51eca16852499e71ac48074ce9835a3fe266ac679060510a621184290b4256ba20ac3af082932762d1948a8a3b209c28e8900992f13a42dd4ba1863247ca488c91121a222e24b8c6c30df9244e2a1903c8f771eec8bd490f8b4e1552413c827122611dc48784232181247e1ea80b69227108c48784252175243e413846b0906109486748df8b5621ae2ce85c490870af42ca48298af6468a413d0e70846209c23690be904f10948664811a3161fae23c87ea8ff711ac23b8f388fd7121485d47dfa17e43342378f1e8eab10541f6944d10d516fe27e87de89df086c43d40a7814e4b0448040a7884a108c2778755014e16fa3aac4251b8a11b46e845bf8eaa16fc2e0c42508e116fe21384290b7e17042cb475589de193e21290d708d643c2277c4ef084a108c327421b8eaa108c21290bb0436430423b90be8eab086c3aa846b08da439a3aac21b084a433c24190cc8a3f086c21284230a3e193e85d84732181147e234847f219d11f623e846b1e791466761821e8a2f46b4a6944fb863a446a26dc3ed2bb912ee1fe88f88437147c48a89010436109421184fb0931086e48084db0c9e145c413821b0032009c07e84bb0eaa14643fd4755a1b2170487844bb8032086c013890109b603f428b8827102214643f5890b0a2e240406884bb0e0e20643aa8cef0a3a20a2408c0190436009c48084db01fa193c41387fb921e210c06884f91edd1fae2138429194e3ed42df8fb88ee70fb419f83af1a05193e28f87eb1229147e41385bb0ff61dcc28b84230fa61d5c8d7851f043e0884382870702e2031c35586530c9e244a3fdc5170ff61f4c3ab91af044212ec38347fb904e16ea3b9c8270b76145c21187d30a3e1fec4874517904e13bc21185170ff61f4c2dd89148a2f1dcc28b88df104e13bc480891f121e16ec3e984fd0eae230c42147738a2e209c277890108521dcc38288190eaa1ef410f8171241e16ec48f47738a2e1aac489859f235114762128423016a127228bc8df104e13bc48095190a2e13cc40885bb0fa61d5c8d7821f0e0a14743b945178a2a145c41384ef0436108c2d289710b761f4c3ab91af043e1c1428e8e851d06473a28bc827084e108c2bd89710b761f443e98757235e087c11087050e0e031c32984e11742145c2bc84b312152e862138423104e15ec4b885bb0fa646bc38386530eae088406384e112021fec46f890f01a213f44214971904e13bc48a47df884a108c98144ef89de1f7c21185bf0b8237046df91ce91bf209c277c4232179136e27784da904f209c48048458e460cf49fb482789ca3a2a26dc59b09b52046422831f11bd20063ab91af261208823fdc757235e38a410f451f8eae46bc10f851f0e091fae21184290b321fac92b85328fd7108c21495c88ee7108c85f44db884e108ca5e877309b5146e06392748a33146428d91ea8fbf108c86447cf89e23a2a176c2ed02491dbe300876e8f7746042a390568f4f4e5423f91ee8f33186c9b2479580ba04dc24680928ea7017c3a9477fa36e49649db93568eb7018c01a8cf28ea700d40f680948e770fc4a3240cb896e032a0b2c5ff02c911c623890e721b211cc86645438e7640e42a190d48e77150429f90408e6f18047a5447188e2436c23b90ca88e3122423890ce8d97010c21a46ad8c6a1be232acfe11b1d117e30f814108bd10be21792010fc64bca324c2e30f9518b617487ca8c5304ec030913481134ba40444611a74249820b2c03d02c915ce0f88736897b018c01981f30129128e9338cb908f63a82138c139130102e6033841e81131a2c0444005800a02e423392e90ae502e62b984bd04e200141458243094a184412d8261094602e2301c05f03da16422e7c5cd267e1642251cdd1025a00dc251813b026a377401b85cd0fc648043c48d2f095e33e494d8d34894739742e68e4d0f4e)))) (q (q (ReplayFast.packedGroup 6 0x4fc174841f062a001c6ac878a862736d497c87710f1a1db48db861905760ba413983fb062512e60028ee31c1238cc2fd838da5f2187ca714271813201d41b28de50d0200146d88dd91ba2458466d40758132128c138807509720a541c644b980961624ab080b723660c2428f81470c2a2dfa1c6c2710132128c30083090a3e0f9c37f838d05c60c0417f93bf09720af476f8ead1c5e17ec67b44b99702103456d438d8132128c300807504e2012c184851f097222a41c687b309da0b9c9c58b47057a3ab2276c1391c56387c03484ec8973164c2c0842f09be18545be8dd51b9212e466d48a99f0e34f203ac2710132128c300807500e2026c68c838d027226ca1c6cec11c4617ec7ae42718132128c184851f07ce22a403a807700e222b417f809b119a0b9c5a582710719233669c8d3108e634b2456ce2b1c3e11cc71148a98f6611c2321c5810b1e190a3d9d36f06121a5a217c589028e10ba300c3090a3e00148378e010c02188e2448dfc8c03163c2c980050b1216047008601271e38142fa8309052a37a47ae8d1d277e1a5a300c00520de11cc70285f51aea1f8492c8f931a3a01c43008615028e02f414a87b31bd1180603880051c0a41bc2c98581115222b426f8cdf09722df2251c3090132379400288cd11c6188c251906f1c0238146508df9091a17d46ba86970fc20a8c92c8f9311de3472251c601094617343f187e1246e49642958001006a4d5465a475b8c3a4f02300cec11dbe32fc75481410c0211d43ad462391c60c2428f83650d0223d47608cbf19fa3aa43118ee291eb128c5bf48e3800a238c1b2868111ea41bc6508df919be188c70448f5857633f467a8c8f19ae33c2471c309000a0e34471814111ea381476f8ccd1d5923d647181410c2a014400282bd1c0237e403184ec91df1c0c37f863105fa19fa471c00519420af4661438d871a3b12466d2e909b118560028615119a381230ac2bd0576340228fc00507ce0f7416b8365069502666e880991bca0014381861520de3a0402186811d921864471860d0a3e12bc33486091d96184475e48e3800a41bc7408043057214ac91b87e30c1a4d1230ac0991bca37043408614915b006402283e30b1e051c05e8f8f016d18566ec85ff0c3211fc2fc87030a3e4f0425787e3246e165415c86690c1222e46ee45ff800a36c226cc30908d30014151442f816e558494e40999bca001404c842f0de21852217ce890c1a006474480051bea3a3415e86011d0216042c984d907ce0c241ee82d90e061c045be88a909721a5c2f895d919da49f496e8e1b1eba34a204cc5810b2613641848de5000a238c2ff88ef0c2a23d404c842f20de0e3402194e4885f0264002847f11da38342178dfc8133006400283e706120f7416c87030e02380476082bd096a2df445684690d2e02642f848f5803216042c984d9000a0f9c18483dd05b21c0c38086170be223d47008ec1057a12d445648f5848a187c3068e23096a23ea477c6f11bc923b62ff8043057a53a2471cec51dbe11fc37880191dbe001438187010c2a3bc447186170c3e17c41228e2e91c7001470280430c223b4a466c2bf19bd22e60219201246e1b2c3588254913b14fc228488da5da2012443c60f0949220e0a993b090df04c4413485b800a0a82424c01905560cfc8e491f504320f6c91a802d277a53aa41fc3df07b20dd2413c2bb107d03ae00c80df01d516fe00c80e72681147606d819e8847313c211428380320a0c02c44bb802a4b4a211cc5118aa1584524421b8766447a0cdc5472199006628e8018804f0aac9f34021823652e200cc027043621bc00c80210802220a00cc19b1ace21bc00c80210802221a0cdc6ab0e0a20643de886f0b761394010882708023a2c483401990de10042df84230042212442d891100320ffc44e85b90fa21f6c3e387a109760fec20888cd11da0e8c1d588e303360cfc13c892319ce4c5491f81ab124e1b142a4401980320c3c18888cd11721aa41fd88ec910f216c2b58922910b0aac18d830290f716bc6d245bf904e16fa43bc087055121c62d487108b7f16fc480486f884623d22f4c1070bd120be7f99163230d1f3e18c91e68eab424488282ef1fb117b61f791dc8bd342347a644238846178e199940a8bb703b416b45c789fa1a6a2e0c7290df5109e1f88fde884b1ca490144238e52209c48080190bd2176c3e7866906721a52209c73d0e0d0e36002906f057a39221a5c3e71b110bee39385c6814f14140bc94528057412c0ae40198032009e0538914803336843948755064e503c01085e90bc619fc477887110de109c2f485db0056006434084190cd10066013801901fa108c6c7821b10ed00ae193838d042a23bc213802b0032009c1f892031abe1a041a580ff1d4e576c2bd85810b4246cc0d282fb06b90d2e10a802b0bda224c155834b07d50e36477887110f621bc2138021084a108c41790e51b8e42f48658dc907e21a2444285c121b617e4206840b080e104c4438cf7111a0aac1c6908491df368401085e90bc619fc477873b8e521cea442c8850b7523be43d84271b420cf443780210bd2178c00c8027081a350433f811b02ba057c6bb810290ff046ca094873815e54c21dcc3b90eb921c621388711216139c480487190de3a2a20ac3ed082921be437802108022462437c68709ca) (ReplayFast.packedGroup 6 0x3a1497480051bfa17ec3808ea51b0e4af41a6841f0fc6480491b86cb1a6e165428a86c30c121964769410b811201d46e880071bca0b3c2ff8dc1021639a430e85fb0ff24af49b28cad0fc61f846ad845324b21952085c5fb27ae042c25187f91d66122c02185fb0e02480491b86cb1a6e165412a8515069a1b0c30486591d59128e2fd8701196a332c6c392bd069a1f8c90092370d9634dc2ca85150d86182432c8cc28217042c6e2448b8fc62e143758eb6821744449eb85fb0e0218746c392bd069a1f8c3f0920124b21b2c7f08515091635e437586c305261824085448b9b02114e0b381ff008e1eb2167d2e900e9042e6b98d571af6186c476408980ea374428f8de5000e374403a80890d5600142fb810b1bfa107c97482ce885f186425142cf9d4a1874a718ea508e61b6c0028dfd04a2122c276410b81121aac00285f7091e11dc24492e91bf210bc65a8ea101ae3ab43438eb10c3236643f1923704a20af41498e44811309140448e6d0ea239dc24184a50c1e3992044c4b9059e091426c84770912120c04485e7021618042528f5b08a5180630786091d19042e765810b1d290226241848908ee091430084a50c1a183c76580891de5183630680891d21180600c87030e02114c7598eb10c1e49f22f3c4d908ee001430c92e908a63acc6fc81b71ac63664363924e89b33b6426c851fa5d2114a276c2931c99136600c80051bfa17ec12287030e02183c0db85f11ad6185ca71924e89730914247847b090e3b6475288871d090b3e1228cbd199611dc2418cb5110e32c203ac007000a0a942c085931bca12e4349868f065e0cec28f80071ba213b403a82cf09be179c32184d88bcf012c26c42cf87ba160402291a3256d01d603a82ce8a3f37946e884b909da1a240028db11b6a37642348d1889db1a4c2f344d99b9a36d46a593871b810b3e6c08db51b7a0b3c6ea44b9800e216a03ac04703fe01d2251d2370fc63662217c41f08ee0e3220fce6d06a23b621a9c3531b790e3675983511cd10d4e1a88ddc862700141898df11c1a0d4c6a74313a4c60d441aa8d5a84d72aec5fa951918d904fe0028e11069e35ea03ac073067602da003cdd1062601d41848005000e021c151409980c2573a003c31300ea001c6f2813f0131090605b8047045904fe00286f10dde09ac26c842f027e343471d838d1c2104fe044826b06120f9c18080050c3618ec3f1813f246e107c6f4413f8c360f9c18483dd000a0b5c03b826b01121f8c3f09237236e4b8c3468615027e090497c92551a0a00048a34241848200147048e0d05d2191434f88a10ba510be03b83d5110504fe0028da31c0a080c97c88831a01026603a83130612001c6f2813f09461bc4135809908a63d84002804b085e37e470f863b0fc61f8491b91b725f24d246788d2d02a6132c94d442f88a6012c7b08309000a164c2c485810b1e11dc6fe8e270c761f8c3f09237236e4be46998d7f194e0b8c038842e891700146fe82bd0915128e28f845289173bec229413f80ea0c4c0038de51ec200142c4858f0de21bbc1358553027e1f8c3f09237236e49642458ccf1c76384476d8eb7269234cc98392f91fc2351c17183811a1a36ac0a791570241122e26c858f0b12154c002813f0fc61f8491b91b7091637e470f92f926924b8c6788d2d1b2e054c0228071040602da245d259236e0c243eb848b1c4e35fc6ce814f0406405a245c0050a7e189c3ff805b07aa37a4441841fa5f2338a189cde5000a1bbc14a92e9062632846678cb50bf6186c04c92bd197a1f8429f925924b90c4e97483131bca1bbc0028db11bc237146e685fb100e4bb45c24099813232d2189c48f08f63a9204cc477197901d66dc8de50d26001e6f28dd1000e1bc41354007883e01d404c8dd1000e36d49d987e1236e100c3e54007883e374404c8de5000e01d418980050916382471985fb00c209da245c41f1ba202646f2800509720184251848b0dde384225cc0751b69128e30c800500c24d5c8db87e11ac2122c3788e0c891717ec13b441f8032107c6e880991bca001c03a8313000a32a465c8ca5198e328430f85fb27821cc43f187e1196a480491b91b705de324c03e848b017a0524251806b19324cf4667838904e612e4171929d03aa1a3c2318cc30bca50847f38051196112e637f870b182d128e0028ca10c3e4f043f19237091601f42fd93530d41122e0028ca1191e094c3478cc2883f001c20f44698bf60bbe17780670d41107e14e8db88133001c04c8e511d823b44245829d197d0266003841f053a026220fc41f1c910c4e3448e511c920c4c20fc4891c990c4e3448e51000a37b42fd8e150c3e162437886ef0c7e397473087e30fc248dc8db874b25c6355c6c68167040211a403983bf0ef207647228271a77e46ca135c0050bf617dc706413fa76618fc30d8e3a813309ac246848f1d7901d60038de500ea1a246dc4075800e0a447288e491cb201d472280051bda17ec14a8d8b00c632a203ace591ca218647248075048a129414a8ca9013239043058696813300146f685fb008644bc25a8e550c1239743da8e4c80eb0a449748e511c9211cc72240079bca0264251804b00ea0d949c184af0d0209c414a85930b1216042c7800719fa33d42448ca6800f001425c800720de188c700400780760aec1898ec11c56)) (q (ReplayFast.packedGroup 6 0x419a219cdaf0582374a176c0170052168c8e1413390ea21541fa83f111aa0eac47840cd870222040998465025a005c00f80b7074617ac2f285dd0bde090c0128e0306461a143478433019a0bb47e14433825a007c01281251fa1033623380cd025a17ec39887e3240248dc21982552282493c1a684688e6318f430c910688d317ac2ee8017005217bc3348469034a1b0c8074469803e009421c81251f95119644083a3048a09241cc8469027a13941cd80c70bca007c1218f111e263a4c3428f251e4217ec39884651e3511a61d1935d019a034c0968017003e02dc23383a3048a007c01482431c061a44842906f21b617ec30f912f217a1de424990ca82670e8c063812d002e007c1218107026604c4097890d0ca62f6c05b84691c061a448374bdb9e2a2e063489582921b091400b801f0486243416090651e2241bc03380b7092e41cc8388d6d20d524361228017003e3c8c84590dd016e019c24b90f321d235b48614469848a119c7018469211643cc86e85fb05de1a2c87e44698d221a1484290db08d2437a440c90d019e0e8c1228249128e0e6c5c086d711012e06206885c968f09141248398921b0e8c5a380c7293251dc1d182450492251c0f280cd01a604b400f8243004a0e049ed890d16fa3c4409781231f85243646a86b112192df6122824926da07fc1cc4b47818e51dc2ee85ef29321b0c2f582450492090c83b82c1057643fc852866926da1a44870813d073207fc7934adb87e2475a524c84b019e213a493c0a904b20a7a491c6790e31204677e8eff1df23c1409d8f508ff7034c0688a8688fb204479b847d0ff63cd248cc303298a190a48ac01b002203f2488c6dd25dd242e67d866d257d242619f83b306f1241e2b1890189d616f247dc11b046923e62d88e7a8cfb1b4c33e871291eb1c743c948ef82260062455c3f10b3a415445591a291c746cc94f85f28dc7143c0e685568047008c00e878a8dbf1b8c36f83e2919b06bc82b48ad8aca16e2455d5d510624cc239ec73d289922a61e6820a91431d5c8d794fc913b14d46558530910f16b438848638b564cc400c823690b71d5c8d7821f239a1c1241ac0af04211e4e2ce94788a4b05ec29240ab8156027c0164121824208cc21884a90249120601b848100c21e4a06cc2bf01b120c605e804d0031201e24291528bbf177c1da833f0bc2175428f476186221d84a5347ff8dae33923fcc067228d1fb632586688fd700fc31e93990fc605e4818478f80ba1e3a034c1e700d11f5e03e92308f6b4d2493c93d8826f438c7ec81371e511ece0a5929a803300648da47ad8032564a3cfc01923211e2e00c95988ee30064a8f475180323a1a3a5c01924f51c2e00c956e8e07006476e46e1803255ea36dc01922711b4600c93668d970064a1f46c780324942356c0192a851a7e00c95448cf70064a3a4655803219ea322c0190f3d190e00c8f588c4f0064767462380323aea30dc0191f79185600c88628c1b006497a460180321b822f9c0191a0d17c600c89088bcf00646684593803222aa2c7c0191061150600c8cdc8a7f0064a27451f803237ba28ec0191b8513b600c8df689b3006436844c38032530a25cc0192429129600c94cc8947006490b448b8032511222ac0192419114600c8fe8883f006494343e3803217c2016c01900590b4630f80610bf600d4168935707c602541d3912127650f8e2fd92ac85a3187c2fd9360859b0b441664391a45e177c256438da45e48c42ef854f0a96130c2249587002612b4218438ba79a02621c2c32906090c4e03b9378859f04dc9364251876a48fa09fc14125ad042e3f587fb1e350226282945280eb012c223400780ea4ba40034069806a5732003c01904a2042c0448075048a374400380050e06164c38085890b02163c09f938f0c3a0b3c1c2834d071618d42f887ed0be60c4c95e80550fc249647f0839108aa3614650805b00d20a241cb816703fe34747ac921c8717163c2c980050b1216049c782cf1be21c0437c860f036e1b0c6a7851503ee0e2c2b8438580ea094409f858f0b2600142c48581271e0b3c003810b01120f741f183850d8a154c5f995a70df10e1600c807504a204fc2c78593000a16242c0938f059e374404482450e061c0470886350be217cc22842cf800a14f429f85411c220e146c2413f8032001c6e880750216022412280050e061c041ee85890dfe0f8c2c785fb059e183c0db85f106ea185c31a863f0aa61f8c91b813f17ea2fcc12a8281007e2f6c3648d7a827f00646e885fb000e01d404487010e06091408582cf0c1e17c40db863504a204fc44e8e69069e358a09fc13f1cf10b3e00c800700ea042c12287030e020b3c30586ad0be10b3e0038dd10bf601d41288089059e39c47568ef10c3a4af41a887e30fc248dc92c86f904aa3f840008da308aa14f41c242cf800a0f8c1ee800706ee37442fd807504a2042c04482cf071a0c4c30e92bd00aa1f8c3f087e9246e49643a482531fc236f400c824506a220d46848da9199601fc0b381ff005a147405b42cf800a0f8c1ee800706ee1bfc0448bf51bca1ca42008be484a3042c04480751ba2001c00285930b1216042c78dfd1cda17ec1678ea5257a1f8c91b924f1ad606dc76c841f2282094401a803b197a329c14983651c9a0af4769410b811201d46e880070216) (q (ReplayFast.packedGroup 6 0xbb41888825107205d441541db8052005c0cf824320f642a480981db1ef910de3cb8245002e00a41218025025a20ec0cf846320f6424c854901305da0dc401f82bb057a14547be91030206133c26a84af21ca43243038481086e3cac3d28147236e43ec9a48fda88c71e5c41d8029002e067c2ee824504861bc470182a3077e02cc38d846306e2112c429900b200a120c80444638bd617942ee801f0bde14dc3d684f70b3e46c42318471120a101c47346f18de2380a445c797281636dc6dc83f923ad1e5e3cb883b8796380a3cbc245002e007c01482430f2e222c701883b215241f485290670dde181485382a3213e02dc2338d610fc61f8445c91b7212e4b8c69d90350ef2426241dce03077e20ec18888b09117380c1df888a913715bc2dc488b87f60ff4445884b117922561fd88ce90770fec41d4891848a0924a8347979c0617742f786c30a2a005c12180250de222543cb889b01fe224244dc4670a2a10e4122824320f6424c87d910d2191225612282430546177400b80b3112a054c07781470892424c87d90a9219243946b88fda912b17742f786c30a2a090c448d3270a5e41ec7be90fb215243c486482bb1b211b9e10a86e691170ffc1fd888a90970914123884a909f15ac2dc46e78dfe475a1b8c3710dce215a1b8c371109e236243ec72928e521d6335882f05d60ba47f6486989e2390a425c11b05fd20b61e88e028fe7091c12483ef2b56567c1f54797848a005c00f824307aa1e5a373c85102f6212a2c1c3ef002e091c12180250666160cad5443391e610cc3f983ff105910ce43a85dd002e00a42f7819f11221b0c21986e710d223640bb872720251b9e3738179109f05d443e46e7803e00a480786b1109e1c743ff86e703b223a4674889891231fcc2cc9461282a1004423482da82a20b4440c72711bd1fce43a87f290a7005c01481a50bba17bc361885311a6240c0bc8cf28fe704b43efc017003e4b0405b87270bd617942ee85ef0b9213d43f987ad11fe042e08587de886721d421988568dcf007c01485ab1a410d3e1a786e690eb0f5443a85e50bba17bc3938e030dfa1bec19786c30b3251b4a30800d0dd120d61ea883490eb505442048618b32518242ec3fb10ab0ff445e484f880224823f9c5e5003e13e49174797816e0a8a0eac2450492075436e83a08dcf0d448f5443390a25464425437182ee05e44344301839214ea0edc2bb05d903362d6952a801b04b41228017003e09241218025070203341df800d0d560c040ed839906e21e2c1bd80fb03fe3d8c7b280b708ce18147b985cd04ee1f8c000903086e3235c0edc3bf03b6091412486dd0735076e0968017004a090c06683bf001a10cc07d8029003e0c041b880b50dce076c0f882130d56007c1218025024a39ec2c491d70dfa088c701869300ca0d441aa90028dcf0efc5a344339ec60d447b4437186020efc0968245002e007c1248025016e251c09183bf049209140068301025a005c00f80b7128e0dc4123824506460bfa1b8c243025a54bc1b88895021223121b8cfc906a23f0a180c3bf26b9003618083bf019a04b41228017048e092401283810732003407d8cdb19b20fac7b482431ec6005c7b8935d1ee604bc7ab837103fe4b0a097c34f249e07dc3cb400d848a0efc12483990736033409685dd002e091c00f85ef004a0e0410986d726ba10cc37083eb0d861684373822701fe003409787f2801b091412184670872213c006907f20ca3ffc84391112101213e85990e720e64304888900a8fe70914124812d002e007c05b89470e62223c20688f68e6310041ff889a801b187c28a846708721cc400692fa8e6342ac835904720091b9e28a8245002e007c11181ff0a5e3d947b88f73016e3dac30f8467001a35b2219c245002e007c12180250b020f746d88db51ba2468c75385fb0c3e07fc25780b708ce09dc8f88fa309263702180c3bf019a04b400b8247003e092412180251ef2376c85a8ddd20ee03ec097878b060242941f58223201e0d3c451831111a10c060128017077e007c09680cd1ef203ec6ee8245211e090c83b90b51bb6091c124838106460c044a3935d21ee0fac05b861f0446119c823900e86030914847824320ee54bc7eb806721ee17ec30f92e50c750bb6451884f02ea2182097c21315b5033618088c50e62033418082ed019e034c0968243061a1fcc39c812f0866042444a4433818e10cc7e3829d170104be39c80c7048a007c014824907360e647e486e7025e04240ed8f1710ba2df444847f3803e00940924731860204b442a822f2a5e0bb406683bf1f920424067886504261fcc398858115b5215618082ed019e04b401288951cf615ec43c87f3818e1fcc398c8f308cb100448b430186460bb406680c7048a091c121846506021a0c1df952288d319e418044339f860b047e942ed877e0914066907f048641a4124838107360e64176876d246e46dc3f19307215a4cf423393c321650bb601d852b216507c61918e02819b0334458413383e23c7a066c3a3018e005c12380290492090c06980cf1102033421984690e620b046d883eb026613c426e843905da068452493591ff91cc60638017048e00a41248dd507d604cc27884dd08720bb40d08a49201a07dc8744469825a005c00f80b726b9119615f90750576428215fc2c1057e) (ReplayFast.packedGroup 6 0x5cc048871d0efd05269ec874324b21ed484881350cda4ba486a81730e3a440426490e2827b11d4167413983f243ba065c1391ef604f4794826d00e200ec853814900a2187c2fd863d0fc61f8491b91b7225a435424980b7053a42dc9279127019504f609c8f7b0076429c0a480bd1a7e44042468d9f278a1f8209cc1391e52123409e838a8273187c2fd803b214e01c40a6813921aa11cc10190ef016a0a7485b881f208e410480881670ef1080e025803b214e02dc14e90b721de187c40f9047019505f60ff90108273012c01d90a7029a01c430f85fb092602dc14e90b721de12248239581019740440ff9040807700ec86a862b1e52032c86390f902723f643a7910505d205f40968147104e3dea0bec0cb218e18ac794803b21aa04e47ec874f220a05f487190f90096080c136c48921dd04e63158f290076435406590c721f205f4871849305ce4d2443781390efa3dec3c68365062a0af4880417da1f2187c2fd817d1ea63f620bec62b1e5200ec86a80cb218e012c24980770612092c136814f123e0a82065c62b1e5205f47ec80cb21c6053c21540cb82fa3f643158f290076435423f9105277e119c06590f91ef6187c80c447f82fa3f643158f290c4a11fc0658f7b203243e223fc47f21f110ae0be8fd9008618ac794803b21aa1f7c87c9105085614ac91b87e3268a133e24190ee88570ae415e82bb22023dec267957882fb00ec86a862b1e52019c215813921c61f7c88290f902fa43ba215c0430856438c6b890f8885718ac79486071ef6019c1738107085600ec86a8077061209b424a87df1106054c8828305228e25f43bd92370e6e165488082b9099e25fc080842d130635549d3460780ce181c3158f290076435415d93dd026202ec3b68797236e12dc8a390e310471f7c882462ba1f218ac8638607006a018430f848711da49cc22f877fa2024414399c68321c518ae01a80610076435487c85fb0c3e18ac8a39349220a3f649df84670922117c871462b806a1dec8db923711164be439b846702c73dec1b29100807701bc87c85fb0e66058c794803508be00ec31590e282c743e4399887521c61dfc97c81630ed91cce39990f88eff43e4315873388ee43ba315cf7b0c5601bc4118f29006a222c8db87330f963f64171814b017a049403c90410efe4bc404a488b8bf61f8431e48238bf6208c444d1b7225a4d247ec48758c564e2c7ec90f90bf635d445987e1225a3dea101c0770612092c136849321f202dc2fd92730542080c035904090db18641228141091a456431e805f0fd241043a48831012e4044434c1f521dd1fe614c828f05aa429c84892dd0ff23f62432c5f9053a0a6414990b720f24244ac09111275e410442cd01108a61f8a42bc1f503de40444189040898b084c2d68507098a3552429c31d23a9005600a801103bd21461969438909b085c24583da8bd717aca00483b82f6022237bc71b24560f0436b86710cea1b4437b483989ee574a33dc3b50cf517fe2cf886886a70d4c2ff43c787da0f1a41bc215238d20b62fa9320905701849a148258c3236622c1c3350b051ffe19c882c86030f0418046e38b5e1b8a011c01500451fce2cc93fa86d308041b4471d88e63e4a1eec71d0ffd0d2e1ee834a8cc3198471647df892a4dc23e7d29f1ddd179e6e585e6843b167c10e4455864211523d6ce5313f91e7e1fa879e8c1b0ed4306403b80764f421adc00506b51c5619c92928c370f04a8743e787ce186a30ac71b0c291b7e2d686df0e291e9638f949a8dcf4b44477873881f30aac07c458381e24a320eac7a50b0607522edc30910ea3fdc17391668b07160c18484248b07160c219c7290a21075637387a5048e090c18481d52b56469c1fb88f307fa10cc3ef41d58dce1e9447983090ca6091c12187ad0bb621e421983fd119249d406382d707e607523d6c6530cce0ff412482470612000c46087ad0f9e0fac1fb88648fbf23240eac3fb03aa22f23e7c83701a249d23d6c6ff08c51b9e3ef88f30f4a09143e786e70f5a224a3efc30908d211923d6c6811bc9176e1fb85da8f4b0c24a0581db114d1e5e01d8cb724a917a62f48f4d1faa0ba47e24469848a091c23446f18622033c97f46e786321fca2d4c86d019e2292231c40107fa232a1cdc8e5080622fa1b8c46311a1075643c8463002e00a40ea81e5075605d40cf83bf200507560ea837107361cc406681c907fe21321cdc1d5048a09242d486d72ab60f041cd45a98e62075623188790b5207542e186e708022162373c401280224942f5c7570fa622b22e1c6d71121118e2198879081e0914124824311ba22542e187d30fb61e841ff88890802238436b86e707360fe41d184632a51170e44a85c311b622b42f588508b8707542e145eb8b52170e1ff88888903158c2dc4463861210421b8c87908c6235ca8c848106e116a612282492a710dc61b88857043e1d5c1ff83fb0fa6226447488ad03aa246a240c3d52a32091412483ff07f622644a388e888c710cc43c88dd2a322472219c465086e1c742d49471081e10cc38b8463079a179412185c90d161e6a231d4150fbd10de2d4949285db1c9c2e141db83b60f5470141db848a005c00f8029048600943cb84371c0603ec1e5819f03b61bc4377888b054602dc23382ed201e402c7fe90111eae1814651914885db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d487790d50c3a021c0198467001607e424f809709961d243d587e92772442202fc05721aa43bc04781f90fb20a2c83c4057848a00cc233800b092243bc8718057220a186402f90a7051641e401a93c10fd21d243ca8fd9052242dc0fc87531a9a41044188f7a80bf00cc24890e300ae43bc31b8467061204fc122800b00aa07e40f790b72082059c693838f005a487c32194be80af00cc24890e321de119c0058057216e0a44853813f03de4104693838f07ca40548d940578066124487190ef048a119c00581f9027e429c14582f520f248142fd803507024f6c8848685220219bc2e68f7b0fc61fa491b874904aa1d4c1a6904102ce36ca01cc28f20f100ce01983a3001606dc37c4033801606dc88485f7216e00cc83c824322b6145414b829b051a43bc8538f292122123c03093b324e61f843f387e9220a46dc9198749269220ac7ec8f7b277e20c442b85430ae100ce85b803921220a5479480350522429c019800b21de015c820805f03de4f2c3b7816280af091402a81671a4e080403f838f03be00b42d780570a524ba42a9405780aa3efc4099248807342dc019800b036e44242fb861f0076429c14e8f2900c24ecc13b87e1236e100c13a40338066424401d90a7053a02ec7944033852a3ca423d81488017002c8538039216e015c87c800b214e00e485b806f21de00cc794848f202217ec06c935b2121036600590a70072023e14890b680df187c034c291212100e601c90d521f243bc0198f29091e002c853901100d241e41689047025e424430c8381220a0bd49024069a1f243bc0198f29091e002c85390110516424488984e28073404487780331e5243e42478063007242dc9a884bc807343e480890ef00663ca400590a70072015e14b9078807307d43ec4033a1de00cc83c80390016429c87c901105260a748489049216d00fe97490908073002c85390f9202211dc24490d521c6035c3ef9101220a0a7485b842f249d00ce0058299214d002e87c800b21aa1874019853d21de11dc320925c8067002c86a8033007e41e401c8fd921f243bc23b805705360a3c85b9091103e173482087e101660a3c05a90172121015e00590d521f243bc23b861d006600fc83c8613048600e47ec90111bbe37848ad866d0a2a167c02b8535053642dc0fb857320820a3c848806f24464414034808f05ca2852047c071015e04840e0812680d31ad428e4057807e41e48ad80330a4e4a42005c033007e41e430980391fb243e48088ddf1bc21d3c249855b220a015c87190ef09124e9c87785150a7a0a6c85b81f70fee002a02bc6130ab6124c336807100ae053c25f829b016e4e9c105854f0a0e10c499d4033807e41e401c8fd921f24044794803300d204c486a80bb21223ca487c814101b2023c317910482833ca48488061028243e2098cf2900d2424403090f9202200cc23d81310283438c0a092b2826343e423d8131202200cc87c8f7f21dd04c687c80391fb200fc83c9011006601a4848808f220a17d43419100811f187c030805705d249cc31485f51ef6440426a82d50f6501a687c9011011e44042fa814d220a186403490d508f6018c31e87e90e924d348774069a1f205348828619011e44042fa803f20f200e47ec90110c6e04c406c863d21c61fa43a48068829b023c88090f9007e41e401c8fd9202218c414690b703e64ca486a8131029a036624892ce811f43e401f9079011e1d243f480d9271a438a06ccf811b05023e87c803f20f2404403490e31a86360c86a846721de018c9a64069891a050404b81f3051a42da01fc0391fb243e4808803f007617ec848808f1e5201a4880860b01b21f8c91b92f90a563dec15c805109aa1ecc3f690e310da441206ccf2921f207a406c90d483d300ec84890f90c6e04c40f4863700f6091417e864b241219fc34086de80d33ca401d909121f200fc12583090e6e1dd491b87490fc6036486a863702624f040348619208244146dd90148263119c96740d988f61d6a047c03b212243e404792370fc6036409890d481b301ec88a408fa5f214ac39b8f7b0572440426a92dc807343e401c90790bf6023c06c8f290926125c86a90e30e3a4bb46ba40d9811e119c01c907921f2404401f805d0f1e4f2c06c87450e923dec88092370fd2182c26a852b05721fb40f4d1050c324f02047c03920f200ec8489011007e023c8808737246e1f8c87c8149026317ec30e863a81b343e401c9079202200fc39b87750e921e3c05dc48f21dd023e01c90790076424487c9011007e036417591050c620b8c2fd83090c160d947bd813101764be415d87970eea12bc3a484490022012c90f8f290552023c1c7904081b300ec848886f1ef603640a4d2e921a9036630e85fb06ca4404a7187368073041c87c90110c26036401c80331ef63ca4147909105ce4d243c091b70f6e1f840f490d50e3a438c24b880a81b30524794828f02923ca4309810721f2424417393490ef61e048db872f0f6e1f840f490d50e3a438c24b80d70cda202c88084af1ef604c405d80d883d343e4848861f0c260c246ef8de1062601dc249862f220a0c1414d81e90c7620942fb9101071a44220f4d0b721224044820839f03d20e0c1058a10829343e4808886901230524233809104074354248814d827e438a048c14908ce4f643a19259026a) (ReplayFast.packedGroup 6 0x480403881651ef644b40a380bd21aa1254871878300024c6c3504039807e429c01990f90016431c02b861d21aa12548718043220212d40428038808743e402b90ef0c32441400590c70c9617343f19201246e0a3c83c80431a6e165493084af05724424304866880af002c86390f900be17e431e806921c606cc7bd912f0fc6480491b84af006643bc30880412212404402b9079016a165415c80450f5e02ccad940698016431c87c85f90fc6480421a85150fc24964019849521de435430880411fc24424808904103fe114c0b387c920f1017e00590c7008600e201fd0f90016431c43290ee806700fc03690d500d2002c863805f1e5200dc87c85f90fc61fa490087490f1212bc0488f7b0066438c3c1879522023f649df91050c32024c853845f10da4242049c00b218e43e42fc8067089e0b342c89079009a1fac808403380be3ca403690d521f2002c86380911ef6024c85387e90e9201a4033859101321f848db868b25d200ca04cd2cf0bca215c87740938fd21d243f091b700da435400590c700be3ca401b90f90f1e3f649df92cf220a18dc3169090812343e400590c700be3ca43f192010fd21d243f091b700da43540b2939522be44048718fd9277e4b3c8828637212218b434890a680db002c863805f1e52568c87c406980be3ca487c800b218e01b403495a321a901b688990f880d301a487190b70016431c02f8f29006e43e42fc87950c063f6482093bf220a186431f87a70fc63dec90090ef272220cc8089091048a20c2034d0b70016431c02f8f29006e43e401f87e30fd248043c484af0e9201a47bd806d1fb2017409c859080db052c28087270df501a602f8f29007e1fa43a481391a9900fe00590c721f217e495e863f21aa43e430f803e80cf0184034405fa1f2019c86a861d00be424400590c7051e0a5483c90b700da08fc823885880db4104036808fa1f2002c6b490c680cf00fc02fc08f220243e400590c70bf2017c83c8299214e019c86a8c95220a1ccc035d0f90c3e002c86385f91aea1f840d988891ef5019e02f90790532429c033806b1fb1019e00590c721f217e46b8806721c649cc411406b80ee017c83c808f22020a64853804921f2187c00590c70bf24efc8829273268a000403587e30fc244bc8209201236e12bc3fc8f7b0366438c877814f008205f405b408f80be41e412190f90c3e002c86385f90c7a1f8c3f09201236e05947bd82990536429c85b9349021e3f64820883120221e8c877405fa1f2023c3f1805e811f43e400590c7008648dc29592010f12023c32c9100811f00ec85390f90c3e002c86385f90d0a1a4488290e30ba20bbc7bd90191fb1017e00587a9218d015e00590c724be010425a84b7202244041f48f7a8067424488287552275002e87c808f20f2015c7948033092e438c877846700be435430e800b01221f8492c8fe10e3a41047ec80cb212209141498831214e22cc7bd4091811e41e42fd803308ce017c95e90d4811f00cc02b8f290016023c884852f0f5632441b991a5016a068a047c03308ce017c86a861d21de023c820888d1fc1023e02b8f29011e0a3c848408f80ae3ca4019800b02ce07fc04791090bee01cc233805f0ef24352047c52f0f91017e02b8f29092600cc87c4057a1f2002c0198467011e424402b90d50c3a017c3d5910921de024483c87d9100a07e40f787e1216e410492c807f071e1fd4986409180be00cc877808f2122015c86a861d08ce024c14692eb00fe42dc28a85732081017e047909100ae43540198467010e0244871805f20f2024c146807b00fe42dc7ec813720821c749358a7a80bf023c848805721aa187401a813d1fb201ec02f8cd7214d024601984670016132c26490ef1ef6440404890790cde07940f780d92081024626384cb006610e40479091010e002c02a8093051a007403f820f23860682047c03308ce002c30f808f01221d143a1923724b2026421c80bb0922132c26490ef21aa3dec8808fe104a641041b49078817700cc04c843901221d0c8db87cb05c6023c043800b00aa02ec83c8367052e344c85391a510a24d240d3957526d23f6205dc0910e921fa430f803308ce4f0204cc0910e921fa4019846700161eac1f09108812301840198467010e002c0489079006a026404a81e50176124487790d503de410406c87ab22123f8c40240d982ce015421c84cb098e470c92440bba1c6032c09b4091811e00cc2338297214e20ac7bd82430016023c1b384d1220217d40198467052e429c7ae8fd9106241046cf87e124b2187c87788571fc2080a047c03308ce002c85b808f05a2429c83c8243017602447bd82cb1a26324488485f72b02410441880d9099605549758d1f020103662338087026e04e404b40bb8c3e00cc233800b0e861d248db87e9021e4ee4820910902ce1eac64891a5070d02460188467106643ba047d0b7010e0c240478f7b054e00c4019846700ae435403193cb20f2024c03d807f1fb241040f68090811f02ec04780578106015a05dc309010e0a9a047d0b70176024c03d808e81770c2443b409380be429c02b90d500c61874122803308ce002c14690b701763dec018813b02e6024c88087490fd24ee488487ab0cce324205dd0d50c3a021c019846701764104877849f099615cc28a92ea8177002c418808f9fb2)) (q (ReplayFast.packedGroup 6 0x6fc17d813886d3045c1b44371a9720c541b4c113003d0d9e0c782292a9a52641eb80e31a5604e400f8d5104690d96090823486ab0c542d082352366072c2c3814d02220c4a18ac11729690c4e035932685f7161c08842e5822e0b9217ac3f102c50bce1f8871485df0cf490142e98b6221148ab95da85cf1bfc262949885cb044c0358c9c85c3117491885d50022112216ac4490fe50b46040922e85771c8422e940305750b3e2cc948882cf0fdc3b380e1234603cc0b342cd8d621482165d2cb0aaa1b6496742bb8cea21c214ec04b00ee02da14cc33f2629091e21c82470d56382cae286530a3648ea02bc59b00ad0a5e0588208852716bca0f42918c660c4a145c25b055109de090823a84eb0aac1eb834505b2214c027801e84df09bc8c9846f233509be243847b231909b664b8255a3fa230a129c32f04ae4a62127cee90d7e025c47e42498872167c0c7922120a6142c07180ab0941091e2cf91eb0e0a05c440c938120a5091627884a08487513440c87bd109d08fe1fb80ed10a504460a68111018908f618b93e084670704a5c82070226045c037420399de15acadf4201867e46720f9c01f033e069407083c283e30fdc11541e982360c120edc1db03d227740bd8a4e83d305d40bc8ab683b72a54511817717e101061aa86b304a900360068040807b003401e4037801a00da0eac00d109905f600686f682e700343734169801a20c2055c00d0155059e006886282cb00342ef4163801a238a0aac00d115505460068848829b00342df40eb801a03aa00cc00d00310526006877082830034385413f801a1b6a09ec00d0da104ee00686ca827300343634137801a1ab209ac00d0d3d04c6006867a825f003432a4125801a1912090c00d0c85043e006861481ff003430640d9801a1802065c00d0be502ee00685e6813300342c94097801a14fa049c00d0a3d0246006851c811f00342764085801a1362041c00d098501be00684b880db0034252406b801a128a034c00d0915019e006845480c700342a0405d801a1142016c00d07c5007e006802c802f06542ff858d241d0036031800d002e007c0ed8db900b9018e3ff88f2802f1ffc00b88f2805313cc0b04017803e075415c81da801b005c00f940b001a00a403183fb080211a44754063803e502c01488e5080e11a447b402990ba0e6a006c01f281600342e1801f0052100439884631096211a014c01f107a23dc206840b111e212c45f401780c601a400b88e5005223dc20588bf077e07c2014c06900c6019c00bc01f0572005c12380290806101420388bf111e23dc48c801f048a0754854907d0e1e0e240004069803e5422033c5c311c9018e00f82b903aa36e400f8879081e0ae42f285dd0bde092412181d52a52419c6db879d0ea210441a78370803f0cec00f406187ea231a02fc5a705d9017610983f723ad007e19c801e804b5034a26401f91e60cbc420800d00ba005c012801f01f63df41fd85a8803f0c8c02e8de51bc6017c00f83fd1175007e00b8247003e00941fa870280bf0c8c420800d00ba090c83d82452126018485c805f053a227c4528f2b21f609bc01a85fb29c901861d2885480bf0174121907b049e09148498309047a10443ce91af21f61c14383861f0c761abc32b87e31042174a02ec8f30e36119202bc5ab09ea0bea021c25b1dc10106368803d8b42128c8d8403b8d36192c34e40398e4e4fd201bc11f023a00b4365954a80670c8c005cf55054d000687c800b218e133c0058001006612840008f29006e4354031808e806f00e4853800b218e000479490f921de00dc30b861f0c3201bc8489105216e0bd404181f9240a4824a5d8ceb1fb201742e740378016431c87c85f926c243bc87c800b218e000479480370c22442401c90a700763f640a8807d007a01047bd8d4d03ca07e40f781f5216e4104808806706d60a440b390910f964d5c1718381024a049c98680130466152c0d28d9b2585010601c90a700023ca487c82f326261924848403d8016431c67f90f8807743bc87c800b218e000479480370c2244242fc803b083a145495680011e5243e400590c700ba3654808915f0b223dec0f281f903de013485b82e1208100ee87c800b2736431a01cc001001600cc250803921220004794800b218e00dc01d87e90e921e3c7ec807b21f21f8c9008789095e48dc1228ddf1bc200f40b288431ef641e405e814b2512013c0928643251e03fc17c83f707d605ac0b4803f905208da01ec03921220004794800b218e00dc01d87e90e921e3c7ec807b21f21f8c90087e124b2091401985f9220213f434191050c32357486a90ef0082404401e813b1ef64a2441887dc807b00ec3f1800b218e000479480370fd21d243c78fd9246e00e48488245012e201c42b90b71ef60a349ee90788077173487c40398016431c87c85f927660004794800b218e43e4877803b20f2090c03087e10fd246dc3a493490b2220ac7ec88571ef5000687c800b218e00e484890ef275e00cc00090e3092a435487c80392122187c01f90a70016431c3f08069111200f47bd40018002440401f90a70072424401d90790092090c87c861f0016431c0d9806b1ae23dec86a8fd9028e02f426882d500ee4b7495b84d70f3d000687c80392122187c01f90a70066002c86385f90c7a3d743f187e11fb2) (q (ReplayFast.packedGroup 6 0x96416d46a587ee4c7210dc1c904351a7e64b8b2886b3071c1ac460381c2180a111c2230d3e0ffc62646a189d231da34fc40d044519ee620944d17cd18960218090849713a452942238c4a092c111866f88022cda312c24b162e088e312866f2976088c33d8fef07f62f8a33dc6410cab0ff45e64223844652ec1fb867b05561904079822500a6195233dc67b0d2330a430a8c808cf70ff450f466f88021892334c3fd07f62e9a324c3fd07f62e8a312c6250c923fbc5f446578556195618e82d68c93189411185af17d20e3c521864b188e469431d856b0c9243c2325d29f083d192686c868d0d2624ba320c5af236608dc0e681208c4b469411186250c7713a461f46258b761f4c8d78613a89a311a125d1a507ee08a431286130c820aac2d4863b163e2cec580944d0d620c7440a83fb0f222c4436e83c12ada092c8dd463b8c4a18ec2008af68c770fdc11491a50c7519162748b288c83190457b864388022c02320c63b163e18fe1fe8af28c77100431d463d8d622caa31dcb19162a51348fd8c968c67071ca1446318a0e167c4b7462d89ce40ca315c6791dc90d660de801e84970fdc0b8817f06b2007c12580e105ad18a60de817f041518967f786248157007c055948c8c4b063488c947701c2007c0e388a884470fdc2d081f10446468a30ec0e1018a15fc0f84615874e47a2309c5a9248e070c2d783d525c2083caa8817f016a007c05e81f10afa15549f285568c230fdc92d460f8d8a546c182460d84fa0a8a305c01d00220692304ca690ad6322a0b5c16b05fd181e04c87128c0703cc00f44738a1611ca300c17903f517fe15894510f1505b6352816d0a2517e61da911e8be70ec412b833f233220fc9959377055a061400f45ef9a1e19e438d8e190e261b3404b43cf879e52122f3c6350dd1179613d809d2a61177e1ea95148bbb0f5437d848b0dfa4e4ca8892988ba70c24a0b45d185561bfc1f5871b08fd173e04b86948b9b47f464b45bf901a14a2297c2ab07ee16a401f8365024204e49e391b2807f06e40bf803e8a4f1ca4a3e44cf8ca622da02bc057081e149a262c1930415015e62484cf0a5e133c62480570cf248ac26244cf989216fc26745c386ca16140bf93a48b7f32ec02b44ed83821b5c6a240579892015c17484ed0b6246f428ec3fd0a3916a61fb95648b370c9ca0b45958632476a2c9c3f123b916462d191f92a9a4eb4071817f02720d922c6c679063a0aac2b9cdff09f515c62dd91fb21a1156e3ab8fce8a9f54c414486fa8a530cbca9a452780ae520c62444d9831603ccaed405789b205542618057086e14ba02bc4c300ae14a429381548a9710042a0c3fb186114fe38092448a5314a426184d9086e14fa297c40107fe2cfa262c3ff098914a626c815509860aac21b840107f630c411e83bf04f200cc01b41678b3a059a26cc4d902a9149e4e28c731d3e2e2a199c2ad02750ba61ff83fd15dd055652e81551892130c1998529064e0ba4599852707764cb2294c4c306660ba4294433398e6130c563852f086e271406883330a7f2ccc2068c848a5f31cc4e280d1066614a2234c3ef08d114a6599840917910cce39685ab078e10649f7810103460ccc7ab4527880a3092199c17502ee300a186c33327f10b1618682c489a7085433383f305560c746e584fb1d1e0d2c07b809123ea24620a1c143044105560aa8c4909862ccc1f8872b280a077426990428a4312643198e468a3f4d2c7df931882ab130c0aa8c4881f30c7407c44ed87fa13b228ec3fb1751135e09094d8899347d48e481de8987132426b84c289db10045ea44d789ae32ec271cc4909b30ff45e444d79892133e2008c848993320c52e84c90e76133a26ac4e9292d133e4e284db0e520c9c26a84e909d62b1c5fe8c7318c654642678c7e89ab136c19385bb0fa61d5c56394af2802575c5b044cf89e210e434d86771c8d132626184c9286a1c7c40684db0e2a0fbc1e8833929da1bf2264ca5d0bc60bcc4e284db190a132427284e909d62b1c26791b91d8e52cc35586530ad6102c5e18bbb1c162f3a267c40b169d13264e285bb0fa61d5c56394a728022d82263c67924563092262c3fb1619130e59983ff29f2312225fd1e30fa512f61f8950289730fc4a0444b587a24162252c7250f25128e998823703720482248c71f281d123604b82748917094c37d404d87e61af4132866505b64ffcadb869d009a132c94a435d84ae54a2174c59b09ea32320b5c16b09150b1e1f887390b621bfc10a872328923304a3482c70ffa03041ae82e8891701fc0ef448981220c0a23fc2ab0cf20c7445791e71bfe1a9c31a809710a511d60938fda88e7061c90744698666502222ac63308a910f629b843d021d119612b945888c7183c222445f8d7e511a22ad209011601f49d144538db21b3c0164451856204ea227c0a91c3a10be04e801e8447088c9bf8169019601f4149442b8b5e1076041823a848b10e412243e98d8a53fa07ac0e301ea007a1cfc6d5073d0f961ea91a0871308a4a4c83d701ce036c1c4424989e2092217dcc9d0b4655340bf82fa87c70fc4a3743e187ee506a1e1c72305dd0e7e38d898487371ca41999202871f143c0e6818527550e3633a955c87170e2c0578206871706ec0e2814c871334ac1b48387827208d21c1c36904690bee1b482352366) (ReplayFast.packedGroup 6 0x76c11186bf1dd211c43308dcb063a024430984fb8cce570427d84cb0d2d184e18e86bf0c7e0fcc34f86128cc309ac0ed84710d7e177431fc6d50eb511c613581db07e6088c2d7808308e20aac18e8641236639fc885843f1a15020e2d782150d7e141ca23933b0b3e57043e680070a5a1984041447188e20ff4363451b880231da238c4710fa646bc31f426b8efa146c13581db07e63ba46e5831d01221a7c33384fb018e08843a6878d8eae1394780469f897e0ffc34f478988021e0e1fd8b108efb146c3bdc3ff0ea70ff4575451b84d6076c111875305560fcc10a8e8f1b96024418e84d3060639fc329864104c6146c32b4775880219523a9c1db05320e7c5d646c784da2efa345c3fb07fa2e92135c26b0fa646bc0ed82230c7f0fcc1fe8707151a194c12b8ee0899b13a455e426b83b63ba41358223099a0ff45468dcb0ea513361118471992e2af213bc3fd151909ae111826b09d62ad2135c26b0b79076e0ed89a903b61a2c23841db899a09dc0ed822315561dbc1368c3e899b088c13b84cd188e546455544cd97d209de0ed8223099a13a413b86c707fe2bec59495190ede2cc213bc63f04ee1dec1cf840109ca1dd4350477baa320e7c3bcc40119011dd633385af042a141c70584390b3e1984a55813c899b076c11184cd0d161b1c1ff951916621dbc5948771a95a230a3b7d44724ae535a3a9c31d0122445a363c3ff14ed1a2e266868b08021b1c28394c9073e1c461fd8c288d8f0e7ca8c8c808d17088c31fc39f0c27100456544cd87fe2bec13bc39f080230020edc1db04ee26a2238c3ff12c509de1ff822303b6263c4a789632a32270c28394c907f6266a135cac50ad22ad20edc27703b613ac61b83ff1645076e0ed822304ee03341358c4d052716ec3e9840d235e1d5c539826d29fa167c58a426b819a10041ff8b36819b141c2d686d5019a1c6c44391cb0aa5076e1118613044616cc13b82b903b60a4c2388501095e199c1358789188e15a43d3426b8f4e1004266826a88e34364345863f08e21e243c18569081a2c62238c401063a09ac2f2874d26de11c231fd0d90c7e4364200878c8d171a2c3c48569188d1a2e200826b0ad21dba31fc7890c3715a43c745dd880218fa149c5ad0daa1c6c49192270e22439434585dc83b7088c15c8293095e199c0ed861b0d8e28fc623802517d11b1e3d3877d0f3d1ace0848bb08c37068c86c87950ef1076e0d185ad0daa1c6c49187750e2243c4809868b147e076c854856f0ad21d4a149c223034616cc13b850121ca4364803871b0ef6076a13bc007042a16bc13b850705261394365859f0cce198430d8597010712a404182cb88a6545a149c22304ee141c2d78215052609dc11182cb0a0e16bc10a86c7063a46cc35985530f2616cc28084710f010b2e13b85070b5e085411187710527070c16592cb05261b649f2922f003600443c985b30a0203f419788108ee3141ca64839f0b5e0854363831d23661acc2a987710f27167c33084528ee316cc28090e50dde42bc39ac4010e151b1e111839f0a0e16bc10a80070d8e167c2cb84a91cf5114e36c84528c37110c07b84dc84ef088c13b861389d62ad45f7951918c113068ad82da84ef088c30985b30a021e4c13b84c10c361dc213bc1c30cce16bc18e924705961cd43cb80f704ed1dc619785dc899b15a464044c18386199c2d780070d2613342608796899b070c2d792cb0aaa1b6437793e5245e55d410644c18982039407b84cd0ee2007c0d383d5013b027410647938b66184c2808667095e088c15c8793147e1e9e87890e90d0e439c875882d0fe21f8c412479383460e7c3d390f10f26404a3d3d4bb0cce0e7c3498bad2a1a19023cbca8505b5184e3cb85bb0fa646bc3094779947e1de23cbc223073e52dc3cb47a388021dba3cfc40104d51e5e0d187790f2b401c3c9c77d03b50b2e0e185af05951e3613585690f191dd60d190e50eea404a31fc3ff0c7d1e461ff8a788d8f141ca6486c7175a262c4d28935134e25242b784e710cd1b1e28394c9175a1b1c3898c3d14962fb4559856f10cd1e3e620826d15591e361ff8b3a8f1330e4553951917c91e0e6298bed2a322aca3c0cc3504da2a9a3bfcaf71632090c4f9477d8ad215bc2008a668ef715a42b78a67081a27e23bcc1a3201243643bac4eb03b51dc610b87be8edf0ff45e946d18da2039400f400f801e254449e817513211db61e48dd68ecf1bfc15583ea8d1338fc344898480a70b7416d8053083d088e44b82228eb71c6c3794755a1b242f4803879921b5193632680c309591d4e1878a1a8e9f095c19791a68e8b15a40124301a65e4ba41804743937a15a44d84299876a0a62111c2231392088c39bc40113511cce4a0856b13991cbe3978d548e6315f488e472fa866481a392c2651f1245421d0c33f07411b46368801e8e4312a4035471d8dd61bbc1bc435f800a0d7a38ac4010e27102c7a2470f85be0f7cacd883e8e171b7c51e83a514591c062758c668def5134533426784ce0b6a373c56f0ad631b2361c6c30de5143628685568dbf0ea41d58be28d231a44600426f84de364a330d4c70cc1114e283813d08a61b6e22095c08da3107c9cf46cb89d613a462d46c789d65622352c2ab062e1a92359d2e9277e479a356c3bf053d184e3098be887330d141cc46a781e6)))) (q (q (ReplayFast.packedGroup 6 0x26a2101c41f040517ce1fb85f28c6f0eac8f4461187ee18da1afc36d06bd17961e486108bbf0c8c2f24561865e177a053c561014d1e261ff87888927016402b438d8e360e3214ec493053908f6155823c81770c8c05d415187e605423e4c3fd080226223dfc3ff16511ede38d92270f6b0fec51a46a18d4227223d7c3fd13011ea61fe8a188f3f30fc2738c368f3310245d84797a9a62dca3c0d4d316f51c3e38787810f2e1e7c3cc47a78802287a3cfc3ff08022bca3cccbb10f2f0ff42058c4d0f031e041ff870f15d60ff43c04795a1a22d9a3c9c40518111e063c0878f8e36489a3c0c70f0ee91df6539940115ed1dd66058405162d1db65e28e9f16a51d6e5bd8ab30a2e31123a1c3fd08022f12399c57116951c3e3878713873e1dd2111c3f304451c3e5d8839f0816313230ac4fd0d39107630a8c12871f16bc1c7870f01ce036c1b4841c8e1f16bc1c7819706d246ca30acc530c2a2fb20cbc3f5032e0892377cc3f290e2dca371c13d0a6912ae77486bd00590ad625582b48db72e3c74f8c768d8f344c24e46b38dde15622adc2a1054e012405b428385560a0a246c003091a0f6a111d1af0ab50166111872900b1156ea12855a8caf19b468582d88c433314155828d04f6195c77086031e82025a2edc5db105d096e406825a868f1884ad64283850a0d1c14183ea8d470c6415583ef2112217c3408e62891b194c7354347868e0a1c246469f850a217a33fc57b25ed18fe5978405184118de94b86028c3b141c31b861d016d18de02580470a6518760398077283d15ce2b98c788c3713a45fb46138546576490f457397f6090c52c425b84b60a8a149c13d0de5088e02c8223052514ee10887ab093901ee03d8071054d07860f08f071e2e07dc78f45299e663cbc0fc81f71e1113ee35195570df1085e10b91f689df24549d8436b8d3600ec33f42df943204244fb429388360f4402c4253a72625c2111c32b00b1075e14281d70a75080e00f86030189076e156861c83b315a469a408387aa14a202cc1d90406088c02c81db07e60a4c333859f1bca020c277861310a6132c283899e81070a4c101808303b5080e11181db1dd2094c6e5831d0122080c7748dcb01220c7415583f327a6384c864813521e243ec37980010df61e641b5901284a701644d482df0cce076c111805904a613be093828183423f6a111c281063a076c6e582230a0e3ba435f809109f60b7a111c0591352088c14081db0937199c31b422385020aac0ed8dcb063a0fcc9e98ee904461d3c34694ab012d088e02c863b044616cc28087810c36436222bc4eb186d0a060ed82810eda0a0402c83010e361c4c62642df80b226a4149c22300b218ec61f85bb0fa61d5c4618aaa850307640ed82df0526199c140429380b20b7c111871b0c76313414994bb0e250b7e1118059188e2aac521826b909e47f467741d980b226a20d0c6b3162d016602c81a104d6076c7748dcb063a02440ec82038cce1a520ecc2e3063a3ba46e5809103b213bc34d41d9a1520ae423387e521f501660d0831d03b6372c1558ee90122016433384d30ae501660d081db1b963ba4048831d07e6088c0ec80ff067e0ed4a6082192b1e01620ecc26b0e36076c77481a1063a372c15583f303b20f3410181350d1a025c92086f927a61aaca55870510321ef42dd84012b49080e0ed86370341076624d81a103b6372c7748091063a1c6c155826b044618dc09a868d012e080c92081d908ae127c14a863883b31afc28383f31a1655f429b899f05be0624398891503b1080e1f993d329561004101463785561d3a24dc22303b606846e58ee901220c74155826b07e616bc32091b323ce098c9b58e7f05be1a3404b80510c6e126c08589b289170cfc1da8d0284a716bc8ab92ae840725044aa89cd2b4a080a0d0c1db04a60f340d086fb0dba122a2fdc6bd0df906860ed81a104a652dc1e691190c7e049c36881c7284d094e0d081db0cce094c140c6bf11f9094e34f826b050243c434f81db04d6068433385fb11fa1bac12945fb83b617ec0d0469f83b60684a5d85fb0796484c1978dcf1fd6445a2fdc6670796095c909832f2a1a200c154425388ce00041a682b904ae0a0483890e70bf6393c5c2424f87f60ff44bc41a1834209ac0ed824f0eda43c41e685b3121656743a190c904a604d488185011da9094e1e686fa849f076c0d0876d03420c0438d8bac8343076c0d086990db2093a0d0c25321e20684135828187fe24aa129c2810dde1b7412981da8503076c140869987964902140c1db1dd2088c13586990d3e0ed41f9825724260cbc6e78281015a025c94a469f844606840ed826b0d320fcc34f85590d8e4b54039924903b20f2ca254699936a16e43e987571276253c67789c28343076c13581a10db21b5434c90f1049e10043994699834252ec0ed86ef04a50686a5d81a129362eb20d0c6990b5e076c0d085070aa6115c12741a18d321b8ca5d85af03b60fcc111869f0d8e095c05681a122ae1c3a363c49f093a1a3434992eb05b6014494a469f8d3e076a34cc1db04d652ec2d786990a0e154c34fd20524251a66a5d89b5069a0f2c12b92132b3a41c49028661a1ce42fc6c390cc8c7f0fcc13180f703221c3a309c31d1bc6372c34c86730cee189a238c6c10db50206283855301024b9a135c26b0a0e) (ReplayFast.packedGroup 6 0x447c0e881cb083e180c8cc858103e10a0e2038c0b080e0a0c1fb82130c220aac18e82750a7e199404b809126bd18462058bb085071034581877f0b4207c430883bf065e01ec11e840b15cd09d618e82ab07ee084c42982d90696038414183eb05fe047c13a46a385ea006412a80570aca16e43e984070d4609b455546a38eae25244cb94011316122e1f9848a84ab006412a82f305ea1a8c27487730f9a1e4c2b88a868f27015c45687d30eae08823c0c7291ef91dce35184e909261d6e2b285b70fa61d5c4618aca8d470bd44aa89c5115a1f4c3ab94d312ee255445687d30eae50048d5899484ab0bcc12a45e38ae22b4a288d0d112e5095600c85e3086615942dc87d3235e0954274880121a2251212ac0190866159420385e30a2209542b88a828c1f0c9c9b1458f8e5206a212ac56504aa16e2288c5b90fa61d5c402949710ee1dcc4a2443385ea015a212c32104f2183c977441d8636478a20dd43b0991105611d875902ad0d768d982350af61072100c4071541006617a820100320ca41ae84150aca16e43e991af0836046c6d288fb0af6348c20e8795080e211220ec31506aa072c0a691c302ae011c113441b86ba210c422835d081a101c4268b02882b31241aec3290849006610082f510fa0d7462485650b721f4c8d78019078f43445b940198aca0fdc07695771a4608942bd801900a6163c20e4053880e302a00cc335062a46cc11b81130032072c023805302c21a34878435d8bf2088e2068b1684030bd410083c715560ca417a87290446046c1ae8889046a519420d8e53002a0f6408182ff052a055a111cac70aca16e43e991af04462b2a1e3c87d078e312445687d30eae1e5a1e3c415023608541558885189222b43e9875728020f1c5f44415882a10cc45687d30eae20ccac844338a2e2dda20ac329086622b43e98793082a1034411443398ae103458d43c79b960fcc1b5ce8f01210d7608d85110d461d72100c2f504022aac3948ac704d315948784223880e103453890d108d229aa100c2f50402088c45687d30eae5004134878117da0cd41ae42698e520f1c28888148447315c219826884030bd41008223115a1f4c3ab84072802534c6058729078e14445aa422385ea312419e87290a220dac11185bb09ce318a111c7d30eae534c5c542019112088c62b88ad0eb61f4c3ab91af2802087c3828bed02e21aac1da82008447222444588ad0fa61d5ca0094d30446102c5a24223866a22241118be891173124444c33d26c5207e2048bb6882b1d5ca69841515b222243be4415867a1ca42348415103d222619a8223876a088a2fccbb708122c7a134c5171725075e20083fb1841073e36e821307ea0ed40b2833f1dd217e40eb930b005a073c0988eaf04d2007c1bb82b106bd17061fd83ff160d0bd62e082f507fe2ca4444839f18ed222620082f585ea170461f4831a8022f9a416c40718111e4e41688308b971e4c58a42f58e52172c17a4887929a50044c6487997ba500454f487194ea500457c47eb8fd62a02409ca07127252bc4ef470f8aa21bca36dc3230d2918061d386008b831704438870f0ae221c402c8a090b831b6c1cf85c08db7221c438805910261b6c43c48878802204a43cc81310e210044e4486d874e07ea409c87105ea21b431d873b102613a428b894e902713a4409486d90e20bd4436857100b21cec5b9487584ba0aa2436c87100b221d441e857110e2016443684db00b216ec3e9875710ee230c2038a7c90ef2514a00896890eb52ec2e048718b8216bc6d282f490db2e3c28b8aca90d313f4059816090cf10045214865851e056a431c4e90ae1172e19385ca90bf0c8c33b94a090bb0ffc31d48598ae22dba42bc94301aa255a42ac6770d3521462b88ad6909f1004571423f842608fa426c21321a22b6411fc3f7055608fc29f8cc5012d212e08a8119003d21261df832104f202cc1534847800a0a0a422d0d116f5210e3838653047d21061218c46907b2dcc28b8aaa906710343c04151876a0542418c7d30f1220c22e0c2f50b8218ac414866f162d20c63ab8a7324e21df2417c405181520b6202878910571034609482987fe20962068c4c90471d5c559940123c60fcc5f6482194ee145c56f47818f022aca2e0c2f50e76170240fd40129a62b5240ad40129a62d923d2d40117c517063d28a770b82101455047a58f4a145c40a8adf0a2e10142e08b68902b11a440a8b37080e2c2240ac40d080a30a2387c4e912750dae27e836a85eb0bd43878bbe8fd750045ad470f85ea1c3c20587ea8b831b742e048079732500454547eb8f4a31da17ac7eb102a201c38782f509d2272428b8723129e489c163899b080a258a17ac7eb102a0ae440384e90e1e145c4a782f5081a258a2e0c3bb0b81205640384e90fd6204e02c897286d718543a3836a900f1fac02c88071302325c3e991af21a22d2a17ac3f10b5e46cc17a8f032536204a403c40b0fd61c3c3d2880700b2521c5c7481389b608dc408d2a50449201e02c857112e52016a4b896a9007034caca47ffa1a22b8a3fec7fd0812521c56f47fda92e25ca3fdd0d116a51fe6868840516d11fde26886968feb27fc2b78b268fe329843f6c56f18cd1fae43e870e8fcb2a94a698b6e8fbf2b8ca698a788fbb3df43ecc0d101a62a0a3e6c7fb12aa03544bb463b8c76)) (q (ReplayFast.packedGroup 6 0xcfca208f8306ee0abc39f835f010a0a0a03cc1dd2079006617a801900f20b7438d8331263e32ec28e88ad0fa646bc1fd833286630cc445687d3235e0ffc8688ade86630fec26382e885bb01e400c82dd19761c6c98f868a85bb01e416e8018861b09a402b42dd8bde1dea04dc3f701da026a0f4c3290b62248c33c811b03d20e5c9d142658cea00b2026c10f0d7a1994adb896504ca1c6c026817327fd058e0b1858c847f0cd411f41fd8b62450c39c4079803201e40fe812d053f1c6c65d8fdc83fb0a7c03c81fd025a10cc2b284e9078e16da14fc079025a07f42198019025a159427485b70fa61d5c3e8876b053e230c539821307ee174409681a11d550a7e118810703420aac18e8cd483fb04b417a80570aca13a42c080190e460a7c1f882dd0cf222bc1938417258a4b3418681fd10a10b762b284e9025a0b743fe85e2861b159427485b70fa646bc3e8876b0462041c91287f885bb13a42048732853f04b408087dc84ab11fc3b341fd8362418a0eac40516cd01e60fe807903aa15941e385b883fb0bd403c8c4903ab0bd40ea89c50aca11442dc41d58032054638f947281b30eec898409ba5a21ce400a805d044901e603c809b01b2006437f82f502a2265c202895d042a16c4968929f1ca6132473d415180320bd40a892d1065a085437f81d50556046c20d41d587e6203412b83cb26ea0a7a0a8c01905ea05440b1c31b0dfe47d415583f319aa50c408a81d500d22d24381415183ba31240fe81b10e36410a06ccd150031026e03c801905ea160404d83f7189215942dc87d5025203644cb898b03621014300895d135616c40b140d981b2054418d83f701da47543298565082507f65cf84091605054620f80ed0aca16e43ea812907ee029c0fe85a1045a05c460581b110d9036607683f725a255dc00a88108137054462480d90aca0c6c2dc87d30eae026c202877d047f19e4013415180ae25242f5898a81b331242b285b90fa61d5c04d8be92802100c544409b97b2500454d407980321bfc11f80792392026c18b848c81371bfc18d815080f308fc00c86ff04aa01e404d897b081217cc4ae407984aa08fc19f83f305ea31242b285b90fa601e44a4825701b101e603c801883fb2c642048bb281b346bc3ab86e480f30cd42b285b90fa61f0419f83f300f20ed412b837706ea036435581712a52528c55640d98dfe0fcc8cc82ad067e085415781fd06fa1ae4360875101b219d471f41fd833a062409d8369274501e619a85650b721f5409487d30fa20cfc1f981fd1a060e8c03c41fd951210245394079a35e1d5c19f83f30e0e0884a9486530966031c132857907b60b7415782ad01b200042a281fd010e055c095894b00f20e8212ac23f07e600641d7830c847f0064198834b04aa1dcc2b285b90fa21dac11f8cbb12ba08c4083823c8ee70bd411f89c484ab0fdc12a434b8662006417a8773189215942dc87d30eae0d2c2b285b90fa61d5c3e8876b0efe041c08d82310ef91dfe18d82ab19a91dce198801907de095618c825486630064198858129e61dcc4bd840912b91dce36b871b258e348a2c0d44900310cc600c833108d253cc2b285b90fa61d5c3be841f08125004544433180320bd4198441f95ee10245cb434b929250044c54331938a312413ac3ef0662095638f950080330bd400c825504ea04b42748057193e1f6c3d0834b083e16041d488588eb70fec5b746df8dbe160620883fb06222dba20fc34b003209d417a812d00ae13a464f87d3235e0ffc12a841f006e1ffa2a5c2b124fd107e1a5801905ea09d4096805709d2327c3e991af04aa107a20ec31108210d2e00c82550e2200641ff834b04aa10743088b36883b0d2c1fb801904ea0bd4096805709d2327c3e987c104aa152c68f83fd083a2f4a2a5c01904aa152c1d58c008a970bd413a812d00ae15941df90b084eb095400c82750e2115061fd89a2883f0ff43fd427585ea006412a834b04ea32142b285b90fa646bc1ff83fd083e262401b8966883f19543ff835d82360c841ae427587ee32142b285b90fa61f0413a809b1a3e273420ec33f0762095c1ba943d1a9109fe07683f71fde07c411283150b02061420f919884eb32142b285b907fe1f4c8d7827f047e259c13a870684ff1f2460083fd2aee18dc5e9409b81da0cb41d8825723a620fc156813f013609fca21434b84aa0bd41a5812d00ae13a43ad434b84aa006417a834b083a152c45687d309171d5c1fd87e4883b0bd400c8255069632142b285b90fa646bc20e90d1150d107612a801905ea0d2c64280190aca16e43e9875704aa534c1ff87df07fa00dc5a9434b8696122c2a08565083a14461fd8aa4883b16e43e983f307f62eb420e89a28917152c2b285b90fa61d5c1fd87a515490d2e2888c850aca16e41ff83fd0fa646bc19f848b12aa29e4547831b106e1c1c329834a891715942dc848b0fa514466428acb0aca16e43e9875728023002228c7d3235e1442199d0d116d10a0e199911e84eb194c13a42558802006612a8c4d04aa00641418c97078f1f4c8d783c6806f0efc1918279006600dc9f0845129ed12c63e184b08033006412a82f500ae0a0c2b285b90fa646bc78e46a392da534c4a4428384aa0a0c35146118d4a00dc11e4283880e302c14183f7042610341da833f26ee1cfc58b82af010a) (q (ReplayFast.packedGroup 6 0x286c2ae8a1c832f4b4439c81130272028c2d8929f082e515204dc197013506162798246809b061419a804c80bb53cc087871b00ba2612324c1cb277518fe27b810f0e36198c2a24601958e1574562450b8a16062499d451385ea297221ec43d032210f40e180a30411130e1e5833b04be1e6a157c24716fd0a6696881b90e7252dc2d886ff042a168c1b388f90186165c28982838bb2043a00bc3fd05062e6c00b82990c022eb214cc3f3079a085419f8d110e7e0abc042401793020f34261829900ae10043b68b53203a2a3ca598ec70ac615743298bbd002e2f4a14cc2991759181612389b88c0316c41e6810f0d7a455c39245ff939a101c4ce4523879a130e087871b0bf50a0e2ff828329e60ff43d342838bfe53cc3e483fd0bfe53cc5cd80190b660ed419f8299098622b42b287d30eae1f048d787070e0a194c355828308022d4ca53932b151e326c1fa8de70b46008c3c58bd3288203d4254850502e2148c27045ff853e2eb22fbc56f120117ce27b86670a89030610a86ff020a261439c80c125a1178e27b80ef02b90dc605781c1040e05fc0c583708ba31c6c2e5c6790d35170627b80ef293d162e27e84a087af13f424f439d83760e720b7c3d702dd0ade15b83f907d50306060858a8b6f1a1434781048b1f40247fc81ef1e0d163602a84488b0300440cf443da48e44641b44315a972070418a83b3087915ce27e815e8a8b0cec34e406fa3ca040c0378e5e8a4b0454a5f451d868a060ca1744b389ee12ca28dc2790676046c18a88fb27c2072c158801f014a1ec40ab44c981d6110a259c315046a12cc0ae44c7815e46fa25ac507113912ce0e580ea878f0f1c01644b18bee33da23fc1bf0372106607584188887137426f84430952007a228c329015e534221ec113015e105c1034233815e0ef41194383867621ca101c369070606fc101443387ee16a40768225083205fc425441f8316089a1c5d499031e0e2a20dc8fb023606e40df80690831046618d82791c3a08f41de8119022a249c00f4419815e0c840ab44178302064400f44158b3a00e2131c263003d0f6e32c83db21a10f8e19d886887b7383c40b438f8e3651c2162ca5f071e0b143968418858b0e3c52f82c5064e4fa2162ca5327d60b142058a18858b0b142528a60858b03444f082210eca1e1c50c8a09058a24ea1e3c279077e0214a9243bb8cca1a721cbc6b10a490e3e52f8397071d0ebe1ec82b11d4d0e8632986da8737557cae84397872e290a177c2ef08b90e5e200843714c10e3e50c837d87fa290a0c2c38f03090dd619093e086ab03447be42ef8fae06b211cc9db148a05ec51041ad8c5e4ba41824151941e145c4f440d182a2034c06889d282a324a406a892c80bb0f2c12f833b2531006616e8019047201740a883fb187d054660483a107fa32ec5d1409b87ea1bfc2d8809b25a24a7c39c8e53002a1d2c370813f0182041438e8e3e80bb017468a82dc80bb0bd402e823905ba00640a881ad05de2f741fd8be685df015c1aa81b1074e0fec02b856505de269c45687d30faa46bc09487052b5a07ec3558c3502e210f21aacc09197619220a8c15105ba0b1c17a805d00ae08e416e801903ba0e6c1cb871f18320e9c25a415186aa017414f82dc80bb0b740d685b100ba369411c82dd00320b1c3248c3e80bb0b7411c801900ba22b43e9875702a20dd41fd887880831814020405d85ea006411c81ad05ba307455f8bf902ea0fec621871f0e724b44809801500b906b611c82f503ba0b7400c81ad07360df41d0c5c10b950e6e0d881af160d0e5e5ee840515f106b660e8b2d035a0ffc621837d8e3e410a1aac23900320bd41aa88ad0fa61d5c438840510f10d5660e840516590bbe6218be7014e31020cbd2d1062a1ce40e5814d032e0da211cc37d05ba006411c86d70e3622bc1aa8ae907fa2c5211cc239097a0b7211cc2dd003208e41778aa907fe53cc53a437da9e60b72177c2dd29e60bd400c823918e622b43e9875728020bbc89b82dc86ab0ffc2048bae85df2f9c1ff887084730b74a1a82dd04720ebc570423985ea006416e8c73115a1f4c3ab87d10ed621c42048231100e041c39183270cf208e216ec3550426006417a82dd05de31ec45687d30fb646bc3d083ff0e0a0fec59786ab18420df41fa83b5067e51047c1837706be0ff42ff8bc486fb00641fd8c2106aa2fec2b983ab00d610443a189c10c220c445c442ef88020b7600c837d188a0b7426d8bfa85bb0bd400c8c7b014e31e41aa82f50e520e5c1cd83e305de0b721cbc72906aa0fc400c94050c7d0df61aa8019080e0df41798c0886fb0f8c61f435586aa006428d435580320d5426d8c3e86ab0d5445687d3235e1d5c3e8881d0aca00641ba872906fa2b0c2038a9f08261c141dd86530d561bd4362840b0e1a2a2c335858e86fb50045fd840717ba22242348887294e1faa1bac83115510d5600c82f518860bd400c8abf06aa500426d8bf886ab1ca43ab87690fa6206c2dc856f18ba015c19e834ba84a1852199c79715550cc60d881af160508e666a92251a49032e1fa8f83004605341b48239045501ae18a83550226032c189806b07ae039c0a6813b285d0b761f885a12b8e3a8c3d6823484ff1d7c3b184b10af106161fb80ed066a09fc0cb82251a4606142bd836908290a0e1f98215076a) (ReplayFast.packedGroup 6 0xc0c03f866b0ce6077c0c4837b25420a3c016815b2516139436282f883c30d343a18037046a0d343a1800b0366217c17a80190d7e05ac0e8912906061bf41258687019506ce1a6874306460f2c0d941d18d7e0f641d8837925161d640e841b3869a1d0c00586bf06fe06cc2858120836708d41a6874300161afc1bf81b3006e46cc2c286990a164cec9b981d190120a9a0e5d3fd0fa506ce35f82150b5e117c285800702421dec8e8400b869a1d0c005832103c1049600c81d081970064372400b869a1d0c0f080271976046c00582f503664f9c17f8677024a0f2c0e5827b0df24aec182834301960a4400c95cb14aa278c28b8a0a860b00642db42f9803216ec3e8881d0e1a07460e88a0e83670d343a181e10236002c17a83df07b20f2c0e5885f024a0de40d9823501961d6413d82a683670d343a181e10796046c42f812507be0f641bc879303650a762db85b88523006417a875f13c907861a68743042a0784155874f0177197c05d41e180160d343a184db006e32ec00c824b06d615fc20081d1803215c452c406184fa0a9a011c01903a1002e1a687431976002c08d832909ee00dc1e5885f0f26073401181250dfa1be42ec86e908960d0c03093e70d0219fa030c3290f2601841ec83790367492447d412586521af435b83e701224f9a011c3cb065213dc059879a80170d343a18323024a001c0058de7053a379c1e582151bf60aa4153827d04f606cc011400b824a0d343a1832307960784005805705de0a441b0829d816e0074039836485230c8c1e5803719760d3435e86b701223afc2ad80b704fa0a3c00a804b0dd2150c330400b86460f2c2d78ee90c8246cc005836105fa0be413e84ab00da44fa0f0c34d0e86136c092800706460f2c01b8cbb042a37ec15482a704ba456c13e92e90c82042c3b981b30df21ba41a187970b7629343e981e106da1dfa0d9c6b706de0d52092c34d0e861e5405081250365008e01184d70f1506ce1a6874306460f2c0d993930ef906ce1a687430b661e5405684db0c82015c278846706460f2c2698cbb060a4adc09081b304fa535414782fd0d2e01b435b834906f620249d48373213506ce2d9834d0e861e5405680a109e2136c182811d0e96134c95b864100ae119c19183cb006e32ec17182a104be06cc37c852105220a741b9c4230802110a14ed0e7219a421c25890ec836700141a687431976085435b86eb06de0dcc04880010c46185c31c829d0eaa10ac8738f71036642fa182c64106460f2c01b84d310be08d48d98e530af6161c07d84df0d0201b418183050d6e0a3c7c4479589e21e5419183cb0f370a9ca6a849e8f2f0dd422b4795887619023b9c999080e26e233fc67f236510ae221855d0aca1b2451b41cb8642072a0e9d30b0261073608d942303a6073421580eb0ee51e4e05288748bcf179c37d477f9a062a741fd8aa68aff280c2038a0e86d715fc525436184ba4cda1aac3610c450746125810106aa204a013c2150556372c1f9836b004d072e0e581d08efb13c442a806d24211b96080881301a23dba125c24b12750ec61ef86e507cd0dd61fd8c1483a30ec4a7b41cb84f20dd40e883b103960ac43be801e8b6f1f4c8d785b68efb097472b883e82d70f7c0b5477b895210aa3b9c2b1273d17662ec85d50dd10b7e16f893a8edb14f489b871b0663077419890428ecf157452d4763880a28ba3afc75f0032145c5064743a9f21d0a3afc01914ad1d46058849f0df6022c106409d86b202723a1c72508121d0a014c0f1066a00a40264743802e1d0c392438d8e361b541c6955d0ce212ac379474387fa2c5a39fc71b21e11cce00c8a46805302c40144631832a0f3431891a112151c965cd84db002e2bac1ff8725226e10345db4725880a2e7a264c8a10fa5005e00b84db09922e6a00bc4c9002e2ec2325d2d1037216c494f87390dfe0854163871f23be0f4c38b81410c9a16949c24203a5a21ce40898139014606e42d8929f05f613dc0758161067a080a0b9c4f702e5061e03582e5030e08d49b98158850708542d483f7007e46f48ab864b044a0fac14193ce8e3b52cc5ae46618cc241c2389cf032ba11b86150800b2ad1132600b84c917d20f44264801728fe2fa2291c98f09d62fba264c4c90a46132400b86e11a2a290c31f80188ddf47ecae546e584be5632267c2210e0e031c26746e1853e1322360d0150d2d1ae62ae8c468d1f1574a5946858fa646bc20387951811192637789a88b6f294c8688a088aff101c51744c9802e102c26d8c4c888715942ae8a66887b15942b1824714a1005e00b83fd173505ce0778c9d02e6011c02a81610b6e20e218ac80d0705080e38d805d032f0fe4060417787c2348c2d4817f0afe080a04dc66d0215017627b80f1293d013607886672b52160a00bc3fd002e01740bb8197009a0c5404d801913a90c5616e8a18809b006450b8401143e145c0268a00832f10f417a405d802e01740bbc197062a2eb202ec01707fa01740308a8c80bb0ff400b871300ba13dc5d684430d0a16e43e98757043e13240bb87a6899310045e944438d1e16e43e98757235e08840638649088619242cf87070ca649bc26481d10475110e2dc87d30eae088406391af0b3e045ca1284428d0b1a142b2856b179d1a3e3478a1d048e158c50a468f8aca15bc1238bba8d0b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f443e381df87d215220ead44d002d073e05788fb02360c940df81b901d703ac0ab40898aba02220d9cd1328b1065647d811b08fd05962738b28825f13ac2738960818b12b48a2409988022c9a049c34d0e86002c04c92bf04be1afc1e6819502ca18c42ef83e50416242c285933b03c614240494099801603141e68099015e56d204cc165001603140d9812f0f120f340c685df064602620d9c165039e002c062948315b22c644ae800b079a06341fa85df064606cc4318b150b4608b407180f50f1644643558b1b0dde1c120e7c00b018a0634a2b81ce83a71c6ca4841cf818a002ca41812f079a06340b283230bbe02641ff8405105502661fa871b01325244944912a83670974a894151a542217c1f38150825f06341fa8213067e074c48440c5818a04bc0b28ade825f04bc06281cf07fe002c0d99463081a2dea0d9c4db12d904be062800b04320ffca2d81d4818b05940978a7703be06cc062800b02ca11443c440c583be0ca400594630a2e04bc0628165162a13dc1e684130b72194c3e98757235e088410f8705018e05c435584dd06f6456c05881e0836703140d941df825e073c0b28962825f03142dc87d3235e002c383865307fe04bca318115080a10342288c12825f03142dc87d3235e1c1c1ff8653039e136c08a840d135d026638d8cd5115e0f7c1ec82b31d5e0262062c16503be29dc0ef81cf02ca2cc428b800b0aba15a4097829d164a2c8488c80c483c3127c1488251001504be2ae800b138a0f3426d812f03c21e244ae41df83be2b140ef81cf0ad2253c14e8ab483bf073c0ef823a818b03142ef945904ba007a14ec00b01620f5c1288329079a0a462ef8061241108ee11d83ff09b61034629423b801615742b4823b07fe136c148840d18790a4626d8251081a315a128c0b107ae162c19483cd2232116488780c50876007a11dc4db07fe26a210dc4fd0ea1077e00582190a2e0f3438d862b0eee22bc2fd86d301320f9c32e83ff03bd08661f683c5272d077e621855d188107462bc86470cb610843f741cf839e136c1ff882928b620ba0e7c4db025a073c0b281d1025a002c0ef855d00ae07843c48b1683c31b7410d41df9632100459d41d1839e059431580570aba2cc2097cee90daa04bc77241cf82ca29dc26d94b302ca2b640d9884e825f476409741b38b721f4c8d7871b0cf20e84383419d90060d8c56e41918e8e1a520c4c33f27be105c0c0c2190a9505ae1918cd482cb002c1e6816502d6082c0dc80a90272048415892a106460bfc0a8828f0d6e0dea0b5c181032207fc1b2416580160f3410a8211041e064409c82b106be0c8c15441518646122206fc82d1889008e35189a68017008c1a68743291e008c1a687430bde46ac092800b01bd052681d85472195049600c8023069a126c3a140d18cce1d3a065c1dd2085008e065801905ea002c1a6874301a2049433c851302a2158c89b871b03ba52442c28ce10292008c8218329036a171c51841518196006414e412581a2032c00c8125193605940a88a5882cb032c06881251936002c00c840d029327d44f5851713a104960658019001604942068405147904964ff840713e1047e2008a4681a3032c00c829d0ece144a065c11f069a1d0c26d80cb001616cc068862b0e361ddca4888af0b0a1b4c0368cb3013211c421183ff024904fe2788a508127024419f83b502ca024c03683e7227d04c62218608824b27e42ae89fa823f1cfc068c00b09b6032c06840df81be047a068c11f081a034208fc9ff020710044f940d187fe292a065c0cb01a20ffc2b5856500160d343a184010206047c59f83fb226e2c3208fc38d08be1fd2081cb3b0c562ce2065c0d10ad6136c0658d1f188d032e00584db01a215942b5856f02060d343a1811f024a1014065813128b6315c3b78c3c8263304c3158c0e824b2abc1c68ab2823f136c06885650ad615bc005840d0205032e2d98423181a0ed4065937a82072c64589845f1635034608183ff01a1045633c871b0db5034608184db00160d343a184050b721f443e3811f022a347c80d80d128b619e4772876d181d03461fa82131826314c1da81cf0196034462b82b1035e04fc2a482850d8a094208ac11f020616e43e991af080a136c1a68743189a19e4a2d8114823f1034081411596ce2a6ca598707132e194c19484f70d2d040e081800b069a1d0c59b86790e3622bc3bb86d300da1b6a081c4db001603fe2008b1681bf0ffc3b140c58562045425480df0189034619f927f000a0dda065c1650d7a1adc098802787ce01b4048913e80170d343a1800b019606cc18b802705ea085407f83f305561afc068811d023e040c1ad82d7024a06640a44125a51e067400a8051046e16142144103823e047408181990f15040e1f982ab25062d2408140d187960bd410a80ff0d7e0342081c3f305560854068811d023e048438193bb000a4c02068c23502d63522065c3cb069a1d0c191800b036600641a6874319761afc2d98103023656841258e39024a204c065802301a2140434686871eea3dcc7b484671eee101c1d68d648207040c1a680370e85040e0d9800b03c20bd41a6874319761afc1bf8103047616142bd86990a62176422484fd01660a9c95c849e82070d343a1885f00161afc1bf81b303c2347c17a8cbb1ca605ac0e8810305fe) (ReplayFast.packedGroup 6 0x8e011803f021e1c6c1ea94da804701bc11d8023019203ec0bf803f031e038c1f286ca81c700fc68d818f01c6100434285ba82ff03ec011803f00de063c0bf4157831e168496485330d7626da07dc03f0046063c68d80fb16f6038c3ad40fb804600fc06480fb00de52640638d1b01261a846008c4d062216ec3e987db0f0a46bc3d082c308220d4438240fb80de2722064c03f06ce008e064802301f6055c2748b8281f7008c03780c9020203ec0d581d1019e13a42008781187d074607d80c90a2e01bc4dd41ab804601bc06486a081f7032401184cd01f504464aa84e91585008ea4181ab0046032403781d100de0754200811083ab10044b641d192ee1dc45c441ab80462a1ca41840114fd008ea4181ab295e032403785bb0fa61d5c01194d3080227020d5d483019203ec4318ac308022aa207dc06f129d032601f80fb0356075406484e509d60aba064c1d501f616ec3e991af0eae1f440d5803f0b3e12bc11080c90e0e1c1442d85fd0a0607420eaca830357520c07d81ab03aa073c20084e5007e091c22b41d5812603ec0d581d509d61394565803f03be091c61e41dfa94e1d943c380cf0ec20c441a782c283ab30042008be8835703ec0d594af039f100455541aba95e2acca5783fb04ee065601b8aa482af01bc4b940fba90601bc4d4803f00de10042cf895501f616ec24084e50c0903ee3e980fb10b6268c2c291bc822309b45b840fb880e0fec4d740a386ca060c105406f80de4b4439c81130272028c2d8929f007e01c61ea814080df044403780fb00e208640ab94810e29055e5b785171841044607d803f071208641008aa481f7101c03783fb2902100c5db406f807e01c46d2811b022202bc2c2857b0652057c0ab806f0a4a19dc339868707aa04f437e407180e2102c07d418b8162091207dc071007e065411981d480e300fc11980712902100c1fe8c1280e306545e6403f81f600fc0e780710356062c16381df03c2260a0efc3fd188d073e07d803f2296044418a41ab831603ec01f8071229652dc16381ab00ae073c0ef868b0c91077e2ae8bbf09aa2d2a0e7c0fb007e06ac163818b0f5e26a20d5c03f01f60b1c0c594b709c603ec01f92d103721ce41b480a30b624a7c0a6818b002e06ac2ae802509ca0584a26880f0f8e15243628688831732ec01f407185f605bc14c403f839e01c401f818b03be102c0f0cb4d10c62f020efcb9118f2521c5e9403f83be03ec038803f0802311a01fd54d007d077e0388c80839f01c40e789c2831701c407d816f03be062c2748c70831701c407d816f1902062c2dd87d3235e101c3838c1b0cb22daa0efc1cf00e203ec0c585fe80e3073c038823b0aba1cf400b407180e207840e794b700ae1574103827f04a1062e8de81c10782077c2bd818b2a9e089a128c0fb0126186c2da87d3235e164c04984010cf643445ab42078a0a1574128945302e205fe203899b01c70f04aa44071a96e03ec0e7807100ad00fe1f891f9007e038c07a8139285101c6282855d02de005c12e816f2a9a4db40718139046a3cc403883d5040d05beaa6816f0372135c09c416f86ca08dc0bf803f0b0a05ba0f0c1cf03c208eea5b805683c307840e7855d0d42009414e41e1839e03eca5b85a300ae157428281e10476005c62693ad04bb05c4a29423b8b2231320f0d54d0e2219540efd1bd0382170a0e7c1df039e102ca408c4c839f03ec0e78111174a03ec08884071799077e07d83fd039e04445e681d5880e2e920e7c3c106e104466d288fb023615ec2c381bf03720534088841f003d03ee11d81d503be03ec5ba871f0672503a07dc1cf047607540ef81e10b6209740678c4707a61c7c11b91b31efa02f407d8169008a084212ec1d503be520c55641e184ba26aa0efc2f703aa0ff45e341d583aa0e7c11d41d5847616c40e781d503c2015cae587d10fa61f1c3ab947b03be0b5a0f0c23b0b62073c182823700ae06ac0f095ca860b2aac0eac23b039e015cae587d30eae0754a3d82f99976005a0eac1cf00ae572c3e991af03aa0fec11d84ed1541077e11b81ab03bd0bde65d823b84760bdc640840b178d0bde17b823b0b36311a17bc7790477073c11d9519296e024c4c78bfd0126157438e42d78126015c4c5868f16ad0a760498c00847708ec00b81cf296e0a7213bc3fd08022a3a11dd4b7039e08ec2dc87d3235e0a4413b429d84761cf2148d4b9023a070422791be84ef024ca26820284bf2acc2038a9a84072a642038a90839f073c6978203039e311c6a9914b0cd1080e0e78d53002e54640e7873902264b4409c80a3296e354c049820304ed073e10c81cf05ee32020e7c1cf002e5464a40825e84ff157439e425f8522073e057811b04be09fc0e7829d064a0b5c0af878d28f509fe12f88fb037206fca5b80210236106413f81d705f20fec61242f9ab961f4c200848a84bf008412f42778b6609dc3258aaa85ef101c61142d7a96e024c5fe429d8aba14141cb855d0126005c057811b00420c940af84e5053a101c5ef429d81262d94a4b8bfa84ff09fca5b8c4884ff024c5f4817b0a0a157414e8c3f16e609fc9f9429d8b6a1f4c61f8b730eae4fca148c2771555097e1008aca84bb452c4ce871f281e0bdc201898284a3024c4c740c187f21c6c060423b8aba015a116c3c1292908660e084c683c3)) (q (ReplayFast.packedGroup 6 0x8a034c02301d2106c04c8069162d026633380f109ee04641c186c101c501a602e802301d2106c15580990162162c0348b312a322bec1f98dcb27a501a60748099004617bc20d80690f11026602e8023083617bc04c85bb0fa605848f183f301f62bea0b0c05d0eae087c0b891af004654a4382866d1c4903a601180e90e3617cc0b0417782ee1bf20b0c0e902c2008c06e8b170046037410cc3fb07fa2b920b0c02301ba1c6c1e086d70dea1aac0b081778162162c3d5821a82c302646f585ba81d303a4029cbad00a504ae61b85631891014e0298c4c81d303a410c8b1681d308642ee40999652139c591406989fa0aac18d80b1037602640ad82ff050a01a204cc0b10376212c21f84a080bb008c02e8d23086615ec04c80e908121014206887d189a0e3c5cf40e98132008c02e817710fa2c5a04cc02300ba05dc66480ed24320cd4057816109fa13941ff8b2315f61d14598405d80460cd404c871b00ba02c42c581df09fa127c2e386150076058403e8675021a24fc09a829281bb0cd4087873925a2045c0898665037204e403482668133008c19a809900ba02c42c581df09fa0f5c0b0807d01e203a406e8069025606e41048183089a24fc2ea85d725690266011833500ba077c27e8465013101760118335015e0e0c2b083d505160174974844902162ad20c4c3b3031108b617a8732809b13dc026402180420d72106c24b0589082e1ff8232840f1c945ce412583ca04920f0c34d0e85072e0f282dc8033079400c41bd87ee18820d9c4e50b761f4c3ab91af099e216a0a6c757235e088415f8706825f1b1c15440e782f6036a011d4830045036e0e585b880cf0e8c3918336808305ec04440238046019c5b9402380ce010407380230c7615c201fc4e7025d008e0338041007e008c06d8c4701ce019c04990d110321ef431681b3186d008e01f80e700ce008c049814d0ae2139c0d98b13187210140f08c06829b019c073809321a215c440c84e70f7a572c0d98c3a825f158ca4b40e780ce010461f406787fe08ec1ff8067025e039c01183fd07f605340e486dd045a3a7c4ac414d9d3e256a033c3ff03aa008c073803f037a07240e3814d07fa0fec0338ae482cb0b34868412f8082008c3df40db831e3554993805101b61cbc1ac829681cf0ffc106802302ca039c74f896281cf04bc049803f040e01040c78229264e0f64073832919aa1ecc04c420787fe008c599802301262bec13f8b3082cb0104128412f825e008c02083ff08023a7c597412f82ca0ffc020802312c2259c203895b07fa15c44ac812f1c62257a0b2c165007e008c0f0878882cb0ffc01180410126059459995cb16760ff4203820715d907861e0838a82cb1f4c8d790d10e0a18f457c404183c22dcc14e8897007e01040f0816500ae082c124824d120e30da126c4811349082e105805680830a740f0803f0046024c3e991af0082093417384090b5a024c0e98be9289a2eca126caf7289a1c149058b188083059402b80410126078414e87d3235e00fc20485a3049a516c5d8424d880a10245f48b9f0e0a09fc3558c0d031e1ee40e94041807e0a743e991af03c2008c0498af704fe1c1458c86ab0d5e063c124871b0a6e2c4c689856322aa40bc1268040853b078401182c68417572c62341e187fe008c1fd840116120ff459b945b15d505962e0803f807e059416b403f804600fc049820b024e49a40f0829d07f21bfc38d945b115e378caab83eb26160bc414c41e1804600fc10592692abe024c0d392b702ca07840d589a916e6311c06795048417082c0b2879902fe0a760b2882504150976629951917d908ce206881e8417059412e409987060bf404c41e182ca2aaa0eac0af2aa905961ff8165007e008c093802315be05940f0803f0046557c95b86f112c505961ff802303c207543a9802315be008c105945b07f605942b88b068417008c119816582ca0fec59188491611075610681e10416075207dc40101f506ee0dd851c84170fec01184f7012654641038247015e0e0c228945925d22c14689847c840f114458541d1a89a2a8a0bfc71b09ee0ca42e54099867605fca4f403f8132074401f81d100460ffc4108b28807f18ec2dd87d30eae00fa0e8c09903a22aac4d4829d035507461ff81e10416008c0e883fb02fa2c220e8c20703a107861ff81e084170264049820b155626a45f4829d96e652bc27284572a32091c623420b87fe008c3374099855e02643cc82c3053a082a16bc83d187d0b1e4128b168587026441282af80462c5c04cc3ff041a082c04c829d8652335415982998cf2074c38d85850af6181ca658694813314e404c83ff0046078456f823302ca145c59042338b761f4c3ab94d308022cba04cc09907fe08360118752813313dc1198099004617720c5c40118cd026610583ff09ee008c0f0820d0eae1f4c0c5809916660fec1808b088133120404c420d865200aa0e2c3c1038a083212ec023162d09460118b288477008c56f41b3816206cc2c5420b8416311c1058aab012654645f4420b87fe082a119c3290ba1089e1fe82e90f1e2b92105c02303a2008c0f08207aa322cc20f0c02314ed077e058857283ab008c0e8c09315f506ae0498be882ff1fdca2c40fbaa322cea071c0af0676056a064d47b188d01be1e0956d073a007a01fc333187d) (q (ReplayFast.packedGroup 6 0x26638d8099293603c204cc71b00ba07940b2829f03b101a61ff83fd14d9017602e816501320e7ca79829f00d2291c1fd8a3881330174011810f29e632ec406808280bb017404c804d00d21edc52e40998e36017404c81770bde0ffc0c34099804617bc1ff849303a605f410c406b8c8a258a02ec16500ba059438d81d90bde008c521400d81320084077817300d205fc035800d05d101ae035824301de0264010817303d101ae0778099009a00840b9817f043601aa04cc0cd01de06a465d839f29e6015c04c83ab115a0fec1fe87db168606541274099819a0e7c02b80ef03c2043ca79871b04fe026452d80fb00ee198c22094df04c2392c1378374835303340f080ef0352043c332953301f732ec0b283fd01f506a624980cd01de09fc65d94f30cd1033638d820301de08b410d821d035201dc066805704d2061a0d4c023003227d474f81a8845b080c07791a50bde006410d83fb07fa2b940be89ec843b258c10dc3ff01dd080e44b805701de09fc0f4c3ff1661074e2f7827f07fe0ff457640ef81de00840e981e9001b1b542d682130dfe141c8e88553094e12a4040800d0c5e1c620f4c16501de210402e41d381de03c60b28069189103be07785b103a603bc0b285b1071e03c20f0c5b1069a1bfc011852f050503be0b280ef02ca073e093871b039d076609381cf850226a20d4c02313d506563d0841c830f008c4fb417785be11d20b2c7232a7d0586005893082bb0eac3a0835682b7094c2ec86fa82b315941a38906826f0f4437e86fb27261aec09b8091035101de2788245087211cc24c807701ea48ec39094e682af529ca3d8b90829b0e54ab8412f8b4230ba08cc32b2ad503fea41829e81e3302c2018bb081df516c3ba40e9863a479a036c3d50aee17bc45786790cfa1b6c2ef83230d9a01b490485d10a0202d409740e3878244c2060c64d0b2d02fe2b289e080fb48c4796807d0469026622a898480cb0efc37d404782ae5262015c04d14b5009601285650b721f4c8d7802b004213dc04c402b804a01a4015812500420194a33804715ee10345f64065804a01a401585650b721f4c8d787570fa21dac092802109ee14f402380bf17da2a64580833d0e5209ac11087050e0e08c42f98c05018e1aac329810716ca08740ad82c100c902fe0128069005615942dc87d3235e1d5c092802109ee101c2068af714de2bd419e872904d60884382870708d22bf4355865315aa08746b782c11a264492023c12507fe190a015c069002e354c0108069002e00942b285b90fa61d5c08d832909ee00ac012856500d2008400b8045008e024c2dc87d1103a046c54c842504050196689806480d300942b2802109ee01a42dc87d3235e0266383865301d101a601280a7004214f40609467013202fc0718c4d069a0ffc034878281c717742fc40bf8a7a009405380c101320084a33840d01fd026601084f7009a011404c87a3017d030601285650b721f4c8d787070ca6008427b80c101121ca42a240898bd602242f5840d080229ca060c0250aca030439490f0818300942f580c101c62acc1fd819481c700942f581ce8183073c13b8ab2817f0084a3384f7009a311c04ccc9d01de061a044c7911565009643e804d00160094513406b87fa27b2012c04d004a290a034c0f9065209e41df82a10dc2344c41c4025804a0ffc05f404782360ca427b82ab01e2160c43282fe807f394c1c982b6804b008427b803f00490116194811b0bc50096026800b004213dc29e80471aa60ca408d8da502be0574259857b0b0e011406380f10afe0094ab38065029a49d43ce82bd06d61cd42084047809a002c0238069066a0302034c021008e013400584f70232030202ec04d1485011e02680e2807f008446383d9193a05c4077853d009a022401f939f046a05643ac8047027500fe1728a5a804b27a420389d8804321f4026801914860ffc43e804d003227dc04c80251b4a15ec6918d5302360ca4010803e804b013400c805d01320bd40b0822d004a01a413f8a44804b013400c816101320094035836a804b009404c4161809a00643d44099809a00644fb8099003201340b2817703d205841fd8a0313b2145c5194177809a00645308407006e28d20b2c04d003208fc5218019080229820b0ca41140a145c4ed40fb8032284c1fd94f31421026602680fb0131046638d83bb021d03ee00c837c81c7038c43383fd1495038e3d38a12817f01344fb4025809a006417a8a5d009a006402e80bf009a0064529804d0032038c0128a191412296c52183db0a0a12dc0b240e3809a00643b34025804a525c50540bf809a00641f081710112296a01fc04d003200fc52c80b1880e28ca01fc04d00320bd42bf80bf14ba00fc05840bf89fa4652058ca31080e294204cc019143101a62d086ff25a201ac39c85b11ca6045c3e78313017e32ba02ec1e1002e27ba026d4810053008c01480990bde03ec626402980d20174011804d09e600a2026c069009a0172034c02300d208bc02e80f10cce13dc921838301c612a44a5405d80ba026407d8c4d07aa02c207dc40d00d1017604c805d0f3e03ec61b8c4703b207845f440fb80ba02643cf85bb0fa646bc3ab80230e0a1c1c10f82210d56194c0b880c70a6e19b467c40e98e361512058c71b02ed0136026802281330ffc034c069065a) (ReplayFast.packedGroup 6 0x22240448040808b01340354041807a00a402080450042167c026800d004a29a426485b8808300a401e8041008b52c4a004041809a00340738a66807b0114063803d008216e43e987572802039402e800d080e15fca53893281cb16e43e9875728020034200836a80d700144f04041808a00f401fc005040100f601e8045018e00140068041081e01ac02e803f00ae0bd4283876f0b3e216c3e985bd14c21c040e9406b818e001400b800d13d22a944aa81cb074e01ac02b80778e5204da035c00d0396001445681b10fa61f540ac91af02522aec3828df303f5010601e8045018e003407280ef0926015c03b82f50a0e1c2c020859f10b61d843ce806b141d03be00685eb147a0fec52540e5800a00340788ab2818f031c2dc87d329c20f5485840c9801a15044d740c7802e008c2f680c7000a0034200825e818f008c0028017001a2a941fd85ed04bd01760b18016808b017402240a38eba005a02ec60f002d0116022805d014610042dc87d30eae500452140a3808a0226200812480bb01740228401007a01141e08017000a103453981c1010313140514045808a0204044849300ae01dca5d83ff01dd022600b800d0bd6292c1ff803713fd0206022805d8b721f4c1e094e121610116002800d156601144f4805d010252ec097805680bb00340028017092600dc0444045802e008c13c86a9198a020c33983c6808300342a0403f801a17ac4a094b3141d00a60028028807b005c01f803d0b721f4c3ab804128020884a3d8407018e28dc01184130ca610045d08c0c8083001401e85b90fa646bc01f840703a100f601f800d02ae00f4022805d0ed2206c3488186807b055c00681d902ee00f412e403f800a005c02085b90fa61d5c07294010442087ca3d80c7007e003c20994a70ca610045058ba1047100fe020803f080216e43e98757019203960208005002e100439e860f1559026610a82ab07de2e841f580f701ca0d14090869f003d010600b800d02ae02640ec8177008209741ff8037167502660ab800d008a01743b4881b0132061e00686f682ef055c00b802302c70c641f784bf0b71055e002800d159e090c13f81d913d104960028aaa81e300140068510807b0fec01e4081801a1e42022c00d0bd6011203bc005001a2acc4d794b316f5017624981d9001a50040ab8940808b0104533403f802e0ee4011403d800a00345528041185900160028401007d001601e8005024a058a01ec03f0802005c006800503960174040804501e203e401f8213025e015c28385af00ee001ca6491d100d6129c3ce8453235e00f2097c017115a1f6c3d0803700d5017601f840100b903c6002803f0802073a04cc243190101a6006824316750176034805c81030474a6c406b87f6049400686df134501a61ff803f807e01a400b806b080e00dc605406b844601a201ec081007a1c12034c06b007f1cec00b4005800a00fc3da8017000a1cec521403f807e100400b8069064e12e2034c005148500fe078800582ee061c2008017004614bc01f80990a5e0aac1fb821300d22bdc0c683b31f82001493f403f802e008c297803f013317b40069562807f0d340118017063a14bc15583f703b201a404c818f025e06ec01f8602830f00340bb8017004614bc59b4177881a0ffc0bb4149855614fc048814882ef008c00b800d02ee01a462641778046005c2f6800d080a304a0a4c31d055614fc0748287108e025c16c40698632109a01fd3e30389005e0068069002e05240c381cb007e04b40f085eb2802015c3ab87d3048617dc0bb81e2807f00fc3949473032907860f082f3007d078e0a48bc683b3008c0268492830f00fc0a48187143100fe01f840103b107860a48a8c83b305245d841958292260201fc03f0293102c0a4403d8d5600f20c4cc4915561dbc61b414980d2005c00681950396090c0a4812d0312076402b81a9005250043b787570fa607820c4c2f3031107862fb8c6683a700340e581e512aa17aca0081550eae1dbc3e9889b137105260e98069002e0654121800d039607941a68c810b3e0784014817523d61aac0a484b5279107860348017032a074c0ecc00d0bd62b2a0e9c00d032a072c0c494671391073e12181a9801a32020cac0f1004650640c4c3fd00d5061ea0c802282fb0034010817d135d0606006802113d22964136894082fb00340108ab32afe31142e6822082ef1dbc5dc41658ade2ad20b1c00d180105260068c8481f70134078c00d14c101ae0068c4c80d301a40358aea81df00344b389ff1602072ca0082430bd61d5c59d8b3f0fa61dbc2fb8b26819b27cc2f58af680d7102c035409995ee09fc58c406b80ba01a6204840d007d01760068b36807f00345e640299596003600682f9007e024c0b2800b0052124c02c83f30dfe01a433c91f502c6372c155831d01d20174333865f2862123495c862703c6095431a868d0002052442e806a80d3003439283fd02ca00fc0058029039d00fe00682f9001a00fc1ff8afa80bb0fcc1d9818103120cfc7e093df04c500fe006816517d1003638d805d003200340bf862b0619003602e80190e360794006834d02ca1bfc0348215195e0e7ca79829f130a4b4433885f3007d01a604c805d00d217ac1ff83fb044d01a6006806901331c6c02e801903ca059404c817f0c5632eca2d833100ad)))) (q (q (ReplayFast.packedGroup 6 0x10bc1074023800a264ca2f89ca8017002c0269477203a018c1e68023031a084496e815080c70f341a188b480170134a3b8fef01c2002a026c04d11ea008c29e872700c601ac036c32307aa53c4a7693930bcd01ae031804d0e4e008c1e0832304f253b4a784063809a008c2ef806280b316ac251404d8046164c002804d001a008c02c806b02de3ad2035c00500d60ffc0368077080231f203bc0051d3e2db42038b9480db32ec015406b800a14bc2f783ff1682101c5874059800a013401189a1080e01a44e7404d8046013407c8058809b008c0068019009a00140228e9f18e9013610983f7055614fc02640698e3601b202cc5a307820c8c2ef8e1d04f2534407a82a10dc2113c68994d901861382026c6a904f2020c0484023804601348e28b9b009a016402ec72b2a7d0166026802307fa47145f4404d800a008c01f831f0031011e002831e807f00145ff4023804622040028bcb07fa00fa022c005171901060028c1f290e2db201fc0050a4e312a01ec005184d009e23380948047008c01388f50bb9009e013802b800a2cd2014c32f0b9d009e1ff8023869a14f4013802307e2346c252872d1e1e0f4c0ad4023804e1c9c960886b0b92161427a804709ea147c3cc812712ba2c4c58a8b190342008a013d4f90019009600281091795008e216855f1fe900860028bca803300144e34017800a321a006c0051895002e1e682570bca0cbca08874a800b003410a80170032024c15584d3000a0c74005804d07e63a3c6e58091060602ec73f400d8032002c04980170b2a0034010831d004600942009562804b103401040238032024c98280168043006400b80930556034401480190126002c00b804d07e6003418e91e30fa61a842dd4019803221f401340198032005c0068021064e009401e802b0396008ca578ec70ca6148c394921080470084207802300820554012802b04d600340e5803d007e00645af859f0ede2d6426485f680830094015803d007e00642b2871c8057008c015403f8042008c00c84930082017401f855d0ac605845148a2304da031c5124041800a006401080170046003454c89d703961034203866714de2a444498098804300840208401008901060108401092601040108017004600642068407019a00dc5ec4045803206aa020c021003200142008a928047005c01185ed004f00842008026807f124c2b2805c807b00644c7402b8032289a013c01917d100960028019152d00860068c010033005c01e80190042009c19484f70056167c0c28041007e15bca00817508021da48f5881b0d561c1c32980250a0e103429a853100aa07349518b12804b0094631403f807e1034026801710f627da01fc025007d010600c8021004e00f40158185001a1fb407d402b804e546401e802b0ade3184015802700821004a00876910361c1c3298017003254641948c470e521852020c027005650043b4881b0e0e194c01e80192a32005c1948041001a1b9c30a872918a60ffc1fd806910fe30b2020c025009a00342d98a630262500463484010ed2108c40d8729069500ae013951900560062013c03d0032009c2b28029000a005c072887b081a29da013c045003300f4002801700b2010400c802700d6022402b809f0b3e22843e985bb09d6100403b8188813f546400b8a5b0ade500420087691082206c19387290e0e194c9088c60811354642b2856314b6031c526406b804e00f402c80410032546400b806b00ae24ec2b7940108021d5c3b487d3103616ec38384e50ca626cc3b789ab064e4a8a035c53d0aca24dc063893c804f00640208059007a001406d808900ae009c0b28007000a27742b484eb13c616ec206859f0a0e1f4c4e891af042a16bc38291d10d56129c44e82ca804f005c278806b0ad6027c21c944729561aec35a80270279027e0028ac48113001405f40198082016400280190112027c13680a3041a204a051c0190802290423480b0813f01640208089003224e428b892d080e24cc23484011269022600c80051252277c43189d3080e10044ec846913b5010602c803d001a010401495190112015c0d4876f0fe1022600685650ac6110c09f843c80b3008c02c83d301450166044809f0192008c02c8401007a037c063812a81bf1ae40ec40c98046005c2f6809f0802005c01e8089019209b40ec8563001a30d471880de8193008c00b85ed0e6e027e04f8089007a07642b1800d0192319c063c59f018d032601e81d90aba06a2063c4390366091a04fc089007a07642b18023000a005c006809f04da317c06385ed02f9031e1368017001a38c40eb409f8046005c2f6800d002e00140be83ff12ce00dc0644089807a07642b18089018e008c02c8005002e027c55a40c7804601640028600813f10e418e824509e2027c3a6810d0931022601e8023002e17b40ec85630112031a06dc005129d031e0028017001a2aec08885bb0fa646bc38286ab2b722acc1fd8e31154901060028019030100fe0268a5c807b005c01e80c701b6010401f85b90fa61d5ca008407009a27c4012887b147100fe02080c7007d03960028ac681b71034063803d00420134002800d01ca039c06d85b902ea1f4c53380250b3e228453440e5801a101455240c7807a010406385b91112005c3e98757081a50040268103004a21fc08f40c7807a) (ReplayFast.packedGroup 6 0x13e420383fb0175028e16d8259033e4b0ca968234812706ac78c40819e8e3d240cd8f3e8003174c000806d830e0032000c00d000204b4023806880030004041400b8016015a028c05109964a3a02cc0e501f5000600080b5015201b402c85ab05da4e9c0c98155088d01f6223819280db016400081c3016a1c9c0e5400187aa016400083090e4e153c10740598612505c000812d009a0f5402c94f30b7e043a030c30f001901660bb8001800252dc02c9407061202a421b872707aa01849be403399760a440984001825a011c1849417011232eca5b82150522177c1ea8001236608d442f85850af616240dc920926fa00cc06883f909f60fac1588139015205041fd80cc8067217c2ef856124361b4434386730ca207fc05a81930dc6111a000c3d5052252dc096830900ae32ec08e8001055615840718139041e020404980b50bb2075a000c3d50612505c148812d008e0224a5b8057197603441fc806d01b600cc00086f90d921aac06491b9014500ce1ea8291197652dc2ec86eb06a600cca67820f010202d403e81d78896064a019c11d07aa085409c8393245200ca0eac5d508c1074e78b90b103de40da0e8c6730cee0a4a060d2d1020a261439c80fd0181073639893f48327073486790e7032643020e7d0f1219206ac87d41cd839a066c0d590ba839b43340ca90be83974fd40e4c57d0e624f9448741c58b4e1554359857d0b8906fe2cc9520837745dc8be819322fd06ce8ba819b22e506c62338434821b119c086405d890a01720d6c48700b906ae241805c8353159c02e41a58abe01720d0c47b00b9067623c805c833711dc02e419788de01720cac46d00b9064e235805c831f123c02e40e3a45a038a0a3c71b028d05b615583ae82b34d2c0ac4151891e0542027c32f009d0226096808881fb15340b640d98e3e036200ec01d0b01037e07e80de831b15b402e418b8d9e1432049c09312250236046805c808301040814149825a04f494d809b251d04ee104813a82374e9c0a440e3a5724d1c17f40df81be0e94071411190fa4fc428d811b0e7204c408880ba8217042c02e407b80f652d20c4c1a32025018ea8e952680bb062402e8062831330dc0c5806303120f748e0418980c610dc0c5417b833a215c4b0413b82de04f206ec13b01ba038c0bd80f6830f0c3c01041858892578422340b1824a1c6c20680b0830714ecac2820e83030e04171846704f23dcc7b2861f04e646dc3f093c125b23d8c6898f6a808f011c00c417d852a42520afc0250055045e0968e9b20a238d2061c12d0185039620280e681b7038418880e481a303ec18880da81871f6406180d0816713f405983e302be1a6c34e811b022e1344309414d829a0faa09fcff9027704fc01f401f82760e6400f4111880e03ea069c1ad08c1033e916922e818f4fbc0d140c3818e044406a80c2818f034c06780c680ab0b543f980552b7503f61d483ab01f905de0bb80bf081602ea0bbc40107fa02c2078c207061e0382066c0e1019a5464078402d8c725494016417183f240f20b7c58f02de079c0fa903c82df3c7c0f58f0a82cb04bc05f840901cd058e283850f034905860a7873882b70f2c37d4159ab0e13020abc14b1f7505562d582ce8287033c0a1415183f204320a4cd17054d051e36686b70de90016002904c827f0014566413d800a0b1209bc005167904c60028c32825f001475a412b800a3a5a094c00516a104960028af0823f001463a4111800a26fa086c0050ae904260028c88820700145d540fd800a2f8207dc005182103de0028a6481eb001461540f1800a3142077c00517a103ae0028afe81cf001458e40e5800a2d8a071c005145503860028bea81bf001451d40dd800a279a06dc00516d903460028b86819b001455840c9800a2b42063c0051581030e0028952817f00145da40bd800a297a05dc00518b102c60028bd6814700145ca40918796373a001c31700061aa46628673078e013e33295368007000c30883bf01da0c5c11e807b2511000e11e831704f2000c16986ad017a051ca854003847a02f418b86a90556000c16c8043009e024407e8f411095000e32986650006052204ec2ad070d026e096802300160f242f2818d00ae0d04a3b85a901c202743014095801a026c051809481570ffc01540a3a82a001404f94dd0055027e38d80e28137025438d80dd032d0256a0a8095007e02bca2c838325720f5c8ad810b000a2ae4a8c8c6a812b505419d8094813300145644095800a55cc41a8193030607540578095037e0da40754095800a20d40c1819306d210040ef8c6f015e0754a2c8f2d0135024e2a1819b000102260058057082a0014625800b00ae1054044871b0016015c04483d50aed02260058057296e020e002957280ef18649b2404d809a01be0028b7880c70014632404d800a26b44ba830b130d008e005805700460f4c31485ed09b252dc319801f024e076a011c00b00ae1054005805700c616a41fb8023026a214c070804c80470f54005805700c616a403782ab07ee08a4314807701c207c4112873102e207fc011831d10a654ec749868d04a5008e0028993135a26841d2802280ef0d6400f80ab0ab2083c22d846080df16a41fb86dd039201bc39880e1045501ae002924a80c7002c02b94b70b52049c0ed804d87aa002c02b83590c52)) (q (ReplayFast.packedGroup 6 0x13c22481ce804f000c97484ff0676009c0a780d3067617a4010402780064ba427f833b054e0f4401492cf198a009a014c00325d20e1419d82a707a213fc013c71b02ed008e8e28022802b4ec4120400b82ea00fa002c015000a002c013802f008e01a40b24027804e002c00a802d01ce0c8c20480be804f002c00280150002000c00c85d1024e057c0068fc7061e0322005c3390e464fdc99983f1092200c2000c027000a006444b80150e36002c00080290dae0192014c13700f1002e00a8005008e009c44b8057005200b4005809907fe2cc441d80ea805b00540028047112e015c05e83ff166203ac358954102f205743e24029804e001400c80150052516c093815f1fe20ce40064029802a01640138897000a015c00a8339005600f40da905709220772013c897000a015c00a8053034a2cc407b809f080a03d2002c8970e12001401d84f7000600a4ace802700a601040164027912e0cec013803b09ee000c38d8067000a00a4ace8051015e018a033c45d27120642031c0050e36225c00a9137026e07748314053831a06a40844041867602bc08d810a80770cec01d871b0d3900ee01d9137000900ee01480050676051c38d85d10d3600eca9e826480530f2c002c02907860054020945b0009010601483c3002a059438d833b112e19e408a817f115e171cac39403032500a644b801500521c8c9f680dd03460f440204029912e00540178095026e077401480bc8083036409b81dd00ce3fea013c0150bde512401381648053068c09f402784ea00ba00ac015053e010400a8019008e022401785b10dfe1c6c65d810f130a07f48ab804f00510056088871b130a4b4414480150706009a00ac73902261c6c4c292d101fa041433885b1042a1bfc029871b03ca225c0b9898525a2022c082867502220cec2d8810f071e130c00a80b300f9014e31f80c4808303fc31f82f30e4616c410a86ff0b4a030200dc58d0a5a1754020801b245d014679590c9032e435a020c5d7088212b201bcf1f03363c6a01acf2101263c7a019d0c921e20174795402fa8b600ba018c0dd031100bea798005800a0032016c02714c100a610a83f90299009e05e93350279007e0dd81b3032a06ac8bd40098a02000e27c94f9001a000c27e84f909e20ffc004802b019a006493b94f307f60102004c4f929f2003438d80cc800753e427e84f9008e007c1fb802700120cbc27c84fd00060aac308802d037a479c17f8687005100b627c803709e204f405390948007007c00184f1004e04f4004832f006e13f427c90a90d0e1a34016803f0c6e0032016d09f214217d485182b90c324ce43f187e724661f848db923701e60fdc09e91570af6468c01682c920ce01ec2958497006a3c52016cdb9042e0b640f980a11e2a42740a881ef212a40d4146816920fa17a43e5401f800613c40138009065e00dc27e84f900c642a484f90010d0e1a3406e90a32142145430c85f526721f8c900801f1f3e05da00fc4f109fa547401b82ab243617c4028802f0362425a001c4f1004e04f4004832f006e13e427e801f005a42a4343868d05b6028c00180e9014e0a3484a402d804e007c0048037065e42a40f8868d0af6168435392a5046d007e2788027027a0024197803709f213f40188497092a02b4050801f0d0e014c81281f72305007e027832f006601b434682db051e0a6c00f82b5010a00b2036d185204a460c8c3807722f100ce0368087027a0cbc00c84e5014e00cc04b829505360b6c006868d028a041c2ed4097a04245b48b5916900ee45ba036c13d065e000c053805302fa03a2029c32f0d061a1c16d829b22e100c619784f1004e04f401884f9007a0fec0064033825602fa018c037077e14a2013c02700620f5405a832f054e405427c8009195e014c019800c806302d400483bd0382083a013c32f006e009c34390a8804f13e427e8019016a026c004832f09e2045c923951d07aa54c42b092b9013a24640c14009865e00dc27e84f9003213c403680470012009c0f2809b016a38d484f8f812a3a1f9c1f28561246642740d385150219009e11e804705560cbc09e80a7215242543438306801313f427c8047006e0cbc03684f124d2002404b90a90d0e1aa2004c4fd2abe0cbc01b84f9003213c40f280b502923c547b390a9213e00c400486870d1a009c85190a10e9218642fa87e92671025e09e9437014e42a481a9095026e1acc24a8096805300a42b080da812f04f4a1b8f15206a07bc84e4029855604846628f410052025c31240a781be03ec1d380e080f7427c84b86ed1f0101b600c812702be3f1a01bc4fd09f213c403680e5006e53d403d8019008e1aa408080c3030101ee9158176806f039401b8309097101861db827929dd00de27e84f909e20394023806d00320c24000803700c21aa4a3594a507b20ac40b6955f02461ecc2d0860b0449018600c812702be3f6c03080b0806f13f427c84f101ca011c00c8001027a0c24a5d8057006e03c4026800d061e0fdc05380ef0b424a5c1df822b00f6180a072c4fd09f2006400094f901b7034414f80db01c70ffc00640db825e039a068c00d019b100400b40bb880600f2036c64f09fa13e4278806d017503261ff812480db00640368019001a0c440018044817713e401e84fd09f2006405d806c815702ac00640bb8cf2) (q (ReplayFast.packedGroup 6 0x9409e8007011a021c002802900620134007813b00260044231902d035a409a009c18f20150046014902d0de6068499e9028801b0004014803e800f000c0048005001a001c191871300760002003c003004a000410a800d0d26001c0088032801b0094001800d00264e9c17080348027000c0048025000a003402b8001004e004c01580290041004e09e81a9002a3c7a006c001004e0094001802900620034009801580ea064a009c00d0006004a006c0290002009c01880030032003400a870f0d2a4cf40ad9552802b00040138236801b0004013800304e10006a7c8003001a00d400083230006003400480250cda04f430682a300ce00dc873805d1e4100360008009000a000c1cd832301a6005400d802d002e007405b8073001900760008009000a000c1cd8323002a006c069802d002e244496a800d801a00e200bc0010012001400183230736034c00b82e3004a04f402b81a9035e007405b8883009212ec7af904f10de418200ec1a900b601cc82d905d1ad2418200dc009000a000c0148043004a035c03a804b005e112436d86bb0036074200bc009004a04f40018005003e012c01780b700ae01cc0d488cc802b00240028003005200041cd832301a6010c012813d002e005400f8075009600bc22480b700ae1aec03981a90f76006e37e83bf0bb1005e0048005000600a4000839b0646034c01284ef032619b406b86db05b6006a00ac0050006000400a8b1712c60c4456f4015803a002400b83f70796095c6698014802300440404001a9f2000458b866f00022c5c1fd80411611000600094f9041500be0318074805b01947e540198bc20b440c54009805e0024014802d07aa1bec37e940300aa0062016c3d50052017c01286fd005a012ca19402d80124e9c0c94009805a00a4018802900a600bc004846329e100260228029005e00f4004820e807b011400c8029005e071c01e404780521bec04580190cda0a941548323051100f6917933d0bc2175437d83cd0d8500261e6802d008e00c4030805904121b64004401b804a05ec01e4013806e3c82008c2e1005a006c0288013002248bc1c885d5088a10c4027401b80363efa033d2e908c20a8a032cfcd032a3f4202ec1f9033a07d40f7818f231240ac693905e806b00d402e818f035a42fa02ed0e700ba430201bc037031e06848664063805a00ac30e4055836e0842022c02d008a018c05a80a90892111c0ea805480c70f5405a802900c61bec2a8819280bf00a4011405580be141c0ff8054801b0724006406383960032030c1c50019017eae1800c80b307340064055837e0032029c05f001901460c2800c809f0154006404d818e0032023c86b001900e601c800c808b0bb40064043886e0032020c3dd001900fe46f800c807b0814006403ba6620032018d3ef001900be960800c805b169c006402b8b320032014c7270019009e2d5800c804b13d400640238b920032010c5c5001900762ce800c802f0fdc00b801d001a1c9c09a86cf0086023a00ec00d002e008413d82790d4a50ac01183f702ce16748d1800d0b4e48740134017801a00840b382792856008c0ee80f9027a00740de8016803b003413c843704fa0a5400e4021801a4ac400684f900420092013c1630aad009618b83f70556469432b800d082a0bbc00c4021862e00341fb942b0556059c2ce822b29520bfa00ec00d0e4e4df200cc49d0215005e0058016801b53e4006806b015632ec06840179e1604cc0e9400b810e074c0f68170801355d491740018006002c21b8001000a002400b83270e4651941ec8018802f002c21b800d001610dc00b83fb0079006632e8298802f516c005c00b07fe1e62005c00b079e225c00584f5027a001402b81af000606a41178017097640f200bc00b09ea000c15d807d10c2002e002800b002e0064010804c80330064391801707e20094a3784050205006600b8005003a002a00bc0e32892005a005c3ff001612f4006400b800a00642728099001a51240054025823202ea010d1a50011007600c830900de0fc49994017800a00642728099001653e4037400b804a050c2048128800b13fc005800d000a13fc035400b89fe002c022802709fe008400e8659002e1c8c1e18099005603542d8810523661a0c0ab4017880e005a013c405004313fca7a803c803b13fc27b811e800b13fc002887d001a0444041400589fe0cec33c800500c200ba002c4f70676007415984ff00161c6c33c80050e2e1a542c2857b2b15007619d8679000650c4067852509fe00140b5814f02221c6caae8071026e0774785903f034240e2005c00b0d0e51cc27b8003003a02bca2c83830cda4ba4085401d80161a1c27f833b003a225c33c802f0042043c0b0825a804304dc065401d89fe0342005c4ff0006009c0058153009e13dc05284490572053c90d833b025a007484c90cf1eda434c7e682eb0172209c841828f20d900760108195212e431400e8fca804343d47e8909f003b0bac010400b8676024401384f7000613fc016813d021619b401482a3077e00c404c801d0ca6002a00ec33b05b6052c405921b0baa487c00e807f02dd002e005851880630cec0ac80ed0332013c224402da8b219b40854029800619b415440278052009c00192e906760a8c19d86950006360c0194029804e13dc0018153014a) (ReplayFast.packedGroup 1 0x290046000c01280070002002409e80870796011c00540018002009c00680030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35813 : (runProg 6 (evenMask 217) (s35813,get4 s35813 0) p35813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h31 h39 h46 h47 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3850,(R (R Z7190 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z594,Z4952,Z594,Z594⟩,⟨(R u31 (R u29 Z1557 29) 31),(R (R Z5631 u39 39) u103 103),(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u49 Z2529 49),(R Z6380 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z129 65),Z4186,(R (R Z7413 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z971 84),Z5093,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,(R (R Z5822 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u120 Z2868 120),Z6540,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z297,(R (R Z4560 u39 39) u103 103),(R (R Z7481 u16 16) u80 80),Z297⟩,⟨(R Z1196 u95 95),Z5246,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2078 u103 103),Z6084,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z488,(R (R Z4818 u39 39) u103 103),(R Z7671 u108 108),Z488⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,Z6948,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3943 u39 39) u103 103),Z7227,(R u65 Z27 65)⟩,⟨(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),Z4980,(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6418,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4315,(R (R Z7429 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R Z5130 u39 39) u103 103),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5976,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2921 113),Z6572,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z347,Z4670,(R Z7506 u116 116),Z347⟩,⟨(R u84 Z1233 84),Z5268,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2157 u46 46),Z6120,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u120 Z3298 120),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z507,Z4844,Z507,Z507⟩,⟨(R Z1412 u95 95),Z5522,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2362 109),(R Z6272 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3619,(R Z6975 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4018 u39 39) u103 103),(R (R Z7305 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6456,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4386,(R (R (R Z7447 u16 16) u80 80) u116 116),(R u65 Z232 65)⟩,⟨Z1114,Z5160,Z1114,Z1114⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨Z2992,(R Z6608 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z372,Z4750,(R Z7530 u64 64),Z372⟩,⟨(R u93 Z1286 93),Z5306,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6156,Z2198,Z2198⟩,⟨Z3339,(R Z6856 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z544,Z4875,Z544,Z544⟩,⟨(R u124 Z1449 124),Z5552,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2475,(R (R Z6312 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3708,Z7054,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,(R (R Z7377 u108 108) u116 116),(R u1 Z91 1)⟩,⟨(R u84 Z925 84),(R (R Z5035 u39 39) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1814 u103 103),(R (R Z5761 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2770,Z6488,Z2770,Z2770⟩⟩,⟨⟨Z281,Z4466,(R (R Z7465 u16 16) u80 80),Z281⟩,⟨Z1147,Z5217,Z1147,Z1147⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨Z3038,(R Z6658 u116 116),Z3038,Z3038⟩⟩,⟨⟨(R Z405 u80 80),Z4775,(R Z7560 u64 64),(R Z405 u80 80)⟩,⟨Z1342,Z5437,Z1342,Z1342⟩,⟨Z2246,Z6198,Z2246,Z2246⟩,⟨Z3452,(R Z6931 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z563,(R (R Z4913 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1494 93),Z5593,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3793,Z7085,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4958 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u31 (R u29 Z1567 29) 31),Z5654,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2553 113),Z6388,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z146,Z4202,(R (R (R Z7417 u16 16) u80 80) u116 116),Z146⟩,⟨Z988,Z5104,Z988,Z988⟩,⟨Z1835,Z5838,Z1835,Z1835⟩,⟨(R u120 Z2875 120),(R Z6548 u116 116),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z308,(R (R Z4590 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z308⟩,⟨Z1201,(R (R Z5250 u39 39) u103 103),Z1201,Z1201⟩,⟨(R u109 Z2115 109),Z6092,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3211,Z6752,Z3211,Z3211⟩⟩,⟨⟨Z495,Z4825,(R Z7699 u116 116),Z495⟩,⟨(R u31 Z1378 31),Z5480,(R u31 Z1378 31),(R u31 Z1378 31)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3545,(R Z6953 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3976,(R Z7258 u108 108),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4984,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5686 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6426 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4330,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u84 Z181 84)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5139,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u109 Z1906 109),Z5984,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R Z6580 u116 116),Z2942,Z2942⟩⟩,⟨⟨(R Z351 u103 103),Z4733,Z7513,(R Z351 u103 103)⟩,⟨(R u120 Z1237 120),(R (R Z5277 u39 39) u103 103),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z511,(R (R Z4851 u39 39) u103 103),Z511,Z511⟩,⟨Z1419,Z5526,Z1419,Z1419⟩,⟨(R u109 Z2411 109),Z6284,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3635,(R Z6994 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,Z7309,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5007,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R (R Z5726 u39 39) u103 103),Z1761,Z1761⟩,⟨(R (R Z2705 u21 21) u61 61),Z6464,(R (R Z2705 u21 21) u61 61),(R (R Z2705 u21 21) u61 61)⟩⟩,⟨⟨Z249,Z4402,(R (R (R Z7452 u16 16) u64 64) u80 80),Z249⟩,⟨Z1127,(R (R Z5167 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1962,Z6018,Z1962,Z1962⟩,⟨Z3018,Z6616,Z3018,Z3018⟩⟩,⟨⟨Z382,Z4757,Z7536,Z382⟩,⟨(R u93 Z1299 93),Z5422,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u47 47),Z6170,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3357,(R (R Z6873 u64 64) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z548,(R (R Z4882 u39 39) u103 103),Z548,Z548⟩,⟨(R u84 Z1453 84),(R (R Z5560 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6320 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3726,(R (R Z7071 u16 16) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4138,(R (R Z7400 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z929,Z5046,Z929,Z929⟩,⟨Z1819,Z5768,Z1819,Z1819⟩,⟨(R Z2785 u126 126),Z6500,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z285,Z4486,(R (R (R Z7469 u16 16) u80 80) u108 108),Z285⟩,⟨Z1155,Z5226,Z1155,Z1155⟩,⟨Z2045,Z6060,Z2045,Z2045⟩,⟨Z3051,(R Z6666 u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z440 65),Z4800,Z7633,(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5446 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2253,(R Z6206 u108 108),Z2253,Z2253⟩,⟨Z3458,(R (R Z6935 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z568,Z4920,Z568,Z568⟩,⟨(R u93 Z1498 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3799,Z7093,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R (R Z7200 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4967,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5658,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),Z6396,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z163,Z4218,(R (R Z7421 u16 16) u80 80),Z163⟩,⟨(R u84 Z1020 84),Z5115,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1845,Z5958,Z1845,Z1845⟩,⟨(R u120 Z2882 120),Z6556,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z325 u39 39),Z4620,(R Z7494 u108 108),(R Z325 u39 39)⟩,⟨Z1215,Z5257,Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z6104,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3258,(R (R Z6779 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z499,Z4831,(R (R Z7748 u108 108) u116 116),Z499⟩,⟨Z1395,Z5493,Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z6254,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3566,Z6957,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R (R Z7293 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4992,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1734,Z5697,Z1734,Z1734⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,(R (R Z4338 u39 39) u103 103),(R (R (R Z7437 u16 16) u80 80) u108 108),Z185⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1925,Z5992,Z1925,Z1925⟩,⟨(R u62 Z2965 62),Z6588,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z356,Z4738,Z7519,Z356⟩,⟨Z1241,(R (R Z5285 u39 39) u103 103),Z1241,Z1241⟩,⟨(R Z2183 u108 108),Z6140,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,Z6821,Z3318,Z3318⟩⟩,⟨⟨Z522,Z4859,Z522,Z522⟩,⟨(R u84 Z1441 84),(R (R Z5534 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2424 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3644,Z7004,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R Z7314 u116 116),(R u65 Z68 65)⟩,⟨(R Z905 u20 20),Z5020,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1786 u39 39),Z5733,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2731,(R Z6472 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z262,Z4426,(R (R Z7456 u16 16) u80 80),Z262⟩,⟨Z1137,Z5186,Z1137,Z1137⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨(R u124 Z3029 124),(R (R Z6632 u108 108) u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z389,Z4761,(R Z7547 u108 108),Z389⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩,⟨⟨Z555,Z4904,Z555,Z555⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5567,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u49 Z2497 49),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3758,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z115 65)⟩,⟨(R Z957 u20 20),Z5061,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1823,(R (R Z5789 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u120 Z2815 120),Z6516,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z289,Z4518,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z289⟩,⟨Z1177,Z5230,Z1177,Z1177⟩,⟨(R u120 Z2068 120),Z6068,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3091 124),Z6680,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z459,Z4804,(R Z7642 u64 64),Z459⟩,⟨Z1352,Z5455,Z1352,Z1352⟩,⟨(R Z2266 u60 60),Z6214,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3491,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z575,Z4925,Z575,Z575⟩,⟨(R u93 Z1529 93),Z5610,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),Z6360,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3811,(R Z7111 u108 108),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7204,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4971 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z5672 u39 39) u103 103),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4226,(R (R Z7425 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u84 Z1027 84),Z5126,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5968,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2890 120),Z6564,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z332,(R (R Z4648 u39 39) u103 103),(R Z7500 u64 64),Z332⟩,⟨Z1229,Z5261,Z1229,Z1229⟩,⟨Z2150,(R (R Z6112 u16 16) u80 80),Z2150,Z2150⟩,⟨(R Z3263 u95 95),(R (R Z6783 u16 16) u80 80),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z503,Z4839,(R (R Z7776 u108 108) u116 116),Z503⟩,⟨(R Z1407 u95 95),Z5512,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2356 109),Z6264,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3585,Z6966,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R (R Z7298 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z774 u80 80) u95 95),Z4996,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1749,Z5710,Z1749,Z1749⟩,⟨(R Z2626 u116 116),Z6442,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z194,Z4368,(R (R (R Z7443 u16 16) u64 64) u80 80),Z194⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨Z1940,Z6000,Z1940,Z1940⟩,⟨Z2982,(R Z6600 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z363,Z4742,(R Z7524 u108 108),Z363⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5292,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2187,(R Z6148 u116 116),Z2187,Z2187⟩,⟨Z3325,(R Z6842 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z539,Z4867,Z539,Z539⟩,⟨Z1445,(R (R Z5543 u39 39) u103 103),Z1445,Z1445⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6304 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3651,(R (R Z7021 u64 64) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,Z4118,(R Z7352 u64 64),Z87⟩,⟨(R u84 Z921 84),Z5028,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1800,Z5746,Z1800,Z1800⟩,⟨(R u62 Z2754 62),Z6480,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z270,Z4442,(R (R (R Z7461 u16 16) u80 80) u108 108),Z270⟩,⟨Z1143,Z5211,Z1143,Z1143⟩,⟨Z1971,(R (R Z6042 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u124 Z3033 124),(R Z6644 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4770,(R Z7555 u116 116),(R Z401 u80 80)⟩,⟨(R (R Z1332 u25 25) u30 30),Z5433,(R (R Z1332 u25 25) u30 30),(R (R Z1332 u25 25) u30 30)⟩,⟨(R Z2239 u108 108),Z6190,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3413,Z6903,Z3413,Z3413⟩⟩,⟨⟨Z559,Z4909,Z559,Z559⟩,⟨(R u93 Z1486 93),Z5587,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3763,(R (R Z7080 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4158 u39 39) u103 103),(R (R Z7409 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z967 84),Z5072,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1827,Z5801,Z1827,Z1827⟩,⟨(R u120 Z2822 120),Z6528,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z293,Z4552,(R (R (R Z7477 u16 16) u80 80) u116 116),Z293⟩,⟨Z1186,Z5238,Z1186,Z1186⟩,⟨(R u120 Z2073 120),(R Z6076 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),Z6713,(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨Z475,Z4814,(R Z7651 u64 64),Z475⟩,⟨Z1356,Z5459,Z1356,Z1356⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6224,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3498,(R (R Z6943 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z585,Z4930,Z585,Z585⟩,⟨(R Z1552 u126 126),Z5619,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3823,(R (R Z7173 u16 16) u80 80),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R (R Z7191 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z599,Z4954,Z599,Z599⟩,⟨(R u31 (R u29 Z1564 29) 31),Z5632,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4188,(R (R Z7414 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z972 84),(R (R Z5094 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1832,(R (R Z5823 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u120 Z2869 120),(R Z6542 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z298,Z4562,(R (R (R Z7482 u16 16) u64 64) u80 80),Z298⟩,⟨(R Z1198 u95 95),Z5247,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6736,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z489,Z4819,(R (R Z7672 u64 64) u108 108),Z489⟩,⟨Z1368,(R (R Z5473 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3506,Z6949,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3973,(R Z7231 u108 108),(R u65 Z28 65)⟩,⟨Z714,Z4981,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5680 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6420,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,Z4318,(R (R Z7430 u16 16) u80 80),Z178⟩,⟨(R (R u84 Z1038 84) u116 116),Z5131,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u45 Z1879 45),Z5978,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2928 113),(R Z6574 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4672,Z7510,(R Z348 u103 103)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z5269 u39 39) u103 103),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R Z2158 u46 46),Z6122,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u120 Z3299 120),(R (R Z6788 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z508,Z4848,Z508,Z508⟩,⟨Z1413,Z5523,Z1413,Z1413⟩,⟨(R u109 Z2364 109),Z6276,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3620,(R Z6976 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5004 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5719,Z1756,Z1756⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6458,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4388,(R (R Z7448 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R (R Z1116 u21 21) u30 30),Z5164,(R (R Z1116 u21 21) u30 30),(R (R Z1116 u21 21) u30 30)⟩,⟨Z1956,Z6012,Z1956,Z1956⟩,⟨(R Z2997 u126 126),Z6610,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4751,(R Z7532 u108 108),(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),Z5419,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z6158,Z2199,Z2199⟩,⟨Z3351,(R Z6862 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z545,(R (R Z4876 u39 39) u103 103),Z545,Z545⟩,⟨(R u84 Z1450 84),Z5553,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2482 u108 108),(R (R Z6314 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3710,(R (R Z7068 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R (R Z7382 u64 64) u108 108),(R u1 Z92 1)⟩,⟨Z926,Z5036,Z926,Z926⟩,⟨Z1815,(R (R Z5762 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u120 Z2772 120),Z6494,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z282,Z4468,(R (R Z7466 u16 16) u80 80),Z282⟩,⟨Z1148,Z5221,Z1148,Z1148⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨Z3042,(R Z6660 u116 116),Z3042,Z3042⟩⟩,⟨⟨Z406,(R (R Z4776 u39 39) u103 103),(R Z7577 u64 64),Z406⟩,⟨Z1344,Z5438,Z1344,Z1344⟩,⟨Z2247,Z6200,Z2247,Z2247⟩,⟨Z3454,(R (R Z6932 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z564,Z4914,Z564,Z564⟩,⟨(R u93 Z1495 93),Z5597,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3794,Z7086,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R (R (R Z7196 u16 16) u80 80) u116 116),(R u1 Z10 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4959,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u31 (R u29 Z1568 29) 31),(R (R Z5655 u39 39) u103 103),(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2554 113),Z6390,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z148,Z4206,(R (R Z7418 u16 16) u80 80),Z148⟩,⟨(R u84 Z1016 84),Z5106,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1836,Z5842,Z1836,Z1836⟩,⟨(R u120 Z2876 120),Z6550,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z321,(R (R Z4592 u39 39) u103 103),Z7490,Z321⟩,⟨Z1203,Z5251,Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z6094,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u31 Z3229 31),(R (R Z6764 u16 16) u80 80),(R u31 Z3229 31),(R u31 Z3229 31)⟩⟩,⟨⟨Z496,Z4827,(R Z7734 u108 108),Z496⟩,⟨Z1380,(R (R Z5482 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6246,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3546,Z6954,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3978,(R Z7259 u116 116),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4986,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z6428 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z182,Z4332,(R (R Z7434 u16 16) u80 80),Z182⟩,⟨(R u93 Z1070 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5986,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,Z6582,Z2946,Z2946⟩⟩,⟨⟨(R Z352 u103 103),Z4734,(R Z7515 u108 108),(R Z352 u103 103)⟩,⟨(R u84 Z1238 84),Z5278,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2179,Z6134,Z2179,Z2179⟩,⟨(R u124 Z3309 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z512,Z4852,Z512,Z512⟩,⟨Z1425,Z5527,Z1425,Z1425⟩,⟨(R u109 Z2412 109),Z6288,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3639,(R Z6995 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,Z7310,(R u65 Z65 65)⟩,⟨Z883,Z5011,Z883,Z883⟩,⟨Z1762,(R (R Z5727 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2708 113),(R Z6466 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z256,Z4418,(R (R Z7453 u16 16) u80 80),Z256⟩,⟨Z1133,(R (R Z5171 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1963,Z6020,Z1963,Z1963⟩,⟨(R Z3023 u60 60),Z6620,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z383,Z4758,Z7537,Z383⟩,⟨Z1304,(R (R Z5423 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2230,(R (R Z6176 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3359,(R (R Z6886 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z550,Z4884,Z550,Z550⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5561 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3729,(R (R Z7072 u16 16) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R (R Z7401 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z934,Z5058,Z934,Z934⟩,⟨Z1820,Z5769,Z1820,Z1820⟩,⟨Z2787,Z6502,Z2787,Z2787⟩⟩,⟨⟨Z286,Z4510,(R (R (R Z7470 u16 16) u80 80) u108 108),Z286⟩,⟨Z1158,(R (R Z5227 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2048,Z6062,Z2048,Z2048⟩,⟨(R u124 Z3079 124),(R Z6668 u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4801,(R Z7636 u108 108),(R u65 Z446 65)⟩,⟨Z1349,Z5447,Z1349,Z1349⟩,⟨Z2255,(R Z6208 u108 108),Z2255,Z2255⟩,⟨Z3460,(R (R Z6936 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z569,Z4922,Z569,Z569⟩,⟨(R (R u93 Z1499 93) u95 95),Z5603,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u113 Z2517 113),Z6354,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3800,(R Z7094 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4968,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u95 95),Z5662,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u113 Z2558 113),Z6402,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4220,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1021 84),Z5116,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨(R u120 Z2886 120),Z6558,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z328,(R (R Z4624 u39 39) u103 103),(R Z7495 u116 116),Z328⟩,⟨(R (R Z1223 u20 20) u56 56),Z5258,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2133,Z6106,Z2133,Z2133⟩,⟨(R Z3259 u95 95),(R (R Z6780 u16 16) u80 80),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z500,Z4833,(R (R Z7758 u64 64) u116 116),Z500⟩,⟨Z1396,Z5498,Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6256,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3570,Z6959,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3991,(R (R Z7294 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z768,Z4993,Z768,Z768⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6436,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4340 u39 39) u103 103),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u84 Z186 84)⟩,⟨(R u93 Z1083 93),Z5147,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,Z5994,Z1934,Z1934⟩,⟨(R Z2970 u60 60),Z6592,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z357,Z4739,Z7520,Z357⟩,⟨(R u120 Z1242 120),(R (R Z5286 u39 39) u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2184 u108 108),(R Z6142 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3319,(R Z6822 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z524,(R (R Z4860 u39 39) u103 103),Z524,Z524⟩,⟨Z1442,Z5535,Z1442,Z1442⟩,⟨Z2435,(R (R Z6298 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3645,(R Z7008 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,Z7318,(R u65 Z69 65)⟩,⟨(R Z906 u20 20),(R (R Z5021 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),Z5737,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2734,Z6474,Z2734,Z2734⟩⟩,⟨⟨Z263,Z4430,(R (R Z7457 u16 16) u80 80),Z263⟩,⟨Z1138,Z5208,Z1138,Z1138⟩,⟨Z1968,Z6034,Z1968,Z1968⟩,⟨(R u124 Z3030 124),(R Z6636 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z392,Z4763,(R Z7550 u108 108),Z392⟩,⟨Z1323,Z5430,Z1323,Z1323⟩,⟨(R Z2236 u108 108),Z6184,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3385,(R Z6894 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z556,Z4906,Z556,Z556⟩,⟨(R u124 Z1458 124),Z5571,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2505 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3759,(R (R Z7077 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R (R (R Z7405 u16 16) u80 80) u116 116),(R u65 Z116 65)⟩,⟨(R Z958 u20 20),Z5062,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1824,(R (R Z5790 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u120 Z2817 120),Z6518,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z290,(R (R Z4522 u39 39) u103 103),(R (R (R Z7474 u16 16) u80 80) u116 116),Z290⟩,⟨Z1180,Z5234,Z1180,Z1180⟩,⟨Z2069,Z6070,Z2069,Z2069⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),Z6692,(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨Z460,(R (R Z4805 u39 39) u103 103),Z7643,Z460⟩,⟨Z1353,(R (R Z5456 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2267 u60 60),Z6216,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3493,(R (R (R Z6940 u16 16) u80 80) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z579,Z4926,Z579,Z579⟩,⟨(R u93 Z1531 93),Z5611,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6362,Z2522,Z2522⟩,⟨Z3813,(R Z7117 u64 64),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z7206,(R u65 Z24 65)⟩,⟨Z671,Z4972,Z671,Z671⟩,⟨(R (R Z1657 u80 80) u95 95),Z5673,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u49 Z2577 49),Z6412,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4250,(R (R Z7426 u16 16) u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z1029 84),Z5127,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1867 u116 116),(R (R Z5970 u16 16) u80 80),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R Z2891 u116 116) 120),(R Z6566 u64 64),(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩⟩,⟨⟨Z334,Z4650,Z7502,Z334⟩,⟨Z1230,Z5262,Z1230,Z1230⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z6784 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z504,(R (R Z4841 u39 39) u103 103),(R (R Z7786 u64 64) u116 116),Z504⟩,⟨(R Z1408 u95 95),(R (R Z5513 u39 39) u103 103),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2357 109),(R Z6266 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3613,(R Z6970 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,(R (R Z7299 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z776 u95 95),Z4997,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6444,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4370,(R (R Z7444 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1107,Z5156,Z1107,Z1107⟩,⟨Z1943,(R Z6002 u108 108),Z1943,Z1943⟩,⟨(R u124 Z2986 124),(R Z6602 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z365,(R (R Z4743 u39 39) u103 103),(R Z7525 u116 116),Z365⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5297,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R Z2188 u108 108),Z6150,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3328,(R Z6847 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z541,(R (R Z4868 u39 39) u103 103),Z541,Z541⟩,⟨(R u124 Z1446 124),Z5545,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6306 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3661,(R Z7030 u64 64),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4120,(R Z7355 u108 108),Z88⟩,⟨(R u84 Z922 84),(R (R Z5029 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1811,(R (R Z5753 u39 39) u103 103),Z1811,Z1811⟩,⟨(R Z2757 u56 56),Z6482,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z275,Z4446,(R (R (R Z7462 u16 16) u80 80) u116 116),Z275⟩,⟨Z1144,Z5212,Z1144,Z1144⟩,⟨Z1972,(R (R Z6044 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u124 Z3034 124),(R Z6648 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z402,Z4772,(R (R Z7556 u64 64) u116 116),Z402⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨(R Z2240 u108 108),Z6192,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3427,(R Z6916 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z560,Z4910,Z560,Z560⟩,⟨(R u93 Z1487 93),Z5588,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3764,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4160 u39 39) u103 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z968 84),Z5089,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,Z5806,Z1828,Z1828⟩,⟨Z2828,Z6534,Z2828,Z2828⟩⟩,⟨⟨Z294,Z4554,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z294⟩,⟨Z1190,(R (R Z5239 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2074,(R Z6078 u116 116),Z2074,Z2074⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),(R (R Z6716 u16 16) u80 80),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩,⟨⟨Z478,Z4815,(R Z7653 u108 108),Z478⟩,⟨Z1357,Z5463,Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3500,(R (R Z6944 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z588 u16 16),Z4931,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5624,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u49 Z2526 49),(R Z6374 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3825,Z7177,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3855,(R (R Z7192 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z605,Z4955,Z605,Z605⟩,⟨(R u31 (R u29 Z1565 29) 31),Z5637,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u49 Z2531 49),Z6384,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z139,Z4196,(R (R Z7415 u16 16) u80 80),Z139⟩,⟨Z979,Z5097,Z979,Z979⟩,⟨Z1833,(R (R Z5827 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u120 Z2870 120),(R Z6544 u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z299,Z4586,(R (R Z7484 u16 16) u80 80),Z299⟩,⟨(R Z1199 u95 95),Z5248,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z2084 45),Z6088,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z6740,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z491,Z4820,(R (R Z7677 u64 64) u116 116),Z491⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z6240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3528,Z6950,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3974,(R Z7237 u64 64),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4982,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5681 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6422 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4322,(R (R Z7431 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5137,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1894 u39 39),Z5980,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2933 113),(R Z6576 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4690,(R Z7511 u64 64),(R Z349 u103 103)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z6128,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3300,(R (R Z6789 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z509,Z4849,Z509,Z509⟩,⟨Z1414,(R (R Z5524 u39 39) u103 103),Z1414,Z1414⟩,⟨(R Z2381 u126 126),Z6280,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3632,Z6977,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,Z7307,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5005,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,Z5724,Z1759,Z1759⟩,⟨(R u49 Z2682 49),Z6460,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,(R (R Z4390 u39 39) u103 103),(R (R Z7449 u16 16) u80 80),Z244⟩,⟨(R (R Z1119 u21 21) u30 30),(R (R Z5165 u39 39) u103 103),(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨Z1957,Z6014,Z1957,Z1957⟩,⟨Z2999,Z6612,Z2999,Z2999⟩⟩,⟨⟨(R Z378 u16 16),Z4753,(R Z7533 u116 116),(R Z378 u16 16)⟩,⟨(R u93 Z1292 93),Z5420,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z6162,Z2205,Z2205⟩,⟨Z3352,(R (R Z6863 u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z546,(R (R Z4877 u39 39) u103 103),Z546,Z546⟩,⟨Z1451,Z5558,Z1451,Z1451⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6316 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3715,(R (R Z7069 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4134,(R (R Z7398 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z927,Z5037,Z927,Z927⟩,⟨(R Z1817 u103 103),(R (R Z5763 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2773 120),Z6496,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z283,Z4470,(R (R (R Z7467 u16 16) u64 64) u80 80),Z283⟩,⟨(R u31 Z1153 31),Z5223,(R u31 Z1153 31),(R u31 Z1153 31)⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨Z3043,(R Z6662 u116 116),Z3043,Z3043⟩⟩,⟨⟨(R u1 Z408 1),Z4777,(R Z7611 u64 64),(R u1 Z408 1)⟩,⟨Z1345,Z5442,Z1345,Z1345⟩,⟨Z2249,Z6202,Z2249,Z2249⟩,⟨Z3455,(R (R Z6933 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z565,Z4915,Z565,Z565⟩,⟨(R u93 Z1496 93),Z5598,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3795,(R Z7088 u108 108),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R (R Z7197 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z615 u108 108),Z4960,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5656,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u113 Z2555 113),Z6392,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z159,Z4208,(R (R Z7419 u16 16) u80 80),Z159⟩,⟨(R u84 Z1017 84),(R (R Z5107 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨(R u120 Z2880 120),Z6552,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z322 u39 39),Z4594,Z7491,(R Z322 u39 39)⟩,⟨Z1204,Z5252,Z1204,Z1204⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6766,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z497,Z4829,(R Z7740 u64 64),Z497⟩,⟨Z1388,(R (R Z5483 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2322 109),Z6248,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3547,Z6955,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3982,(R (R Z7272 u108 108) u116 116),(R u65 Z34 65)⟩,⟨Z722,Z4990,Z722,Z722⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4334,(R (R Z7435 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R u93 Z1076 93),Z5141,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z5988,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2952 62),Z6584,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z353,Z4736,(R Z7516 u116 116),Z353⟩,⟨(R u84 Z1239 84),Z5279,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R u120 Z3310 120),Z6809,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z518,Z4854,Z518,Z518⟩,⟨(R (R Z1437 u20 20) u60 60),Z5531,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2420 109),(R Z6292 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3641,Z6996,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,Z7311,(R u65 Z66 65)⟩,⟨Z900,(R (R Z5013 u39 39) u103 103),Z900,Z900⟩,⟨Z1763,(R (R Z5731 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2719 113),(R Z6468 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z259,Z4420,(R (R (R Z7454 u16 16) u80 80) u108 108),Z259⟩,⟨Z1134,Z5173,Z1134,Z1134⟩,⟨Z1965,Z6022,Z1965,Z1965⟩,⟨(R u124 Z3026 124),Z6624,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z385,Z4759,(R Z7538 u64 64),Z385⟩,⟨Z1307,Z5424,Z1307,Z1307⟩,⟨Z2231,Z6178,Z2231,Z2231⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨Z551,Z4888,Z551,Z551⟩,⟨(R u124 Z1455 124),(R (R Z5565 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2490 49),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3733,(R (R Z7073 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R (R Z7402 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z936,Z5059,Z936,Z936⟩,⟨Z1821,Z5773,Z1821,Z1821⟩,⟨(R Z2809 u56 56),(R Z6508 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z287,Z4512,(R (R (R Z7471 u16 16) u80 80) u108 108),Z287⟩,⟨(R u31 Z1165 31),Z5228,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6064,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3082 124),Z6676,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4802,(R Z7637 u116 116),(R u65 Z447 65)⟩,⟨Z1350,Z5449,Z1350,Z1350⟩,⟨Z2257,(R Z6210 u116 116),Z2257,Z2257⟩,⟨Z3488,(R (R Z6937 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z573,Z4923,Z573,Z573⟩,⟨(R u93 Z1527 93),Z5607,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6356,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3808,(R Z7106 u64 64),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7202,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4969,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u95 95),(R (R Z5664 u39 39) u103 103),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2574 u116 116),Z6404,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4222 u39 39) u103 103),(R (R Z7423 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1023 84),Z5117,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z5962,Z1851,Z1851⟩,⟨(R u120 (R Z2888 u116 116) 120),Z6560,(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨Z329,(R (R Z4632 u39 39) u103 103),Z7498,Z329⟩,⟨(R (R Z1224 u20 20) u56 56),Z5259,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨(R Z3260 u95 95),(R (R Z6781 u16 16) u80 80),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z501,Z4837,(R Z7769 u108 108),Z501⟩,⟨Z1402,Z5502,Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z6258,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3581,Z6962,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R (R Z7295 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z4994 u39 39) u103 103),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1736,Z5708,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4350,(R (R Z7441 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u93 Z1088 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨(R u124 Z2975 124),Z6594,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z359,Z4740,(R Z7521 u64 64),Z359⟩,⟨(R u120 Z1243 120),(R (R Z5287 u39 39) u103 103),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2185 u108 108),(R Z6144 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3320,Z6839,Z3320,Z3320⟩⟩,⟨⟨Z531,Z4861,Z531,Z531⟩,⟨(R u124 Z1443 124),Z5537,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6300 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3647,(R Z7009 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,Z7323,(R u65 Z70 65)⟩,⟨(R Z907 u20 20),Z5022,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z5738,Z1789,Z1789⟩,⟨(R u62 Z2742 62),Z6476,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z267,Z4434,(R (R Z7459 u16 16) u80 80),Z267⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨(R u124 Z3031 124),(R Z6638 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z395,Z4767,(R (R Z7551 u64 64) u108 108),Z395⟩,⟨Z1327,Z5431,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6186,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3393,Z6896,Z3393,Z3393⟩⟩,⟨⟨Z557,Z4907,Z557,Z557⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5576,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2506 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3760,(R (R Z7078 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R (R Z7406 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z5064,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,(R (R Z5791 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u120 Z2818 120),Z6520,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z291,(R (R Z4524 u39 39) u103 103),(R (R (R Z7475 u16 16) u80 80) u116 116),Z291⟩,⟨Z1181,Z5235,Z1181,Z1181⟩,⟨(R u120 Z2070 120),Z6072,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6696,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z471,Z4808,(R Z7645 u108 108),Z471⟩,⟨Z1354,Z5457,Z1354,Z1354⟩,⟨(R Z2268 u60 60),Z6218,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3495,(R (R Z6941 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨(R u93 Z1532 93),Z5616,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),Z6364,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3816,(R Z7130 u108 108),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7209 u116 116),(R u65 Z25 65)⟩,⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z4973,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6414,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4252,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),Z5128,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5972 u16 16) u80 80),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R Z2892 u116 116) 120),(R Z6568 u64 64),(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩⟩,⟨⟨Z340,Z4654,Z7503,Z340⟩,⟨(R u120 Z1231 120),Z5263,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2152,Z6116,Z2152,Z2152⟩,⟨(R u124 Z3296 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z505,Z4842,(R (R Z7797 u108 108) u116 116),Z505⟩,⟨(R Z1409 u95 95),Z5516,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2359 109),(R Z6268 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3615,Z6973,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨Z830,Z5001,Z830,Z830⟩,⟨Z1752,Z5716,Z1752,Z1752⟩,⟨(R (R Z2651 u20 20) u56 56),Z6452,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4374,(R (R Z7445 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1108,(R (R Z5157 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z1948 u46 46),(R Z6004 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2987 124),(R Z6604 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z366,Z4744,Z7528,Z366⟩,⟨(R u120 Z1247 120),Z5298,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨Z3331,Z6848,Z3331,Z3331⟩⟩,⟨⟨Z542,Z4869,Z542,Z542⟩,⟨(R u84 Z1447 84),Z5550,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6308 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3677,Z7039,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4122,(R Z7363 u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z923 84),(R (R Z5030 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1812 u103 103),Z5755,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2763 120),Z6484,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z276,Z4450,(R (R Z7463 u16 16) u80 80),Z276⟩,⟨Z1145,Z5213,Z1145,Z1145⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨(R u124 Z3035 124),(R Z6654 u116 116),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4773,Z7558,(R Z403 u80 80)⟩,⟨Z1336,(R (R Z5435 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2243,Z6194,Z2243,Z2243⟩,⟨Z3434,Z6920,Z3434,Z3434⟩⟩,⟨⟨Z561,Z4911,Z561,Z561⟩,⟨(R u93 Z1488 93),Z5589,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3765,Z7082,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R (R Z7411 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z969 84),Z5090,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1829,Z5810,Z1829,Z1829⟩,⟨Z2831,Z6536,Z2831,Z2831⟩⟩,⟨⟨Z295,Z4556,(R (R Z7479 u16 16) u80 80),Z295⟩,⟨Z1193,Z5240,Z1193,Z1193⟩,⟨(R u120 Z2075 120),(R Z6080 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),Z6719,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩,⟨⟨Z481,Z4816,(R Z7654 u116 116),Z481⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6232 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3501,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z590 u16 16),Z4932,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u31 (R u29 Z1555 29) 31),(R (R Z5626 u39 39) u103 103),(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u49 Z2527 49),(R Z6376 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3830,(R (R Z7188 u16 16) u80 80),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3857,(R (R Z7194 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z4957,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u31 (R u29 Z1566 29) 31),Z5653,(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z141,Z4200,(R (R (R Z7416 u16 16) u80 80) u108 108),Z141⟩,⟨Z980,Z5101,Z980,Z980⟩,⟨Z1834,(R (R Z5831 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u120 Z2874 120),(R Z6546 u116 116),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z300,Z4588,(R (R (R Z7485 u16 16) u64 64) u80 80),Z300⟩,⟨(R Z1200 u95 95),Z5249,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 Z2110 109),Z6090,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z492,Z4821,(R Z7684 u64 64),Z492⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,(R Z6952 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3975,(R Z7250 u108 108),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),(R (R Z4983 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5682 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6424 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z4326,(R (R Z7432 u16 16) u80 80),Z180⟩,⟨(R (R u84 Z1040 84) u116 116),Z5138,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u109 Z1905 109),Z5982,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),(R Z6578 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4692,Z7512,(R Z350 u103 103)⟩,⟨(R u120 Z1236 120),Z5276,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2170,Z6130,Z2170,Z2170⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z510,Z4850,Z510,Z510⟩,⟨Z1416,Z5525,Z1416,Z1416⟩,⟨(R u109 Z2409 109),Z6282,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3633,Z6992,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4046,Z7308,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5006,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R (R Z5725 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2687 49),Z6462,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,(R (R Z4392 u39 39) u103 103),(R (R Z7451 u16 16) u80 80),Z247⟩,⟨Z1124,(R (R Z5166 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1961,Z6016,Z1961,Z1961⟩,⟨Z3012,Z6614,Z3012,Z3012⟩⟩,⟨⟨Z380,Z4755,Z7534,Z380⟩,⟨(R u93 Z1293 93),Z5421,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨Z3353,(R (R Z6868 u64 64) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R Z4878 u39 39) u103 103),Z547,Z547⟩,⟨(R u124 Z1452 124),(R (R Z5559 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2485 u80 80),(R (R Z6318 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3716,(R (R Z7070 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4136,(R (R Z7399 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z928,Z5041,Z928,Z928⟩,⟨Z1818,(R (R Z5767 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u120 Z2776 120),Z6498,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z284,Z4474,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),Z284⟩,⟨Z1154,Z5224,Z1154,Z1154⟩,⟨Z2041,Z6058,Z2041,Z2041⟩,⟨Z3044,(R Z6664 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z434 65),Z4783,(R Z7629 u64 64),(R u65 Z434 65)⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨Z2251,Z6204,Z2251,Z2251⟩,⟨Z3456,(R (R Z6934 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z567,Z4916,Z567,Z567⟩,⟨(R u93 Z1497 93),Z5599,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3797,(R Z7089 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R (R Z7199 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4965,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4210,(R (R Z7420 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z1018 84),Z5114,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1838,Z5956,Z1838,Z1838⟩,⟨(R u120 Z2881 120),Z6554,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4596,Z7492,(R Z323 u39 39)⟩,⟨Z1209,Z5253,Z1209,Z1209⟩,⟨(R u109 Z2122 109),Z6102,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3242,Z6770,Z3242,Z3242⟩⟩,⟨⟨Z498,(R (R Z4830 u39 39) u103 103),(R Z7747 u64 64),Z498⟩,⟨Z1394,(R (R Z5487 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z6252,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3550,Z6956,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3984,(R (R Z7277 u64 64) u108 108),Z35⟩,⟨Z724,Z4991,Z724,Z724⟩,⟨Z1733,Z5693,Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4336,(R (R Z7436 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u93 Z1077 93),Z5142,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R u62 Z2953 62),Z6586,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z354,Z4737,Z7517,Z354⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5284,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨Z519,Z4858,Z519,Z519⟩,⟨Z1440,Z5533,Z1440,Z1440⟩,⟨(R u109 Z2421 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3642,(R Z7000 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R Z7313 u108 108),(R u65 Z67 65)⟩,⟨Z901,Z5014,Z901,Z901⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R Z6470 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z261,Z4422,(R (R (R Z7455 u16 16) u80 80) u116 116),Z261⟩,⟨Z1135,Z5177,Z1135,Z1135⟩,⟨Z1966,Z6024,Z1966,Z1966⟩,⟨(R u124 Z3028 124),(R (R Z6630 u108 108) u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z386,(R (R Z4760 u39 39) u103 103),(R (R Z7546 u108 108) u116 116),Z386⟩,⟨Z1321,Z5425,Z1321,Z1321⟩,⟨Z2233,Z6180,Z2233,Z2233⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨Z554,Z4897,Z554,Z554⟩,⟨(R u84 Z1456 84),Z5566,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2492 49),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3756,(R (R Z7074 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R (R Z7403 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z954,Z5060,Z954,Z954⟩,⟨Z1822,Z5782,Z1822,Z1822⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6512 u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z288,Z4516,(R (R (R Z7472 u16 16) u80 80) u108 108),Z288⟩,⟨Z1167,Z5229,Z1167,Z1167⟩,⟨Z2067,Z6066,Z2067,Z2067⟩,⟨(R u124 Z3085 124),Z6678,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z455,Z4803,Z7639,Z455⟩,⟨Z1351,Z5453,Z1351,Z1351⟩,⟨Z2260,(R Z6212 u116 116),Z2260,Z2260⟩,⟨Z3489,(R (R Z6938 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z574,Z4924,Z574,Z574⟩,⟨(R u93 Z1528 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3810,Z7110,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7203,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4970,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1655 u80 80) u95 95),Z5671,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨Z2575,Z6408,Z2575,Z2575⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4224 u39 39) u103 103),(R (R Z7424 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u84 Z1026 84),(R (R Z5119 u39 39) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1857,Z5964,Z1857,Z1857⟩,⟨(R u120 (R Z2889 u116 116) 120),Z6562,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z331,(R (R Z4646 u39 39) u103 103),Z7499,Z331⟩,⟨(R u84 Z1228 84),(R (R Z5260 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2146,(R (R Z6110 u16 16) u80 80),Z2146,Z2146⟩,⟨(R Z3261 u95 95),(R (R Z6782 u16 16) u80 80),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z502,Z4838,(R Z7775 u64 64),Z502⟩,⟨Z1406,Z5510,Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3582,(R Z6964 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R (R Z7296 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z773 u80 80) u95 95),Z4995,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1737,(R (R Z5709 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,Z4352,(R (R Z7442 u16 16) u80 80),Z189⟩,⟨Z1091,Z5150,Z1091,Z1091⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u124 Z2976 124),Z6596,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z360,Z4741,Z7522,Z360⟩,⟨(R u84 Z1244 84),(R (R Z5291 u39 39) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2186 u108 108),(R Z6146 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3324,(R Z6841 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z536,Z4862,Z536,Z536⟩,⟨(R u84 Z1444 84),Z5541,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z6302 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3649,(R (R Z7016 u108 108) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R Z7336 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z920 84),Z5023,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1799,Z5742,Z1799,Z1799⟩,⟨(R u62 Z2743 62),Z6478,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z268,(R (R Z4438 u39 39) u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),Z268⟩,⟨Z1142,Z5210,Z1142,Z1142⟩,⟨Z1970,Z6038,Z1970,Z1970⟩,⟨(R u124 Z3032 124),(R Z6640 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4769,(R Z7554 u116 116),(R Z400 u80 80)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5432,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R Z2238 u108 108),Z6188,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3397,(R (R Z6902 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z558,Z4908,Z558,Z558⟩,⟨(R u93 Z1485 93),Z5580,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3762,(R (R Z7079 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R (R Z7408 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z960 u20 20),(R (R Z5065 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,(R (R Z5795 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u120 Z2820 120),Z6524,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z292,Z4550,(R (R (R Z7476 u16 16) u80 80) u116 116),Z292⟩,⟨Z1184,Z5236,Z1184,Z1184⟩,⟨(R u120 Z2072 120),(R Z6074 u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6704,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z472,Z4812,(R Z7646 u116 116),Z472⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨(R u45 Z2306 45),Z6220,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3496,(R (R Z6942 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z581,(R (R Z4929 u39 39) u103 103),Z581,Z581⟩,⟨(R u93 Z1534 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3818,(R Z7169 u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7213,(R u65 Z26 65)⟩,⟨(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),Z4978,(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,Z4314,(R (R (R Z7428 u16 16) u80 80) u116 116),Z176⟩,⟨(R u84 Z1036 84),Z5129,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5974,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2895 49),Z6570,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,Z4656,(R Z7505 u108 108),Z343⟩,⟨(R u84 Z1232 84),Z5267,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u124 Z3297 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z506,Z4843,(R (R Z7807 u64 64) u116 116),Z506⟩,⟨(R Z1411 u95 95),Z5521,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2360 109),(R Z6270 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3618,Z6974,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R (R (R Z7301 u16 16) u80 80) u116 116),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5002,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R (R Z5717 u39 39) u103 103),Z1753,Z1753⟩,⟨(R (R Z2652 u20 20) u60 60),Z6454,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z227 65)⟩,⟨Z1111,Z5159,Z1111,Z1111⟩,⟨Z1951,(R Z6008 u116 116),Z1951,Z1951⟩,⟨(R u124 Z2988 124),(R Z6606 u116 116),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z369,Z4745,Z7529,Z369⟩,⟨(R u93 Z1281 93),Z5302,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6154,Z2197,Z2197⟩,⟨Z3337,(R Z6855 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z543,Z4871,Z543,Z543⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5551 u39 39) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2469,(R (R Z6310 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3691,(R (R Z7053 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R Z7364 u116 116),(R u1 Z90 1)⟩,⟨(R u84 Z924 84),(R (R Z5031 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1813 u103 103),Z5760,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2764 120),Z6486,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z277,Z4452,(R (R Z7464 u16 16) u80 80),Z277⟩,⟨Z1146,(R (R Z5214 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1974,Z6048,Z1974,Z1974⟩,⟨Z3037,(R Z6656 u116 116),Z3037,Z3037⟩⟩,⟨⟨(R Z404 u80 80),Z4774,Z7559,(R Z404 u80 80)⟩,⟨Z1341,Z5436,Z1341,Z1341⟩,⟨Z2244,Z6196,Z2244,Z2244⟩,⟨Z3451,(R Z6925 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z562,Z4912,Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3767,Z7084,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R (R Z7412 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z970 84),Z5091,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,(R (R Z5817 u39 39) u103 103),Z1830,Z1830⟩,⟨(R Z2839 u103 103),Z6538,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z296,(R (R Z4558 u39 39) u103 103),(R (R Z7480 u16 16) u80 80),Z296⟩,⟨(R Z1195 u95 95),Z5242,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u120 Z2076 120),Z6082,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6723,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z486,Z4817,(R (R Z7667 u108 108) u116 116),Z486⟩,⟨Z1359,(R (R Z5465 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,Z6946,Z3503,Z3503⟩⟩,⟨⟨Z593,Z4936,Z593,Z593⟩,⟨(R u31 (R u29 Z1556 29) 31),(R (R Z5627 u39 39) u103 103),(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u49 Z2528 49),(R Z6378 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3847,(R (R Z7189 u16 16) u80 80),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35813 ok35813)
