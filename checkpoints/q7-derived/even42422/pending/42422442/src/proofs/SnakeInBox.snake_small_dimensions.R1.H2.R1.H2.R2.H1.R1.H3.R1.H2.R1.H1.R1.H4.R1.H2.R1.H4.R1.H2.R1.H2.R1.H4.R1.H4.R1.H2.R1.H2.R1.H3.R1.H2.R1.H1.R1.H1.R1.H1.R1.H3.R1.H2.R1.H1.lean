import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 8707745999584586399782) (lf 57349)) (node (lf 8707655931444491223180) (lf 117659421818926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 698136016694919176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 8707610875103090622472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 22541129293831) (lf 14362894422) (lf 1071971072872398904) (lf 22541129293831)) (node (lf 134702859460757) (lf 138553498501216) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967253) (lf 10403037198) (lf 8120967253) (lf 8120967253)) (node (lf 9298276040563618513076) (lf 8560117989505461846028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136283283) (lf 1117002669690388552) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 1135007169977434152) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 891803996086911014) (lf 123709958095056) (lf 123709958095056)) (node (lf 3219847) (lf 1044949472289554446) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 900819985864507408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 9150593965840568942644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1130537660177088582) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 7231952421693516349462) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3383707) (lf 13960003622) (lf 1204363)) (node (lf 131403519221903) (lf 139650057355316) (lf 131403519221903) (lf 131403519221903)) (node (lf 131956429430984) (lf 138002669043720) (lf 131956429430984) (lf 131956429430984)) (node (lf 202317723713644) (lf 936856483759947784) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 7453250302387237781643) (lf 89620801191966) (lf 1098992671441977412) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1144001175226744862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1044920335634071572) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 5534689832924518449166) (lf 8121147509) (lf 8121147509))) (node (node (lf 10671546503) (lf 11677319184) (lf 10671546503) (lf 10671546503)) (node (lf 138551150149804) (lf 1117009263874179112) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 138001058758712) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 936839991890591764) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 10603528222) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 9298113876334496874550) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 1130537662458789992) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211591) (lf 127553416003606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 138551552344080) (lf 114362364067908) (lf 10000343173)) (node (lf 16107577516) (lf 16107044928) (lf 16107577516) (lf 16107577516)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 9003074032256896827400) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2080514063) (lf 116553870016547) (lf 134153707094086) (lf 2080514063)) (node (lf 66524816023607) (lf 1116979577060065310) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 1130504671606538262) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 792723703900438542) (lf 1024123) (lf 1024123))) (node (node (lf 12416376969) (lf 819741997224149008) (lf 12416376969) (lf 12416376969)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 1130512370469748792) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 13959856148) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999369) (lf 11677319208) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 1117015860944044096) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 2056310) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391835) (lf 7231952429390097743908) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617368583) (lf 12214362166) (lf 13960085622) (lf 2617368583)) (node (lf 64324987297813) (lf 136353133035596) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130494775464869902) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 6789140486433576091660) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 149534722342924) (lf 1008905283517022260) (lf 15972876398) (lf 149534722342924)) (node (lf 1007677) (lf 918829986595848232) (lf 1007677) (lf 1007677)) (node (lf 778327) (lf 828752501791981604) (lf 778327) (lf 778327)) (node (lf 1139548160517701820) (lf 1062946278613024782) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671546511) (lf 1116987273641295888) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 9371909855430677545006) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751)) (node (lf 3391789) (lf 8560036930209727168534) (lf 3391789) (lf 3391789))) (node (node (lf 11068532865973856059428) (lf 11543248940) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 9372062992111659581512) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 936831194992132104) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260777) (lf 114361021808678) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548871) (lf 3342711) (lf 107763280150566) (lf 548871)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 1504262754990112838) (lf 738675560167014408) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 140203907735727) (lf 828759097586679816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9740061023700435124228) (lf 16107462768) (lf 8707908139066776682552) (lf 9740061023700435124228)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054145634376) (lf 738675560972320788) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9298276040562678857908) (lf 8781532961585907662860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136283269) (lf 963886874261880867) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 123151745286184) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 1044926383417786406) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 8707908115977032499214) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 1116992771199516688) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 9372080995515052818484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 127557308735592) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408193) (lf 936856484699471894) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 127554489745446) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 116560447045686) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 107761266884616) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42334217707533) (lf 963877533244899358) (lf 127556503011396) (lf 42334217707533)) (node (lf 100617327796375) (lf 8264925058224903012382) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1130534358286712852) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 7305577264003856629774) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642887) (lf 13422362640) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 1117010363385823272) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 138001998282822) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 891809493175287828) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 100066161770526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 9298276005921082507318) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465800) (lf 16846225512) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391821) (lf 6789149506826970382372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 107763951648836) (lf 11074117765)) (node (lf 12282405043) (lf 112163608428616) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1044920335097200652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 9127772168) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603750407) (lf 138551552344104) (lf 127557308432488) (lf 25840603750407)) (node (lf 66524279119913) (lf 7896125284738862252062) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 6789149494732342476814) (lf 2056435) (lf 2056435))) (node (node (lf 1515657) (lf 1144001175226662928) (lf 1515657) (lf 1515657)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1130531062167699512) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789))) (node (node (lf 3154468875) (lf 13422362664) (lf 3154468875) (lf 3154468875)) (node (lf 936859236700815496) (lf 1144050653250650176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091627) (lf 8559919828922833928200) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 8781532974780047196196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 1597504) (lf 15570698344) (lf 9597689991)) (node (lf 101716973740197) (lf 123159530176596) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917328870719638) (lf 828740405016592398) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 134706483601589) (lf 6789149493632830849036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 100066497396790) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 954862082686615592) (lf 417835) (lf 417835)) (node (lf 778271) (lf 1044925283906158628) (lf 778271) (lf 778271)) (node (lf 14093884496544902529086) (lf 936849887092736014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1843359) (lf 954858784151683088) (lf 1843359) (lf 1843359)) (node (lf 97926681115941660810297348) (lf 1008905279020466228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130534361507938372) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 747680009434742806) (lf 3359023) (lf 3359023))) (node (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 9298122900026426048596) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 6125057697579801018376) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195245) (lf 11812519974) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8781541983078813581350) (lf 1138821)) (node (lf 11142328850567594852366) (lf 109963242962996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504262754990080014) (lf 138000521560072) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 9372026984762366017710) (lf 1044931879700856840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13490004103) (lf 16643981379) (lf 130854232637496) (lf 13490004103)) (node (lf 1499191) (lf 783713199668396062) (lf 1499191) (lf 1499191)) (node (lf 1549304248956256328) (lf 138000521658388) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 66528440148023) (lf 1044949472155336716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 1080981565829988387) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1135017065582231592) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1130534359494672422) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 792716007721582612) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 139646432968720) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044231) (lf 1116992771199598646) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487591464) (lf 138005085552756) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522881) (lf 936857584211116054) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 548880) (lf 891813893100847160) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 136351656640566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 85221278924808) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 1044949471886901256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552835717) (lf 1144021518340046878) (lf 13154304068) (lf 112711552835717)) (node (lf 855785096552530070) (lf 9150395795362336374814) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056403) (lf 10403086356) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 7231799294908138962958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100615985488007) (lf 15033171984) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 1144037459110920232) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 138004682637422) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 936849887495389204) (lf 3277077) (lf 3277077))) (node (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028745) (lf 1008918473160097856) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 16846258284) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 8781397866791225835556) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 1062958375522631750) (lf 13221798021)) (node (lf 16308953267) (lf 131954818023496) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1130537656284774412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 792714907673067532) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 783713206178758790) (lf 1080958479508570156) (lf 16376266868) (lf 783713206178758790)) (node (lf 12416639157) (lf 9298239963929923944478) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 1098963531296833558) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347516) (lf 8560036925811680657422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269907) (lf 116553870016528) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130537659237564472) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 8560027923010472411158) (lf 3326245) (lf 3326245))) (node (node (lf 11745452171) (lf 15033172008) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 9150539933640156676168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639725) (lf 7231790284410349322248) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539297) (lf 9003056033251550101540) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 13690830915) (lf 936856486981173304) (lf 10134610055)) (node (lf 134702322573461) (lf 139652204838996) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 1130512367651176462) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205973) (lf 882802293383659532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 1144013269854748712) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 11007123492) (lf 15101321375) (lf 15101321375)) (node (lf 140204511707358) (lf 8781532962685419290638) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1351843) (lf 1144009971319816208) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 9150485879449511854132) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 138001863589956) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 891809493309505558) (lf 3391797) (lf 3391797))) (node (node (lf 130304007577765) (lf 138550008840236) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 9298239993616737894484) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 8707601867903835865096) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1062963872409681958) (lf 1138823)) (node (lf 97318524477583) (lf 123157382692916) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 1130511267736879112) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 8560117987306438590472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 16913031292) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 65424767508503) (lf 900806791724859422) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 13959790604) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777044239291965446) (lf 1144052856904466556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 1117004865827602472) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 11141341222) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 6125057704176870785044) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1144030862041055248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 9150485880549023481910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1130533264412213352) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 1044949472826425366) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 109964249595920) (lf 1071957878195994680) (lf 2483200005)) (node (lf 11879694508) (lf 13690830912) (lf 11879694508) (lf 11879694508)) (node (lf 5704818709) (lf 1130481581190922252) (lf 5704818709) (lf 5704818709)) (node (lf 132506789224625) (lf 8707908112678497615880) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112161729912970) (lf 107214597963816) (lf 1044943973120802886) (lf 112161729912970)) (node (lf 1515577) (lf 9150404802561591132190) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 1130494776001740822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712106168) (lf 8781325797102559870990) (lf 16712106168) (lf 16712106168))) (node (node (lf 10134659209) (lf 17046683664) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 6715398563727063498796) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 2056368) (lf 7315693605) (lf 7315693605)) (node (lf 3277079) (lf 8560172037099036901396) (lf 3277079) (lf 3277079))) (node (node (lf 57727112241161) (lf 136350046027806) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1135023662652096576) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 138004682162286) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 882802294994272292) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1543577607) (lf 12080930868) (lf 127557308907624) (lf 1543577607)) (node (lf 31339638464533) (lf 116561923440716) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 698139315632504846) (lf 5839052823) (lf 5839052823)) (node (lf 66528305913909) (lf 8781316788803793485836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95668115988614) (lf 819754099167117364) (lf 1099005860347019368) (lf 95668115988614)) (node (lf 136351858475188) (lf 918828887084204072) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510338135) (lf 10403102742) (lf 6510338135) (lf 6510338135)) (node (lf 139104664527037) (lf 882802293517877262) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960965571011592206) (lf 139646432772112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 8855337970971087274030) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 16845832248) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 6789149499130388987926) (lf 3309863) (lf 3309863))) (node (node (lf 1417261) (lf 17046683688) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9150548940839411433544) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 6051207670890045292552) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309923) (lf 11006820388) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 891813889208533048) (lf 13355901063)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 1071941932995690510) (lf 6510272585) (lf 6510272585)) (node (lf 139104664461493) (lf 96766419451916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645083369476) (lf 131954482479168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 954863182198259752) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 828753601303609382) (lf 1843297) (lf 1843297)) (node (lf 1148555359906676926) (lf 8707754993589701623822) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351717) (lf 1116991671687872528) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1044943975603830854) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 1071953478404653078) (lf 3178809) (lf 3178809))) (node (node (lf 130304812884133) (lf 11677466670) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9372026971011221946454) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 792724803009429512) (lf 69826572574767) (lf 69826572574767)) (node (lf 3482023) (lf 101166210285606) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3211639) (lf 8781532975879558823974) (lf 155653)) (node (lf 8707709976289488486540) (lf 123156980039726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 698139315229851656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 9002758780282980319240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 40133315338247) (lf 15033720928) (lf 1098992670636671032) (lf 40133315338247)) (node (lf 134702322458773) (lf 139653010145376) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120868937) (lf 16845488142) (lf 8120868937) (lf 8120868937)) (node (lf 9298276040563618382004) (lf 101164465455116) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925125) (lf 1144024267454660680) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 1144014369366392872) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1130512369261789222) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1071971070053826574) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 954863182198259728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 9298167918430513791028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 138001997807686) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 7305739397988488773654) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3408255) (lf 8707908129171172032550) (lf 1335435)) (node (lf 96218744414351) (lf 12214337590) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713640) (lf 8560172030501967134728) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1155085) (lf 810737553727979550) (lf 114362363592772) (lf 1155085)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 8121147497) (lf 6124985643284297842702) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282224791) (lf 12080021520) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1135023662652096552) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 107763951951940) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 8560036929110215540756) (lf 3195149) (lf 3195149))) (node (node (lf 127005338427527) (lf 94568603549726) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 127553751662696) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260743) (lf 1098960780370280470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 139651063988240) (lf 1044942877501489220) (lf 11074084997)) (node (lf 1466419) (lf 16643981376) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1130504670935449612) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367650955440) (lf 129751499767816) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3154255887) (lf 117658683621416) (lf 13288521798) (lf 3154255887)) (node (lf 66524279136297) (lf 1134993975837982750) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820749) (lf 882790749182656534) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 7231862345302922264590) (lf 1040507) (lf 1040507))) (node (node (lf 1220745) (lf 86865713807376) (lf 1220745) (lf 1220745)) (node (lf 1144019320927797406) (lf 9150404810258172526636) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16443580645) (lf 114361558589496) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8707908119275567382548) (lf 3473695) (lf 3473695))) (node (node (lf 10920724715757726105608) (lf 12080021544) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595131529) (lf 1144037459110920256) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 792710509358055432) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539291) (lf 8560118002699601379364) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 1704112) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 138552156323916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 96767426281486) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 7231862344203410636812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 149534722342920) (lf 1080971125033140276) (lf 16375529588) (lf 149534722342920)) (node (lf 516147) (lf 819754091852234792) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 882795697320525860) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 11812323342) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966579351) (lf 1135001672419213328) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 9150593962542034059310) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1130531062973005892) (lf 7449927719) (lf 7449927719)) (node (lf 3440941) (lf 8707610882799672016918) (lf 3440941) (lf 3440941))) (node (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124504285601153036) (lf 9371900864724097204300) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590573) (lf 8559964864919107715080) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309929) (lf 1044931881714122790) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 936857585284857894) (lf 286739)) (node (lf 61026049810471) (lf 139649654702126) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504253957554880526) (lf 747682759421771784) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 140203773485231) (lf 882802293115224072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9740205138888510980100) (lf 16107044931) (lf 9003056044246666379320) (lf 9740205138888510980100)) (node (lf 9002839869819446395028) (lf 138555109113976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248956272724) (lf 747682760227078164) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 69827109511283) (lf 107761535320076) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 954862087049461892) (lf 963886879429279828) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 954873077803057192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 129751902421006) (lf 3326211) (lf 3326211))) (node (node (lf 810742502000967812) (lf 1144014369366392848) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 918834384642506806) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820840) (lf 138004280246376) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440961) (lf 8707745990788493377558) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1062940779444273190) (lf 1089541)) (node (lf 7010555477762724118670) (lf 117659958689846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107185) (lf 936857583271591944) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217674757) (lf 1080953531370700830) (lf 9003074065242245660740) (lf 42334217674757)) (node (lf 105015642742935) (lf 8855220868584682405918) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1098963531162615828) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 6051207674188580175886) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 13690830864) (lf 14429905047) (lf 14429905047)) (node (lf 8523358271) (lf 1135024762163740712) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 16846028976) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 114361021661204) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 10603724830) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028805) (lf 954873077803057216) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621449416) (lf 1130534364192292972) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3539277) (lf 7231871364596804927524) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 1335336) (lf 13154779204) (lf 13221601413)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 1071941932861472780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 792711609138135052) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154370575) (lf 139648916504616) (lf 15570960488) (lf 3154370575)) (node (lf 66524816023593) (lf 7896161313535881281566) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 1044920335768289302) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 7231871352502177021966) (lf 2056427) (lf 2056427))) (node (node (lf 101165137297544) (lf 98959536488464) (lf 101165137297544) (lf 101165137297544)) (node (lf 175926223028284) (lf 9371909854331165917228) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 1130533261190987832) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 792723704437309462) (lf 3195173) (lf 3195173))) (node (node (lf 11745468587) (lf 13690830888) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 1144052852273938496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 76974940848136) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473761) (lf 891802894092255268) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 130853695832174) (lf 10134560903)) (node (lf 134702591025331) (lf 131955623329876) (lf 134702591025331) (lf 134702591025331)) (node (lf 122060220809366) (lf 882790748645785614) (lf 122060220809366) (lf 122060220809366)) (node (lf 139104933028069) (lf 7231871351402665394188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 900819991971561526) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 1008905279020367912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 1071946881670430756) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 101164599672846) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1835166) (lf 1080959575597105168) (lf 1835166) (lf 1835166)) (node (lf 97926681115943859833552900) (lf 1116991671687970868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1098986071620747332) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 91269531746326) (lf 3457327) (lf 3457327))) (node (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 792723703497785352) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244397) (lf 7231952430489609371686) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 891803993603883046) (lf 1204357)) (node (lf 97318524510375) (lf 112162266251316) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 828747552714588168) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 96766151016456) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13490004101) (lf 16644595832) (lf 1098979472067952696) (lf 13490004101)) (node (lf 31339772796967) (lf 810734797835272222) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 828747553519894548) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 1062963870664851468) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256777031044682629126) (lf 1144037461594194016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 1144024264971190312) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 1098969578946330662) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 954873077803057168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1135007169977516086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751488355205353373736) (lf 16846028918) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 1597456) (lf 114361558761528) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 138550679928886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933397) (lf 137997837058056) (lf 5704933397) (lf 5704933397)) (node (lf 132507057856721) (lf 1062963870396416008) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 94567463469188) (lf 94568939094056) (lf 1044949476047650886) (lf 94567463469188)) (node (lf 828762948696850582) (lf 819741997895434270) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728667) (lf 16845537300) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 7305586271203111387150) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118209782210711) (lf 16107044880) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 1117024657037197352) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 138005085290612) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 828743703215931412) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1117004865827602496) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 1099009161364930670) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 9002758795676143108132) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7231862348606289805445) (lf 13087637548) (lf 1071965574777389126) (lf 7231862348606289805445)) (node (lf 16308920467) (lf 136352864600136) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 85221547360268) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329415221) (lf 7231790286609372577804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86871016292486) (lf 1008901984982138926) (lf 1704054) (lf 86871016292486)) (node (lf 136901614297269) (lf 9298275992726942973982) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353229) (lf 1130537656955863062) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 8707610878401625505806) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269899) (lf 123151745089552) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 9371765740242601426990) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 101165472596024) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 738672810179985430) (lf 3162407) (lf 3162407))) (node (node (lf 15772016811) (lf 16107044904) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 9298113886230101524552) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8559955857719852957704) (lf 130307900154029) (lf 130307900154029)) (node (lf 3162467) (lf 1044925281423130660) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 8781532985775163473976) (lf 11208351879)) (node (lf 103916265447589) (lf 123159664394326) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 114359612325902) (lf 6510272597) (lf 6510272597)) (node (lf 136905641205941) (lf 891809492638416908) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243022085866012676) (lf 1116992774085738550) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548443) (lf 100059853537320) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 16845668388) (lf 17114587351) (lf 17114587351)) (node (lf 140204511707326) (lf 107761669537806) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1368227) (lf 819754091852234768) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 7896125296833490157620) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 13154607172) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 114361021677590) (lf 3424565) (lf 3424565))) (node (node (lf 103915728511117) (lf 139649520484396) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 9372062998708729348180) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007367613317292) (lf 9002749773083725561864) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375473) (lf 8707691956389057855526) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1071971071664439334) (lf 1204359)) (node (lf 131403519221927) (lf 131953475846196) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159329734856) (lf 891797947497889800) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 17046986878) (lf 108864805060676) (lf 13624254603)) (node (lf 65424633159703) (lf 918821190502776862) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 891797948303196180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213253971785714155574) (lf 8707908114877520871436) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10671546515) (lf 10603446288) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 1135019264605519912) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 16845684774) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7231862348601457147924) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 1144046255204073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 7896125297933001785398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1071984265065775208) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 13959872534) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 112163272884240) (lf 101166881882168) (lf 4630683653)) (node (lf 131953275027628) (lf 14227767360) (lf 131953275027628) (lf 131953275027628)) (node (lf 7852433429) (lf 698139315498287116) (lf 7852433429) (lf 7852433429)) (node (lf 1085498367919587536) (lf 9003056017858387312648) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112161729912964) (lf 10939269160) (lf 127556637229126) (lf 112161729912964)) (node (lf 35737953558581) (lf 9371765731446508404766) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 96767426347030) (lf 1810525) (lf 1810525)) (node (lf 136905574121656) (lf 9002686725987477143566) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12416376981) (lf 86864103194640) (lf 12416376981) (lf 12416376981)) (node (lf 17114325175) (lf 810742495222071340) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 882806692436803640) (lf 7852564549) (lf 7852564549)) (node (lf 3293463) (lf 108861583835156) (lf 3293463) (lf 3293463))) (node (node (lf 31338833158153) (lf 138549069316126) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 1144030862041055296) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 16846274670) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293529) (lf 891809494249029668) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 129756332163180) (lf 2617319431)) (node (lf 64325255864357) (lf 117661435084876) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 1130485979371716622) (lf 7986667543) (lf 7986667543)) (node (lf 68727329169461) (lf 936831195260567564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206178758790) (lf 98966985769012) (lf 134155988795496) (lf 783713206178758790)) (node (lf 516157) (lf 1008900880973791272) (lf 516157) (lf 516157)) (node (lf 794719) (lf 16845553686) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 891809492772634638) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777399830) (lf 783720896249823248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 891820488761327684) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 7231871356900223533078) (lf 3326247) (lf 3326247))) (node (node (lf 59926403964965) (lf 95669054717996) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 9371954905720602493000) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091597) (lf 6124994647185017716744) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178857) (lf 828759099599945766) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 108863999754296) (lf 13356032135)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967255) (lf 1130534357884059662) (lf 8120967255) (lf 8120967255)) (node (lf 139104664330421) (lf 11812306956) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132456452) (lf 139651063988288) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1564827) (lf 963870381587218472) (lf 1564827) (lf 1564827)) (node (lf 193520556818524) (lf 1130504672680280102) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162371) (lf 8781541969884674048014) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 1135006070465789968) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 8855392017465150701620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 1130531063107223622) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211577) (lf 1098975076168925206) (lf 3211577) (lf 3211577))) (node (node (lf 130303739076749) (lf 109962840309806) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 9298276029010826690656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 6789149491433807593480) (lf 7584210991) (lf 7584210991)) (node (lf 3195253) (lf 7305793449980110340134) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 9002893904764476096550) (lf 155655)) (node (lf 8707709974640019669132) (lf 131953073193006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1130484879457419272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 747672312853348360) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 40134925950981) (lf 15033172035) (lf 114361558286392) (lf 40134925950981)) (node (lf 6936804533563976614036) (lf 136355548954736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967241) (lf 698140415546802196) (lf 8120967241) (lf 8120967241)) (node (lf 9150688575524852891828) (lf 8560172032700990390284) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408773) (lf 1144024269602144328) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 112155286831144) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 114360350629926) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 114358739714062) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 963870381587218448) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 13288824902) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 828744802727559190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3441023) (lf 9003056034351061729318) (lf 1597579)) (node (lf 131403384971407) (lf 109963377180726) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 202317723697256) (lf 8707745983091911983112) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 42332338626571) (lf 819744752982736926) (lf 13960249412) (lf 42332338626571)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810587) (lf 1130533258775068692) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 792714907807285262) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429708439) (lf 12214255632) (lf 14429708439) (lf 14429708439)) (node (lf 4362592311) (lf 1144030862041055272) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 138001864065092) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 8781397857995132813332) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 95668115193886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047028807) (lf 9150593966940080570422) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 138004279509096) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293511) (lf 10067296278) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 1062957276011003972) (lf 13221568645)) (node (lf 3691421747) (lf 16912449600) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 882790748511567884) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 130851011411976) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 25840603750411) (lf 123156241842216) (lf 1062977069367787624) (lf 25840603750411)) (node (lf 35737953542185) (lf 1144001175226941470) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 1130511268676403222) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 7305649321597894688782) (lf 2072827) (lf 2072827))) (node (node (lf 1515669) (lf 1116979577059786768) (lf 1515669) (lf 1515669)) (node (lf 1441187619047702584) (lf 1008900880973955116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 138002669436984) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 127553281785876) (lf 3490079) (lf 3490079))) (node (node (lf 10920940896786378440712) (lf 12214255656) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035209) (lf 1117024657037197376) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 7231754255613330292744) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 101166076067876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 1335360) (lf 1062977067220303976) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 138000521609230) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 90169349013516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 149534722326536) (lf 1116991674574110772) (lf 149534722326536) (lf 149534722326536)) (node (lf 516139) (lf 98960341893160) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 891802896575283236) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 7231952417295469838350) (lf 2089087) (lf 2089087))) (node (node (lf 14966579343) (lf 810743593928343568) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943860034904130) (lf 8264961099116549947444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 1130533261996294212) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 8781397859094644441110) (lf 3457325) (lf 3457325))) (node (node (lf 11068532865973856059404) (lf 112161729380396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082885) (lf 9371909871923351961676) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 8707538817509052563464) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342697) (lf 1071953479478394918) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 8560181054193896308774) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262753647902734) (lf 1130494775062216712) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 140203773452463) (lf 891809492369981448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79791760605864921497911300) (lf 16107724912) (lf 1044936276539408440) (lf 79791760605864921497911300)) (node (lf 9002857884217955877012) (lf 139654620758136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248285167688) (lf 1130494775867523092) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 69827109511255) (lf 936857583540027404) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237015) (lf 963886881576763476) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 963880277192015912) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1130533259983028262) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 134149948997646) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 131948912050192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 954863182198341686) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 138004548681836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473729) (lf 8781532967083465801750) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 286736) (lf 11141038118) (lf 872488965)) (node (lf 8781505959783715651750) (lf 123157516910646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 891787500929466376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797121270128132100) (lf 1080971123556745246) (lf 129755526299716) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 9150368773764572102686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 1130537656821645332) (lf 1826971) (lf 1826971)) (node (lf 8121131065) (lf 6124994650483552600078) (lf 8121131065) (lf 8121131065))) (node (node (lf 100615985488019) (lf 14227767312) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 1144031961552699432) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 127555161251944) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 11812372500) (lf 3178773) (lf 3178773))) (node (node (lf 8486322024707295297670) (lf 109961766567966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 963880277192015936) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 8560036937906308562980) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 1597480) (lf 114362498285638) (lf 11074183301)) (node (lf 16308936883) (lf 117661166649416) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1130534357749841932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1126034063570387122) (lf 6789041407241773760524) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 96217938911371) (lf 139646432993320) (lf 15839395948) (lf 96217938911371)) (node (lf 11511308765289750364200) (lf 9150539910550412492830) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 7305658328797149446158) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 100059182333968) (lf 253979) (lf 253979)) (node (lf 175926223028280) (lf 819750793988456494) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 7231862349700968775702) (lf 3260709) (lf 3260709))) (node (node (lf 11611234443) (lf 14227767336) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 7822338331533634011208) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873069) (lf 792711608869699592) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490145) (lf 13959987236) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 15973351534) (lf 11208302727)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211594469526) (lf 1130511268139532302) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104933028053) (lf 936839991353720844) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161207443) (lf 963870386754863158) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1116991671687872552) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 1098968479434702884) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 7305793436785970806798) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 1116988373152940048) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1135006070465888308) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1130537660042870852) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 828759098526203926) (lf 3506479) (lf 3506479))) (node (node (lf 103915728511141) (lf 131952938975276) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 9298167936022699835476) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 6789140484234552836104) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260781) (lf 7305739406784581795878) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 108862791794726) (lf 1335429)) (node (lf 97318524510351) (lf 116560312827956) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 1130504670667014152) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374702) (lf 11812274184) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 109960357789828) (lf 16912769148) (lf 12348997688) (lf 109960357789828)) (node (lf 31339772698647) (lf 819741997224230942) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 1130504671472320532) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 1071971069919608844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044239291965458) (lf 1144046257687216240) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094074925) (lf 954875276826345512) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 936831195797438484) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1117002666804314128) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 7822320307239519846454) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803303) (lf 1704059) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 9002902903167637831702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 13086556176) (lf 1044936280431722552) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 139650191573046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 10402988040) (lf 6241820693) (lf 6241820693)) (node (lf 132507057856689) (lf 114358337060872) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112159649513604) (lf 98966985670696) (lf 114362497810502) (lf 112159649513604)) (node (lf 855785096552431766) (lf 7379517371482252951582) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 2056395) (lf 738675561106538518) (lf 2056395) (lf 2056395)) (node (lf 16712106216) (lf 936831195394785294) (lf 16712106216) (lf 16712106216))) (node (node (lf 7896026205551422750854) (lf 16643981328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 1135043453861691432) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 16845766774) (lf 7852630117) (lf 7852630117)) (node (lf 3162391) (lf 101165002326036) (lf 3162391) (lf 3162391))) (node (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 963886874261880896) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1130537662861443182) (lf 16040943787) (lf 16040943787)) (node (lf 3178841) (lf 91270471270436) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 11678277678) (lf 108863463276614) (lf 1105927)) (node (lf 8929043885775664726162) (lf 138551887888456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 10403020812) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 936830095748923404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95667109314694) (lf 1080959579020197934) (lf 8781713156148537688168) (lf 95667109314694)) (node (lf 16711622839) (lf 9372062969021915398174) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232471756) (lf 85222218448918) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020088513050138345532) (lf 8781397854696597929998) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302559) (lf 136347495235600) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1008901980485582894) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 138001058283576) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 90170020102166) (lf 3211559) (lf 3211559))) (node (node (lf 15771984011) (lf 16643981352) (lf 15771984011) (lf 15771984011)) (node (lf 630859) (lf 9371900862525073948744) (lf 630859) (lf 630859)) (node (lf 139104396091621) (lf 8707529810309797806088) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195235) (lf 127554355527716) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 14228414548) (lf 882806689953775672) (lf 13355835527)) (node (lf 134702859493557) (lf 131955757547606) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167561) (lf 1044920335231418382) (lf 5839167561) (lf 5839167561)) (node (lf 136905641074869) (lf 114361021595660) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243039678052057092) (lf 1144021519950659638) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056381) (lf 900819985864507432) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 96768164585510) (lf 14967038111) (lf 14967038111)) (node (lf 140204511576254) (lf 936857583674245134) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1400995) (lf 900818886352863248) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 8265060178308352278580) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 16845930564) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 1044931880640380950) (lf 3359031) (lf 3359031))) (node (node (lf 130304812916909) (lf 98967723868206) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 9372081013107238862932) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 738665113598590984) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 8781478932684030279718) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1098992669428711462) (lf 1335431)) (node (lf 105015240155279) (lf 136351522422836) (lf 105015240155279) (lf 105015240155279)) (node (lf 131955422757064) (lf 1130512367248523272) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946281) (lf 101164197019656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 17046683715) (lf 1044949475913433156) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 1080950779504033822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 127552744914956) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 327696) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 1144026463994478632) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 101166881374235) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 792724803814735892) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 1144050653250650128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1130534363923857512) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 8707908120375079010326) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 117660831105040) (lf 12349472824) (lf 4630814725)) (node (lf 131953275027628) (lf 14362001472) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135043605) (lf 1130484879725854732) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 1044909888260341768) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1171471) (lf 109962102112296) (lf 129755660517446) (lf 1171471)) (node (lf 31339772813353) (lf 963857187447767070) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 138000521674774) (lf 6510321749) (lf 6510321749)) (node (lf 16712007864) (lf 675618017350172686) (lf 16712007864) (lf 16712007864))) (node (node (lf 1237129) (lf 783713199668314128) (lf 1237129) (lf 1237129)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1130511270958104632) (lf 7852564517) (lf 7852564517)) (node (lf 3326231) (lf 1062963871201722388) (lf 3326231) (lf 3326231))) (node (node (lf 57728185999397) (lf 139648580960286) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 1117010363385823296) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 138005084815476) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342681) (lf 1044931881579905060) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 130855843790958) (lf 4764803079)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 738675560569667598) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434528969722038816768052) (lf 82472767504396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9346855575561) (lf 954862087988478004) (lf 15570223208) (lf 9346855575561)) (node (lf 499755) (lf 1116987273641295912) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 747687708499165220) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703804) (lf 114361021612046) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399822) (lf 810742494416699408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1130512371275055172) (lf 7047274535) (lf 7047274535)) (node (lf 3375401) (lf 7305658333195195957270) (lf 3375401) (lf 3375401))) (node (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 9372026963314640552008) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091565) (lf 7231799291609604079624) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211625) (lf 882802295128490022) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 1044949475108126776) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120885321) (lf 1098963530759962638) (lf 8120885321) (lf 8120885321)) (node (lf 134705544077493) (lf 7231952416195958210572) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147925139) (lf 963880282359513160) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 1008906378532012072) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 882796796832153638) (lf 15101321425) (lf 15101321425)) (node (lf 3187075) (lf 891790799464349710) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 1144013269854748688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 9150539922645040398388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 1130533262130511942) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 96767090540566) (lf 3277113) (lf 3277113))) (node (node (lf 6936768500368374268044) (lf 112161863598126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 698134917183275016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 936839991085285384) (lf 8523735087) (lf 8523735087)) (node (lf 3277173) (lf 936856485773213734) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286727) (lf 3277175) (lf 882796794349125670) (lf 286727)) (node (lf 8707709976289488437388) (lf 136351119769646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449665551) (lf 698140414741495816) (lf 7449665551) (lf 7449665551)) (node (lf 132507192058031) (lf 91268592222216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 40134926016521) (lf 15033983072) (lf 13960151096) (lf 40134926016521)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449786155080) (lf 1130485979774369812) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9298262528114529304756) (lf 8707745985290935238668) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670933) (lf 1144026468625399884) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 116553870213160) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 138002669289510) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 13959806990) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1008906378532012048) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 9298276004821570879540) (lf 5839069255) (lf 5839069255)) (node (lf 66527500509225) (lf 16845946950) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 101165136543766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1044926380934758438) (lf 1335443)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 882780301674709000) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42332338626565) (lf 900827138461597726) (lf 8707908145663846449220) (lf 42332338626565)) (node (lf 101717107859607) (lf 7895990176750040891422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1071941933398343700) (lf 1827027) (lf 1827027)) (node (lf 8121147449) (lf 6789068429939049660430) (lf 8121147449) (lf 8121147449))) (node (node (lf 12282159239) (lf 524304) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 1008923970718318632) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 108863463579718) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 828759098391986196) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531652258) (lf 98966650126366) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528713) (lf 9371954895824997842998) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129425608) (lf 15570526312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342663) (lf 792724804888477732) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 10603749406) (lf 1071964475265761348) (lf 10000375941)) (node (lf 3691405331) (lf 17046683712) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 1130512367516958732) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080497675) (lf 136350381572136) (lf 1099005866386817128) (lf 2080497675)) (node (lf 66524816023605) (lf 9150485867354883948574) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369933) (lf 891795194289283094) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 792724803412082702) (lf 2089211) (lf 2089211))) (node (node (lf 12416360585) (lf 1134993975837704208) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047702584) (lf 7822320301741961707564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1044936279022436408) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 134150351650836) (lf 3522847) (lf 3522847))) (node (node (lf 3154485291) (lf 524328) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 1135043453861691456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016382146554406048989228) (lf 936825697433911304) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375457) (lf 8707745998485074772004) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 548928) (lf 127555160948840) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122060220809414) (lf 828747553117241358) (lf 122060220809414) (lf 122060220809414)) (node (lf 139104664576181) (lf 792724803277864972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 1135006073083625524) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 900818886352863272) (lf 516123) (lf 516123)) (node (lf 1040479) (lf 1130512369127571492) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 7305739393590442262542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 819750793317302288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 954862082686713908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 1071964473856475204) (lf 7986798631) (lf 7986798631)) (node (lf 3522861) (lf 9002758787979561713686) (lf 3522861) (lf 3522861))) (node (node (lf 11068532865973856010252) (lf 116559775957036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323595) (lf 9150548947436481200212) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 82472499068936) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178861) (lf 96768164282406) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8707755006783841157158) (lf 1106053)) (node (lf 11142112669538808283150) (lf 12080119860) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1504262754990112782) (lf 96767426232328) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1144046262788374758) (lf 114361021562888) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9740205152082650513412) (lf 16644333688) (lf 127555697705016) (lf 9740205152082650513412)) (node (lf 9002857885867424645268) (lf 139654889193596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549304248956272712) (lf 96767426330644) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 69827109511223) (lf 108861046964236) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650327059) (lf 1144030866671910996) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 1117002666804314152) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 136347495432208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520135) (lf 1008906378532094006) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751456828358694338600) (lf 138004682899566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506497) (lf 107762206408726) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 1335312) (lf 882806693846089784) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 131953610063926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8929188018558074372242) (lf 1130537656016338952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 108860778528776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112711552835723) (lf 1116982328389730334) (lf 134153572876356) (lf 112711552835723)) (node (lf 855785096552530086) (lf 9371729702649489375262) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728715) (lf 85222084231188) (lf 1728715) (lf 1728715)) (node (lf 8121032761) (lf 792716007318929422) (lf 8121032761) (lf 8121032761))) (node (node (lf 118208171532435) (lf 14362001424) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 1117015860944044072) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 138004279984232) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 7231952420594004721684) (lf 3195157) (lf 3195157))) (node (node (lf 31338833174565) (lf 112160789856286) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1117002666804314176) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 15838961772) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 8707610890496253411364) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 1044943977013116998) (lf 13221666949)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1098963530625744908) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 78074720927756) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 139651063988264) (lf 15973613678) (lf 96217938911367)) (node (lf 11511308769138242388008) (lf 9371909846634584522782) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832804045) (lf 1130533258909286422) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 936839991487938574) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302683) (lf 4295294992) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 7896026214343152943150) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 1130534360702631992) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 7305649325995941199894) (lf 3309861) (lf 3309861))) (node (node (lf 15772000427) (lf 14362001448) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 7896161336625625464904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639757) (lf 936826796945555464) (lf 139104127639757) (lf 139104127639757)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 1441910) (lf 13355786375)) (node (lf 134702322573477) (lf 138552693194836) (lf 134702322573477) (lf 134702322573477)) (node (lf 122060220711062) (lf 891797947900542990) (lf 122060220711062) (lf 122060220711062)) (node (lf 139104933028021) (lf 828759097855115276) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1135006070465789992) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 90170356318244) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 8560172033800502018062) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 1135002771930857488) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7822320306140008218676) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 107762542362692) (lf 15638257831) (lf 15638257831)) (node (lf 3522863) (lf 882802294054748182) (lf 3522863) (lf 3522863))) (node (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 9150666041026793046100) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 8560027915313891016712) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162479) (lf 936849888703348774) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1044949473900167206) (lf 1597573)) (node (lf 105015240155303) (lf 117659824472116) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353741) (lf 882790748243132424) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341934) (lf 936849886690082824) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1006739467) (lf 16912449603) (lf 936857587298123844) (lf 1006739467)) (node (lf 65424767508519) (lf 86865713889310) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 882790749048438804) (lf 761883) (lf 761883)) (node (lf 113039213253971786519461942) (lf 114358605496332) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10256777044238822162438) (lf 1144046259834699888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 1008918473160097832) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 137999850324006) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 1117009263874179088) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 7896107283534492270646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 2056400) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 98966985670672) (lf 1062950678941237304) (lf 4630618117)) (node (lf 132503030849709) (lf 13422362688) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852433477) (lf 16845438984) (lf 7852433477) (lf 7852433477)) (node (lf 132507057660081) (lf 13959757832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828891447050372) (lf 107214463729704) (lf 13960265798) (lf 918828891447050372)) (node (lf 855784546461073558) (lf 7896026205547059920926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 747682760361295894) (lf 1663131) (lf 1663131)) (node (lf 136905574121656) (lf 8559964868217642598414) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1237141) (lf 16912449552) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 1144050653250650152) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1441947) (lf 7315693637) (lf 7315693637)) (node (lf 3211543) (lf 936856484565254164) (lf 3211543) (lf 3211543))) (node (node (lf 57728185999399) (lf 131951999451166) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 1117009263874179136) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 130852286546030) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211609) (lf 828759099465728036) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1006706695) (lf 11677491246) (lf 13288996934) (lf 1006706695)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 16845471756) (lf 7986667591) (lf 7986667591)) (node (lf 68727597867061) (lf 8559955859918876213260) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95668115988618) (lf 1144009973803499566) (lf 9003074085033454960744) (lf 95668115988618)) (node (lf 16711622837) (lf 9372080983420424912926) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 137998776582166) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 747675611388231694) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551816850382935736334) (lf 138546786926608) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 1144009971319963694) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 12349300792) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 792724803948953622) (lf 3260711) (lf 3260711))) (node (node (lf 8633859947400709554314) (lf 16912449576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 8265105225299742343240) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 81372987424776) (lf 132507057823949) (lf 132507057823949)) (node (lf 3228003) (lf 130852890460196) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 107764488110136) (lf 11208417415)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885333) (lf 1130531059349127182) (lf 8120885333) (lf 8120885333)) (node (lf 139104664461525) (lf 1044931879969292300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243039680132456466) (lf 123156241842240) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1564851) (lf 918834384642424872) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 138000521805862) (lf 17114587295) (lf 17114587295)) (node (lf 1148555359906676926) (lf 8560181040999756775438) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1466531) (lf 1080962874132037648) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 9371864822732938641460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166769830) (lf 138002669551686) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3424567) (lf 1062946279149895702) (lf 3424567) (lf 3424567))) (node (node (lf 130304007577741) (lf 100067235512366) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 9150666042126304673878) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 90169080578056) (lf 8523751535) (lf 8523751535)) (node (lf 3457393) (lf 828753598820581414) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 114360350326822) (lf 1597575)) (node (lf 131404458762415) (lf 138550545711156) (lf 131404458762415) (lf 131404458762415)) (node (lf 131956429430988) (lf 114359612276744) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792662171752) (lf 7305793433487435923464) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624270987) (lf 17047249022) (lf 1062963874422947908) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 1116979577059868702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 138002669142036) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 129751768203276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 11543085072) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 963886874261880872) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 101166882185272) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 7231871355800711905300) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 1144052852273938448) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 9150539923744552026166) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1099005862830047336) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 1044917584841736214) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 131954482479120) (lf 891820490170613828) (lf 9463472261)) (node (lf 16107577518) (lf 15033172032) (lf 16107577518) (lf 16107577518)) (node (lf 134704470319301) (lf 738675560435449868) (lf 134704470319301) (lf 134704470319301)) (node (lf 8892402629997261095088) (lf 127552476479496) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 25840603766799) (lf 112161125400616) (lf 1098987168649347142) (lf 25840603766799)) (node (lf 35737953558569) (lf 1080950779504230430) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 828747553654112278) (lf 6510321741) (lf 6510321741)) (node (lf 136905574121656) (lf 82472901722126) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1515671) (lf 810734797835190288) (lf 1515671) (lf 1515671)) (node (lf 17114325167) (lf 8264952087519248678956) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 891813891691561016) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1098992668220751892) (lf 3359007) (lf 3359007))) (node (node (lf 57727112224777) (lf 11543085096) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 1144031961552699456) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 16846323828) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 11812503588) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543626759) (lf 12215148598) (lf 134154378674292) (lf 1543626759)) (node (lf 64325524299813) (lf 131955086458956) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003799) (lf 747682759824424974) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 792723703766220812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224988445433233416) (lf 954870335466537012) (lf 15838658668) (lf 1224988445433233416)) (node (lf 499739) (lf 95661806960680) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 138000521789476) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054572732) (lf 1044931880103510030) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86441664369572064459407374) (lf 954857684640038928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 138002669535300) (lf 7986864231) (lf 7986864231)) (node (lf 3457321) (lf 936839992024809494) (lf 3457321) (lf 3457321))) (node (node (lf 11068316684945203691532) (lf 100067101294636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 9298276015816687157320) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 7305586267904576503816) (lf 132507057627309) (lf 132507057627309)) (node (lf 3228009) (lf 891809494383247398) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1062963873617641528) (lf 1122313)) (node (lf 134702859460773) (lf 136354475212896) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256201) (lf 1130537656418992142) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040563618513108) (lf 936849886958518284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408787) (lf 1080973874818842696) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 1116992771199516712) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 1130511269750145062) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 108861181181966) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 100059853537296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 9298113875234985246772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139051561) (lf 1071965573368102982) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359035) (lf 11812388886) (lf 3359035) (lf 3359035))) (node (node (lf 8707709976289488486564) (lf 116559910174766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1130480481410842632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332567834670) (lf 8560036922513145774088) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3309941) (lf 8560172046994641551398) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p29524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b207ac439000a000407a513f81f244fc24651918f6e463e408874a835b0204041805b00ba015c02a8ecd1d523b9c0b981ad087215cc2b78efb04a63bda8c4c05522ca0d6c040808300b6015c02a8009000245f48ae8ea31d923b4421c85310d5e094c1b48ed50f2e15c4380839b0f6e1154246515d82c2035a7b3c0810106016402d86af04a645743a8843707c23d247b38f6302e201342a681f10506064a8bec3b922e715b48c651478a6200240028001205710e48a383688ea3155c2988007000245742c780a90fca05fc386c70d0ea13a96040808300ba015c02a81730436086477d8ea91dce10e4129917f1ded02860a980a0960b3b54398c43904a5084e10b82130615094e00480010a62155c357917c83f30d84148805b00ae01fc02a91891d4a1cc40b4841b083e07e4582863702c246448b983e11da507e60b4841f0c36106c19e80810106016402d805d00ae015400480070002463c7b88f571d5e0d6c1dc8173044e3dd47bc85310aae16343ee87010e961e5c1b3836907c202a421c84371eee05fc7888f7b1e9601342a48283032607e41294ea58102020c02c805b00ba015c7528eb5026e04fc81591991dea0864805519980aa0024000918d0aaa15d42b68f21203e405c21c86a3232b14c48bec58f22760da2815c3610106016c03f8055000a00041e883c90ada0d6c1cd845522e63c847f7901f08721a9c07ac48d0f6e204439780f49d4b016c02e805522f92b76246914106d11cc63988add160b015c02c8ebf00b2016c10c8f6a95bb1cc48c48081010604dc09f8add09fe13f44e483610522016c02e805700fe01545828ea522e63b32752c05b00ba086480a4b0586c20a4402d805700fe01541ad83b9160a3a9409a9173073600840a880ed18c2145c1ee84b89d4b015402d8291160a0d8402b84630d7a112c7528ec91d463b44357843914d93a961b0829100fe01548b94b05a2720864069918b004204d42318d1b09712b761b082910102016c03f80550836107c31b82370c7245cc35e8b0507c202a481590230d462b72582cb0516320b047fc4731a312020c02c805b00ba015c02a8ea5083645e427f84fd026e04fc82b805506b60e548c6856d0e613a9602c8ea51efd464e3f091858fe21ee2752c29100ba04dc09f816b09fe13f482b808300b6015c02a835b07721cc409a839b004215d40698ec68e6301548c2845508c61cc425c918b1d491cc664887311a5d462e04f80d29d4b3a9476f873188721cc2793c25d16f91cc62988009000a00041b487970f321c0438287b70e62123407a86af1e4d46261b0829100b2016c02e805700fe01548c59193232a3ad40b0812523123bd48cbc35b07293ad675a82191ebd46260b09188a32b463c7b951938102020c4e483df06c2016402d807f00aa46448b98f6aa3230d84040808300b6017402b807f00aa0584092813f22e63b34764835b07720e6c76885550d5e44f28c7c161024a3b6c8b38ec6a31b0d6c1cb518b86c20a4404080830146016c02b807f00aa05ac4e4916108260f640699189a2e63b3a8bccf7106b645e28c3c5710aea08b28b9c17322e545de1ad9176a30b44e46315173835615bc2ba83cc8e7f45cc39f51838816460638887428e2f1c5c39f517f8ade06aa8bed04d229a3f82880c17303551b3e36086ce8f6344043d84cbd8b5e183a129c1cb029e05840668f731ee23d5c65e841f005215d418585cd04a614a28bdc2191d6145e67b88f5722ef15d41cb517582d226aa3d6c7ad22e720843e3517181fe0414014516f839608c28b6c4cf089545ae1ad839aa2d3452427d516786b615d41cd516582e615d40d651638f2e20443bd51618996104c1fe515f8b7218828aec5572279456e41087aca2b31e64402c7f10e611fae40287eaa2af132c1fe513fa27e1cba8aac4cd22a70c748a8c6c50dc1453e4088796a29b05cc8a5c57503551c4638887b08ec3205c3b047178e2e1f1c27d5149902a1f228a3c7990e0a1cc407a51458f361f143a75143891a45063cb913f90221eda379c6c70de544f600480010a620d9c2c7913b8f2e20443ee5139829e054c06951378cae0c5c369481f903e188240cc773101a20622d5c1cb045916a62d4850d0b5544d628c851f0c1d44ce286850f0c1d1b9e2fb86e72263188c40fc81f10421fca897c10906f2114a3fbc7110fed44b687688128dcf1b0c27385f70dcd44ae15b912985fe08d2893c17502ee0c2a892c1cb040543ae36185f721d5448e1ec84b8a2431b1418f85e70dc5447e2c18622a23b01c4069472ba21e0d1a389c7130e55446e3c48771902e1dc288cc35d06be12e288bc0b1030a081288ac2492221444e06084e921ed44460e5831b0615443e40a8788a21b153c1c047498e92442e40787528c2f439c1a646158c2a145c30b5109818243c206bc0d700320362883c787068d44164158791868e1c5638a87908edf1c543b751038dfa1f4c28550ffa1fe1bb2880c7f9104d43fe413876b8ff21daa87ec2110fe61da64108768a1f7109422647f58c421b543fa8815902e205287cc06901a543c636190f0a1ef0534194834b02ba43d63c390f390421cfa878c4e9029a17dc19a86ed02ba43be41487458f9e1d12876c821103d43ae19584e70dda43a61a590e7903e20843c3434f89b613ea1a6c34f05b60d32872c3d707f5) (ReplayFast.packedGroup 6 0x1740039014842f10fc22184b8835b13e40b5400784a6017402b805502e63b2476d80071df6086c2b981a8800f001c1298ec900ba015c09f8ee70d4e3bf2003c25300ba015c7648edb02e601540d68ecd1dee06a40d2850d054e0aac1548ee700ba015c6388c6f0102020c09b8ea90e6234440038eed06163b1480381e9031d06b602e825300ae3b246388c6f1db605cc0d682171d4a0a9c1548ee70426017402b8c7118de020404181371d52344477b8639048244540f68ec50efa09647518eec9a230204041805d00ae1cc40038eed1d8a401c2a98d109d4b094c02e80571d923b6c0d680810106017402b8137027e3a947768af515fe3b461df86bc9d9301540b08d051d913b360b9856f03513b2602e825320ad3a8e1df8ae69a0b086406c4b058042034a3e9c00900024652129c7d300b6094c8104395899e1002129c13f0fa6016c02b82531d920e543538ed6872b1f4c02b805b04a604fc76481371d460e545824c618cea1aea582c05700b6317c630835b0102020c02a917d1a0a0e6c7688ecb0ae22c121cac7d300ae016c12981371d46317c630808300aa115407a8d051d95094e09f87d300b601548be8253072a3fc43518ff6872b1abc353902684a701540b080d300460084008825322ba088410e917d027e04dc3e9835b035a0204041805b1d9a0e6c1ca81350a1a0ecc157824903223c3c7f58ff11fea1d447d44f0f9e323c3c7ff8f230efa3eb278cd0031e4a1df47d84f0f9e1e3c7c3a88f189e1f001c3988faa9d9b01548be813f02561af457f4253827e04dc3e9835b0102020c02d805700aa3f847ed8f1d229a10e48be8fe30d5e094c07a8fe508aa3c3a756c313069534460f6818e8f731ee483e86a321091ee635786a721911dee8c7877a8e0b1c143dc848c8fa7015463d857506b604ac1cd477d8a7e0024000843904b20da48b182cc8dfb298405489ee8df30c4487545ff8d8e1be21f9c0a913bd0fb63f8877c835b0a4402c805b00ba015c02a81ad07e60fb47598f711d9a3d721f6c29100b2016c02b805507da3dcc7af8eb522c90fb61ad829100b2016c02b80550dfa3d6c65b8f571d5a32e41d9839507da463428685711eca3da46888f630bfe036406a81650022027c80e45ff80b6016402a917d1ec2020404182090d4617fa37ec05900ae01542ba91650dfa45ec7b743f38522016c02e805700aa0fcc3e98ef5209a402c766c2191ecd1f4e1f9805b00ba015c3e98ecd22ba016c02e83f30fa63f7c0d6900d1ff5403e1ac817100a200a2806c05b00ba015c7668221202208240408083027e3fb480c84fd20261a9c829900f0bfe403431c83bf0841414e1f78637083d4066148805500b6017402b8ecd02c2034c0108135027e3fb4008918b0442404410483591a063404040808320a64034357913f084a404c2ff9019201d44fe25c84ff02d5414e1ac83bf0a8a0fb480ec3811df3109425c47d3852201540b981a507e606b402e80570fa63bb476d820900ae017410d8ef91df5401e040808300ba015c028804f1d8a001c7544ef982e60a44040808300ba015c02a8137027e3aa477381ab0a1a145c2b78efd1dee1a9c2ff8ef907de18dc2f681f11d8a001e12c80068fa708641138209200d001e00380010aae1abc29987d2a00f01741f981ad207e414c0b0817305220204041805501a6462c0088021026a45fc22a805d027e40c41ac8d291a4e413c2ab86af203a401c27e90550bfe41442a583ef083e0e0c30d84310b22464c2465007a00e12e280ec359084a41542ff90512033152c1f78382a00f127c23343f3835a0a4402d805700aa0fcc8b2900722ba3b3a803c29122ca45747658c6118be34161d9835b231a0e54286851708ca118c1f684b907ca0f74008837e87db13fc1f6841a87e744fc10481ad0102020c02d8057026e04fc1f98ffd1fc23b3c7908fef02c20884682901a9da7152c1fb837a9a0b341c682835b05220154069918b0022008409a845508ca118c80f84b90d4e3b4c76a90190bfe405c1da91729dab152c1fb83829da710c42218c7904ba40721f9c13f04120204041805b00ae01548a683f31d963b241d980810106016c02b805522fa463476885710d5e3b5476b85ff1da634461f7863708390fce09f820906b60a4402a81610442034c8c5917d22720044010813508ca118c1f983b3231a14341bf83ef07da12e46888cfb1a16345c68686af0bfd0fce8018cff1fd63ffc80384b90d5e17fc27f90010c6e0fcc20f514d86b63f7467a8ec719ee0ecc0b080d3231646341ca80110a1a1194231837f0702133c25c513f852231ee02a914c98f30014000913e8e5f204439747ff8e121ffa3f7cc7b18f212e23e9c58f0302463c3ee46fd87664632349c55300a20dfa2ffc55f0012001c296861d0b5a163c3ed86fd0fa61fbc28586930bfd3c3e2b8839a83f318e411f41ad83f20a4402c805b00ba01540d68f0f1f2245947af4f0f80b6017402a8137027e3c3c7b3900a9e1f020c02d805700aa45947678f211fde05840688021026a115407a86a7203d06b60fc829100b2016c02e8055035a3c3c7ae8f6782e60692787c29103f206b402c805b00aa45948be8f611eae3c3c0a28f591ece3d94815c631047d3c3e02a829122ca016402d917d1ec214c40418009000a00048158f0e835b04dc09f918922ba)) (q (ReplayFast.packedGroup 6 0x47a61f8837ea3cf0bfc17c82ae834b109423340d982e6036409181a4a383046c0144207875647020d4c06d02e608640d4420184020bc410350858c3a162282ec06302de46c482e9084a27f0eac89f51e580de46328f1c03b227d478601080b2a3bf01bc8eec5712319445619b91148eb71e143ad51b5836e46d28edc3d90801476677d858ca3af13cc39951c180761de489d913e9ecb06dc3528f651df6163a151d1c1022d06ae0b981ab03520a8c109513f86a214c489f51d58066023a8e9c15502d5473e1a991cea027192425c80ed085d1116222901286d30d441b4419b82de066a8dac16f0aba46d280ec52f0d5240725a0c17316814746017808ea39f11641c44b41854e2d028e6c07522d5419e03d91668fcb1f94390439786b60e5a637c06320cd200e267844c872f0e741cb455f89ba31ba005c55f00151fa62b5862f0b491f568df85a48eff20443f447538a7610f432e473d836a0a5c3a98f648e7320843bf82ea801716b434c8803101220443c287d50e7a142c00581168e3b1ce43f8871ca397039c21c803b01f1472621d848ca38f147c30951c5863a0a128e1c35b0ada0ef41cb519d82e62d02229c699233a1d6a227c44f093e114a8e0c73d0f0a1ef21c0c359070146fe2878612a37b12bc2548466a3770bfc11551b98a86169a39ac80f0e6946de023810aa36b0a540cd4f6582de3d923cbc797087220443db8490a36716b42e351b181ce045a8d7c16101a53b3610c8ecca35b146c28e8028a357016c04751a980b2023a8d3c04701694696408879708dd468e0b280d2a34301748bc519f876a16928cec78510111ffe40887d50a151e6e3ff879aa33715b41da85450b4d466604c80d4a32b15042d1519382de016c7b2c5671ec9452e2d786128d37452c2f4469783a60c2a282c69b0a0a1a5a8c4c03308dd45fe0b785670536066a8bdc56f010145e61a9856508ae0e228bbc21b1d99458e027814aa2bb12a41fd514d8a5a163a8a5c51f0cfd11be1a8853b086e0da2236c46d094e11ba8a3c07b22ed4516212846aa27f10e41b4510d86b24432863c29b218d1c7e80e805d0fc6023c15ac7c50e3d0ace15982f7056944f62a186b30b4d3b260b68ec8a1ff19fc1268510a18f05bc8424f1982de06d40cc8f19011d42162ae806303350e4e1ad8392a0cf05bc07382950336045c82ec75720b71fc439c428f80ea0e5a145c28f05de0a2a5a0c07b22952cee09284f508d52a465488b6d06322cea548c313061e0c445a046898946127419d86f48d0705c4024818a8be703040618a908a231a2428886828bdf17cc28785ee8def0bd417686f6a0a7104c265840490371b0426380a91d5e17140f2876590361fe43b24bb98cae19645dc47678f261d9a80ec55b0b1d40662a98192a027110425c5011866e0ab27fdcffb20223fec83e50118d5a431a806d07d2102187483f500b818617ec781500784221b0c87f47e58f0a1f927fdc6af0d52420a05bc099016d3fd682d905d0c3a41627f2c0d5039a02641024fb186b213242658382904b16f486642a1854220943bbc80d0eed3dee04c80b49ef3054c05a4f77884e19327b8c7a10ff720443fd477d8132034a3a8c7510ef93da60ba81cd00513d9614b819a9ec700742944f4b8d521abc8494f2586a6019c1c4474d8e9a1ff63f887fc9e4709241854f1d82e615cc2944f19a2161c62787c2f309711d2e3a588110e353bee88587da8f3f1e7c40787189deb006c5824ee78ad6168a76dc16d228a060a405c327068d1c3e387880a8da30c4c368436786a20d9a76bc80f0f3d2bd614b8af482ff05b40bf46d18d821b42324c6c90c9212e2764c2590a6600e40c047798a620eac2c74753859a1d4c40787789d8b19ec36f4ebb824a13d40b340bb89ee0d0437b40b98172004405d4eb98d8e13cc37a4eb7829a0cc4065815c9d6b168420a86449d5b0c9c7564eb18cee19942944eaf8632171436a4eab8626130426c8ea989f60d2c3e687cf0f1d3a9636284d10cda1b8a3fac4c70b7a1fd2370c4d30dc13a8e0b880430aa209e40c84ea1809e0df2688c42d08d51c0638d86ff801a1c0437f4d058b660f7263dc6c70dea129c3264c6f89f61bb456ed0ed0f8d1f4e004800115b91df681a86a720cd1d4635786a320751cce19f85fe8e6315141bd47098a8e1692221d1850e3902060b982a70355001e0038059010201747cb443f85aa1af207ac33b0de50206003805900b6015c02a80811ee63d7c75a839a81071c24399408180b6020400380591ed5020604180070102015402b805901ea0e6e2ba825382e606a207ac21904363ae2041c0810aea05cc003805900ae01547578f79044e06a2040c57502e601540d480f5000e016402b821901021a740418eb70d463af2041c639077216a2040c0f50432001c040808300b2015c63d8253028a0b5475e8ea1161e157c1dc83b31d6e3ac421c87d284a703d410c80070aea05cc040808300b2015c03f805522fa463475b83b30aae052c75887d30ea210dc7558ebb009a1544141819081eb15d41ad800700b2016c02e805522f245f41cd83b31eea11547b7800700b2020404180f50d5e3db48a381451e2103d62ab8173227a1f4c3a880f507c210dc7a58f111eee3dec02682830a920642003c05b00ba015c02a8253000e3bd4826900b02c23412003c25300b6) (ReplayFast.packedGroup 6 0x4bae39586d2a5d3443c36a52e78bee207a972c4af08014b8e083844ca5c3133496252df8a9e0dfa96ec573034d1ffe3ff87a0a5b710a407752d983623f8a96bc5f70dd94b5640a86d2a5a71a34375415f89d2032c0af52d18b061892967c7f70c454b362128468a597065c14f52c987aa103a963c5f9103d4b162ee9150903f207c3765181a302103a377c3350dd643bc0ae445f819613a436185fd081e1ebc3d987110f021d1c413815f08be1bba961c7b108114b062fe86eca57f1bb43d8840ea57b109422452bb898a195436952b989320f8a95bc4e7256544b689686d2a56b1a5437552b3865e4ac634786eaa55f44cc94252ad8ade069a3b7c76f0f654aae2a8818ca5530f7425c52a7809e3b12952c04d03154a8e08682b0a543151c0c6529f80f2465a94ec0e125371ca43a1479f80b60e9c2b4808f0f3e0e2294cc4390922461401d8799247d450e21c803b22860da294bc54724bf010c0c7480f877a203a3bdd25f04b61dea94ac5430a8a42aa075c0eb00514a4e0748254a52313bc37a528f80ea47728e4c6a9239147e621e91f8844f01cc113528d8aba1abc3bc51c78a32471a945c62d0b494a2601783ad247d4a1e3c3834aa50b15ac2d2519f8a8a467a93bc55324ed499e0269266a507003c0c8464b8c960952940c55300a248ea93fc04b06f949f62a980510705075e2da81d6a4f7086411d4283809a0a0c927527984f2064293bc051070149d689d8366a4e700441ee527187ca12e2937c219233149b61069224a4d70ecc3ec51af80e246ba934c545077e1f6255ac04f15691f6602587d8a4cf151c932c2770321497e12d925ea4c701e48b952618a7e0d9a91ec56d2479497e29e8180a4bb041c144525b87ae16da92cc56d0b49495e12482b08ef71dec16652558d660b6291ec3b9051d0a9603b923c835749540d5850d0322063c13481e904260c2c1528f66a4ab07b4139818aa4a71e7c0455251807609640c0524f8aa20642926c49d08d5492e286918ca4930c6c8925247820e43ea922c11f01dd490e021806d247949062a3818ea47f10e41b4523d8ade151c91dd10104a6064488a818ea473154c0c8523785f2080a91ac3c5246718e42d25231808a0f0404a522f8aa6063a916c1ef031d470e03791c2a457473c22c87058e0a1e8a006c03b06a2039c00691caa45301141e18094a44f088406a52258aba06e40cc440580b606e48e843ff87fe128420248178bbe18fa113c227102d3d4e22c8f52a4470ce415851cf80ca473a910c65f0a51487e323846f0d321f043cc521d84920a1290dc2511eed48660e98528a42f116c34c4fcb8a2e17a27a7cfcb1e9d48563c99213a2761622908c6750891483e2b585410c4e168a906c4390919482e3178ee6a41311648d8520786760c2a901d17908ae480a902c4cd0db5480e3d19185091d48062b8916aa36b018c8da47978f2e1e4a8ffc4c90895164e8858592a3fb132c1fd51fb89520282080c10101dd47e629d8368a3ef0bb415b51f5807e02527a9c4571ea547ce2538500a3e3093c077482190423eda8f4c06d10353f2e22c845b1f9510ce21991e38e8e126a89bc2d50565164e3ed85918b26140c2c84ac780da025255ac44722192a6654c8ab505862b1a897c06f232d203e037880ea25713dc0b3501d87b20282673cce519ce12e2809c33722553d962a086270b49341604d83eb1a093c66298858c9d8b152c1bf4eaf894e1132410cfbd036e3e9a40dc21b102f15cc129400d900a0032408c5750731203e2b68398901b1abc1034807a232404a06cc07101b11c7e02d8f1887530ea438f47f58d821fd23fcc55d1ec91cf602d873c8fe30c6440d47d986b247a23ebc3a520391f3e3608eae8f9b1b1476247c5899e44ba0abc14d02ad05760a6815c8daf1b0436b418382da060a0bec16d02f906060b6818086cb0d441b2436b86a20daa0afc14d02bd056e0a6815a82b305340ac419d82de06721c4c353071106660b781988dd31b0c37446ef8d861bba375c6c30dd51f0e36091368da71b0436946d58d821b52376c6c30dd91e4e1d591e28e8f1e4c3a347858f9e1f32385c7850e151c863c287208e0f1f1438347bb8f8a1eea3d2c7c50f491cee3e2873a8ebf1fe43af47298ff21ca23b9c80d0ee51e0640b87808e07205c38147a9902e1ea23c1c8210f051dd641087748f831fc4403472390221c8a37dc80f0df5142e3ec850a8f7f1f5c285449b8f86126a3c1c7bf09351e063e0849a85d71e0c17547038f020baa006c70300191bee37d800c8e0f1c1c006470b8e1600328f7c571072546861d391a0851f0d6c147501982e240627bbc6c91eed1bde27786f69d77053c75d4d0586ba3412370c6c50dc13ade2748eb69d9306f47644ea186b23a82769c3591da53b561ac8ed48e630d64398408180ee02028f6c56f0e1103be0a880ee8c9b1b2432641d782ea075a378c6c70de11bd636386f4834f05cc0d343dd86ba0f720c9c171032506460b88190831b05c40c6418f82e2063a1bec35906f90e0e1ac83828b6f1b2c2db46df8d8a1b7a36ec6c50db91b6e36286da87330d6c1cc425582ee0952217c35f085d062e0b8818a82cf053c0b346e38d8a1b8a1bfc35906fd0dee1ac837aa2f701dc8bd4ecd80e63b328f5c33b1d7102ee36380baa2cb01ec8b2469386b21a4a890c4d32241))) (q (q (ReplayFast.packedGroup 6 0x3382639cd47037e33824c2c1c11309319e6338d09036233a2633c1b9037e3372631cd47037233e262fcc0b036630225cac1c1036a342255bc1bd038230224c2cc23037633a2485c6350ade4dfa476c153029e086406848df83ee02ca0fdc54d03f6063a1cdc13d02860e6c5ca814902a212b4259815318ce26141e283c3077a11a4476817300da00a44858ab7096612942258149190a330c21c8cbb05e60c0446f490b89661294225814905e60c0464d8d5b0872349c46fd3a112160a1412c88de956f12cc252844b02a6054403681730052053c22c890d107a22a455b8ecd018231ca55bcc8f0872348a485d3a11f9923b625684b308d2052417d8301055a324c4858295035e2adc22c809111d92ade25b84ad094a12cc69393a119cd23b60a8815311da23bc014490b89661294225815102a6322c680890b19f926160a48b9518ce1504563809500d201bc4c28c5f1a0233d43f484071a1d261664984ad096611a40a4830105f60ab41828295035e32fc1158d2718c6116455b8984997f15049d087e919ca31742038cea992732dc0d78cbb274232d2633cc67192632fc0a884ad094a12cc0a983c3077a112c69d84691a7e242e21c8459121a242c048802898cf32fc25684b3012a01bc2348d3f08b2319c9ad8d4298cf324c25284b3089634ec21c839f179d2e560a480451a6e18d46338b95197e324c69d8cf900c610e4049939f0b5234fc34e839f0e0a354a633cd370c6a15042b780930b492e5625984a5008a112c69b82f306020524021828500fe12dc25682fb055a319c65a8c8919ba305c21c829501264e7c5ca839f19cd319e25984a5089606bc6458cfd04b24d1a1cdc1491a5a010c1cd8c671a8e33a40d78d0898cf319c0de81b719b9319e67081b319f10e6e021804526e64ddc65f8c93001e34dc8f48d4d0aae011469d802b227e0eac3ca8ed70e6a473c69f839b233a459c10c829108aa319c9bcc05f23614dde007804300fe06f465a8c89182e14c435783ab2286115422c916719c94dce1798301050a32846a38ce904b2358465084a50966112c9a3c439142934b60a4815105e6129418084b302a64d1c6508d471a5a4e841428ce9035e0964684817300da4dcc0148d61089610e446f53479a6e05240a8815327424d1c0de81b319f205cc036937326f200a29a3c4b702a212b425284b302a632d46448ce1036e33740b9806d26e600a42258ce306b64d1c21c937719cd4e860219318a73f18d42a09258a63307c498c539d8d4e1c1293cc55124f148ce2a392328e931d240bf539b860a0bcc0a980b5017201240ff5399846a08ea9cbc15102a605cc03d8028a72b088406b40db8432036a9c3d17b0ade12b4259807b270d4e4e13b844ca72313ac0ae538f8a5a06e42c640db82a6053c03980daa71b34dc31b84ad094a053c280816aa71712b4259938980f615d45a0938788d645aa6cdcceb037e366a9c2c14f02d54e0e67a81b91a594e061948eb7220f43cc883520f8ae60bec180920f05614dfe2a085a4a6fb030c5534ab799ea32ec17d8301029e347c1568295156e02fc5a7537b8a2a00a29adc54b008a0f049ad537986b612b425284b3028604f40a4844b192611a465f8d3b1a7e10e49bbc45912194dd616a931ca6e705440a98359008a00a29b8cd6724ce35348fc934b1b65499e6758d4d24ce329a9b7c65f0c99483e0b9920ea6db04ac0a5520f8a820c0425985af241e14a4359864ca69f0bcc180856f0b464a849a791010cde01341698288a6d700c40168c3ea6d3005c29453678dea183a9b2c05d07114d8e2d78f1ca6c30d641ad83cc854f0a9c09a8b4108cd4d7e2a5935aa6bb1564351858ea6b70fbc1bf535980ba06ec0475357836a023a8d6c15102a646b2929d25323414d5628b85f08f3f115c3cf535387c20ebc1b34c17982e01440228c08982f305c0218ce2a6a301648d8534f82a2054c0c781710a2600a29a6c32906911f36268831d0f991c1622b870522f14a062ba807b25014d2e13c818ca69311fc24089948baf172c2eb8528a68f0d7c1ad84688eef13d4099846a853b0c9414e83490eee1e2a2d9c6cb0b6612e29a2c1090cea113a9a1c41506e20f4299bc4150bb6134c212836d266e11248728eb0a6831094225533f86b20d741fd533d8baa172429446798cce19e42945007838e030c803533b8a321434342533987a20f242b6916aa00f0ccc2fe9006a5630cbc95853378b2e0e2c1e341e7895e12a423541e383ce0b740f153358b620f72999d0ed25ed3ebe6f88fcf03723eba998c5790d754cbe28f868684670cfc75c422f84660be411747338c121cca996c5c1260d4cae2fe8210a6530d1c993d0e70dd54c9626087c2a647127c235532180e63d9a98fc5f926354c7609582b0a6370cd427586eca63315340c7476f84221dbc2075317898e1b52989d31304214c562a6818ca6271d143b65311832e083a40cc81904c94c3e1748264a61b1da410852b189ba4ac2985c5c5098e1b5a3e7c4c70f9d4c2633786dea60f0cac40fc5f709ce207a982c5b90dc54c0e0cf90108b9b17642e68528a6030cac969c4e325a54bfe19586ea90170b1440552d789ce4b5a97ec3170cb61b4a97dc4ef25f30cec37a52e1863e4b8297bc4e9066a4b5a97ac2c5068d4bce2fc86eca5e3092414452ef89521002976c54b0701) (ReplayFast.packedGroup 6 0x33aa6adc0a901c1355e0e7925a9aa713940ae4d4d865205726a3c0c121ed350e305925a8fe30c4c3e787f1103a0b9469fc715069534ee19c830a9a5b073c2db4d2785720d32691c0492459347e0888d1989ca056a689c4af07f5343e2de93169a130db4680c107089d33f609182b099f30db42274cf58a5206841574cef85fe0812676c201040a072c11f4ceb81520792674c2110ed21e1a673c2492445339618d8237030e338e0e581fe8c07180c303852899c30ccc963455f8d86157a635c4d318d52b2e1d08aca91db0ec44764cdd8aba4e3a66ac05b26ad33461d393588f2f0eac3cb4ccb86664bca46fc55711bd330e19d931c997f139c80346ef89d61bba65dc1b7251910161d88404996f016c9364cb5807648fa62cc4eb18b1314e1978c52980f0c746034caf80e649ba655c03d24c1329e2a8934a9943150494a4c9b898a4bf264bc56d233d324e1d69188991f00ec8fc4c8b86324c2a644c547032132163518f4a81d309c40744c7d86b64e5a63ac051245d204603d881098e7014480c4c6b8d8a0fbc1f28f0f22a12b7697b8add069d319e25f84fa98c74c3c0ef4c5d89ba4b9a62cc3350dd5314e27192b4989f132c20b850098970c441a24c4989d643cc876815b05321baa622c675089930fe30480ba98770afc1a64c3182ba4a6c0714c2d95ba1baa614c3d50986126a60bc49d094e304e33a92e29817048c19c82ac980f19bc36e4c0386264aea600c5e70dc12ff619f86090de513de27486f50de20c8c2fa918102b90fde1a084f70de90bae1a0912a85270c940e3834505d60a4c10743e987d20fdc25c4acb806614c42ad808f07521c6c38c914f1dae0da423b9364956f13a48c18158930b00c429983a881d303a4325490980b64892476c53123121aa490948df8a5a42123f7cdcd1dbe06e4763469b8a921a6a3cec00f23190a9e6d78d3703e215341798301054e0a240c6479ba3b206623a9c66d0dbd1c2e00f8f628bdf14fc92844438a620d9a1fac3b326bd0d461d98350873745a436a435187de1a4a006c00d1a6d07ee67a81b51a3d036e02481fa801b36bc0068ab701b6319c1a885f501b607c498c800f0c6a0c1417d913927310d4631a84ad05f60d442d7856b26cd0d4606d8ab70a82343c65d8db7036206d498c81f101163534933802b031a359c9a58257075a36cc9b886470d421e6a06dcab7096e129448583510ea6036c1ad807b076a0ee49cb93871a9a06ec675804907fa17ba06dc3510ea635fc1cd890b07ea12dc06d84a5095a12cc3f7839d156e110c9b5870a8ea715bc40d821b003e01dc90781a68e17015c6258db701ba494a221c5410c6a15bc2d1890b073a036c25b84ad094a12cc98c81f1009a022c007818d22ee440416987ef1afe36dc6538d671a9a015c21c939c86a312b42b784b306a201ec8ce916b025611aa1a8cd8501b60d421fac1f711be02e402583f507910d462038c80854f013498c408b80a24c62006cdaf0736261447681790a9a4c640f8804d269600ac028818d04ae00340458c171846300c6168531075648fc35487990ffa1d4c3238c308117022c153813f19950a9e0dc813f196d022e0458ca11b3e358429d8442811706e41d88c8b1a260d4467e400d9b5e23b42a681f1031a095c4c2934b26320144026844f005601240bc839b095a12cc15380db08d62424045800d18ea316463e8c6b07620d461a891888117332c6618c8519aa022c668400d801a116c6d18d6f195e14c4221d28906a345648e5400d90f60d44657800d18a50d4602b844f029e110c6508cab192e30ec1d885590d46462421b921f06a2025c3ce8acb021e1c2a221c00d1892313c622808b87621a8c8c486470f35003602b80dd012e00346b08d6b07624724221808a921312b4259846b0056305c6018bfd180e30046188351239610e4073809700be116c39689090df523b64768ab7873630d2476c9850736317c1538c63156e23b403d8d7900e6326c2038d9b0c56324a476c9850736317c1538c63156e33a40188059095a12cc6d1846b11da302c38c808b073a0e9c4088d7898173b5c8d091671af123b64c2839b18be0a9c6318ab711da326c06e8c491b1207dc1fa80b8854f054425684b3029e01dc1534ab7837e0e6c62f8985156e003c40d8d9b18164e2c6724c0b880e23b462e4ab780b206fc1cd8c5f130a2adc6058c89005e0d641d88173096e054425684a50966054c9cb802919ce01cc2ad8c9b239e1e9c390808b01ba237c61f4c0b8a960d641d88173096e054425684a50966054c02793970052339c03b855b196a11648e787a3230a302c976838307de0f3a605c431088e12343548cec956f06fc62f8ce3156e05146444ab7837e1e4c21c87950f323b5c8c28cef076246843518ce5091a2d0422d8cb4930b0e6c6058ab7130a31ca55bcc13156e308a605c39b172a05e498c81f1009a003c40d8c8f0c6e49ec6058c171802304c6018c29184614c435783ab2286115420391671835302e6d381c11aad2e565ca8c23181606dc6094c8f983e350c0e08d888bdf07c42a68635269e17ba604cc8f1812302c0d78c1291bf054c46f4cbb9a1e06c46754c6799e206c468c4c5f98ce317c611479b8f361d4a64dcc75037e3172649c5730436452a631cccb037e32d25cacb9518c5323e64781bb036a3372647ccf90362)) (q (ReplayFast.packedGroup 6 0x4ade19992b6a6570ccc061932a8ecb0c64645876519d54f1627a813302cd37fe2fd91f88e031c040474dfb837a3f8a6f4cdfb1bd206f46ff53c38c0a1bca96cc4b10946112a93ac3e124e93ef62b585fe9f4f030c0704deb9bd63ef496c8e109bd737ac0dc81bf1f4d4f060d88e6ca57f139c95f53bf865a30c23efc7eb0fbd4ef60939302a77738547f481b11f7d37ae6f581b31bf14e3e18d8185271d18462b98610a77315bc2d153b78d1a1bba9dac5950d794ece215866324a14ec609e846ca75f092415652f7a5ee38529d6cc111a42070469753ab8cfe0a1a81cd0391c0d4ea66408c3501ba31529d3cd591b5206f467953a5838230da9bfd37f1d0503460348095002203429d1c42f09714a8e272833518a60444951539b986e06d468d426d84da0c2a94cc53f25314e667fc8e0703763ed20bcc179147d4e3e01f81fca69734dc88a530580da440297ec39d0b1d4b1e2fc8db721de4c6a8e0ce151b363fa2672c33d222117662ec8ce4a25704cc1585085a2ca3d9c03b846ca07337dc0d98e3e97b7092489591150d924e3a153c74d0cb9083e18986d282f3083c842817905720b4416b832b27324d2a0bcd085041e05e45ed91c082f30a9c97e8179041e373452e89eb015202e474192c70cde301c73d86350d7d373618e92c0854f083c153908497b70c444f542a797b6280a107cdcd02f2083c90c866f05ae0c7436290852072092488a8287094a4c141535039865628b44e88a7d18761e1c87692d69b9b05e4107921905ae421411f90390492373281cca2d13a2280c15f819714fa3f6c2fc92dd207148662ee8c06841f083c84282d12735083e90c938502f20c7460086c5041e4454963841f210d4bde73d80dd1dc548660bc9219041f42149cd92f706560d343c390f3041d4e6e963832b069a4e663c390ed14fe28b4347939789ce1baa90cd38503960c7436285dd046e33940ff924902e206140b5833d222209341379121243202d40128602a71f092488a83370d9633d29c5c675270f041c1454cef863633bc142537f81ba38729bbc2b1024605aa9b9c5a1079d4dc6038806902954dae6b780c125394d9e27290f6a6cb1784371535f8cf633e29acd2dd01754d5e17c820482f305e4540534f8f0e43cc6b7534b989627aa960c5db0dc14ade27392c082f305e484282d705720c4c19583490f0e43b41688a7f256e28b29a3c3291add4d06189911282f305e418991c121094aee8a3846c99fb46742364aa982520e3423640fb8e5e03de07d800301ed05e60bc831325760cac554824919fa0d2a951d0ef02b533f619b878721e633f44da84eb2546056a990d277262f127c2578402974b0cf475d4aa9a5760cac0bc831306961e1c3c490ed102a2aa40b5832b06260d2c3c390ed145a314c539833d1d7602f427392b314fe1da45278ba513a1046e083824b02354aee95d8178a62705dc9094dcd9b9a05aa3c8c32b0f214bf6124816b19fb0cdc67e507187c241c2916c49d25dd05e68428179062647068758a7c9553193c91686d314fe124c9598a2c82f3280c0bc8d6b155144ae18d81870ce60a1a554c32706260d2c3c390f31506083e76f8aa9041d3b7e1248dcd867233f20bcc179140536de2758dcc82f305e46b58a8317b732fc4f54ba5857e021c1a2871301c51e46409881d18921e423b4c5a10d7505e60bc816a841f4e444da417982f2280a105c121238105e60618a0306263ab43c4881502f2041c895922d0d7105e6756878d0ebe1e2440a878721da0c6c6b58313041e082c91692fd05120a2c17b8179174a2f6c5168c53164e065c3b44bdb9d7604940a58bd780d202523b4cbd7164e0afc3b44ba5974e2f6c59882bf032e1da604381c2841735ac1058a82841f3ab43c488150626421410585a1245a1aea105cead0f0e1dd43b48edf06264b1c775903d02c24c847c38ff9174a082c6db8a2d0d1e083a5d2c789102a1e1c87686ed21221ba4249862f05361b4c847869f1749046e08d92daa6230d1487a815aa61f0cc40ae530b82a2092c8885253819e494a97ec18502060a2a965d0211f360a5484352c7a5964b1c59752cb85960afc5d2420f945a27440cb92cb05d2083a97bc9d1059629fa979c1851ef54b9e32786d2a5c70db49a052cf8cfe0a2290cc23719ca4862963c2c115f94aee80c8a82a50f43cc94352b586da0ffa94dc28b252b31d4227528da1ea0572944c74724f7108c614526f821a052a8dfc50d237d49b603b8252a4cf065c15f8fdaa33f0bfc1788305233d49860698234a4a703340145251849a193291fc287051201340c7522f864a0d2a916c64f0cea1b4c2628a68a44b1b54911cd3f103948660e5831b0b5608c492481ff02e60264039939b030a48ec888851b2427092c014520fa59e1e328fcceb706624c4a8ecc4c714b91c4e389878ea39308b47b18230a25744ac53f519fa24e4864185516786520304618513f80924902895cc0314d13b7e1938edea10b35ac5415019987e05aa803c07507993d8e03991009e9716843214edf864a2d42763c24d0615373605f815c9553030c0608aa89b6f2d8c5978ba5064e4c426d9c1cd01a9369e09e83ce9b47012c1c14d9f883e418a6cdc06d1ecd35fe1b683fa9adf0304274815c9ad70fdc0b5426984d20c2a6b3c60d0a5135862fa8622884f109c2244ceb8b8a) (ReplayFast.packedGroup 6 0xc9c1928b52a9370d6c0b9949aa7a713549e95361825611b294ac1070cea4a549c5528da6c24a341e847918f221f3a9c5c2d72715491607e92449fc3383c0d88fe0a9471514a5154c390f2226432a8892a983153c1c1530f817e4c3aa5fc019001e02ca6d1c5750a510fe61fc8da2a97b06fc0d8901683ab07542db54bb89ba3aa2a5cc997105130b661684faa96f137497f54b585ee0bb414354b389ba0cac75454a182e25282979c31b03fe4bcc10154b1837233daa57c32b0abd4ac69588a32a95b130449b410188520402a55c429026952a625f892a9a77053c69d54a78bba4feaa52d27703de0ffaa51c04b070152860ba81fea93f0c4c9e35245885a491238ec71d022552764fd8485140d526e2ba85d6a933150c2a38286a92f15141c05495862227baa49c32b2445524625f84bd14b1523e3478a2aa91b0c7433c86e2977b092c5de53a38baa176c1c14bbd860609349d1471789be1c5c0ac4bad975a12145de41018496040292fc54d24bd49161259244a6ab14349aa548b88f6290aa44c329069551ee26084bf14c551e614582890636063a9bdc42b08d541fe26084bd14dd41c6838907e97170b0c5c5528da6f60e0a903c54b06f5368e2a58da29fe351e4a3d8a9f05822a527e1c10300a53eb6188831313e13ea60378e19808602526f7c0a9135d2f5e194928c84e7010c5eb426984e609a26f6c6c70492481a6f4cdef1c3237b40d981bf1bd138666f781c1036e37a26f6cded03723ea26f7cdef1c3206bc0dd8de89c333fc40d88e189bdf3f0c7d681b51bdd521e0b0814a9fc7521c7ed8fe3038237e2a43d4871c2206dc7045487837206d481a5485849603f40775349824a11a2038c07100e64eba909d12724260c2a4cbc78509f5264e9a48997090a264aa41c5190a1a19fa9d5c17102ee4eaa911c3132446083a9d5c5270a2a4eaaa40cc0306261caaa3fc4df065251f627d873f02b92eae5d58bb708fe2ebaa3dc2cb057e2ae2a3cca9715820b0c5594c6f8ac631ba5d5c48509022eaa967d3d1259d258e188831312c551de00d800f0215502e330940aa8eb0cac88292d2a8431344a10531598ea4c5434183fe9e1705ec7df4eeb89a23ac436f4bed862643da5c1c5510d012de65bc8bed17052de632b8b7896cb0c4c9b34b099dd61ab47864afd96ca2bf457582bb16113a7e74f80dd1e154dfe9bf8eea960b01c45828134a8e7493c0c8854d0db94f1600893c4a8e305246f5546f8dea127436f546d8022003c0694bc1858a0b245e05369a4f215449b4546b8bc651a633586dca8cf4aac98a86daa8bf05ac1fb945ea893139c0619448a8cb134422454638a921a1aa30d10518a50a8608882a0a8bf2a0c0bc8a1914fa50e451f545d83723fa2a2dc1490d7951660d98e309b6f0ccc6db53f789ea4512952d2ab262a1a0c63992a527ed2de632a8b78a8af08347f45455861e099aa29c30f06222cfaa28c30f0695513e18986d4a89b10ac233544b838e0c5438154498bfa4b2236bc3170dad511e40a8d0e98030c7c6005445863e197c36f5443a1ea4fbaa20c31f061550fe2109062a87b15342f440218042006c06a4bed8cb22fb2a1ac5dd28121b72376c32b0dd90a7612282bb053904660108013016904561879434800b04640028114a87719b48904b8f848a0aec5c75439861e43aa3a9c4d10ea550de01f80b4a86b0caca19c2c7069150c62ed86daa8570c941958ba6a63743cc8769391263602f4a15541fa1e6507a38fc3a70ad21c7aa17c3e9089150a62699428a85b19b435c542b8bea08d2a14c5e1284f19ac36d5425867617fa910c4d30dc21b7c2e785e12441508e2b68528a84319b436d53c5801e03528f0c339278946de02391e1236d507e3c38c4aa83b13d40999144844b0c9c625409d844a0272150c32f0d2a0a84629541b84a219847bb541980860642a0bc3351add4ad620a92b4a82b193c35c54138086052aa08c5430d0d503e27a81252289347e1968d1ea81b0cbc96b509180a248e25c7c345223609925b4d07b1dd6101c8484b6596d22d941628b8e96d30af415f8b68a81719c42945409840607fca03c049249d501601180150169500e1af835908914ffe33784d327fd3ba602480470509385e73f8e1701ba3ba26b3c32b25ad078618881e08c17182c6b35401862207923bec3250d1e139c993834c87971df403a806907954ffe18e923f0dc54ff6144804d050d13ae275833502b54fee18e867b09a21b8a9fcc03f158d4e4619a939082130de4084916ca7ef133c20184af08a14fd69f18043050932ae1ce8caaa7e706dc70353f187160f3a9f7c32506894ace19584e70692439c95953ed862643aa9dfc4e901824efa9f5c42527d30db48b646ef81821bba376d1050dd94f9e0ba817304594f9627985fea7c70a149e8818ea7c301a43be53df8a9a17aa67ac2490ce6198c67a46978d961a5a098c425099e0db4224412d826204b40144077a7b601dc11553dd865a35ba763c6c91d8d4f6e118822b0ae6440277cc31d2611075e2678ef8813b02740eb4edd9c1e3b7406e8e748ca3194488153d9885a12e29ebd0e727ab0c441a553d38c9219fa895c33922554f461428551051134ee1248d3aa79f071c6ff523f850e153491f53cd815217140f14ec19dc2077476053cb80fe038a9e4c4d30bb61b8a9e3c32b0695)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa625a84a307fa036c1fd457f8fd215fc026810719111fa62bf839d0fd216a43df913f03de1fb49348d2a8fdb15a400495088f7f12d425187bf18ea0ff431984028fd315a400487e7212254223f3c4a3096231123dfc307096a0bd425185df080218e4101457f8afe15a40048c25074e35ea2bfc56900120ec41d28c1c8ad300240218569191242442bf95031af515fe00485692122010c644839f2a06358a2b4c009073a15a43df857f0b0e1a4a3dfcd2b0ad300242b487bf1af61fa469447bf8fce01ac0048cc900da340c0348c7109560bf418187bf02ce0ae40db8295055a1fae4a680c1152915a61d285688f7f00241ce84a30962540ca8392771d464e4a2b4c7e700d201ac03680550fd61fa46858ccd0fda08243df8569052a06743ab905b0286482465147eda05631dc2038d9c8fd31f9c0368069073a0c1c17e85470fd218e411a823e8fd71f9c03487eb1a5e15ac698840718c91fae3f3801f0d961b240b894fd0a52151c1cf8d628fcf010c1ce80948aff357c1cf8d7680130e742bf8fa900111efe0a48d488b0f12d4251808b29ba10022bfc3b10afb547c6d4457b8b5a18742e345099b1a022c69543519aca4f7c69242cd852e2bfa004d5212a3e0e746128c1918ea42443499277001215fc296852f0af615f46138c2f0bbe19d4599400998420b342849521183253f42b88c2b02e2154c6198da3181a0e7493b84310aaa424412b8c752a3e309418382f50d8e0d443ec952304061f9c3f6877f2a1e442c3fe87dd0012161c0db865d182a09e461740098012066c2c5868f11990b360b895211832154c6d18c0d02de53f42b88c2b186615548488257073a0144a8f8c2518420d44a918c270fda1fac2d683ed0f7e191c6179279182a1a940db82970599548ea7e857118561a4c1ef8c7503b2154ca8f8c25060e0bd41a887d90406309ca8791b2aa430eaca8f83ad184a0e747d4551f82e2151ca11551d8c62183a8d2cd211a661aac2c891a50fb9546e36586c70c3618743078d30aa33183c6d54da38d961b241ad8da2a5d31abc6a845bb89824ba21b2c5bb06c9544e36486c52a25545e3548778aa2b1aa46b655119b021a7c6c14b838aba016c69280330a622e0c69995110d52163a5c1c5310d921b1413c85510d0e2e0c218869d06d244eca78551384f22e0aa11c6cb0d920d6ca1140b7809207bc05b53df8c6e4f7a5adc02d005e30f25accb5b0bee2d62a88c7e3056a47529a9c02d0a5a4d4a1b3c3e106cd4f7e36586c527bd543e36586c50c36187461393df83e24f7a8eac3af23a95436296861d0b15542e6ba83a3186d5426a848c19074e3572a84c39f075a3072a83c3a51a81541635186af1aa9540e1d283ab1ab9540609e8ccca9ff35040338cfa9a0f341c0338d76a9fb1b2c364817106b2154c29454fb8a6214bc6b654f9a4ee104c93e4e1980da3862a7bc417017218c473d54f58a9e4c521cdc5bd073553ce21b853b0cb91a6622b85650d3153c62ae858ea9df09dc341479b8aba1e6a108c32706960b7410845f98bf2157a9e7c0cb279d53b618c85bf073553ae060947ea6130c742669308a9cb0b049f7436b8a7e0daa0c1c0390a7a060aa03c279280d538ea7194e51c5d53a614a88d8a9cf38dc1d390b6a7334e640da81af1bed53961d6909aa9c70e7c1d38e28a9c30f5c20054df835e3fa2a6ec1ef18e9536e0f7913e9e4b15a479254d9a14a0e7c85b474d8e9a0602a6bc2611e61535601e8182a64f0cac2719327293d534e8ce8f8f052a4022a5cc4dd29724bfaa68ce0b073e383259ec3e103ba2cf2a67c4ed2599533626491f3089147d6a5f91f4985b13746164edb899e11221b5cedb06d552b67e690d104b6421aa54c041158d4cc6265915d0a014c5626490faa5d31374189832b09f61f243e888150e2a1b4c1a4864f05721aea882c3130b7e4ba49ea4c5da95252b425e892d124e4c5449c832b18ba24d43369121123e0c44a638933220a0ae4a6685b906961e343fb93310c49533688294ad097a24b449393fb12460b1448e5105a95a52a425e892d18ba24d43369121123e249ca6391051265531e2ed9420a20b0c4498a910498bb249c98a8939065652b4a5494c70b72176c62e8932a98f249c98a84bd125a52b49fd8923061e0b1ca6694c712655336493910592720cac88292d6a62b0fdc98a53e5869a0b2c48e5315924e12f4496882f106652b4a548493092a246c19494cd126a4c54332867b0cee248c18782c706921e1c8798eb708f62484497833f0c164f9298ac495092652a4a5684bd125a246ca668935097650c4a549315097a24b425d84f908420db423d94cea99b19b489087532852247c17782ed18f6533437954cfa57a24baa66c82f106617d43058921038e032c198876ea9970cfc3795315a95252b460084bd125a1f34491891f123a4c540bd8fcca99315b41c954c7897a24b44178833295a52a4242847b12524cdc497532986564ca2a62c30f058e51d2a35c5cf24b550ce19a92d2a8070c3ca195181819646029afc0cb1bfd4a0e0d38f670a1a4a0a9a2c7150699487e083935e959701745654985837e2612668c03119a1476618f946a9a87074c6a1476d89824762149c76d0525318e18a8c6288bf0cd422f52118d42487a1cdc4c107352d361978b4c81d719d4a019345242203ac2274b538656) (ReplayFast.packedGroup 6 0x241b28437087235446178cad0d5e04e43bc8cd30fb63b5c8e743658a0653ec25884a30892156c06c8055070a002417a86c506062c2c4608b23079a010c234813905120644574854d06ca35444068cac86cb156c1a987d70d52194c3ee87db040e440c8a78365194911a61c284ab096211a458f845919821abc35f8b208a07036402a8385001212ac25184b11ac6140c2248da1086e2c2c1e685690b8e04e42348ccd08b22c7a2e3cd491b420bd41818ca30b5b0a2412e8ae88a0701546b180d9070a002414180eb25b2328c21c8b0b0a060f3206cc0551b52036434e86a90d4636f4075c5511191036606c800901d630640dc8cff1a4a24349ef8d691aca237c3ed848d9dae0d468d08d7081d70d442ad8055070a03641e686c90d8a1234075857f8aa20a0c13c92d90d0d03ae07593df1a7103ae69c84b1094611242ad8055070a03641e680090d8e03ac6d68c27086e06e44768bd51a1a24342fb8daa81d712c4251844900aa03641c283cd0ab615fc2d680eb185d16b600484b509461b1421b8bd30b5a16fc2de8b4710822f322d6c8ed186d15fe4868c37001215fc6da88df0fba453c9a9840718a232bc63f457f8ab623b430d861d0c2236ea246d3ad182a4f7c0dc868b19f612346a888ed0c3618743088d4e891b002425a84a30aa20a0c69192d9192a100c2468c4286a301541c280d9079a002425a84a30572070435793ad183215fc9ef83510aa20a0c69192d9180a100c5ff848d88720f845e6435198320ae41c283cd094612c42248c2f086e1aec5e840d980aa0024021848d0aa20a0c4648ea3031e1a7428180d90a6216b464a81b7191a32449ef91e903de32946548c3d11be00dc93a40d98012015424682830aa2232475185030ab61a7469e8351036e33fc69291e91ad2237c3ed8ed7239e101c6628c6d043203622d6c48d1d46356400480550086123414185511192493c12b85030a621a742ad8793229e1f742c4861b0872063c25a84a30a761e5c27c8d3527be07bc201841e8a071a746b18ca3087204f466684592456140c8a1453b88ae31e49ce448d80aa002425184b1089212346b18da10ad254046a486ad0a7611648a18143194515a621b853b070a002425586c50962051c6518cb50f3220148c2814108d2333422c920d2396195c5f4448d8012156ca7d848d1ada15a48e78cd302821234004855b29f635b42b491cf1aa206dc3578d151a664f7c8f48dad0b5a36d22b4c0090f421e948a787e3196a32b40a38d51036e1abc68a8d3327be47a46d688df1b6914d665c81b7198112362b494fb0012171c24684371ae233140a087f8891b15a42e380550a6a1a6424681411989123622b86a9001212343db87b5229e3b5c237800122f11a660a08cd68a6b12ac1c284b108ce1aa425184490d7614d45f381b708ae345a246c0090919171e25583850962119c354855b0946112402a800908b2473c3d187c10b8e10dc35a8be68b8f35c467f864705361a622b4c6a90ab600242b491cf0f461f042e38437087635c464c86470d320a4414c93051a7a14343f445c7801248aa2b4d4fb0d5200242b4814119ae331421b84570fa61c122b4c0550d76171c2b4453589560e1425884671aaa14d469e45698ad234d22e3c0550d7612ac1c284b108ce1aa4251844927be47a43ff85ad1b7235a429ac4570a6916b6a7d804300120bd418188df0c3a101c2d687dd0efe244409c82890322062c28681d903de06a42e38c3907c231b2488c2fd06060ac462d82191b3524363188610920f01748e848cd855e06d457a47f999fe34f403387f8908307bc20146118d961b1c10d86108aff15fc613483b828230da3f4c04d24c91a2e6a581c1184d142e6cc93df1a5d03ae0dc8d1480ab23342a380550a1603ac46485688ca315bc15745698962128c22484ab070a119c69285691a6514d621b8be681d712ac1c284b108ce151c36586c9094605c42cc85290e16009400b8c8901d6349422b890d087210dc64882831a65142e69a805580aa151c1a984a30d8a12c49ef863910763b9c2d193b90aaa210446484490ffe16b43f485350a1635c46de8d17086e324c0b78bef17e219443ca45358a6e14d46b6450b8b5a12ac1c284b108ce1554363835308ae46845fb8bf912221e94345850a8fff12c4251844909560e142338dad1aca15a486f47e98962128c2a388c9089201549ef86391dce168c420855527721fa41a985ad120e35b467f8d710a6a05bc8d086470ffd241e4838dbe921f06d48c949078d8a1b1c21b85f717c616f45fa48c98d921b1414192d90cfd21060048d691b5636e4019853723421e848a7846f196a36d41418ca890771fa431c93df119a01542a386cb0d92128c36281710b3214a43858025002e063c64481ef01d6223448385f7121e20ec43980250d8a16f446482d710823134621881b036a3102420c3e101ba35a49138c6c907721042de883a921f1b2c3639518920f1b1436389071232243c2de8d65087210dc65282831b592a566ba91891b7d233669c86390fd210723fec5fb0bfa2f722bfd3df1821015661b8043078a025402a857f0c7234e22bfc0090b521a7420e84210fd213e49018d348ad310dc350845717cd00261ce80090ad215fc34995088fdb15ac94547e98fd212d425193df29b6100a2bfc56900120e742bf92772a11)) (q (ReplayFast.packedGroup 6 0xb3a285c47302f2254a1f6cb2d08e62cc2167c4dd09f6524c3e482cf102a0fb436787e12299101612b84310cea27540e0856886cf044405b83a900aa00dc848800924ee19d49d28b0e822302dc1d480372122015413c8051001212ac17e84a3060612c41e082731c323ea404a9277182601ac58792cd055a14d40b38bd91732044454c40b7806e424402880090956128c25880b707820d9c04a9277182601ac9668bd91b0e116466d40b7875200dc848805504f2095ca7e8553001205c420280b72a3e368c612850b1a1502de60e8d7b077e02da202c0372122015413c82830d920bd43628303080a49dc76892ce8a171cf46d24405875200dc84880550506095c00484310cea10141df8ca30a763692202c3a9006e53f40048b0f1b5215bc9cd43a9806e424402a827929fa00242028c1507523524a8f856f077e02dc6aa94ff24ee10c43824405806e424402a827929fa1554028800907823ea404a92771a8201ac218922b19810ea601b909100aa09e42a9800902e230541d48d411b460ecc67d9277037219d458743a980aa0a0c01b909104f2325460a802f0aa60d6400486cb0d9201746aa91a10e0a1e9c3d284310e421f8c93e8405011e0fbc67d868b1e3a237c6a740d9806e424402a827905060024a7c84310cea0ea434983c1077e0ecc20c80d90a16153460a8d4100ba1c146aa454d8862095c2a6855b0ad3301460e853b1865156e20c86c503822cd458c8b330b7a36c22a6cc251af601749ce8da48a17002401b909100aa0a0c13c94f90cea0ea434983bf06c90ea6209841708860d9452942778d5e36a202ac037212231d40ec850b0aa61fa425184b1089a49dc1e083bf24fa0f7c1f883ef1b520ecc1ac800904ee30dc5ad86cb0d9215346d68d810a5a0ea40dc8d151e3a01546da454d85ae32cc21d8a6c8a1700dc2859277077e36a401b8c750a1649f41f8830705ea0fbc1019277082a0ecc1df83c129f2154c1ac86cb0d9212ac258854d185e305460e86ab0ab606dc6068f1d18561aec2338c332a1e115c5fb455b985e3054355855a8a9b00dc28594f924ee0efc1d98d59038215342adc4ab09621aec2338b21165211cc597454d8d564ba2285c03721220bd4181925c8a0749f42c38d2a891b0e2c233446f876e44ba234c64722f23dc432e44438fce16a21b3c037076e3ea21b2d5051b510d46353873c81d704f4077405591be1f7c2bd403780aa00dc6c340b79a820bf4181856f1b06233468140378afa35d46cb803700aa361c1a88c36806f00dc02a8d86806f00dc6cb80eb0a5a02dc6dd86cb0d8e15c430c860f0272082430d83672962002467b805b0f3502de01b8d97016e36ec09cc6cb0d8e15c4a8e40b786b600dc6cb80eb00121b2c3648171016e155429485510af201fc9d680332a36469205bc57900fe4eb40758009016e453c3ee8751229902de1ad86cb0d9205c46988571192614a42a88d32806f365c075852d0af2002430e855708d204e423780371a4a304469093ad006612342c6914f0fc60ad4476879319aa0d9469940379b2e11bc09c84690aae03ac30e8c37091a453c28180eb0a5a00240b8850b038216343ed87e322160ad401b8d6d0aa2368c6b8890f19fd00de2968009006e0024019844307be07043c98cd523aa015c1b28c51016e31fa1b2c1710aa20a0c1b2450b9a7a35443c982831929140e6cb80eb027211bc2348c37091a0024281448d8aae1874296800902e21f742c6858919ba070467d8da30aa21aa46a8446f827211a42ab80eb0c3a14b4004846f0fba1f6c8a7910b091a15341b3850b183230bc01b8c8f17fe156c602450b8a9a453c075852d0012142c65b8cff1a2a00dc6478c41191a156e0f794ee8a1703ac8a7854d0012140c2968d150a160824484454d8d921b142bf450b9ada31fc01b807523323142281d14f0c9e2a52246c00918220d9c67b81b9170511be075852d0012162434e951304ef1a8c3548dbc827311a42ab80eb0c3a14b402a80091aba34a460e813904ee453c3ee85890d3a544ca884277801200dc62381ef280e1a0c6c08277191e327209cc0330aae187429680091a82070478c87dd229e00dc2218c4707be04e2234c05506a2361a1b3c4ab09624e221b2cda3191903ae02a80eb1afa4f7c69440ebaa3e142c1ad86cb0d9205c407585710a5215346d840eb9a724f7c6b28dab0aae0d44613803306ca359400483671b5a0a0c0758ca50d3a081a1b3c46f2276545a1b2d3df06a2309c01980090d961b240b8868b037234342ba919d01024da41488ccf1b5a437c22d921086a30eec7d4413983de02e206cc6cb0d8a50f202ac0551b2d00de01b836680ab0364281855b00aa0a0c075869d0272081c659413980aa154436486c505064b6434382790a06156c0048c991a7a04e4662806508b2473c3d1905b23620a646b8413980aa0a0c00480d9193204f460c805d23a2123438c40558a06156c06c8055070a0024a7d83652a2a35b42c787db1dae473c66284690876326409c8351183111a66b684b10946112400482f506062c2c1e68139193205042d68d3c86cb12c425184490a06156c06c8055070a0024565836508d22c2c1e681470ad21f5c35487db040e3b5c8e78141190d15a62ad8cad0f261e5476b91cf0282334a234c437087230bc0a38cac86cb140c06c8acb0ab6) (ReplayFast.packedGroup 6 0x19760b488870cba0d6c1af83668fbf0ce409182d124ad1f7634692fe8faf1e1c9a647d388c237023dfc4ef0de11e9626e8cca8bf30ccc2fc479b9dc6515c836479989ba13ea3bfd039036206fc8144779838206f46fb472b90421cac0d78dfa8ebb38dc0d890208ea30ccc2fe80c3257d1aae18386aa8e9b3f847e6472b9fb606cc81a4719865e157a36ece290dba38ba382c32927a91b761d08e3e8d9f02cc20146ab801207fa34cc2bb061e510c68f468ba88e1e2232ec88108e621e2234c2d508d1148619f85208c1f0c9c1a5460989f235aa2f4c31f22a1171e160834c8b470d0475c458f81864b222c6ceb707aa46022c3c009247515f633a8d008ae70c7c2ee86dc8a770c7c9624525838e032c8fc45218c1208c228dc5dd19c5144e887934c8a07134c77c446984920cec15844438caa101e18992ea87530c5c3958c9a802f005c43443658b421af200fc0bf066230c200bc01f10ba0c4c00b884d058a0d249a6832b10920fdc44f4359858a0d3200bc78f0f0a005c00688871102130426c84fa803f005c0068359110e2204260801f0f122054107864f08e6340443c435d857e4fba00fd49f0626227c1fb94891091005e00f83a9038a005c44f41c5801a221a00bc017038a0aec15f88b6838b1374260831327de00964cb878e802f130418982d7002e5054107401786b64d841d48813103a1c5400b801f057e233c192835f18922cec424401f86b64d844314017a7de0d2419588f4801b21a42e3835b06b2003420c83c9002e13bc28084c902861a0c2c385a1003d005e00b889e803f1494289867f06b2530c43c90af08723d1a00bc32b001a171c2c385a111262134165801710561c541a48313062222649708852802f161c00685c70b42224c195835b06be4b4c2d68880801b005c2f484cd003e0bcc8a885b9001a20d200fc3650049005e01285870b8e0f142f480250b8e104c00f8017038a44e49d441c58d8a110a00bc6c5002e3de4221402586ba17a42668359038a0ff4012801708d2179c05941c58a42146c2f486830c1e1334281850109e214ec0e288ff120a20e42c688a6838b0d6c1ac83c9038a050c2b941c58bd21a0c2c384cd0a021484289868b0bda0c7c36f801706b60d641e4807f0af2146c0a4813d0286168c984924f1f9a213420382b3032a13c4290851b0c1e071432e88f9058a238a0e2c4f1038a1d74879857d122e20fca0b88ac8afb163c84044078a36144c2c385a30d3a0d6c1ac83c900fe17a426685010a7613c4276868309f2007c88084070d3220f447793bf1151101e28d801f22021484307857d035e406c2038ece8b1f13c426b85f70b1d15f628d801f22020d6c355857d21691aae1ad90148afb06bc2be46998a060d6c1ac86990d561b3c22d8f828d9f019c90146ab9e664a6483a46999fda3fdc2308f588d170d6c1ac83c900fe17a426685010a76148428d86830c1e13e428185130a4a454436d82ef05da0bc418f831d029204f41208685056208c434e868a88bf0f5422f468ba0de4704771905700c2480a341c4cd0c2313bc28045e9906618442818587111a1a0c27785010996148428985e91132209443946838d8e007c221913910da005c01283c5082602d49d4465d804a007c069889f109216344194611911a05a442488332212227a2c6c5f701823c0a2c3c83306b20d6c2e383c7079a163427e858706cb110c36284ff06ca21a4446889f27da22622c3c07f029e212427480c118620cd42c345c78a0621b22d6c4ed08cd163e47d884322ce22c22c6c35b06b210641e345879092227c97c93bf10c515fe1ea85f7066a030495f457d852e22e22bdd0511f76077473945038a060e7400f8017012915ce1ac835f23fd15a682783ab207d156e266854d89da140229dc01f004a468a29ac3a707620eb484c452f89e612e2285c39f074a388a284c66d0a110dae01e836a8a130d641af94648a070d641ad94e2875313cc1d4444386ba0d7c221446989964cfa221c4ff09fa12e2202c39f1c550fb611b924887530d6c1af846686cf13d49a443658d8e13bc88c42cf878a18e42d442838ab20eac29886a3242909de28685170bd9044629e803d0e9a53ca07dc0dd0111036618c85bf09821b5205bc44b25be113202ac03d06d100de028800918fa4a02004c03700aa00242188502801301540888d45006e53f400480b71b16547c2b780d8816f01540888d45006e53f400480b71b1e15c42b980d99aee341c9ce8d92816f0154695805501b20a0c64f80b7006e424412b80090116363446f80fb0fb9036602a80b7006e53f484882570012364429780d91b1e09dc46f850884ef015401b909104ae02dc6c8852f0fba1fec32e86471b25044602a80372122154c25184b104f21fa4226850281b315c42b98d771a0e11a46c940b780aa00dc84880b71a8a09e46c886a11b2502de3538d9280ab00dc84885530d921b1402a828304f202dc34e867f01b21a4c3ec83650f7e110a06cc03700aa424413c8d59006e0efc13b80b7806e0d9c06c83b3016d036601b808b1a7102de08880b70752036401b909100aa09e4141864f29fa155463a81d90aa60d6400486cb060e1b2417a84ab0d8a1b1c258840524fa0f7c1f8820308ce0b3c34581c1036e14b46068f1d1856543c46f87df23650b3e12b89cd07da142c5938b2b20fe))) (q (q (ReplayFast.packedGroup 6 0x1042409cf1108b23ca2406c1d328d520162e287fc90031834a6547ff821a055a39fd4170e7e0d3a22fc14d08bd04be216812f08d51ff618992248ff71c4c07243f5899a13b428094210cda4c5495e92cd009e0fd23fcc31d0dbd1d268c08eb6806300c40d8805b0e92066a14cc299052a3f9a3f5cf7d052e3d5a3f3c093012200a23edc53100b606e48ea87e529e11f4e18f944523b245442e882ce8f4f15ac7b247a380ea465a2d7c5af0ae20b3a07dc649042e1a1a02bc057005a03ea3d0c5a10d691bce3a9942105de0bb463d86f30c0a11423cfc31329111e5618186c505ea002414286868e7b03041ea8ab68e3b13b40d2400d801a5232386c00d26251c2e00692128cf30034775460b801a502a096c00d0259082e006820a8c07003491045d7801a33d22e6c00d0c15159600692528ac300348cf4533801a2f6a294c00d26c512d600685cc894700343014471801a45c2228c00d267910f60069336880700342eb4399801a19e21c4c00d1ed10bf60068eb0859f00342944029801a00a2166d18d0a2e0f720a3c05901ce1c740a3420789e61bc20ccc04506f9051e01891a882771b2425186c509621a04288854f089504462b79304810301741d3920280cf512c3c4406592b603045514061801233dc66f81b1182101563fe8b588083002467980611b0e01540a38cb300ca35d429f839f196a1e5476b80411a36019c8bc8dc0808301040308d87010236a402a8147196601946ba839f087212c4251844b22f6044466d87d3179d019600680611b0e02046d48055008215146e08565028e32cc0048cf30d961b2425584b108ce115c09d806511fa1e8c294905b0ade346c0d88067186e050466d829b236104ee0408da90a8a01540a380611b0e010425184b1074e30dc6cb8045070234e422686b3059d01560308d87008212ac25880550276119c0cc83a71075066666d8dc105fa0c0c2018d1b056e0a6c57d405580c2361c02a813b88ae370202ac0811b5201846c38041161a01546dd856100ca1e9c3ad81111a36019c0cc86c70bfa2c4a088c4ab09620442032cf250712346c032917b19b501560068b0d010236a40308d870082002467986cb0d9212ac36284b10ad622f4588913d0a5236fc29585451aea01543d08f251a3604468bd847080ab00f48a7918f00aa196c0c0408180c2361c6e08457074a12c42558467149901860048cf300c202046d481b302210206030814719663704020800919e60bd425186c5060612c42b6913d1b7e0a3413080811aea114421e8b7f11ba508c2a08db10c8e14f435094f316fa20042cd870d16f616fca6a4081801a32cc0048cf31b7e098418182f5051a1b2c36484a309621514294844d08762372030cdc109560bf418184b100c235d40408cdb08d6116c4088d1b056e0a6c5cb83ab075a36a44078c36810301846e0808124c636a2040cd75008215643518207027632ca030c0610aea15b46d48081059a0ec409e8c36859b01842ba856d0102346c3858399186d02066e08da90d46346c25582fd060612c466d846b056e116c14d8ba320ba12d435a40619b82002467984ab09620b346d4853300c24d743ed910b0102336c23590c71022346a040c2cd00c201041cc8c370e16020468d470b801233cc6e08da90a664d7401887e3056a46aa1ccc141008101866e082cd1b521a8c2ac8041095612c41d88c371b2e01bc8ee935b051e0e646dd8db1190611aca868b410fb6346c885820d00c20662166c6cb0d921514385918c8223451c68d4041801233cc0888da90fd6010461b82cd228e26146c342cd8222370416686b71b5235640048cf3008230dc0dd8d1b121e1f9c3aa83af231e35d476484b5956a32ca166c1111b5212d43f58041186e002467989851b0e46743f58d59001233cc61b81bb059a346a088c7eb1ab200246798041186e06ec17a83031b821e7c6df82870d72096c3238b7111ca1cf408883a71a3635d46c385451b451e7e0068dc1008230dc6ac800919e606ec01886cb0d92150c3fc8529284615bc6c3879f1a351fe66e08041186e356425a87eb001233cc0b98d1b052e1cf44758259075a32cc55a8d748fd735643538dc0896b1fac25a8d8710220bf4181931c896b00343f581730d961b243fc8da90ade12d429447f9801233cc0208c372a0a26123f5c2fd06060aba25acd59001233cc0208c3703760bd418185430a8a52646df950b04b62b9a020c0411a71100e00681730d961b241d2839f1b5235d42b785450a51010625a8d1b0806356425582fd06060104034806b1906336c1568167052a1faa020c4031ab2002467982f50606010404a44b5880635640048cf305ea0c0c5638041808232cc14282591385100e6cb8d59001233cc18384b505ea128c1818147274e06bc65982851a3609649fc806d1216315c9188db1040a100c59e8d748fcf0bf418182af15e9051e0048cf3028e35640dd81af186e52a468d4147801a002467986cb0d9212ac25184b1028e30dc0df81b11b52346c0b9917b0ade336c294913d0a8a36fc6ba8449086e0eb46e0846b08b62f3a32ecead21ea36da284c2ff05e20a121b3c05118ea492491c41e382f6078a1afd2b721de3ada00bc2cb06990036006801702d50d6e18792f4838b0cac9ea4017838a19741ad8893002e142444c435b86b60d7c23d83671101) (ReplayFast.packedGroup 6 0x3a0a013c2ad08664b8420283970472099c1a6878702e605d40b4802705b2226c19b931b10890e5e0b98171095a0e5c425440585721014256c8c1109510161568433080a009c28a440585720ab40b98177080a0bb41574405804e10cc26686c522a218d431b84ad0a9a449c426833b027a1012013c31d004d145628a88f305762392424c42f255110160b981711bd221e446388cb298a230a013c4cd22a218dc31a92c10866147400a801d004e008c3e693a310920ae416881490d064a348c684051202240c3be88ea909314740b98015003a009c0bb817100460a140a1928d1bd2463420288bc895b12b469b86370a012016a38872a855b05a4219880509de212419183290bfe22bc45585f5055a0d343c687f70c46160c45042ad865205dc0b882b9058e0ab4451813723892126402801d0046034c362817502ee21140608d6f190243cc3c3834b05ba0c341858889067e37fc42a42b7866e0ada41bc865111e216443e94c5113510ce9848432900b2114444889b109243c2399c0bf10851a0615f83488cbb0b544314527a6461402156c17302ee0c8c15688a48a2b0b1c16088d88a27081431b81fc888713bc627426789de1cca07bc65d10be03dc133889502e24e2c219888306260c9442c82bb068e1304203c78f0f0a0d3a1cbc1492775099e44a887501ee099c327865b10b20a3616b86b884cf225443a84c50cba217c44a83130da6207438a922e81ef197442f8325111e0b0407b868f113623241468895111e197442f831302e2099c0aa883729ca220c3c484c1102a23443e1864f270e2162133c8cf0cba217c44782c1112a0c4c28a8527108a0e5c3408859115a09142898883262a03c413387710f1253921cbc845119e0a34447865d10be22540b881070516193c45b8883084a13cc1608895064a0c4c28e801d0886124c263931110de043444340f7919e0a3432e885f111e0b0444a832502e2201412b88d50862041c1458f330c9e03dc39787b7072e130420343978862115428e801d110612241cb871c91ab223c44a85150a4e21d433f88d4919f197442f888f05820a3443e86912129201628a85270d0221644569092851b2254447865d10be0c4c146887d29ca1e1c87990ed1a3e314c42283f711350a3609f828c88870b0444a8325062653944648789262a2054973428d912a197422188830982233c260888f10be05dc0b888b70c9e195443a8107051a0c6c427842510be0c94401880510dd22de18988b711a1110e44a851d0a2a007429384ed0886131426388ed10ea21bc3408107084a221e44392cc8887197442f888f0582225419288cf0886193c20344439066110c43a48cf8cba217c4478895062621643e188b7903a1c54a72465d912a145429388e9111e239c43e812b119e211419488b70d02216416388ad0a26220c32e840711db131443a81452629197644a88cf108a239c43e812b02e605dc66190111136215432e882e916f05cc0bb817105a24ebc17688b68a27130418982c70a261f0a467c8e7119e21f2473c8e9111e239c422816908f6220a473c89511d2223c47382d110b20ae42728329062605cc0bb9311298a043444d833b056d239e27288e7112923a644a817305aa218c43e81771816211427288e786262134086832911c74a1c0ad48dd903a1c54a4f48d58caa424a468c4c1041d1fae0a787ea919f0ce40b9817702660ada466c4d32861229619483251149232643a948111291fae3638341224d0a6646482990fd63db214cc29b05323f6a464d03b05323df2460c17302e23efca6f903c917310546bf48b7850a041c9d548b182e605c47338dc30362397a456c8950cae223a454cfb71c1206c47ed48a782e605c47e68e6d1cfe396c72a825929d1227e2f3831f294121e60b9817110f1224e4688915197e2352219c82f08662194449883691330aec1a6489386524d3ca28483782d22112219c433106e239c0b488db2682228a446c4191e95221e9f4918c80cb083403248818992140243ccde9116921ce970886d0bdb213c054886e8987104c280443382d22114219882e88bf005401180b318025012219c85902d2117c4398015003a008c069843325c202cc436886f1092213c0548e4c886705a422f8865065210cc600884f283e35ba219c01d004605a4069885908be21cc4328015004e17b4085886f0652053443a84c3109213a46b783d518d210cc75345ed8a4614543a99421063e17b2439c82f05aa2194194830f10be441c9ee486d899a313c20b85db25dd21a67a98f4e88bf211422f885910da21a215ec2bd058a23a2436c2b902e605dc157445f90b221b443c868310ca0bb43a98859057621cc960885f066e226c43a885510de21f4261845e90f30bb43a98527004e21b421784cd22a20bec3628523004613f425c83e707b921ce191886925f60cdc444889b105e4b1c42a486d857205cc431886990ca0aec42f486382560aca42ec66d21f5214e27991448a3708dc28d484d82e60aca424c0c11089210e5eb834c90830bb4156483f8b9220fc2ff849d0952454417885b6907f0bb417c9151094216da41ec67b248d20ee2b691cc8a5302a44f9450b846214a411544058a6a10142858e1e907308c49f38564816b006400780b4906b09249814833820e4c52412c6c1098a1e02410c329250e4c3a270c4e1070e)) (q (ReplayFast.packedGroup 6 0x43b43d6888b06a6115423988770f020b9c0a688470176227495b8c530dd6215c430845b0246404c0d0819f22d6331a3c0c7c90f8e0d5c1aa878112321b0444e86f3112d1eb63d685f50bee17ec44e94cb10ad184e75c8207067e15c430945498a921a123d6c34f0f5a10261a9835509b6102254ac6c5084a19b4a178ea4932f1814103498586823aea4adc35306aa254e26d840a91e323c444e485185aa1da2170c30f0622216c488885085bf0b8416f878292330d5c1aa86c309c61e0a479c33111e5245e14d905c922b0f5c1674913a97e465a238c4ed2289112e238802906f2112a488c67b2241243e32f84a2921b012c88648f189ce0d4c1aa88f092170e4c8cb850d001e0dfa483c37f0fd524064808392920b132428084a70cda5084a6692a70899240e1be837b001e492a480c6050f7d23fe1bd92070a9e1b6a479c0cb11e523f617d929091f70cfc94848f9849244aa418c169106123de12482d1198520c6418884691eb0b04a40483190ce23d4060883091eb0ca4479c35306aa13a48c1815c91e3359c2fb92c291df0c4c9a644c38996130a476c3d908e123ae06180c1155500c614d80308867030c19384db08663aa41a782dd261a1f1a474c56502cd239e8478e3f036a40a2472c1cb05de093c0ff8859009200a23a8c8d3092a1d42470c1cb046e50223ccc4c70f31236e2d0841507a12366a5a93ae91af2de45c08beb0cb62fea46ac3ef240d0d26195831309820d2435386ad225a52da469c3330bfa157a467c3271d51232e25f879891930c44a5948c79c2a06d47f448c588b6115c7c148c3a12219d493b48c183a2028245fc1cb046922f617b912891771e3c3c284dd098213ea45cc13f08d9223e2de888e916f44c496b42a79f06115c7c2426184c20a9a2e4c6470d42485a153c2a70301005600a85c88de7005437947e7802a1f9a2d7c0150b5d1f4e00a87d2916b0054a11400d802a003233cc0150cf1182e00a860a825b0054096420b802a082a301c0150c05158600a85608b9b00542e64565802a159228ec0150a3912d600a84b4894700542514471802a11c2228c01508a110f600a843c880700542014399802a0e6217ec01505f90b3e00a82ce8053005401448b380c645fa36cc2ef0db21932458c05124f122be42684af27d122b60bd8c628a4b17f429248ab88ae415a453c4bf114b0c3ca5948a389da45aa450cfaf1142408c0d88e38914306fc0d98e00913f429486583af1c6d226e9cc8ff91f8a06c470e4895835e40a2449d08f1ff206cc7e2488f898e1ff2444cdcb03ba390a3bfc77f20723ed40dc8fd490cb13b4627484f818213a442140f78992213a00ac01501ee2192443c6572445220e260834e905f0c6c6f64015802a20ba43ecc75009a113a43cd19d08cd21d626986e28b0f061438642ab80da010c2a8858685530aac154830a8df7039c02f86fa87470e8c48345ef837617ba439c5530fd121be1d9828e90c701a4914485f84a20ac242ec501028a3aba2e4c4d10cda50842ea85c90dbe1ad417785951eee0b3a24dc4c707aa126a42cc237224921562a185410db5213e20c8500828311b40a083cc908b13cc42246f38cda1bca2ebc30f0bad15861698560909b133c45c47958d921e523eec4dd0fb9212e0a78ce4908b04ac8a242a580120a922a6c4c90a9920de268885c825f13d409747eb89924af20c1c2610305146e17c851a8efb0024921476f8a8e5062355c2f50d551bd62e98d568bdb0eec8ef42938f1e0a4a2ebc325171d158619b85d686030c045de453383e252920b8c17126d10a76187829c8a470b043be4319863233aa28ec2d30a6506ae00481aa84d30024134451b860e158228ac33f0de912b626089d688670c9c2498495081e1dbc3d982dd1a7d10163629440855b0cfc18542a1898e513a0bbc245054105d615d824528a9009e26d8ea8803b0c7c28d4015804e1b1400a831f003a4e14893401d8646007400a831f02ea05c4156833d067205dc2028433040a16e4444889b10aa117e26e8ce088670ab419e8405002a501411f889e880b005418f817502e2177422f820482ef009c478801d122605e447088f7061e0aec1a2878721da05da15ec0bf28fd008e1878ea8803b005418f87eb0559005600a8023016600720bbd2b711a50076013801d110505ce0a2844a803b213c43282ad004e4e140bb86c50622007419e9127063a05cc44d90eb2966222425e8875298e503c41b4173855a0cf43628027270a449c18e885902e230fc1208f0b1095007643282ad02ee00740b8802301aa0af40b985db10aa030c11c8ec082e7007401180d50622148c28e8173047a184c05d879b112643ac46b4397847a39ea15ec01d0046035442a80c31c9d0ab6013816a82ef0af40bb8397004e090411c816b187e17b44378239067a09040b98175097e0ab42028631046a02f407087290f960d3a202c17302e2371c9e08fcc855b22ec156832b11950af6013888282ef0e5c2f6884b0292050c202813d02e605dc0b882410472404415e8e691cc206cc7408639114d0af615e88db057e23621cbc3970286052420284330bda05cc0b88e5f1cce06bc737443382e222cc45f88b50152397c72882591cdd10160bb817123890e5e2f688b110950ab646288bb116622fc4658311097e52ea013c865080a117c156802710e6) (q (ReplayFast.packedGroup 6 0x3b6a3d5c38920391ea68a3928f0b551d9e02a94ae8c9b10ac326410f8252043a3a9c75116bd1a1632d94928bc7178c34247278bba2162387c24f08091bde1c2846c8d630c4ca594515884a133c60942b78cb61954558410f823e00a2052c2bd0e020294087870f056e4b84960831d125e28f43588a990a291ac618e92e104ce23c428a46258946190228ac9e915f6507c55142b7899a176c36d841725c250a4a63865f10da4cc402583811d6a168431d84a30471043e38782b7125e1c0415e80a525c22aac28a8a99021e4b8455587a91365145655e87a9177d0ade4978701057a02949708aab0172099c3878acb01ae392c34192e1099a53dc31b86f722a1055e0d082b6821f2f945678b4b01524daa052c70f147a24bc0528701180227a421789b2814b29d415e892f014a296c0b48a7b0afe26ca052ca5b057a1b9408788fb0149043e53a8701057a28f408793090d621d9a087c2bd09de1c044978a3d0a2a4c24358876726121ac497d88bb021e2dcc5cd82bb02d20d149a78ac8821f05a4500858d1365029e18f8752814b236c53d8a3d11e224bc38082bd099a29dc053831f25f621ec50089b322a228ac05f85b905820292053c23d15e90296421834d09261e1c3c6872721e61ca43fb80a5014e055c08786248e1f05a415ec2bd14e50f8e18f85dd11c215ca15ec16b0f560f8c15e8a3d11b61c042ed870f14ee12045338485149a1e2e95a884d115e52fc476470f8bb65084387878a91b70fdc53d47ab87c61c0415e831f2581160e890801d063e176c42c804907da493a15eca3d0b060af4587878b919227a215eca3d0b060cac1f18701125e0c7c2ee8b0f069e52bc3e385f521e60af400e8237039621640248f7b04620cf455142bd961e0af43c594b324321ac23c5c4dd0dca13eca5987c70fa21ac48768715296e0d3457382b91dbd160e51e83e30b061e2c80c8a7a8f1724bc55580b9057a29ec05d8af50c623a622c1c701063e17742c1801d046e072c42c80491ef6148453d4583925e1c043c5892f057a29dc58787ab0d62160a3d5c701294e1204533478b961e177418f92190ae61ac447082bd0b070fdc46d43e394e629d41f18701147a160c4f483110ecf43ac53d45839802160a387c4bd14cd1ac61878a168b072c3c4308a7a87c729d44978a3d07c627a418883f71366137c6a343e3925e28f43b387010f5612ec25e8b0f07c6299c2f3912114ee4fec3278afb069a273c3c3878d0f16160c87987f70e1e1ac453c8aa68f5753ac1fb89b28ecf1d9c53a42bd961e280415e89b28ecf28f44978897140110be188911287c74764a22817483cb0c4425f80a90b8210bc633849907c61eac38a876703c910be18887c90fa21d8438a81e583ca0b949ea41e5815217040f240ed81da10ba587c4bf14b52c362f185d1059d29e63518d61017522b62fd92c88e0322b453c462581c6189496880070b021c02585c379089d22b6585892f02d228f4189911313650b2616488ac961729cc0b58a3d07ee0c4c26094b314f52bee50b82c714ed22ee19388ba80e301c46d94af5925e02e45558e7a95cf29dca478a7a959703049be4ab783824fca234c12308d12aae52d80a913d11ea606087a8910b0ca4189834b110a1e1a553c9b306522a8e6b789b281df03bc0144a9986560ca4567495b863608fc10146fb90e20e02078c0f10df51c060788700801703c4005470781e21c1a37fc0f10dfd24660e6812c91e7106430848f186520c9c55346ab818617ec2de87f50c420b7416d90fc8633071c18c43ed867a053c2ef831b039608dc2ec83ed1d8e1aac05884a3261620e2472c4cb082618423d4d29d27211c9e05f80e10e4a1c9c87987a925724c3a46dd4b3113a2d8245dc325169d227626d88ce912f17ec2194891864e071c6748c4a911712fc46447b1a8921ec495b439b862e0e6a442d0f3282d21fe19e812305aa217c0d082b1096a23922c6c4e90bf6163243bc2f1239121c6009842e90d70cac18890e9256d1f3e26087ce90cf17f4a5748618bee52ba3e7d1690f9d062e0c592ab10f9216e45d949e90af0dd499c484788560b3a422c29126b20a6241fc4d122a220c61768eb88f5b153c1bd47838d721af4320865f0b2a114235bc59d0c8901d603a82ea8d13182c35b859b28360b3a07ad2f9094e1e0434480f50c0a18042289427059d1e06128936e8dd719bc14646e39df2301c18e866f093e1274a3782f70c9a1bc43028450887b0b5c33a86b8881310ac92843578c0220fa1aac5e30dc503c641880f111090b8627186ec85bf073c0e692a881e30b7c25f84bd098221c443b889701e2531c445886711e20b7c2608897097a21dc078866d097e21c43a983f705de0bb4423942918f623cc42b81758b9a532a078c2df0982225c25e8877097e21c425d8891090a11ec435887f25c6487c09880f110b6193c43382e1058e0d54422886127de446c0ba43559122219c16f84bd10ee121443584c1112e12fc438847b10fe10f4478888a86a719d468442e786da236a16fc4db06ae0d5427d87c70fa21c541738891090211ec43b887f06a62274422886110ce0b7ca7242e789b613ec3e3915b081217d4173887f06a6081c44e435389b613ec3e3915b12b602f4876835706aa1b0c95b878310ae05345d2884685cf136c27d87c722b610242fa895b017a) (ReplayFast.packedGroup 6 0x15446d907f069e1f1c3e8915b0e2a178c43087670919020e27c816b0f5252441a787c9102a1f1c87694eb00aa0c6c0a780830e5a072c19e85d9046e3b1c251822d04624bcc2dc85dd0b4612d4a278a8f15160684958472da9220d3c3d487d10e2a1f2440a87c721da01542d187170d8a01c61a6831b057201c439f8751296e281c34789f68e2f05f4545848114dd083e00b89d682fb3ab41078a070caa27fa079ca8b058228ca041c4f50fa21c5402a825703b2115427c841f1b2e1c5c19e930b024a21ec7cd802b030a040c7e68f4101ce03cc39680830e6a1d3c0028c3b02f91c5e27c841f1b2e015418d834d05721c5c038cd3b067201c48f0471790a6225c38b4853950a0b0451747a989f205ac02a9491069e1f2c39487a90b464864423949109bf0d3c3e88715091a1d4426f47a9869e1f2c39480550f52211e19e924505ae049475d8565017a040c9e5814a8f53168c3d48a0510c2282a3d4c8d30eef225c544473f951a0b0451a4717940e0b044fb45e3950e3ab450244df891a527c504448d94163ab4547400d89a60032242c655244511fe8738eac86ab0d5423f848514d90d56525848114a504c6545848514a90156098892709f201540b5432d89b60f542054055a81e04c402a8159926a1204496405589f205ac02a813118ba168c49c8861126616840ac83e310ce24820acc5a3127216ec49b413182620d5424684db135603040ac85e3065a12fc6008a3882b3030426d84df0f8e43cca0b8159148e043442944df869e220c25f8a45287628e2246d40f06ab04c41aa84db147626ac25e80c1065b1cfc1a784df0e2e291c3e3832d021a13cc8ad848d14450d561aa81310ea728ec2408a4286ab04c43a984db00aa28ec25e834f0f8e1f24876915b102a326c52283550b46288c523940d0ea229041f189f88ea7283c098c4f9026205aa358c5cd23ad12363a994248263503c0984171897e289a098c131091a05c483f834f0f92205455e8c9b09022a2a246c131143a1204a078a14826313e40b584f5029e1ac418780550eee12ec25f84bd02620c7c246875121d61ea45538a9514bd1ea64ff83e314d512362d184f5029e29c454a8a64826312ec27a814f20fe51ec2128131109a1234305477780aa1ac426d834f0f8e1f44876915b0e2a22643d485a306aa28d4195875125ae27dc1f18a2e86ab0ce48f081330eee11b405e81e711da10ac1c2838b26ea0d542088b0d059e0bfc2fa85b68f530d3c26d87a9108e22945474847869e1f4438a88990f9220543e390ed19362b3c2128777146a0cac96b85bb0b4228ba3d4c7c722b61d9a358c4f90d6205aa3b3c985017a1d9a358c4f5029e1ac425d84c1097e12f450f8a13142a0c7c54a46b1869e1f1c87686b10b462884195875125ae27d41f18a1a8d630d3c3e887150f92205450f820f0c9e1ac23b3c12501761d4e23685f5070a1042358cd270d71015602a892709f2474c02a86b1126a121449446b180aa3174491891b09b613ec3e88715113224948f0896f1595178e5078a4514864c948a4888284ab1094279885304aa081a02ac4f900aa05aa199c0b10f550956233812923b90156a078054825f300420d4055825e01540b8c5e3167501560978bab024a01540b8833d046e3aec3d4846c82e304bc09282eb159104be27c812f0836300483f805509f204bc20d85a3024a1ac412a8a470ece10fc199855f0bea1bd459d846d0d7a1ad4215914715f601bc1c881710efe1d4456f42558d6241fc2d182550ece10fc3a946b1824a177c27a82371676344435880b110f51d9e2cd85950c5a2cec37a88468ea72d4c23f876717ea0c4c01346b1a6420802097c055025e14ec32ec49f167504be09780550b4613d409282550d623aec59d842d0cba08dc43d87a9161d1ac62d1825508fe41fc19e8a710d621d4a32ec5a304aa11fc32e47678b761d4a32eca711546527c3a94055824a4fdc02a8bab00aa19745668c01156d178e18f849f08561b7c2f191508cbb41fc2d18a7904ab41fc5554055a81e0154097ca3708fe28ea02ac0550b4630043b3814f03960cf475d84051596451c32e828f0a3204bc12a4767a9222b9c3b38a5680ab13e42108acd00aa0cf475d80cf15f62b2a587d4e7008a536257dd18d22e614642868af58d0e1ad202ad07f00aa2b9e23f8a15159f22945384acd930a02ec9478acb82c211b2564d07f14f22b245b7848116e12b26187907f293a0c9c1a58789102a2af423f8c9b14a92af653787c314d92adea488a791557295c4528a10954f1774a104aa389ba41fc0124a9986ea0f3253dc313126d29e65d5848508fe2df44528bf294ef05449ec4355863e19ac1aa4a75a34e052a3d5c7ab015e00a2539c30f119d0ab636381cb0559296e1949402945704fc35e44df89be51f250bce971c6a037478242eb88da02ec94782ea856f0adc5664a0194022dac5e3865b176d28065dc8b6d0caa2d9a49fc115127d273e430886712d526ce9b0896fa28e197247cc2d311f123c6433896e91db127c92645e58b6e0b3a2e9c5e50ba60b3a3d5c7ab005123a664490910799238655b88e691b719bc89040558c2a0154867427b8d6a09ec35e426d801209b2199c333169922ee2cc859f059d21ee19e88e88dbb424492784488a6b14d436e48599c6e3c1c06e8e98909b16cc37a484386ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14be212852e881319b4227400d801a17843588667081100366a1800d0c1b18348eb46038cee210a2e6c33f2852200430182ef0e06173440682ce8e07197c63d43638e060d8c5c048ad8bc20032285c78721da4ada126c2ff049a142a412caaf1d6d1d3e19594608e0f15bc1e641e183c21d02381cbc1058e2cba340c46d11da16bc8a8453d89d2032c45640fd81fa040c014436385962baa149c4e511c5091e0c28028844b0d8c74541e1884620920e3c2cb28e90606264844c81930c9c34040c58cce1142055d2070e621912033c6c1029a019c2e281c706260c9c3a090f30e8a1d8440a87030f0e0a4ca0081e11916091c11280c9018a02ac29e8707057e1d3c0c0479186221e42033c3270576091403382249597204c21c8f6f08b64122387c1cb066e1c3a564c3d10ada0f2255ec38b0799098629e826095771304a274ab783a200a2302c3570a7615cc8ec849d0c092abe87a8224955b0c743378c0705a6092491f49198636053c19c82d304924bc49fe8287123209b2302c65f0de218141674aab863619bca37440583a229e2096c2490672053c20281cd063604b248cc91919cd09de13b8cbc825b0b4c33793fd025a495a554c6bd05620abc2ca926c8a3b1474184934a954f10ac9b74a79866e3c8a1f9c3f31249181e3038a7895470cac56a4a95862626ea53bca7700512a4605489a294f3165c32148e1924202a44ed45298a5224e238bca050bfa2a2224dc71711c109f6360849a84db09f413649cf820a2c2a4cfc4db29d9035618780d481070ca40414727863e1c9a1f1d21907c5266e01080a481f7153c07d429386220a4a4c9c329262120e619e8838931b0c4c5314055840e265c3008054930b12fc4fe496f864e4f524b6ca051ace282a4adc0a91f4d23e625f8c2c91e308e476e43dba76619cc16741d587b607523edcfad01aa2a421d7c3af0fb5239e347892486bf0d7c49048e192e2032c4a448c7819625b244ac77f1239224e75b896c90cf231c81e4853837e3efa018c5670061069e0d392dd0ade18f2423c0c301822ab241ec137027a014c087481984b6535a297c6c70a5d1f2e1c5846c8f5312748ae476789e6509239fc3cf07921514773472d8ea22882050c1cd014104c626081308e33451c15947178182030c55745e3878e178c1e746d78dae10dc21c81431e7d1b5e850814308763cda2f1c045298112c644984b1036e06f47da45bb91ce238470e81b91ff1161e7e684df89be06f40d7901689bf41f40d98fee896322547ea448da4c6119a1c4c50d1f950dae92c846c82830e2c0a086bc86671924a0840f386ae265c16740d5862e2912038c8190dad015630580f2804313e40b5940f00e21d4c02a84f9004203549d985d9094608dc0b5833d11f23aec2d5919d15950356010823300e2015406a8c5d131a26442fb8add0e32250c47c897e81ab03541ef802100aa095c0ec84f902d60cf492282d706923aec0c28103290e024c0228421214a3d047e6843906d50356010805509f252442f1816a80430154010921900e213e412a8332804301549d980210cde3be406a849f093a119c35a838b072245ca010c0710666015427c8020869313d4092887a8667291c83f88d313f10bae268883c830f127c689417d820e4faa0acc325064e259a06acb0d180d01c627c816b01aa0cf402a81cb0636049492284f510f606140ac80b1270a3b1c10285d302fa01c402a8125248a13d443d800f167611b4258838b22e6212c4c986b504d61af206ac159030e13e402a817d02d601c41758993024a23b40f385df082a2aa420080d5248a0c6c75d87ab05f2445a175cb3b0856049423688ed0bbe0b5c35c86bd0ce616842ca9173059e003c37a83810c5a43920c3c07102b2182427c817d02d6049402a924506362cec236842b05d6185437a899307162aa42e982cf030e0dbc7f28333262d0bae59d842b024a11b416b86b90d7a19cc2b682cf0c2a1bd206ac0af01a90086010816a82b313e40b5812509ea4514175807102b10bae27c816b024a015492284f505ae0bac1a481cb046e0cf443d8ebb02064e3ca43434980aa0bac90c84f904aa01c462e8389083616841a488f1133d0e2627c805502d623e416b9085024a01c49658924869316ec49c42eb89f2015416b816b024a491427a845505d6072c19e887b1d76107c0c281031f9a521c9c782210432421c7cd8f41219e40840d78c6e85d713e420f84f904aa01c462e8615219e273c4cd82ad8bf625c212ac5a302d507f6212846700f245120bed40f02d501c627c807102d503ce35a85a104a901c6a07807081070cac1928aba804326149e2802101760494175846d155215c406a8389229602644ad407189f205ac0418055063613d40fe83ed055a03cc0be86c5069212f41a787c70fa243b438a8070869329c43a889fe82fb41fc1a787c90fa2205438a871681e74b0483f834f0f921f4440a871502fa2824219834d0bea509407942ad87da236c2d1907f09bd07f60418055091a1cb40fe8c0120fe0d3c3e487d1102a1c541568349151e218454343498692300c53842ad950a218454641fd867a072c0a7831b0d8e2614156930b019e03342b28587016207f411080ba8e5b0154246808311b641fc2f1c34f0f961ca4423448d891a178c2408a6b112e27fa2f1ca85112e281a246c08309b6) (ReplayFast.packedGroup 6 0x349c521465d8fa21c543e390ed292219746298a23002e23245a1465d951a005c523435386a60292111c16510e205243cc82eb29220cf475d86e104460c7432e86de84470c74362833d029e09ac13c830b042a088c3a64871867a3aec06780cd01fa4914175812502961f9c1aa479985d6491419e8ebb019e033407e8125063a13e420d87a50fce052c3cc88ed0dbd1e6618e86c5067a053c135827906160854111880529221b86333834e82cb37340b246678fa21c544e289c7137e276419793d4886713e420f90d305fe419c1f3c457216d0bfe8699021210e0a5c219416585fe059409f80a507330904180cf7f08b641ba0b2c24109f2367c18e84d30dbe199c37082ff014a1f340a78399019a033c0b2816101fa0c041f385cf9f36116c8694301863a1b1418084b910e24f8a1ccc24105fe029419e879911050bfe092833d1d7613e412082ff0292367c067831d09f2134c37086df0b9e0e64831842107de1e9455e42ff848213e46cf824109ea4914092887b02060c7426986e10dbe173c1cc82ff067a461c092846c85ff0bfc9fa814a886710cc51a48cf8b423182456c50d0a1e22b2455c68d16050a1e1248a7900120a1a080c1010ac9214e7cd8459216d189624f92e48c0f41a44298e148a2b3854a2e9068845708bc115856b0a35100e20a860708061454312489d956e4f6a44bc5bb2482226a441c8ab20dd1e668338799045d21464a68c5312b10a2619e814f0d2e0e64144484593ae274c4cf89be8ebb3f340a3cf411f361d740a38e368f4b45f42364799845644d489985710a351cb603c85e68de7074480e4109884a0422300d25b059d08463a190f30ed61e1c10843db85ae265c35c82070c020f6a35bc0d90359183e168812b056615d42364225a4322ab206cc22501b227e2112c22501b2283a2fccf7f20ae118483745e7a40202ea112c3f70449145620a86b68a072eb423d8479175d1206348898a844b0364112435388e611ec5364225844a0d4c22fc021148611ec51e4353948e11a44934225948e0d4c281822508be2902112ca390cde249c16b9219087a301c77c876913c202e451d8ed3146e02a41124353948e249c52284690042245451e8a2318a620a43c283530f3228e21a9c9151446314c41387110bfa030c23984e114760d4c51b4469997e2782219c68d146104060b0810086831a3434a898882fb134c2f3915282630afc4ec412d839a407206cc12d13ea04b406c8131140e11a4175848113fd04c609680d9140e282444187d10e2a005c4e0412d825a248c09684330ea217d405d8a20825b05f409680d902620fdc1a0847b09020294175895f10d626621a0c96110d62672098c021026202920bec17d133603641fb847b0ea22a320bec12d01b20d040be85150c1e17e20bec327292a1b8c0be8ea905d62b3a371c4bf14c10d06096831d01b20d0428a92c10902225c53545f989021d44538451585d611a623d80a4868305f4175921f014a0c6623c8a5282fb525444e84bd14d904c623d8934825b0c9c06c812d13363aac23d8a8a825b0c9c06c8fad06961e3c3c2888315160d3c23d947b20fe02940be813081b3036418c899b08d214544b2812d068231740ac89670a1625c228ac4690632036449192190682317449985f9127111a618c899b01b211a44fa88db025a0d044c28b5313ee142c5054469912e266c28a8a1b0ea211a228ac3271336486446d812d06822a2452f8a2f097e142a18cc3190a2a248448f896f0f0e43b43d283f71271145618c889707ee276c37c8a0a86330c6406c86eb1245142e34a8c2c8633036418c89f5140a276c371850314162614464431981b21bac18c44698a16288218cc319014a11a450d450b8de611cc50a446988e6005450a43198b461cb206cc31908d203644cd89f5064e3aac50f40d9863211a4285895d12f6259406c910f12dd142e18c8469112e27d2234c469122a142c18984c11336136475488cf0a29142e49b8897141111a628584690c3608f44288a09108a1c0426c8eab29da0c9459c484585ae23dc092884513ed21461938fad06961e3c3c2889718ba0d3a285c50b1f5a0c9c1a5878721da1e9454784c1220a27ca18cc31910a1245616b8ede90a30fdc2854515864a27da285ca0910b6282a18cc3191336142c28a897b12ee21441fb897c90a3266c19384c124464c9c32784790d2a25d442889728a2b183c1938eab1229142e28589330a160c641fb89371272317419382d71336488c99384790c9e1a5448c87691301142e18c899b07ee0c9c7558751151d0c6618c83f7064e258c1a5850b12710c6618c85150c1f02ec2fa84328a2b287c42d8a2086330fdc3a885151f5a183c3c48761151e27cc18c8a648a2b1d4419385150e023aac54745159f5a183c3c787850a2a41fc1a7434186822aaa22fc5f908be12ec2dc9152959f136405249158ea22e220afc33102bd112e267844a87ff0b540a5439587fe0e541bb89149087210c6f98fd103723eca566c2ef23ed2abe009800f0269238e94983210615210e42181b3037e380a421d025036238ea420c841108606dc0e08e009087408c0da8e389083422470d81b91fe5200671883a51c551c0e027837e8d63471c8df868686af134c2ed86db0cbe4b04176942906ae4f0c167467785de2102127c24f01fe4b6a2f0caa708a1)) (q (ReplayFast.packedGroup 6 0x4dc10586f3089e33e463983f11f9a206418e9082864f282c4ed831504d627e218ec2bb061711e451b42ff80fa28844ee8a1b065e207c2dc85bf143e3a94507830d21d504962fe85f712d500961fb8024804f0c947544025804a279c538892d004e28ec19593d50f0e1e3c8ad878505fe049419e8ebb017a0d3c24a86f712a5009e0128a3b004a299c53889e700fa28541958271298a4f545148a6d0f0e0b548768027296d0bfe65f89fe804f048c1598a6720ce273416288c4804b009c012828f924e291c23489f8804f009413a80d9061e12f40134275864e0cac505424d9272247c4358920804b12f403e833d08e602940928ebb04ea009414784bd069e1f2440a8c9b148a1f1c8ad8753017a4d844768385049a0cb451c428f80fa12f413a828f114a27ca147c07d097a09d414684bd11910a361a7827f8fa21c54146402580fa12f413a833d1d7602f409280251446291c197834f0abe30b43e387c90bea17dc347915b102a29045218c9b167611b4522842b070a0cb451c880d28520b3c0c68cfd138e165435e81490efd009625e807d004a277c2038898804b136c25e802504fd0a361ac89d884eb283c13a89dc8513291c6298a22850328846298a0c84ff09d444c81c5146909d64648a2084e3314c873889884df0aec1638a3084d70aec3a7424d85aa217c15982b1044e0684177880d059e19ac9b24221a56e25b2098c1311469085628d85b683472f2c9518b9280fb095c03e86b68313005c4df4173a5462e320b2c8bb0d75058e327876882ab13044f84147952237bc552411ba33a44042b783ce81fb09249de80cf01f901f627c807d02d50426a4c85a6819f054c202409d84824f6a03ec3f70fbe0274146807c813b042403e809d014a0b5c27c80cf027a0a3c05286bd078a173a067c165021201f494a809d0ce6198c27c84d505ae0cf40a7831d019e0a04138869702034ed416740cf8ce6198c251929505ae0cf40a7948702961e540908163100e033c2848235276a4402067c33d029e09fc137818f0d2e49ca04ec2d70d3a0cf427c8455024a3aec17f80cf0206521c11180450086106c8528fcd1e8214fc8a18b0f075645cc865407d8212093409f8149028a01f404e80a506a6046c227810110f6129c24e844c820313e41a4409da81e0bfc05c84f902ca0c7419e8ebb013a014c080841b0e6202ac90382210c75040617f80b902ca0c7419e8ebb013a014c1ce8101067a3aec22a815520c63f3410c814682030ecc236409d819e0cf40a782690312074c04e82150be219043d2863c80fb09340a28149027e042419e814f04d609e413a869705120bfc1a9811b0cfa19a4080887b059e129c24e84ab02e60c2c1bf81d10052068c1c7807c8513059405c84f90022014c1ee854f051202941a9834986ea0a3e20d85ce8513053c27a914527a50936126828905fe0d4c083929a8513040c145804310fa052c0928352849b093417f8289020e0d4a144c109049a0bfc0b280a5086602e419e828908f611e41a9867d0cd204040c784a30a1208d4147930502224d5431d428fa33a052c1a483cf0242165c88042898212093417f816509f2029421984db28f602e419e841b09f60a3c32e811b0cfa19a4080818f0946142411a8231233a18e4144813d0fce47ec43d428996d21de486e8457217509360b2810901720cf40818289014a136c219824d08f611e41a98355027a173a1aac00f290e215c1a4c85913290936081816509f251ec05c814f083613ec14780930cba0dd496c8fc3049a09fc1378639042616ea144c1251d762cec212948305110c7627c841f0482418a084c109051a0594084867520fe193c27c831d014a11cc1a787c70f9243b440a834911a228ea1a4cba118a62fd218ec2d7024a0bfc081822302962cec8fa8045093e12bc98b83fd084218cc35e42ffa48a0d22125c4c115150426084824b0236041c3e28803089e129c63a887b027e4e1a125c35302ca042419e8257024a3aec9228349019e040c125814905fe0d541ce8371063a43447cd8f41214a472c8ac8c8e863b1e9420a83cd0482467428a42ffa0fe1b82125c1030296088c139828a821305940a7824b0212029426d828f05fe04fc0a4826b04f209d42e78399082a010418e82130c721dfa18ec30101490bfe0b2824b02120294334810702360c7417f847b08f2140c5ef885b17c10bfe20a88af08060bfc2e78635233a369a18ec0a509b60a3c120847b08f2294c19e836d27d2129c126887b0aca048444e424d849a024c433919d0e0d0a3e256866709f5042608d81090691092e1a9824b02ca520c19e815508aa049475d9245019a033c7b1834901fa0a240a4827908da0a3c1ce84150eb90a26111828f08d9092e1258352849b003c049910110cd092e120816529060cf427a81251d76491406680cf1ec60d2407e824b04f211ac215867f0a862014422424b848213e4a1f82238126052a0b2c6c5063a0594124812305a24ef469d901103a2068407e828882cb092c0b292950cde088c052847309b2524427d87c70fa243b438a8a2918a62c9461d8a468497059433782d7063a0cf49e488ad27fe21d4120824b049a0334067856501fa0a2c021948684470b5c27a8125248a21ec0819413051505960b28223014a136423d83530dc6041c33d84fb089e1f4463a8715270e) (ReplayFast.packedGroup 6 0x5f41fd84fb0fa21c5461d89d880431b1413580ce802700843048a21019a283c009885b143d004e0108355002603641f1847b1439033606681310042216c50741318042287c0108a0f1436182451080131802284c06ac4bf10c1033601086091441008e0cf80cc80430d5423c8161004604c40b2824b00420c5c26088a509820d5426c860909f61f1c3e490ed102a0a2436982d528290086009802101b229540b88a8701aa43ac522424b82ca0d54239907f114a28ea0b8c36d046e0b9c2d084150122205c90083c682cb18245238a8f09820a32098c161004605941aa8131062e51ec26c84fb0f8e1f2487688150da6193c0b882d50d7105c626c860908060a220b2c13114c6232c3e88715148a0cac1ad89d6826351ec1aa84d9002603643048a8f06f213ec11b87d10e2a04c4523416186b2008c304835508f6092c4528a8c80470594130840700260d540b0827106561374202943b02e2008a203c26102ca101a20fc32f0a15101e1ac860900260d542398289147620a4a1d8785119628e20b2c35508f211cc13080d90026101c16a83e302ca0c3c05390eb14d5059618f8a3b02ca28da203c47b04c2290c600840684c309843048a35148e0c94304801306aa136423d8473151a29c4a1d83fb00450986304801306aa0c7c23d847308f22a345388a5705aa05963368ea50ba2486c0b240cd819a0982098c0d90c1204c41a644078dc62292202c271145212f4452439b8182260a07ed2a312fd03660d680fd080a0e6c06c80131802107c20340fd873603f220fca0909822292203c39b13f110161cd898509ba0e6c0d680d913f2100e195802283371d6c0cd439b88061d441cd44038736317446943ff980224da1fec123226d0e6e009899b09b206b406c83fd098229cc12343798c121b341bc870109b229941cd8a8887fb0ff4009860918022a3a1fec1ad01b2004c4cd824709b229cc1fdc609097e2992123c609148d03f63048a0a819f0c6c16880cf01fa092490e93bd048d0e6648d80c313490de6010801286b3117c00943559336004a1a9c45b1bb23d440dc8f48869f12044ce43498b964ed4344432d846e16aa193c6b525562012190c30f27dd0c7675c82f7154e0bb4103868111da19ac36f40f3932e3ae417b82ed154e1784a3480f28633129c36c430b823a47c217fc81515750a3e22383fe85030c3c405413193b204c4162851d14410096012844a828316640a040fd85a203f213fc4e90e9109dea63890484eb132442e420b8652082a135c1510e1d04b6057812c84c308dc43f425f863e50d2127c4c5090909362fb88b6807300e4130422187e6289a039c0730235082e19a833116ad004e00981ac83cb4424523402582a600920c9d3cf13f5055675b89f88243286c96b8a20820b1bf449a40ffa62e45b2009c3f70025009626784b907b2112a009c0250026503c0524013802603fc4f289f3097e01f44ee88a513c1004e00980ff00fa0484082948b298a1b8c464401381fe004c26c8025002a51ec0aa87cf14ca232451c4155948a232454741219426283c4458a2081ff03fc00989f300fa277401289e1298a27bca63885b13e103fe009802500fa03fc09081550326130423d88c91485064e0aa8025002601f407f812129160094a628a8b0bb61e2c18c4161a98a09c45184155804a004c03e80ff02420c5426c81550982232427d87c9102a1b542dc878b0615055601294c7148a0cac13893d514661e1c091833905aa43b442f94b708f2115c22d82b314aa10543c5949b1f210486523810509b2531c54784c104fe13ea07fca21141e0cac9ea8eab0f0e287c87694c70fba2872009c01309f2107c05c80ff02aa04840b08a5f111627b20b0c07d0df2277445389e482ab291c4f98a8903ca2992090ca3913c229042e080a90bee3a4c13b8e9481d324e44918927298a24d2009c07d01d2004c082812114362a14a628a40824301f4a4586f913ba53144f7410588f62a32074c0ff01b20a3c187827506961e1c87682210eee282a009c4f9004a004c0748123049e0b54082812110f6129c0aa8a4106563aac543866d1db611e41b68a5082ab13640b0819302aa21844f04193a9da1be45224105899e0044007810506f2112c0a584af007e024c21083fc82c3009403e866d139e21ec2538edb06da0c2c37c943913b9048626c89f3151253b4547866d139e21ec2538edb06da11e452b40ff927224cc48f86f9124d03a651a89df145e1be4511409d9ee611648264013802601f404e847b151a09c4521409d852228844ee8281141e0cbc9eb4013804a0bfc0098327051e0c3c13587770499004e01282ff0522115403e81930642097c33086710026027427c802501d221ec07f8429024103a627c833d052200940a7807d094e03a4090d3e90842173a074c4ab09520c8426780e9088e238c34b81d10bd61b3a04ec33d02c2048410581d10139004e01286710cc20cf4267814f00fa13e40088013001e0de4325844b0d2e12bc2f5931707f6012401f842111762a64833877f1089097e012807d139e0cb412f8025099e01f427c880308920514639836d084252b20c9c02505fe01f433689cf065a064c12fc4a7085221ea0c9c0250cda273c17f84cf00fa13e430188030892064c0a2836d08423f3418e908304be11e452b826b146d0cb64e78161027e))) (q (q (ReplayFast.packedGroup 6 0x396144830f08d10336072844d080a111c26080e503160adc0c6846905fe0d743c390f322b611a411b9347062a12b41fb80cc831b101422384c101ca035426d818b0bba065c1008727031a424494181c3206e40bc1f084288387177418f8203039e0804848872705b247642b99473278a3a8c359865f1dba18f4167841b0ae20f320cbc4db0bba0c7c05a8197003a07fc7b381cd286e37ac2b992551151065e18f804928e506362ee82011cde424416c8e7123b215cc3f486b31ca239dc1418e78831703540c48071089905f62428071092903962028447098205ac2ed80d509b611a40c58c01258250a41ab88cd05da0bc40c684d90cbe117c0cb84a3101a0b3c2ca863b082a0adc0be83450f1a1d7c39487870eea0bfc146808701c6039405e8ebb046a02940ca86950386437c14f81dd048a12520cbc4db056e108411c82ff032e069c40286b31fb5062e269818b187e14ec0f1418b81aa11a426d84030b06062a201c4d909b605f41a2878721da0bfc22f93970d1e11220bec17d08d1078e1fb801303c6062e22f834d0f0e43b40c5431587c61814210944908bd033606684490a46117a174c61718b10b96326866909010b8e81884591ed9098e11b916e83c711ec20f8cbf0805062e95b84bf0a46101a0bcc17903162cd20efc51525424eea0c5c6cd02f22c8432d8aec815343cc3eb4071851201c415b817b01524f340ef84c0815319bc23482b702f60c543b1876101521dcc3c4844b0876062c13140718cde11a415b817b062a01c426081df0ec61d843b9878904ca062e1718c4a81530f7c0ec80b901520adc0bd81d9031639920efc66f08d20adc0bd83150152078c0ef85b905ca0ba41ad87890ee2098c631843b0896134432786da8cdf11a433782c5056d19be06a82888cd3111c054844c8cbb197452445e38b4210642b885e30f41198e33189068ccf193451c46638fd6013c98a46619c861874722465d8c9a24a232bcee9030a33ba326c0a9031113e673b8e511ce212f621c84f88853127421492670979192ea1b8a748c2701148b146098b1a281a2f5c5eb0f7d180e7e694bd28b237f22d8c3130b6117c640083b1074e42ca2f5d20b0bc30d3c94245b38b66184a2ecc8c520f1174622b84591f3d171617693568b7f1a4445545bba33601e499c45b18d161e7a182c2d126d90b7e18282de87eb0fd409b88368b570be494845a7872615c43df4493862623bc4c984930f1111ce26687f8849f53441d683a7207d091e2098378831306244d1816908e5062623989e1031227bc274891f01822fb487b89f1061e169a0c4c24713e606242d889ec848f247c2748473048e23ec4ed424793c216ac2394189831227744f08a5b048e247a0c4c9e1065211cc0c484ed189e279412787cd106627c432784c72445093e23984ed13c20ca44f385bb08321404266824f13e116ee4f3848313c506264f4891f09ca278419485bb13e64b4c4158715031116ee4f0847304ce276c2d5c733058216aa2d8d109123d16ae97d89de8b4f4c244ee4565829e111a230d0151ed61184816455f8a522992267d383181d0c0e18180090509124e24992d4819b0334267401388d2004c28ec0d5088d142e274815a8a070f0c0228380835315d40d444fb8d5e13520c1c43b0306464424544f987561e4c8a0848886c7109426686c509da23f441f84b90b6220c433c87bf0ae20692009c01306c5137600988d68103004c04044db80262bf226cc013285513560098796899f004c4c344c180262a02244c0130911122e009848a891f004c24744878026121a248c013092112fe0098b50897b004c5ce44ad802626d224ec013176112560098b3e890b004c5ba448180262d2223dc013168911e60098ada88e7004c4f54469802628fa22fc013150511360098a5c8897004c5344449802629fa223c013126110ce0098b168853004c5ae44218026280a20fc01316a9101e0098b62880b004c53e440380262f0a1fdc1070cf61132034c069200d0fb6288864c86f3133428043598d921b2c1674355937e02a44e5434f91f6168411f869d20c6004c1e283b91c2a415c040906e86833dfc82b845901490cbe26687d2862f0bb491b42ff802628b2066c013019a2d4215bc01313a10a360098a4e8513004c50c42618bb623343d4890d2459092e1a582478f0e43cc9a341ad835a321484586a721b106b632786a1190a1ab4846419f87e249fa0bec01328a505e60bc8b230cae2ba20bcc6550cb22bba0b8c78706b5059669682ce82c30adc569414f8026517a098cb8521d62e2206cc337033e46ec9de4071862e131c2e2876505d201c206ac01302f103360098ba70f622e72047c39d011d01f61a0834e804f13944104013819a009c00981ad01b201f406a83ed039608dc19e814f06363b1c2ec84a304624bcc2ee947b0b721f7c1aa84d9297213ec34a87c905fe28ca06ac027019a216c066802700260d5406a8c53105220ac3c2871508e6232c61d847b026229bc21e8a8a8263004c03e817d1395035601380cd002601f40d687df145e28cc0be80d5144d033606684c1004e004c0d687df06aa107c51140cd804e004c03e81ad0fbe0d545228a2302fa0cbc34a88f91471009e06682470626130400981ad0fbe0d5426c8609004e28d2066c01300fa06b43ef835509b218245478a47146a) (ReplayFast.packedGroup 6 0x123208fc11f04f60d3c3df856b07b608cc3ea4279a41e3ab208fceb905da0bdc08f82d70509047e75c82ed05ee0f6c3df811f27a2178435e411f84f21ad41a7856b0e11009621281fd228a047c0124333a17e3e54236845b01490c9e7c9845b2171049609289328643138400643198c7e3fd44994315a66a12e2178c46308ca0fa2156c57500f6228a14fc425237a12e2092c12505590a6642388c712890a3633284268507227c1e8800c814312bc21680a1005109fe004869324ee0f940eb4277870e003213ac3b9246501f603e892e83ff0f3c0ff426188d21bb422f425f851211a422f94c5089108c611890db0d46438a118c6a90d424372112c01515e9075635c83330d79070e87990ed09d650cc08684710149064e2e0862081eb0cdc02080f3a616033a05fc49f23e501962768526802b186c36680f3019a13341188065002a165489e92050dbe18cc22883190a010056032826104621b3430d80f3019a4b849848149028a02e400a845507ea03d405f81a10202064c11081a7087606240ea864d1396070c51c41d5924e24740e1c17b0bad069e491864d1425064e112892c8203040474283ad1b91040625e83b11b8902fe366861b01e603341188261002a0fd407a855b017e115497080b900ca051434e865d0c36123c3dd87e30202394c72c8e570a62155c2c441019d3a123c3dd87e3097a3a2446f84f90c6e3a1a00ac231001a1b3430d80f3019a13340328261020205241188015099a1b1407a889f0a6a13f41c985190a2e064a080c2f3271a454207ac37b240e070a032c26104621b3430d80f3019a05a49709309017e1af42cd8595254202e413a80f50c6618e4080837b240a069c133865f059e0754032825f107a079a032c0d7028e09dc82290471fba3ee476c81dd00c909de13b83e111c2032c77042778f3627f213ac6cd0c3603cc06686bd0b2a166c26680bf0a0212a413386350f05099e266826684c308c4366861b01e60334a63841704c2313a133d20522a2197c17885e484bf08c42ca8393014a18e473984571cf1051e0a3891a84631b3430d80f3019a4b8405f84190b42223435e855b014a1a740a4813f047208241e79067073a08c46f0845b1c69093e702845b1bb508c61188f5f08b6407a118c2311f32116c86442318372164c48442258c9a29620d0c1a107620eb479c41a19ba60eac6e84193a32e006400d884882031b3430d80f3019a133405f86330b2a18e48a882ed10ed03d633694210c661afa079c43f01ea133407986330b2a11448f9878081eb05ac07985dd0bb60b5419c812307fa217c22881a1047203d2079c2d5017e03cc8ec81930a761284696810081e703cc21f41d38a6a0032097c3ab001903ce0c980f3017e166c31c8595059e08e4097851b099a16dc25485008327197c3c0849f0db504be11c833703a616dc25086db22a21acc177937681e702fc320863d0b4203cc09780f50b2a166c05f88cd2582197c1788600825f02fc31e85950b36133490291510cbe1acc17782ed05e20b3c1588aa9046207548d740f58172111c17282d50cde39ba079d2e1025d02fe366861b017e03cc06680f5044a093c2ca862f0326099c1f1825f0b6a18620c9c24f0d9a186c07980cd119a4b04359819305de0bb45544267888e02e41728e74849f1b3430d80f3087e0332079c24f0c56176c2ea80bf0ab6099c13b91ef06f60634079945a84cf093c2ed826704ea19b432f85e308a109d60a4876884cf093c2ea80f3017e156c1e783d1240216bc007865f0d7a09d49d1424fa40a064c07980bf0c8a4b8411c41ff8be20032079c0bf099a14042ad85a10c4e18bc13b91ef240a454413086b303260bbc176873115524b74052818d028604f4079418d849e0032079c299159628a205fc6290d9a186c0ff80cd082e4b8420c94f70cba13348a882ed284202fc335837b0326301c3168631031a47bc8a3928f23ba13b4079807902ce0c9c133864d1239099e58e8ae115b2149454d418d831a15a20ffc62d087d02fe31486cd0c36481406682d50ed202fa0c9c66b121d02fe466920508350036146819314aa13340068a532612284413389ad146e24a4194827f03fe295c97d8611144a0a0c15d83210d3227ec3c38a4d017e43cc3ff831c8507173420e41ff851a28dc13f8a51032629540068a53261250e4508400d851a064c52a8169146e26b40ff827f14a21f345258477001a293213fc28d02d226b451b8929032629549708251885e06220ffc28d146e28440b489ad04a2296a0c9ca3704fe295c0ff828d032629442d1800d135909fe13f8267135909fe128949e84cf05a4146424588fe4ada0ffca4d051a07fc1224193832609160b489ac832709fc51284431492099c4fd8eb7048a1d0c52a8729032509fe13389fb09de47aca128a4d0bea139475b87430e22099c4fd84431252163c5244245866213a4065815d21e61e1c51b8313019227220c9d2e11252256c0c4400d925213a40608bed14aa09143a288291ace295c30d90f30f0e47ac3418a25083a22646008a11031200340c942518f0e43cc122d347125107fe27283131a8e24a20f1c3d504fd070e3359204832f0dfca7a837c831b0e7c1d2904282c30584536865b1515058626e818d02d205820c6cb8714020c4c8898978831704ac128914507d9033622380d5019a)) (q (ReplayFast.packedGroup 6 0x423c83b838720f509ae043841e84cb138c19590e925fd098e6b385f7226109862f7874b0745097e26591da82fb15ac2d2817d255d0916825837d20ad090e723800d215d076e55c8ba926822e420ecc49f0742003484d419b8ace0fea0b8c29b02e106560ca8e210742425a0cac00d06fa38aa0bec7bf11f646fa066c703088a14340668019231905ee05d90ea82e314142b3819b101105ae54b8a9d260e2a820b1c33b023d055e8f7929f2025053e7a88de303623d82099d1ef0bfd048e276887881cb0afc1658a3081ab41c473f40cd8a1e0ddc1ee40bb86220622011d0a5001a38da00ec2770815004e6b5801d088e053c260845f01aa039414480bb031211a412284e70842004c17f84850576226415e82610f0e1e242fa90f3102a0fd464d833d09ea112c1968195228a043414e401388d2111c06a8289002605c415b4013802635ac22f801d098211a4223824508420cdc05d8189029e139c06a80e505120adc16282610bea0cb40118262802735ac22f801d098211a4195844701aa0a24224801304be0454a4082bd0f0e112c879941d07e900766b5845f088e035407282890176062423486cd21d6139c20280cd002a1124009811504c21e1c2fa85fd21e610841fa81cb04d61c9c11b801d009220e2061c05505b102ee2168469088e02ec21784ac81770fdc0b580c308be02ec17f82d5282a02ec17f8123067211a42238163080a00542608133057a0b541588243293e1e2440a8c9b08960ff43f8844d0f0e0cac361825706220764a4986d1092e16e439c878b03b620449528868826711a4a0e844b050a1a12061c469088e117c1958163080a02ec17f83110892004ca628347057a1e243c687610ee21ca40b5813323c213d405e84291ab6108422682b7228a05ec22594810cb2130416482650bb6028c121815708d611b4312886f262d02ee14880bb02c6033205dc44708d2035414488990f0e43cc1fa80d5051211a415d83250752112c0b1840502fa30fc05d80c3084105f6144817d281e0af20bec46904e2117a0b1c61b0ac901d639680750bcd02a624883a10151030e2fa80c31121038e1f28444815338bc1ae90ba80e30524141400b88321054226841908d2147422382b70512002c21082810f0e43cc8ad83f528920fdc22f400b8832111c28e8415001611a403881890152028c1ea8289056e0ae407284b50e4e13043b68d270f0e1e243c690f322b6205439483f501c60fdc22f84e70f864ca4040840a81530a2415b84db084212d426c400b883211a420c8415089a106422382b70a3a039414482c5001612b405483f48017106420a844702fa1474144861b0016033417f876d064a221c22483f708be01760b1949280170adc17280a302460fdc1488289058a0f54072845f0656139c1a287870f1a1c54876915b0e52512421082370e4e12d468e8f6d09824afc20580e30eda1ff444385c3292609f497f805d0ca61174005417d88321474223841509a611ec0be843300e211e223dc47b00e212720bec4190a3a105422384d302fa02e41628e8289a7106428e8447056e134c23482890842136e7d387130501134e20c82b70a3a111c26984d981c21c9439490f30f1a11a414483f506b60fdc195845e89a7106415b851d088e12d611b81cb017a148407284690512117c06082c509ce12b426985f504c1059625a816489a70cf413144d189a2116c22b8eb289a33bf422c8ebc897f371c1ae8e90893f38a41be8e2e893338fc0978e28892b1254776812f1ded12561be839f1ddd124671f839f1c5d123e98a94ab0301068621d86ad1e4d031606281a0891b09b408544899c5e115c72444878b7e2bfc34a8b36890b0a2413882fe8907383c00690408903383c1d0904c88ff38541d0905688fb3854006904a85470a8c1f0447589da075a239c04506fe14348f24453a2820f3a1fdc8b30536114a0e1c1c30f0d0a9e15384590bb10cce1fd833288cb021c00f442d8a3a0a22214ccbf08bd03ce19b80f2884f193c98a8178883f1fec1a6415182a605443f3441b924e16c449b4411911e275a206ce8d08b2396a05bc4c9016d101e18d8202880752148f882d887f7116422b8fa282e312b41fa832921e605c21fad34709590e76861837d216102361ce808c87db0e742c443e3873a12221f0c39d091d0da61ce836887b70e7424343cf873a12421d6c39d0b2100361d6800c876316140064087810e0032042c08500190eae241800c874f11f400643a588ea00321d0c3a700190e7e1d2800c870f0e84006437d873e00321aec3b100190c9e2c0800c863b174419343038636195a17cc2c125650b7e18382de85db01542d3428d89a20fea13ac4d1051909562b6827484670bd418142258a8a140a0d0c4730a39047e948851c820344bca64828280ab095411987bf09e60d742808055069e18b48df87ec80ab1af409f837d001a047c02a82550d7a051435a84f306ba140475c82fb05f20bb411987bf25f61154363831d26f611b40f386b101f60894a3191650bda477443286310aa2068405a94091bd604041aac35512390df612a86b50d7a0d7402a82330f7e047c47986b1027e0c721aec2550f7e13cc24f88ed08ce01e48ee834f1455015612a8eb905f61efc279805509921c7421285b286af104424c840c850b1314225411f823e147213dd145084a) (q (ReplayFast.packedGroup 6 0x13c7a2803b887212f401d83e30f6e453c39783690a5614fc29b8f9d1f9e472c12b8190892705240a18455211e3cd425e907686a30d44249909c8997132c1be812f21750066008801901291336265837d1e76135485d44cba1360e7c85441e383c6249a25ace830d5e3a72249c37d21650d461cf812f212d0a064e38b1b16322bdc1408b14864b40c47068fdf06a2415218ac3a3062909be70b89c304de271a150c0bb278d092e18281532245013e1d184c300ca013c1d1824b05f2132a125c24b1472092c493824b009e2904192804f00ca092c150857f0b1a291c4fc860d23290a86125806509923fec521424b864a019402785b90926119412580c109d24d1c3a0874321e620543888787259217d41508a8715160d342bf82c1151e1d9c519424b865226341254493809e124c49985b9260e24e2249c92b009e24cc1928329082e12d2192c49302d226f4266804f02d2105c4d589b713760c4c4d7888f0fea0c942fa8767135113361d184c289970de434d44938752013c0b489b7065616e440f4065809e05a42dc83a306f20154032849315862b449838ad68927019402a83a306f22a3c19a806507460de402785b9103e2a1a032c065009e132c266888509251336265806500aa4d0452344cb80aa05a44de83a902d216e419587fd098a0be44d84493a2122902032c3a306f2013c4998055126e249c9f68938809f019402742f192962a4c5778af1110a2b9215bc1ad13a9048e212849680cb04f403240ab87ee0c82027c4c90746133402780ab03fe0adc1788387084a01041f481231d890bc690392ed0c26010417840ab874618d417c83fd0155013e26683a3009e0ed418ac0bf08cd048e1d180110c26118c18a404f89a613342a58465099205a41d182f9064202fc1fe804f07f249f41c1814b28da043409581231bd2132c70b893b12a2255c4aa894f0caa124a265c0bf03fe048c6f483a3064212ec1fe838508ca16e47f884cb138e0ca43fe873d1635132e0918de90995134e26684c907460ff417c8365240d1336141863520c5132e4a689550582253a264c13f00c9130e182832089833c041ae8dce896b223c49b404f809e3b52256c3a3042d127e2a186b881332edc5838bb5058604245c640138132004a0e1c1c30025078e0f1801282ab0554009425f84be004a0bec17d002512768aa80128247048c0094499a99e004a05bc0b70025125e8ff801288eb11d4009448f891e004a213c42700250ab61568012892321940094485a2ae004a23dd1fd002506060c0801288f3130c00940bf817e004a0cbc197002511c6331801284cf099c00944699102004a176c2ed002511962ad801286c70d8c009445f8bd6004a123c247002511762d58012869f0d3c009437986f2004a197c32f002511364728012889723f400944498f7e004a223c9010025110e47d801288671844009442da40a004a07bc0f7002510a6221801288434bec009441f90da004a20cc71d0025105e3418012882b53dc0094413a62a004a205d33100251016a7c801287fb313c00943fba5c2004a1fbcfb100250fd68298012879b458400943a9a2ea004a1d1c4ed00250e1e2648012868f13bc009433b89e2004a0b4c16900250ce620b8012865b104c00943218a02004a188c4ff00250c2627e8012860f133400943058996004a17fc35d025e382a132c68d04c90be62a6801285b3004c26486dc85a716b4009417382e62eea07ec0fd13210af68be91bc856301bc90041d3879a074a14ecfbf115206bc0dd8df8813f4ab48b28d9b03fd023e38d808e8133027c04c9160850f1b2c183830905ea0b4c2b0828683bf013411141a18a22077c05481490286068214cc35d1c1d04260848013025611c2084c12b00260ac408441a183421aa41cf907b057a3cea0d0d08f03423d120efd0c1073e436a084c12b02121c6405481d90c26525a084c10902d20b2414e89b302560b4495d87a505ca02a4a7c88d505b247743bf920528da05e4809823105323c32084c2c9053a26cc095800f03be0514a3b860f02120b9405494f9228e2362084c249292e07648a386770211077e00782c9053a26cc18282d905f216a464484170c7218cc05a8201240a0764121914703be109a17cc00f05b20b9624c835d001a42a216cd4f911aa525c90280a9228e1dfc0bc8e4706ba436a164c12b00cb019400942bd88763c9a15dc84f13410ade6c4835d183d0a76009812b09da45144d9812b053a0b442368511099a13b48a3846b159a10ac2a49150853b04ac14e42b182920a7638c846c85133e5c22d90c2850b2554346895885030c9447a41c3838604520f1c0bb05f21e4449b8155a5c2005408240cb8196259a033cbfd0016007403380a509ca030413b81e305020f5420587b30e8e0552140c1e30026105c51c41e380ce0294005801d0182004c27793470e861c4419085f50de1019e00991eb00aa007420b8067268e43cc3c381e3144e171c53041e3803a004c27780c107aa13da033c00b13f213a423289c6803b249c00984ef03c617d4a1284171256019c97089371242004c27781e30bea509449283130026105c495801d1d6e43cc3c394e5126900760058055014a347c3a1871109ca032c1ea801c80cf249c490882d0312249475b882500ce0b0449b827d802a24d20f1c013082e24ac0f1892084e3) (ReplayFast.packedGroup 6 0x165c2ce816908ca013c1d1801128da012411181df0c96040c2888053031600d4250809904a6226c0bc90d080a71684005811b113609bc0d6404982d2002c000816128da0f241c683850156168417c859d009e043409581370236014c06a804911350356072892b01aa092c16582bf1311092e4c782c312fd039670b8ff101ca1cf45c58bb280a751b42328053009206b470b82810e7a3fc20d6c92b12aa25344a782c101a9014ea36846500a602e40d6851121fe0c0a0d6c4650516109c48e905f046e17cc58489d482c302ac00583b5062902ae000800b08ca013c1d181ff05060e240a5812b08c6092c0b080ab06ea014443c8de90d7a012c15b851121fe0c0c1aa84b513a9058600581ff08c60a0c23283a30a9e154c1b98769035a0a2c0b0887910862752055c3a3001602aa125c00b000207fc23193f105060e8c9a1836f021e0d641254389801602fc1c443919bd227521c4c137074611aa110c2210a46199a1bec339028e1052062c0c5093906760ce837b827a00041b5c85301490bfe2ac858b1df622ca169ce0f037e4162151cddd025e378a100c283065a0b920cdc23d0351065e1eb83d9059e0e44014416f874609ea073c5f70bf6282a066c241117e08fa059c89312890216100857b031100f601e80851c85025e9b8848e810b0e8485e403d807200347214039819a00e417f82d3228e065c0cd902302de016c1518085114221048329277116221cca6e84131e863a6c1c9929f0f4647bc2aa8f9d1e1202cc86f829b01ce025c01e42a3a28e408c18290c507ca437c151929f014a116c7ce42a38ace36bc22a83a30972118c7ce829b11661d5c82d87c126a217247a18ab521ad066e0cb80cd00720bfc6d794c922e6003c1519496832f00e4853856d24c63e2ca64845505a6451c80080cd213e0ce42d4869d21be16942a38ca11f8e191c0d8819a819b00e417f8daf215a242c1d180cd032e0044007918d059a14341bd821708e10bfe6cc8d650a8a22d2133c85504cd0b4e01c8e251c7215142b682d30f3a0dfa169c545184e36bca649173001e0e04151c47507ca0be201ccdaf0af20d747128c271c6600e47208ab51baa0aac18283e5228e437c70082a308aa0e8c13f84b91142118c48b8de48557153c3d6837f0022003c48582cd095900e686f8e33184e15e46d7864700720c141f291471c020a8c22a83a304fe12e44508463052a3792151c0a5253e116c6f240398d52309c2bc8daf0d2637c44818431228e228401c8dd512160e8c06642958d3e0972066c0cd1d410a461488e2d073e38f2148c3a106ba42e212fce37074242da12ec6470335089e834861d20d9089636282170db508562248443238d0836183915083530bfc821800d1c210676000912e832300640b490f882ff0c841d1834082db3004120411380d62abc04a40f9873a03e40b6811324d216a40b4823f048205fc21e80a7212206441f783888323090411f81cb0ad615bc2e2823510c639220bfc1cb24d215bc2b588d5292e49dc008800f0b8a49820b6c3a12185044e85a83a106fa38d4851822524521064052806b10a503e631c80bf05a6029407c8853216a0e8409e8e3481f318e405f82d307ce0292078c13d10a5034609e82a6818f4adc50240b3a0463c2410690d4813723ac4994099859e128c10a406398ea49f4057825e800304f4000846d00bf011403783b7012900fe2d4849f06d500f637f8755033900ee1d184a1064100d61d18320800304f40a4814302d211549d880010212467401a803b1e5e3e047f5803d053641d201ec0631f523f040b680e700de025401f8e7d005646c439b873b0dfe1d6404b8ee501a24a3c104805f20e500ee01a93b100de000404a803f005604248ce8fa9028604f40b48455007600f47d58f4d1cc605bc03180e7052a045c39b873b0dfe1d6404b8ec301a24a3c1048fc900bf158c0ce403d828604f4091800102124ec47d4919d006a00ec22a805f007a0eac21d89d5037a06bc7ff90050ada46e202fc1231f52467401d805500be06f40d791c31ffd017e03780950056534c34e825915f22b8c579877b160610d43759493160100ee7898f1b1e3e06bc14a89c4806b00040a1812f00763d140008143021200d401d81230292115421c86bd007b026401e82cb057e2e7a01ecaf905822c8201dd1c3276100d69d891c3092500069d8813d0292050c22a83bd01260eec0278001006a00ec79840358002052483b4001a7620eec027815101260ef409e814302d200f479b90a90716115435783e10f6e1ed4397918f22161cd476480351f8e3e2c07391b5200233f41558291215646c412e843b000203e201ac4550d5e0f843da873522160eec29680350c3a02cc7c491b51ff900d622a86af07c21edc8c78ec90f761f8c3da873507760eb41f681b70a0e155c0598fab1eb6400c7ee80e7272a3b2c02f8113018e03c401a8e6b03de026a059c06f08aa33f414880b326f23e3440d8f6e816702cc76c8227208d02ce0d491e91de100f69d883bb009e054404983bd0716050c09e845500760644357853107c21edc3dd914f231e1f8c65d803d01660da436b8fcd05563c82059c4550d5e0f843dd87e3197600040018f151e420a8c1488cfc813702cc05c809b08f500f629881bd195600f40bf83ad0b823cf20c8c14308aa04f41de80930776))))) (q (q (q (ReplayFast.packedGroup 6 0x10a400a8a3913f2026451d402780ba0214024801d068e03dc5fe8015062602dc013847713fd02de02e808509ca05343608049003a0d1c07b8bfd085200545308a0714da0266944930e810b012400e834701ee2ff40b489b1075226e4601881d0e2a3ab44d2401d810a00740b489ab148e017400a868d0ddd0216521801d80920174005801d010a0fec05b80c50132051409f80bb017252fc2ed88cd1b9a22bc99d916b10a502ee024805d002a02141fd80bb02d202dc07880c501320ae41a2878d0e5204fc0a4800b01c2396c05e845b142d0316051841f02a9026604280c5027a02640b480b700ba00541fd80cb27c202e46e682a709a2030407440cb8092031409e809900ba002c20640c58132012402e8015010a0fec0058379095205a40ff83c90b3a165c062836d0172032c06a80d711e1031604280490132002c0ff8597018a05a405b80f107f60de426b80df083e46dc93780ee81e30ca455140ef81de056c4dc40ef817643cc3c3834513aa0b1450e40df810a012404c800b03fe0f242cb80c50b3a02dc1fd816900ba005405c838328da184c70b810d01d20ca406f40e9953e0b1455840df80ba02141fd8d1921e61e1c38281888133021407480b70092002c1bc801d055a02648cd846f07210266024800b010a0de425483fb00ba005400e80df05062b2499c859d107616ec062801b001e52fc76e814b0c6a08e408582750131037e024800b010a0de4156805d002a0fec05b84a9017602fc0b4801d00fe02440498143027a0ef4158863b0c860acc2ed8239010602e408280df017a230445e80ee81bf037c392872921e61e346a98ff1068903a61fd83070092002ca338c75093a031492f8ac8816f02dc04240cb8a3e0bf47bb82ef0cf102de02e801507f605a405d818904ca10bc4de408580ba02dc04293010d1a20ac9938715041d021604280c986262a2a042c08500ba00540609366816f2a34042805d002a2764165884e810b01740b48a95137a09944dc405d803a029200ac015126e249c04286e500ba02dc1429326816f249c189808501d20176493808500ba24ac263804911ba1684189800b0da61b5432785b90ed218ec15c85f505c102160428927016e24e42728d4d1a3e2ff421080ca816f05a448d408582d2249c18990f30f0e02144a4893b17fa24f4064842112810216272814d21e61e1c3a3892706261b0402e892b009224e493d834717fa03dc210895112d203244c1405d924e10a449c80b7010a012448e80f105ae233c49684c500b903c618980e9838e24d202ec04905ae017205bc015126d0216214893902d2246c4938049010a0db40058923123a02dc162817705ce24942058149069102de21480e8810b012400e800b010a16841b2814926e60f448339091112902160428934802b01240058015082e02dc3e680e881ab114404c40b784fa021623b892c809300740528049016e0ce406a86390c661a4c934801d299209dc04240d5816e007402494c90c72091205bc01d00920ce405b912f12160b9205bc01d014a02a405b8143074e133205bc0a9016e012419c80450d260dfc2a7813d02860524118886906660a2c153825b143902de35e80b701aa0b92072c2a306ba053a06ac2d5016e007402480150e020ce435a890b0a9e0dfc0b48aaf063a0e7c18e829106ba116c6ef40b78292012419c86bf016e011496f40b7803a44bc34e81430999019e33389268093019c02481490d7a012400e880f027a0daa024c01d0092532412f404980ce05a400a801d014a01240ff82831022465c22391ef12164a7c3d1800f0d6a1af431d85df25da19d41478ca705721f6c05b892701060d143c390ed0c06214205bc4bf142e130422d80dd1bc1019e00e8067027e173c05240ab81e207fa033c01d014a02ac05b890b0852466c024805f003a20443dc919707264a7c3d1800f0a1a052c1c0810708820b642c38067142e255205bc01d014a214c09e825e81570074052810101e20652033cde90566121a024c049033a097a024c01d1226007402480b5232d01262ef801d23de532431d401d87460ff4055804901aa02dc02481090236007403380e50442157a033c11b05f205a4033837d040d007617c816902062ff400e891a8207012408d8189125605a4084891b01ca14a40f1892481cb012408d80b9016e0e8c8a2827b027e12d205bc10301ca046c08280b68237109405580490746046c1d18425070e0b7c17c86930a9e1f6428982f305ea0aac14f40b781ca02e40b0813b084a01240558ab5016e003c00883a3228a069409f82cd0466315410b413b8156012455a8103074604ec0d28c550555058621283a30237060409b914482070124081816f02060e8c515914482071244072c049015603560cc873101520124248890301570124055800105c902ae00080ab009218e423e40ab809200040114053a6d626aa024c00b09920e8c1fe800b015605a4232804900a624744e389a113b222144eb4053801603548314049801602ac000816107920e34029811b0092219c06ac62f040d0126005800102c20f241c680530236012406a8867046e225a06ac00b015600040b083c9071a014c08d804902d20d0c2cb859d001600d443384a1094a18bc11c8165113632240f481ed1d8d014e00582c88093002c000816107920e3405585a105f2) (ReplayFast.packedGroup 6 0xd405280c300de220a061c027006e0c1401a8071014902c61828035014a02342a2800b277201c6244889b027e21a40d8846080df002c11f824104361bd2022c02704be00de00c8027006e0cb40ec403780160cb401b846d014a15142d2856f277603e422b8288806f04fc196800b0a8a16942b783ef07ca0fc42d4830518120a740b68241061204dc67686b919de0bd407d40198032009c1968037000202940a48fcd008a06f406840458002029409e831c8033009c01b813d0016006449983b100dd006601380370002029409e804500320ec418e406f804e00dc000831d014901160a483511f9a011456384de803300dc0a484b1006e00640b490f902860524036923104e2125403782cb099901be00580c1157d00de0ff832d0151009e06180370aea02c402f802700de002c038877e8187009c058836f00be01bc0058071006e0cb418282cf01960f5c06480c3080102c6013806f079a12a423c40718ada0ed41e683f507ae22ec8ca406f8016009c1968071006e01bc058824105a63efa064c2411bd502c612081490002419c3954071804e0ed42b6806f006e0cb41828071059e43942e582410162030e02790668163470c9dd4071865a15041da840a80df009c196807100de15b42e9840a815f08fc19f80cc80df01c405780b1006e009c19680c300de00a40058149028600040b4906705620f2c39580cd03ee0bdc0c380ea818701c4077802680e3017c01b8027076a0c1419680b1015e0dbc1f5807120ce1dfa038c3a327e20e341ac8a76806f01c406194dd004e032402f80370a29030e0388c75004e0dbc19680cb071e030a065c305059e174ca7040c380e2009c06480c310e642441b8805f006e0cb416b813f0196022c28a40cb860a18948ed8403005101c6013832d019201c406140c5860a0312064c32d060a15b41da8547059e03161eb90e501b61212061c027065a030c03783b7008600048b5850d031e018406f40c38012009c1968305050600dc1b6836f06e2424463a8b951fc6348c98c831b03d218948ed922d080221341e982cf0ae20e2c1c780a5201e1c2c3868323001608fc425911529960874a42810d048e030c499900d017e03f44a140c39c2e285c05f80c3029a13940d18d1903c205ca061cab30d2a2b1205fc2bf017e0d2c3c390f31a3226a205fc313146501860f881ef07e900e616786f5031d009e0138fa900c1009e00d802700720004030c01b004e0b9201cd147225e4a7c05280e50196116c097835d1c4d009e00d91472992470c2b683a300c2151c01c800b0b524eec005802680c30ff42d24039803600e49cf840a8077002c2d44039a386120a00dc01b29920e8c080401b803600e42b8810300c2030c05f8305080200ec8f740bf80be0104682914718be47bc1d18305017e12e2061c55324ee348c1ca4061a3ba003c8f783a300be451c030840504fe2e5493c8873082501861f8813907ca002c8ee8079001e47bc02f914718be37a423a8241070233b4899831b159a030a01cc01b00be451c01c8061018a4a7c05280cb06ba093c0d983531be903168a3805f18be0fc41f783e5001609042e280cd19da21bc28682f508ea0e040b4946c80c300e41f2801b001210142a980512122063c37a82cf00c20e8c23a81fd235901863d1800b228e08fc0668157299622f417d833d0612029448883e5088a085ca3c82b9087a08c454680c509c60324994874f03b601f201cc01b060a00e403085531a46021e916832080c3017c8a386028073017c8a3808b0c05006e02f801b07de03da00dc05f003600e418c80871c1d00e6030805f06c200e48a38fe3001649ac082840500a2063c93c887306ce0c5c0c08413094e1e8c94f87ef02ce089c04d410580be451c6f54061a28e017c030401ba28e017c00d80618aa637aa00dd1dd001e006c8f783a3228e017c0308381032e133c0eb41038a9616ba080c3fd192d03de14c9058811b0f240ca405b8aba016c97e87e5011903c621f919c81df0cb414140e988b60a5206ac0b9013a181c06a40e7827e17e2070ce0d08ae384a06ac3551cf50276074814901c2050c04e80d5077604f400080a505c604f40a180e90292038404e80d507760004052881301ce13ec82784591ee9027607483c1076e04f4000809d014903a60708001014a44bc074904f08b204f47ba40e9800244bc1cf905681c3038409e8455101e17e2073d03f08b23dba070c0010149037e1418149028603568209059206613ec79540cb829e116c71e902703623f4a062c00b178a263c5609109179102f620d891a8177002c4e940b7923a104454d91091639028e0e681d1047500961d180248133039c38b408580160b5c2d4405d80161072029c2e5007f53240ec402780aa000401f80270af205f435c81d9057209040fc9147247a09549cf81cb046a1714191833d014601740428053124d0216135826312710176499826b1481009e0008027007f0b94359803f0093498c0ec402785ca052435c401d87d20e0a00ac3db22820da2005c049003a1684005801528b60f4200ac01d004e0b5c8488049001605249b982d5057216840b4805d002a467430182bb138d009e0248365003b009c024800b003a105c545805d004e012400e834701ee002c20b847714dd009e00e8085004e0174272814d0d8201241a380f717fa)) (q (ReplayFast.packedGroup 6 0x1c441ab85f50891012614380f2808f0fcc1ef8045888602e40058396808700c435f403f860e519a01ec8e7127100e61af891a806f04f40014031827e000a011c0490005006e3908cd08007000c01a8001014a44bc006c4590511000e001800584be008c01b90cb06ba38da001c00305ca00d401c845b014a0e8c236846b228a10ac20288d5033e00f400287ad221a006c007914723ba003471f8e070cc214b435182fe801b0d747ea8e9d205214e40ee8030800b00e422d82e50462001400640399c920d7486e400d801a0d747238df71bae22240c1400da1b63f5474e8f4503ba060a002cea10036451c002835d2052097486d40059c7e391c0748e068007000c1c2803508b211b40524003800611b401c40038006003c8be4003800a000c0ec800b0ada00342a185a4801b003401f83a3001607642d4937b08aa1a7401a8243086e122c3da910b083a451c0048e0711663922002d497000a126401cc28901490016a4b816f2991000e005841d001607642d4869d247a3bcc01a8e2900b2451ca64900908aa0e8c9bd90b1001205c4459829b0eae1d6482d82b5022e001402b8003066a4dac044403599b633647cd8035065a010c7d080391f2e45f48e194c9001e379c1d181e703ae0034a4b8f8e80730e1401c40439f3600d4196812f073e0d747c78f9700be379a01ac0471e2e00d46f380431f423e6c02283c11f1e13ec0a48f86808f00d40a18de6806b010c7d08f9b00fe00d401c404580863e84097839f06ba3e3c7cb84731bcd010e7cd800b083a3e6c1dc80399f2e3e942368457014900de8b994c9001e0be4a4b40359bce0d747d283b91f420ecc7c785310776379c2ac86a3006a00dc72e804700724bf43f0918500860ebc7b5403999b206fc0e081b91eaa3e1c7b58f7f00f606aa01bc3bb07663e3c1dc8fa10d4600d46f38cd9006e00e40df81c103723d547c38f6b1efe01340d5403987723e8435183bb07663e3c2ac853125fa1f848c280391ed6010e833845507c100e66f386a3075d00de7d08f8f0a6200cc034807b1d7e3dac06e81b900b500d626a8f16804f437c86e861d21c1007636288d511fe10b400cc3e50c92153c25c82170df5004e00c839f0025006661183a11af1004e1ae8c1a8013009c0058019006a0cb40b48009078e02340628547252e22ec0a880130efa00e40308ee7045d002601a832d0032009c2a98051212231d401b812d008a032c00e81ff012205443868c7521220c6c01c80092222027410f82130aed00e6005823f0139007601a832d0032154c63a8045019600dc8488051001215bc00e80f304920b4415791e705f600e200ec02700160064004855300a231d401a836d006e011419680cb0b320c5400e856f0ad60f0c02180cd04563b74092807d20d5010e013800b006a0cb418281690032154c004805118ea0db401b804501960c5400e83430086022c043401d814a15bc2b583471f7a02bc17d83170bf203b400e4045806e00d400c8c75212201442a98305065a05a40138d2303d6011404e81ff009e0bec01c8433068500e6005882f05a2185401c856f0566047409387aa809f00d419680270032154c691800b008a02740ff909100a2113430a804f007209241688650809f011401a832d013e009c00c85531a46027463a8037025a424412b8051060a05fc08780a5027e0c9422b9060808b006463a81eb0aa6348c01b9091060a00d41968009004e03cc022807702fd011600c85531a4600d41968027008602740ff404385f600648488c75006e04b412b8051060a00d4196800b004e0f0c0bf82a5021e08bc052873f0d3a0b5c19280e1010240ec0da8fe6806f00d41b6801918ea42440288553065a05a400480271dea035c06781cb006e07fc039804300c6034c88e804529b6013c11480390f960d02027c00b045a1cfc16b814b091a07ec607404583960c142008407096e0874136826926e1010e01a832d0032009c045804f1106029201bc305006a0cb40b4801901224f848c584010116027201ac0190012009c01a827303b2424463a81691dea035c06780a924ee42440b4810704e6002c2d480851186025c0a540358032002c0138035008602341a880371c3205f42d492970ede08bc2be8532808700d400c802724ee4244182800b06420be460b80a50b5202aa01ac019004e00d42a98051212249dc63a83f107de0c6c022806b007201b402180a880db002c70c843d0b5215da035c169001605f430a80a901ea00040a48e19022602941538461036e0c72022c00b08ba080c0ba823e8087002c21e85a8806b00640138037006a010c0ec8169001600040a481431c32044c052822f274209040f780ff09961c2407c82a709a20e9422b845b13620e6c14b8f5c8087009c005817d099500d601380370032002c01a817d03a6010c0a48143012a036403588350482493c60086bf089e068201bc00b047e091201ac337006a074c70c80cd045d00d62a391ed019a08aa00cc00b003200d40a480370ade01142d4849f0b49011601a8019006e04440b4806d245215bc0a1800b065a024c00980450482174c3d581870615011604e8034806f00d401b809c8027004c87c4037806a0064013837b065a0644005832d02fa08fc00080a5029205a40668337022621a415381af08c100d600c8045004e00dc05888bb060a) (ReplayFast.packedGroup 6 0x4dfa012c00100160294086805d0b320f141a780b526e2049c97b937f01060076120832f017e02da004c013003a002c00489b704a20002004c00b000200e401e804300ba002451780bb057e213a004c02500120112012c00b0002015401280a5150e03045b24043800200e401e832d010a04f4021805508420bb45578053160a0224a4b83f106ee017c97b404380160ca4042810d0a1643cc3c38c011512527c543403d809e00040058379007a0c142198042807b013c1bc803d008b002c000804395122214543403d809e002c0008a5f029a015421984691b2a029425d84e514d64d1c1ea842323c500e600589b6804b013c02a80a518020de4012805c803b002c5424013801629045218001002626ac00e80a500aa079200ec04f007a0de4183845500860174001807b007204f40ec8c6b09660072021c04f048e019c01b8045148d00f6027837918020cbc02e8043007a0292021c5990d7a0e2c45c403d809e0004600837900ba00940f240138002290c4d58013147200dc5238055084211340528a23018209dc0264037a2120002009c001148a01642bf8a4680130cbc2cc843e8003249c0b4800100b6002449c800b002608342dc881f12650026009831f00fe24e2000c16900120154497842100261bac000841700ba24ac0128047008a051c34c81a6804b110c1a7832f08921af42b8806101cd00260048934802705a40058933000202f4495400982d2002c4998001125600dc004932d0311002600580370026016c49980011256223c49b86c5001250e449140099236009400980f3001100de0098938804b004c48d800b126624e4490931f10561c549f24013801624cc000892b12360094009833f023d009648d8923061e0b1c9c084431241004e2c68920801324941608939007a0ba2000c04f08f2004c0048305006e000402a82ed004a0232000c00b0012004c0008037060a010c09185a902860b92021c00b004a16a40454037810e00dc00580090026110c11e8d36806f013c1f2800100121b1c071806d125e00dc02180190111010e49380130012000402189630af2110c210803102b205a40a5807d021a0a4a021c04f060a112c20b804307de0f941124043860a010c1b180248087010c04594c90119022e005804f03a6066c19f81328087002c02a85a9040100060008002804b013c005912f0996052401285a91f7a10cc24f923501390096005833f047a0272000c0130012000494f813d004a010c045808d8886002c11e818c8117002c02786c7060a151422186fb047a34dc93884808087002c10a402580024a7c09e80a8800300040048013004a002c00480550b5202a2012c00b009e1b1c182807924c6118c8c691dd0c1a17fc11e82fb000203dc25c83e50351004e004807700260066042807923ba1122009c00b004a01dc00486c7060a022c21980550062117401b8013093e023422184490ad6471c16783d703b2013c93b94a30df63c3c1024013809e0c1426580430026006201bc077006d02363d38448811701dc01d8088804b009403b800900d61122012c077004a01d601886bc804b013c493800900ee0094600808b015201d40998323067e0234879878714f60d2a046c92f074e02ca045d12f011300dc0544087809e130a03bc04f08f100260b4800b12720024493805b010e24cc03b8d66810f013c23c800b124e00e44998d6710561c5441387f70bee021c4a283270c3e16e49fd893e810f00e4043800b124e00e4499808912f21be4488818881130e9c05282eb1245021e49381c3001624cc6b3882b0e2a0d6c4aa4085809e11e40014039809e091c018942c801324e40048039124e01fe005817b126500e60058933124e359c4118815125a248c64d83fe801305a449c800b124e24cc01c80091ace20ac38a8c3b1239002600589271266249448e86f90012062436480f280fb002c4998947127a17ec13c407b8062532435e40258d8e009203bc82b0e2a527c49b4073860e099a037c1bb04c101b61c3852e80d7002c0be406980160902031c3871da90186005823e80bf002c22f405b80b60cd4194899080b7250c195894880a31ebc3888815104e01442218a470bee4b5c02d82db1a1e2912028c9f900a217ec522805b860e456c3f981930312457c2f440598752108451186cd00aa1c040058a4109ca347c3a1871107aa030429e840f13f2015e2fa94ca80a31aac4fc404f868e002c19d804f00a20e8c05289b9135626f44db868d26021b9c41586af26890146027800b06760d1c4d589bd136e43ac1878a950dd6269a027c04f068e014410583a30016029419d80570136354c3a28829018d015e02b9109009d015e027805106bd013e19d834700a2082c26b849b02ba002c0278927024a08444b8404f868e0cec028800b0c2a035c505804f151101461a3805100ae0ca4523405787460d1c028800b014a129c49c8a47018235bc9a093670e8a2a3c187882902420a343758a7108ee2a32028c3a3014a12ac19a8051124e4a8c02b8787038a062449280f312460d6c48e405780a2002c999893280a344240058a4100a20cd46b790f30f0e527c0058a8680a301441d180a508460cd4361814d0016135c6b7842f03121d1c6008c2914bd01461d1800b014a29ac060842f276e06240538a84809f0c24805400d801a00d2026cd1f0e86))) (q (q (ReplayFast.packedGroup 5 0x3400886bd00360c14024927d000a01341a7859f07ee418c8438e371e823f3402580690376096467782f08023006c024806307f251b4027400d801604f400283c900f204dc99c8e371e82429422a8065005e10e486685370029002e006832d010a04f403a8023065a021409e807524c611fc018813700820c441f8806b00261ae41f283ef07e20cb4018849f006a0e04202946d002215bc03485c50015004624f80730021004e0a991af00510046013803d059e142492d400f865626f2006c00f00ba0efc1d9800d11721af2006c05d07660294008813f00190046768805c801f004c0048011001d00060288000809f2164000400b80160332026c04f06f101260278468808f002c04c401f803e0002022c84f0001010e9a38000807f15fc000403d809e03ea01ac04f042d00ce9b5800080574cac0004029a7520002013c04f0c91001e0038000804b0304000401d8016290200dc04f0641003e027805d0d7a1ad40a2813f05aa052416b81d301e2003c02a812302824dec041801b065e00fc03480d4803702dc34385510efd003e00580010d7a0ae41a6878721da04fc01a82d702920b5435a80a50602090403084430106003c2b8801b109e359c550401b8efe07c422d8026801f45ac197800f016e493c3bf401180ba0ee4008846d001a0292008c05d0b320d3c009813f026e004409581290246020c880800b009e01741dc944d11760f142cc859f069e0c440098009057a119c259801b04820cbc05b81d51136073c0c28d2303e202849ca85b68037385482b808120dd00460058013026e04fc02e85990b3e0d641e283b9069e0c4400480a500520044218857d0812113c24b860b095e12cc44180610482006ca369395043223a469680710b7202dc194816a8037002c00080a511060904244801b1dfe426c06e83cf00663a3c3db81f7229e007485e401b814a00941e784570f7a006c7ec4025801600041208061039608246448d2303da07c40158aaf1d3e0aa4229801d0e3e402200ec53706d10046000805d0772029401483c5004a004469b8c35196235cc89c8d8500de4ea4a6d8cf0802301742cc859f077200740088aaf009e002c05283590d72220c403806104820f74024832f265d00a683d8457212900760058001004a029402e85990b3e0d641e283b9069e15e400e811d005200f402180610482028c024832f008a226c15491771d9a0c340fa81f309123a7c9bf800b058a04c40dd85bd1fae17dc5bb4045816e098c19489bc808740f470a8f2d1f7e415c037904a807b4904644804900c2220a00ec00100160294086805d0b320f141a78083026a2c1408c92f7003a) (ReplayFast.packedGroup 3 0x4c221800c802700140058007064e010c3a187f70c46005402340078026110c009801513f2001400585fb066213a42c693cf1d6e007c9af87430066001c01681c90fee02b488f8723011d0056002800b004a13a487b804505ba0c3c160935f13ea058c4fb4013801a002c008c037148d0036002800b006e011416589d88017001400e804321e61e1c00b80ba80030094274800125910026008869d000b05a40048005001a002c01290f1151a00460428077027a00ec00c80a8801b0014530800b000a0024006800b001200142218608801b00fc546400b9372001600580050036173c47680a4800b002c09f813d026e)) (q (ReplayFast.packedGroup 2 0x2c00386e9104e1dac002800100160d2c16e834d0582001c08a82a1152a269c4d4802100562692005c32b000d0026000800f00021e1c87686e91379001e00089bc800717dc01c8001801600340088005001a002c0038327000227e42fd86230fe643cc0af810d00050006006800b00ae00240008a38801b) (q (ReplayFast.packedGroup 1 0x110c06b839900c23b8a001c001135600040028009000e0cac0018039049a1a941a640098002001c195878721da4b5c01c4003800226ac00380030012) (ReplayFast.packedGroup 0 0xb480010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29524 : (runProg 6 (evenMask 217) (s29524,get4 s29524 0) p29524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h44 h64 h72 h76 h78 h80 h84 h96 h103 h108 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,Z7592,(R u1 Z3 1)⟩,⟨Z1144,(R (R Z5109 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1974,Z5958,Z1974,Z1974⟩,⟨Z2815,Z6813,Z2815,Z2815⟩⟩,⟨⟨Z147,(R (R Z4168 u14 14) u78 78),(R Z7708 u40 40),Z147⟩,⟨Z1352,(R (R Z5185 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u44 Z2254 44),(R (R Z6166 u64 64) u128 128),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2994,Z6986,Z2994,Z2994⟩⟩,⟨⟨Z495,Z4578,Z495,Z495⟩,⟨(R u93 Z1494 93),(R Z5361 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6414,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3320,(R Z7146 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z907,(R Z4839 u72 72),Z907,Z907⟩,⟨Z1762,Z5644,Z1762,Z1762⟩,⟨Z2645,Z6592,Z2645,Z2645⟩,⟨Z3591,Z7343,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R (R (R Z7611 u40 40) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1184,(R (R Z5126 u14 14) u78 78),Z1184,Z1184⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6000 u40 40),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6840 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z244,(R Z4190 u84 84),(R Z7745 u40 40),Z244⟩,⟨Z1383,(R Z5207 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6210,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3055 44),Z7037,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4754 u14 14) u72 72) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5400 u84 84),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),(R Z6452 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R Z7219 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z980,(R (R (R Z5057 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨Z2671,Z6664,Z2671,Z2671⟩,⟨Z3644,(R (R Z7387 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u72 72),(R (R Z7644 u24 24) u40 40),(R u65 Z63 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z5144 u14 14) u78 78) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R Z2890 u128 128),Z6875,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4285 u84 84),(R (R Z7795 u64 64) u128 128),(R u39 Z309 39)⟩,⟨Z1420,(R Z5265 u96 96),Z1420,Z1420⟩,⟨(R u45 Z2332 45),Z6252,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7083 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4772 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1595 93),Z5441,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z6500,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,(R (R (R Z7271 u40 40) u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1009,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1009,Z1009⟩,⟨Z1857,(R Z5744 u96 96),Z1857,Z1857⟩,⟨Z2750,(R (R (R Z6712 u64 64) u123 123) u128 128),Z2750,Z2750⟩,⟨Z3735,Z7512,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4143 u14 14) u78 78),(R (R (R Z7665 u24 24) u40 40) u123 123),(R u1 Z100 1)⟩,⟨Z1327,(R (R Z5162 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2209,Z6120,Z2209,Z2209⟩,⟨Z2975,Z6948,Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4450,(R (R (R Z7851 u64 64) u123 123) u128 128),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1472 29),(R Z5331 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6358,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3208 u128 128),(R Z7113 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4810 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,Z5576,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3528,Z7326,Z3528,Z3528⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z5091 u14 14) u78 78) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,Z5787,Z1943,Z1943⟩,⟨Z2777,(R Z6771 u40 40),Z2777,Z2777⟩,⟨Z3797,(R (R Z7570 u24 24) u40 40),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,(R (R Z7596 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1148,(R (R Z5113 u14 14) u78 78),Z1148,Z1148⟩,⟨(R (R u39 Z1998 39) u40 40),Z5974,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2822,(R Z6818 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z4174 u14 14) u78 78),Z7718,(R Z162 u12 12)⟩,⟨Z1356,(R (R Z5189 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6178,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2998,Z6997,Z2998,Z2998⟩⟩,⟨⟨Z505,Z4649,Z505,Z505⟩,⟨(R u93 Z1498 93),(R (R Z5368 u84 84) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),Z6426,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨Z929,(R Z4846 u72 72),Z929,Z929⟩,⟨Z1789,Z5652,Z1789,Z1789⟩,⟨Z2649,(R Z6606 u40 40),Z2649,Z2649⟩,⟨Z3615,(R Z7354 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R Z7622 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1194,(R (R Z5131 u14 14) u78 78),Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2869,(R (R Z6847 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z263,Z4232,(R (R Z7758 u64 64) u128 128),Z263⟩,⟨Z1400,Z5230,Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6220,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3066 44),Z7044,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4758 u14 14) u72 72) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1556 29),(R Z5405 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R Z6460 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z7229 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5061 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,Z5705,Z1828,Z1828⟩,⟨(R Z2679 u84 84),(R (R Z6672 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3672,Z7490,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4124 u14 14) u78 78),(R (R Z7650 u24 24) u123 123),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z6078,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),(R (R (R Z6883 u64 64) u123 123) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z317,(R Z4308 u84 84),(R (R Z7806 u40 40) u123 123),Z317⟩,⟨Z1428,Z5279,Z1428,Z1428⟩,⟨(R u109 Z2356 109),Z6260,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7096,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4783 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5476,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6512,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7307,Z3488,Z3488⟩⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1866 u108 108),(R Z5751 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2762,Z6725,Z2762,Z2762⟩,⟨Z3759,Z7527,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4148 u14 14) u78 78) u96 96),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1335,(R (R Z5173 u14 14) u78 78),Z1335,Z1335⟩,⟨(R Z2237 u108 108),Z6127,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2982,Z6960,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),(R Z4470 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z5345 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6378,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3233 u64 64),(R Z7120 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4819 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1736,(R Z5603 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6556,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3536,(R Z7330 u123 123),Z3536,Z3536⟩⟩,⟨⟨Z1122,(R (R Z5096 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1956,Z5841,Z1956,Z1956⟩,⟨Z2781,Z6793,Z2781,Z2781⟩,⟨Z3811,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7601,(R u65 Z20 65)⟩,⟨(R Z1172 u24 24),(R (R Z5117 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z5984 u24 24),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2835,(R Z6823 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4179 u14 14) u78 78),(R (R Z7729 u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1360,(R Z5194 u84 84),Z1360,Z1360⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6188 u24 24),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3009,(R Z7010 u40 40),Z3009,Z3009⟩⟩,⟨⟨Z531,Z4677,Z531,Z531⟩,⟨(R u29 Z1502 29),(R Z5380 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z7176 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4858 u72 72) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1811,(R Z5660 u96 96),Z1811,Z1811⟩,⟨Z2653,(R Z6620 u40 40),Z2653,Z2653⟩,⟨Z3619,(R Z7362 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3979 u14 14) u72 72) u78 78),(R Z7634 u24 24),(R u1 Z38 1)⟩,⟨Z1198,(R (R Z5135 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2136,(R Z6022 u123 123),Z2136,Z2136⟩,⟨Z2876,(R Z6857 u40 40),Z2876,Z2876⟩⟩,⟨⟨Z292,Z4252,(R (R (R Z7768 u64 64) u123 123) u128 128),Z292⟩,⟨(R Z1409 u123 123),Z5244,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u109 Z2323 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),Z7058,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z4763 u14 14) u72 72) u78 78),Z555,Z555⟩,⟨(R u29 Z1567 29),(R Z5411 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6480 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R Z7240 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z992,(R (R Z5066 u14 14) u78 78),Z992,Z992⟩,⟨(R u44 Z1838 44),(R Z5720 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3684,Z7497,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4131 u14 14) u78 78),(R Z7655 u24 24),(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨Z2947,(R Z6905 u24 24),Z2947,Z2947⟩⟩,⟨⟨(R Z347 u72 72),Z4354,(R (R (R Z7816 u40 40) u64 64) u128 128),(R Z347 u72 72)⟩,⟨(R u76 Z1442 76),Z5308,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),Z6282,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3180 u64 64),Z7101,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4792 u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6524,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z7314,Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),Z5771,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2769,Z6754,Z2769,Z2769⟩,⟨Z3764,Z7554,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4155 u14 14) u78 78),(R Z7689 u40 40),(R u65 Z125 65)⟩,⟨Z1343,(R (R Z5177 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2241 u123 123),Z6136,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z2986,(R Z6972 u24 24),Z2986,Z2986⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R u93 Z1486 93),(R Z5351 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7133,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4825 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z5614,Z1751,Z1751⟩,⟨(R u113 Z2613 113),(R Z6564 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,(R Z7334 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z1134,(R (R Z5100 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1963,Z5848,Z1963,Z1963⟩,⟨Z2785,Z6801,Z2785,Z2785⟩,⟨Z3823,Z7582,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7607 u40 40),(R u65 Z24 65)⟩,⟨Z1180,(R (R Z5122 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2073,Z5992,Z2073,Z2073⟩,⟨(R Z2839 u103 103),Z6833,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4184 u14 14) u78 78),Z7735,(R u65 Z221 65)⟩,⟨Z1370,(R Z5198 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,(R (R (R Z7015 u40 40) u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R Z537 u12 12),Z4732,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5387 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨Z959,(R Z4888 u72 72),Z959,Z959⟩,⟨Z1815,Z5669,Z1815,Z1815⟩,⟨Z2662,Z6656,Z2662,Z2662⟩,⟨Z3637,(R Z7371 u40 40),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u72 72),(R Z7639 u24 24),(R u1 Z43 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z5139 u14 14) u78 78) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u44 Z2151 44),Z6032,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2885,Z6869,Z2885,Z2885⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4268 u84 84),(R Z7785 u123 123),(R (R Z297 u72 72) u78 78)⟩,⟨Z1413,Z5255,Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z6244,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),Z7064,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4767 u14 14) u72 72) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),Z5419,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3427,Z7251,Z3427,Z3427⟩⟩,⟨⟨Z999,(R (R Z5070 u14 14) u78 78),Z999,Z999⟩,⟨Z1850,(R Z5736 u96 96),Z1850,Z1850⟩,⟨Z2734,(R Z6696 u123 123),Z2734,Z2734⟩,⟨Z3729,(R Z7502 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4138 u14 14) u78 78),(R (R Z7661 u24 24) u40 40),(R u1 Z90 1)⟩,⟨Z1321,(R (R Z5158 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u44 Z2198 44),Z6102,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2962,Z6913,Z2962,Z2962⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4422,(R Z7840 u123 123),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5318 u84 84),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u45 Z2383 45),(R (R Z6290 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3202,(R Z7108 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4798 u72 72) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5547,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z7321,Z3505,Z3505⟩⟩,⟨⟨Z1095,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5776,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6765,Z2773,Z2773⟩,⟨Z3773,(R (R (R Z7566 u64 64) u123 123) u128 128),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4164 u14 14) u78 78),(R Z7703 u123 123),(R u65 Z129 65)⟩,⟨Z1348,(R (R Z5181 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u44 Z2247 44),Z6154,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2990,(R (R Z6980 u24 24) u123 123),Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),(R Z4540 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5356 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨(R Z3263 u123 123),Z7140,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z883,(R Z4835 u72 72),Z883,Z883⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨Z2628,Z6578,Z2628,Z2628⟩,⟨Z3581,(R Z7339 u24 24),Z3581,Z3581⟩⟩,⟨⟨Z1139,(R (R (R Z5104 u14 14) u78 78) u96 96),Z1139,Z1139⟩,⟨Z1969,Z5859,Z1969,Z1969⟩,⟨Z2796,(R Z6806 u24 24),Z2796,Z2796⟩,⟨Z3830,(R (R Z7587 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3852,Z7593,(R u1 Z5 1)⟩,⟨Z1145,(R (R Z5110 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨Z2817,Z6815,Z2817,Z2817⟩⟩,⟨⟨Z148,(R (R Z4170 u14 14) u78 78),(R Z7709 u40 40),Z148⟩,⟨Z1353,(R (R Z5186 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u44 Z2256 44),(R (R Z6168 u64 64) u128 128),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2995,(R (R Z6991 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z499 76),Z4586,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),(R Z5362 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6416,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R Z7148 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z908,(R Z4842 u72 72),Z908,Z908⟩,⟨Z1763,Z5645,Z1763,Z1763⟩,⟨Z2646,(R Z6596 u123 123),Z2646,Z2646⟩,⟨Z3595,Z7344,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7618,(R u65 Z29 65)⟩,⟨Z1186,(R (R (R Z5127 u14 14) u78 78) u96 96),Z1186,Z1186⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6842,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z247,Z4202,(R (R Z7746 u40 40) u123 123),Z247⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3060 44),Z7040,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4755 u14 14) u72 72) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1553,(R Z5401 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z6454 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3373,Z7221,Z3373,Z3373⟩⟩,⟨⟨Z981,(R (R Z5058 u14 14) u78 78),Z981,Z981⟩,⟨Z1822,Z5695,Z1822,Z1822⟩,⟨(R Z2676 u84 84),(R Z6666 u123 123),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3647,(R Z7395 u123 123),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4048 u72 72),(R Z7646 u24 24),(R u65 Z64 65)⟩,⟨Z1254,(R (R (R Z5145 u14 14) u78 78) u96 96),Z1254,Z1254⟩,⟨Z2179,Z6060,Z2179,Z2179⟩,⟨(R Z2891 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4290 u84 84),(R (R (R Z7796 u64 64) u123 123) u128 128),(R u39 Z310 39)⟩,⟨Z1422,(R Z5266 u96 96),Z1422,Z1422⟩,⟨(R u45 Z2334 45),Z6254,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7085,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4773 u72 72) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1604 u96 96),Z5451,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2550 113),(R Z6502 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7278,Z3464,Z3464⟩⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1860,(R Z5746 u96 96),Z1860,Z1860⟩,⟨Z2751,(R Z6719 u24 24),Z2751,Z2751⟩,⟨Z3741,Z7516,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4144 u14 14) u78 78),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1328,(R (R Z5163 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2230,(R Z6122 u24 24),Z2230,Z2230⟩,⟨Z2976,Z6949,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4456,(R (R (R Z7852 u64 64) u123 123) u128 128),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1473 29),(R Z5340 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z757 80),(R Z4811 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1723,Z5578,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3530,Z7327,Z3530,Z3530⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z5092 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1948 u40 40),Z5801,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2778,Z6773,Z2778,Z2778⟩,⟨Z3799,(R Z7572 u24 24),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R Z7597 u40 40),(R u1 Z15 1)⟩,⟨Z1161,(R (R Z5114 u14 14) u78 78),Z1161,Z1161⟩,⟨(R (R u39 Z1999 39) u40 40),Z5978,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2828,(R Z6819 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4175 u14 14) u78 78),Z7720,(R Z163 u12 12)⟩,⟨Z1357,(R (R Z5190 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6182,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3000,(R (R Z7000 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R Z510 u78 78),Z4650,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1499 93),(R Z5375 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,(R (R Z7166 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z930 u84 84),(R Z4848 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1799,(R Z5654 u96 96),Z1799,Z1799⟩,⟨Z2650,(R Z6608 u40 40),Z2650,Z2650⟩,⟨Z3616,Z7357,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7625 u123 123),Z35⟩,⟨Z1195,(R (R Z5132 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2870,(R Z6848 u40 40),Z2870,Z2870⟩⟩,⟨⟨Z266,Z4238,Z7760,Z266⟩,⟨Z1403,Z5231,Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6222,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7054,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1557 29),(R Z5406 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,(R (R Z6464 u24 24) u40 40),Z2522,Z2522⟩,⟨Z3397,(R (R Z7230 u24 24) u40 40),Z3397,Z3397⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5062 u14 14) u78 78) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1832 44),(R Z5710 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2680 u84 84),Z6676,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3679,Z7491,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z6086,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6889 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4310 u84 84),(R (R (R Z7807 u40 40) u64 64) u128 128),(R u39 Z320 39)⟩,⟨Z1431,Z5292,Z1431,Z1431⟩,⟨(R u109 Z2357 109),Z6270,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7097,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4786 u72 72) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5498,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7308 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,(R Z5752 u96 96),Z1867,Z1867⟩,⟨Z2763,(R (R Z6730 u64 64) u128 128),Z2763,Z2763⟩,⟨Z3761,(R Z7537 u123 123),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4151 u14 14) u78 78),(R (R Z7683 u24 24) u123 123),(R u65 Z116 65)⟩,⟨Z1337,(R (R Z5174 u14 14) u78 78),Z1337,Z1337⟩,⟨(R (R Z2238 u108 108) u123 123),Z6130,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z2983,Z6961,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z441 65),Z4474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R Z5347 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z6386,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z4822 u72 72),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1737,(R Z5605 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z6558,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,(R (R Z7331 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z1127,(R (R Z5097 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1957,Z5844,Z1957,Z1957⟩,⟨Z2782,(R Z6794 u24 24),Z2782,Z2782⟩,⟨Z3813,Z7578,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7603 u123 123),(R u65 Z21 65)⟩,⟨Z1175,(R (R Z5118 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨(R Z2836 u103 103),(R (R Z6827 u24 24) u123 123),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4180 u14 14) u78 78),(R Z7730 u123 123),(R u76 Z182 76)⟩,⟨Z1362,(R Z5195 u84 84),Z1362,Z1362⟩,⟨(R u45 Z2297 45),Z6190,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,(R Z7011 u40 40),Z3012,Z3012⟩⟩,⟨⟨(R Z534 u12 12),Z4706,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),(R Z5381 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩,⟨⟨Z934,(R Z4861 u72 72),Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5661 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2654,(R (R Z6624 u40 40) u123 123),Z2654,Z2654⟩,⟨Z3620,Z7364,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3980 u14 14) u72 72) u78 78),(R (R Z7635 u24 24) u40 40),(R u1 Z39 1)⟩,⟨Z1199,(R (R Z5136 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u44 Z2140 44),(R Z6024 u123 123),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2878,(R Z6858 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4254 u84 84),(R Z7770 u40 40),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1410 u123 123),(R Z5247 u96 96),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u109 Z2324 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,Z7059,Z3093,Z3093⟩⟩,⟨⟨Z557,(R (R (R Z4764 u14 14) u72 72) u78 78),Z557,Z557⟩,⟨(R u29 Z1568 29),(R Z5412 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6484 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,(R Z7246 u123 123),Z3418,Z3418⟩⟩,⟨⟨Z993,(R (R Z5067 u14 14) u78 78),Z993,Z993⟩,⟨Z1845,(R Z5722 u96 96),Z1845,Z1845⟩,⟨(R u113 Z2719 113),Z6690,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,Z7498,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4132 u14 14) u78 78),(R Z7656 u24 24),Z87⟩,⟨(R u93 Z1299 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),(R Z6094 u123 123),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2953,Z6907,Z2953,Z2953⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4402,(R (R (R (R Z7817 u40 40) u64 64) u123 123) u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1443,Z5310,Z1443,Z1443⟩,⟨(R u109 Z2363 109),Z6284,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z7102,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4794 u72 72) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5531,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6526 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7318 u123 123),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨Z2770,Z6758,Z2770,Z2770⟩,⟨Z3765,(R Z7555 u123 123),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4156 u14 14) u78 78),Z7693,(R u65 Z126 65)⟩,⟨Z1344,(R (R Z5178 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u44 Z2243 44),(R Z6138 u40 40),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2987,(R Z6973 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4502,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1487 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4826 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,Z5619,Z1752,Z1752⟩,⟨(R u113 Z2614 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,(R (R Z7335 u24 24) u40 40),Z3566,Z3566⟩⟩,⟨⟨Z1135,(R (R Z5101 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1964,Z5851,Z1964,Z1964⟩,⟨Z2786,Z6803,Z2786,Z2786⟩,⟨Z3826,Z7583,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7608 u40 40),(R u65 Z25 65)⟩,⟨Z1181,(R (R Z5123 u14 14) u78 78),Z1181,Z1181⟩,⟨(R (R Z2078 u72 72) u103 103),Z5994,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2840,Z6834,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4186 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1380,(R Z5199 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6198,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3024,Z7022,Z3024,Z3024⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4751 u14 14) u72 72) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),(R Z5388 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,Z7205,Z3352,Z3352⟩⟩,⟨⟨Z960,(R Z4900 u72 72),Z960,Z960⟩,⟨(R Z1817 u103 103),Z5674,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6658,Z2665,Z2665⟩,⟨Z3639,(R (R (R Z7376 u40 40) u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u72 72),(R (R Z7641 u24 24) u123 123),(R u1 Z44 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5141 u14 14) u78 78) u96 96),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u44 Z2152 44),Z6034,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2887 u128 128),Z6871,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4270 u84 84) u96 96),(R (R Z7786 u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1414,Z5257,Z1414,Z1414⟩,⟨Z2329,(R Z6246 u24 24),Z2329,Z2329⟩,⟨(R (R Z3102 u108 108) u123 123),Z7065,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4768 u72 72) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1592 93),(R Z5432 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3428,(R (R Z7264 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z1003,(R (R Z5071 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1851,(R Z5737 u96 96),Z1851,Z1851⟩,⟨Z2742,(R (R Z6700 u64 64) u128 128),Z2742,Z2742⟩,⟨Z3730,(R Z7503 u24 24),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4139 u14 14) u78 78),(R (R Z7662 u24 24) u40 40),(R u1 Z91 1)⟩,⟨Z1322,(R (R Z5159 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u44 Z2199 44),Z6108,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2965,(R Z6924 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u103 103),(R Z4426 u96 96),(R (R Z7841 u64 64) u128 128),(R Z352 u103 103)⟩,⟨(R u29 Z1468 29),(R Z5322 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6292 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3205 u128 128),(R Z7109 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4799 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6534,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7322,Z3506,Z3506⟩⟩,⟨⟨Z1102,(R (R Z5088 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u109 Z1917 109),Z5782,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2774,Z6766,Z2774,Z2774⟩,⟨Z3793,(R Z7567 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4165 u14 14) u78 78),(R (R Z7704 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1349,(R (R Z5182 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u44 Z2248 44),Z6156,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2991,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4552 u96 96),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1491 93),(R Z5357 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6408,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩,⟨⟨Z894,(R Z4836 u72 72),Z894,Z894⟩,⟨Z1759,Z5634,Z1759,Z1759⟩,⟨Z2640,Z6580,Z2640,Z2640⟩,⟨Z3582,(R Z7340 u24 24),Z3582,Z3582⟩⟩,⟨⟨Z1140,(R (R Z5105 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1971,Z5866,Z1971,Z1971⟩,⟨(R u39 Z2797 39),Z6807,(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3843,Z7588,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7594,(R u1 Z9 1)⟩,⟨Z1146,(R (R Z5111 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1976,Z5964,Z1976,Z1976⟩,⟨Z2818,(R Z6816 u123 123),Z2818,Z2818⟩⟩,⟨⟨Z157,(R (R Z4171 u14 14) u78 78),(R (R Z7710 u40 40) u123 123),Z157⟩,⟨Z1354,(R (R Z5187 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u44 Z2259 44),Z6170,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2996,Z6995,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z500 76),Z4588,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),(R (R Z5364 u84 84) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R Z6418 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3324,(R (R Z7150 u40 40) u123 123),Z3324,Z3324⟩⟩,⟨⟨Z926,(R Z4843 u72 72),Z926,Z926⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨Z2647,(R (R Z6598 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3613,(R Z7351 u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z7620,(R u65 Z30 65)⟩,⟨Z1190,(R (R Z5128 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6843,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z251,Z4206,(R (R (R Z7747 u40 40) u64 64) u128 128),Z251⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u109 Z2317 109),Z6216,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,(R Z7041 u24 24),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4756 u14 14) u72 72) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1554 29),(R Z5402 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z6456 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,Z7223,Z3392,Z3392⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5059 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1826 44),Z5699,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2677 u84 84),(R Z6668 u123 123),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3649,(R (R (R Z7397 u64 64) u123 123) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4122 u14 14) u78 78),(R Z7647 u24 24),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨(R Z2892 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z314,(R Z4294 u84 84),(R Z7803 u40 40),Z314⟩,⟨Z1424,(R Z5267 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z6256,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7086,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4781 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5459 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R Z6504 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R Z7282 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1863,(R Z5747 u96 96),Z1863,Z1863⟩,⟨Z2754,Z6721,Z2754,Z2754⟩,⟨Z3756,(R (R Z7521 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4146 u14 14) u78 78) u96 96),(R Z7673 u24 24),(R u1 Z103 1)⟩,⟨Z1329,(R (R Z5164 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2233,(R Z6124 u24 24),Z2233,Z2233⟩,⟨Z2978,(R (R Z6958 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4458,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1474 29),(R (R Z5341 u84 84) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6366,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,Z7118,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z759 80),(R Z4813 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z6552,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3531,Z7328,Z3531,Z3531⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5093 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1951,Z5806,Z1951,Z1951⟩,⟨Z2779,Z6774,Z2779,Z2779⟩,⟨Z3800,(R Z7574 u24 24),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7599,(R u1 Z18 1)⟩,⟨Z1167,(R (R Z5115 u14 14) u78 78),Z1167,Z1167⟩,⟨(R (R u39 Z2000 39) u40 40),Z5980,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2831,(R Z6820 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z164,(R (R Z4176 u14 14) u78 78),(R Z7721 u123 123),Z164⟩,⟨Z1358,(R (R Z5191 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6184,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3005,(R Z7001 u40 40),Z3005,Z3005⟩⟩,⟨⟨Z512,Z4652,Z512,Z512⟩,⟨Z1500,(R Z5376 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,(R (R Z7171 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4855 u72 72) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1800,(R Z5656 u96 96),Z1800,Z1800⟩,⟨Z2651,(R Z6612 u40 40),Z2651,Z2651⟩,⟨Z3617,Z7358,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3977 u14 14) u72 72) u78 78),(R (R (R Z7632 u64 64) u123 123) u128 128),(R u1 Z36 1)⟩,⟨Z1196,(R (R Z5133 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,(R Z6854 u123 123),Z2872,Z2872⟩⟩,⟨⟨(R Z272 u14 14),Z4240,(R (R Z7762 u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1407,Z5232,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z6224,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3068 44),Z7055,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z550,(R (R (R Z4761 u14 14) u72 72) u78 78),Z550,Z550⟩,⟨(R u29 Z1565 29),(R Z5407 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R Z6470 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z988,(R (R Z5063 u14 14) u78 78),Z988,Z988⟩,⟨(R u44 Z1833 44),(R Z5711 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3680,Z7495,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R (R Z7652 u24 24) u40 40),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z6088,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2942 u123 123),Z6890,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z340,(R Z4311 u84 84),(R (R (R Z7811 u40 40) u64 64) u128 128),Z340⟩,⟨(R Z1437 u12 12),Z5295,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7098,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4787 u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5521 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,Z7310,Z3493,Z3493⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z5754,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2764,(R Z6736 u24 24),Z2764,Z2764⟩,⟨Z3762,(R (R (R Z7545 u40 40) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4152 u14 14) u78 78),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1341,(R (R Z5175 u14 14) u78 78),Z1341,Z1341⟩,⟨(R (R Z2239 u108 108) u123 123),Z6132,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z2984,(R Z6963 u40 40),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),Z4490,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R Z5349 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z6390,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),Z7128,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R Z5606 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6560,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3542,(R Z7332 u24 24),Z3542,Z3542⟩⟩,⟨⟨Z1132,(R (R Z5098 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1961,Z5845,Z1961,Z1961⟩,⟨Z2783,Z6795,Z2783,Z2783⟩,⟨Z3814,Z7579,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7604 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1177,(R (R Z5120 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2068,Z5988,Z2068,Z2068⟩,⟨(R Z2837 u103 103),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4182 u14 14) u78 78),(R (R (R Z7732 u64 64) u123 123) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1368,(R Z5196 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z6192,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,(R Z7012 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R Z535 u12 12),Z4718,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1505 29),(R Z5383 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,(R Z7180 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z936,(R Z4865 u72 72),Z936,Z936⟩,⟨(R Z1813 u103 103),Z5665,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,(R (R (R Z6627 u40 40) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3632,Z7367,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3988 u72 72) u84 84),(R Z7637 u24 24),(R u1 Z40 1)⟩,⟨Z1200,(R (R Z5137 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u44 Z2149 44),(R (R Z6026 u64 64) u128 128),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2879,(R (R Z6861 u40 40) u123 123),Z2879,Z2879⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4262 u84 84),(R (R Z7774 u40 40) u123 123),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1411 u123 123),Z5248,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u109 Z2325 109),Z6238,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),(R Z7060 u40 40),(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z564,(R (R (R Z4765 u14 14) u72 72) u78 78),Z564,Z564⟩,⟨(R u29 Z1569 29),(R Z5415 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),(R (R Z6488 u24 24) u123 123),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3422,(R (R Z7247 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z997,(R (R Z5068 u14 14) u78 78),Z997,Z997⟩,⟨Z1847,(R Z5732 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z6692,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3725,(R (R Z7500 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4134 u14 14) u78 78),(R (R Z7658 u24 24) u123 123),Z88⟩,⟨Z1304,(R (R Z5155 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2189,(R (R Z6098 u64 64) u128 128),Z2189,Z2189⟩,⟨Z2958,(R Z6909 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4406,Z7833,(R (R Z349 u72 72) u103 103)⟩,⟨(R u76 Z1449 76),Z5311,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2381 u78 78),(R Z6286 u123 123),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3182 u64 64),Z7103,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4796 u72 72) u84 84),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z6528 u123 123),Z2575,Z2575⟩,⟨Z3500,(R (R Z7319 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5773,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2771,Z6759,Z2771,Z2771⟩,⟨Z3767,(R (R Z7556 u64 64) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4162 u14 14) u78 78),(R Z7695 u123 123),(R u65 Z127 65)⟩,⟨Z1346,(R (R Z5179 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u44 Z2244 44),Z6146,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2988,(R (R Z6974 u24 24) u40 40),Z2988,Z2988⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4512,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R Z5353 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z6402 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7137 u40 40),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5620,Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z7337 u24 24),Z3572,Z3572⟩⟩,⟨⟨Z1136,(R (R Z5102 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1966,Z5852,Z1966,Z1966⟩,⟨Z2787,(R Z6804 u123 123),Z2787,Z2787⟩,⟨Z3827,Z7584,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7609 u40 40),(R u65 Z26 65)⟩,⟨Z1182,(R (R Z5124 u14 14) u78 78),Z1182,Z1182⟩,⟨(R (R Z2079 u72 72) u103 103),Z5996,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2841,(R (R Z6838 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4187 u14 14) u78 78),(R Z7742 u40 40),(R u65 Z232 65)⟩,⟨Z1381,(R Z5204 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R (R Z7026 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1533 93),(R Z5389 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),(R Z6449 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3355,(R Z7215 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z962,(R Z4902 u72 72),Z962,Z962⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨Z2666,Z6660,Z2666,Z2666⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u72 72),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R (R Z5142 u14 14) u78 78) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2156,Z6036,Z2156,Z2156⟩,⟨(R Z2888 u128 128),(R Z6872 u123 123),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z300,(R Z4274 u84 84),(R (R Z7790 u64 64) u128 128),Z300⟩,⟨Z1415,(R Z5262 u96 96),Z1415,Z1415⟩,⟨(R u45 Z2330 45),(R Z6248 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z7066 u123 123),(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4770 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6496,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3430,(R Z7267 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z1004,(R (R Z5072 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1854,(R Z5740 u96 96),Z1854,Z1854⟩,⟨Z2748,(R Z6704 u123 123),Z2748,Z2748⟩,⟨Z3732,(R Z7506 u24 24),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4140 u14 14) u78 78),(R (R Z7663 u24 24) u40 40),(R u1 Z92 1)⟩,⟨Z1323,(R (R Z5160 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨Z2970,(R (R Z6931 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z354,Z4442,(R (R (R Z7842 u64 64) u123 123) u128 128),Z354⟩,⟨(R u29 Z1470 29),(R Z5324 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),Z6350,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3206 u128 128),(R (R Z7110 u24 24) u40 40),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4800 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6536,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3508,Z7323,Z3508,Z3508⟩⟩,⟨⟨Z1114,(R (R Z5089 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z5785,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2775,Z6769,Z2775,Z2775⟩,⟨Z3794,(R Z7568 u24 24),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4166 u14 14) u78 78),(R Z7706 u40 40),Z139⟩,⟨Z1350,(R (R Z5183 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u44 Z2250 44),Z6158,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2992,Z6982,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z488 76),Z4566,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),(R Z5358 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),Z6410,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3318,(R Z7143 u123 123),Z3318,Z3318⟩⟩,⟨⟨Z904,(R Z4837 u72 72),Z904,Z904⟩,⟨Z1760,Z5635,Z1760,Z1760⟩,⟨Z2642,Z6584,Z2642,Z2642⟩,⟨Z3585,(R (R Z7341 u24 24) u123 123),Z3585,Z3585⟩⟩,⟨⟨Z1142,(R (R Z5106 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1972,Z5954,Z1972,Z1972⟩,⟨(R u39 Z2807 39),(R Z6810 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3847,(R Z7589 u40 40),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3855,(R Z7595 u123 123),(R u1 Z10 1)⟩,⟨Z1147,(R (R Z5112 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u39 Z1996 39),Z5966,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2820,(R (R Z6817 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z160,(R (R Z4172 u14 14) u78 78),(R (R (R Z7711 u40 40) u64 64) u128 128),Z160⟩,⟨Z1355,(R (R Z5188 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u44 Z2263 44),Z6172,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2997,Z6996,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z501 76),Z4620,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),(R (R Z5366 u84 84) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),(R Z6420 u40 40),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3325,(R (R (R Z7151 u40 40) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z927,(R Z4844 u72 72),Z927,Z927⟩,⟨(R u39 Z1770 39),Z5650,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2648,(R (R Z6600 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3614,(R (R Z7352 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7621 u123 123),(R u65 Z31 65)⟩,⟨Z1193,(R (R Z5129 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,(R Z6846 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z260,Z4216,Z7754,Z260⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6218,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3062 44),Z7042,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R (R Z4757 u14 14) u72 72) u78 78) u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1555 29),(R Z5403 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z6458 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3393,(R Z7227 u24 24),Z3393,Z3393⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5060 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1827 44),Z5701,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2678 u84 84),(R (R Z6670 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3651,(R Z7489 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4123 u14 14) u78 78),(R Z7648 u24 24),(R u65 Z66 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z5147 u14 14) u78 78) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4302 u84 84),(R Z7805 u40 40),(R u39 Z315 39)⟩,⟨Z1426,Z5274,Z1426,Z1426⟩,⟨(R u45 Z2337 45),Z6257,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7095 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4782 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5466,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z6510,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R (R Z7291 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z5077 u14 14) u78 78) u84 84) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),(R Z5750 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2757,(R Z6723 u40 40),Z2757,Z2757⟩,⟨Z3758,Z7526,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4147 u14 14) u78 78) u96 96),(R (R Z7676 u24 24) u123 123),(R u1 Z104 1)⟩,⟨Z1330,(R (R Z5172 u14 14) u78 78),Z1330,Z1330⟩,⟨(R (R Z2236 u108 108) u123 123),Z6126,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z2979,(R Z6959 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z4462,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R Z5342 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6368,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3232 u64 64),Z7119,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,(R Z4814 u72 72),Z776,Z776⟩,⟨Z1735,(R Z5601 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6554,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3534,Z7329,Z3534,Z3534⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5095 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1953,Z5840,Z1953,Z1953⟩,⟨Z2780,(R (R Z6778 u64 64) u128 128),Z2780,Z2780⟩,⟨Z3810,(R (R Z7576 u24 24) u123 123),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7600,(R u65 Z19 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5116 u14 14) u78 78) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z5982 u24 24),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z2834 u103 103),(R (R Z6821 u24 24) u40 40),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4178 u14 14) u78 78),(R (R Z7722 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1359,(R (R Z5192 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6186 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3006,(R (R Z7008 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z524,Z4672,Z524,Z524⟩,⟨(R u29 Z1501 29),(R Z5379 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7175,Z3333,Z3333⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4856 u72 72) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1801,(R Z5658 u96 96),Z1801,Z1801⟩,⟨Z2652,(R Z6616 u40 40),Z2652,Z2652⟩,⟨Z3618,(R (R Z7361 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3978 u14 14) u72 72) u78 78),(R Z7633 u24 24),(R u1 Z37 1)⟩,⟨Z1197,(R (R Z5134 u14 14) u78 78),Z1197,Z1197⟩,⟨Z2133,Z6020,Z2133,Z2133⟩,⟨Z2873,(R (R Z6855 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z283,Z4242,(R (R Z7767 u64 64) u128 128),Z283⟩,⟨(R Z1408 u123 123),Z5234,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u109 Z2322 109),(R Z6226 u123 123),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3072 44),(R Z7056 u24 24),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z551,(R (R (R Z4762 u14 14) u72 72) u78 78),Z551,Z551⟩,⟨(R u29 Z1566 29),(R Z5409 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6472 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7238,Z3413,Z3413⟩⟩,⟨⟨Z991,(R (R Z5064 u14 14) u78 78),Z991,Z991⟩,⟨Z1834,(R Z5714 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,Z7496,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4130 u14 14) u78 78),(R Z7654 u24 24),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),Z6090,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,(R (R Z6900 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z343,(R Z4312 u84 84),(R (R (R Z7814 u40 40) u64 64) u128 128),Z343⟩,⟨(R Z1439 u12 12),Z5302,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2360 109),Z6276,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3179 u64 64),(R Z7099 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4788 u72 72) u84 84) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5526,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6520,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7311,Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),Z5768,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2768,(R Z6740 u40 40),Z2768,Z2768⟩,⟨Z3763,Z7552,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4154 u14 14) u78 78),(R (R (R (R Z7687 u24 24) u64 64) u123 123) u128 128),(R u65 Z118 65)⟩,⟨Z1342,(R (R Z5176 u14 14) u78 78),Z1342,Z1342⟩,⟨(R (R Z2240 u108 108) u123 123),Z6134,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z2985,(R Z6971 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z455,Z4492,Z455,Z455⟩,⟨(R u93 Z1485 93),(R Z5350 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6394 u123 123),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,Z7131,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5610,Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R Z6562 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3543,(R Z7333 u24 24),Z3543,Z3543⟩⟩,⟨⟨Z1133,(R (R Z5099 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1962,Z5847,Z1962,Z1962⟩,⟨Z2784,Z6800,Z2784,Z2784⟩,⟨Z3818,(R Z7580 u40 40),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7606 u40 40),(R u65 Z23 65)⟩,⟨Z1179,(R (R Z5121 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2070,Z5990,Z2070,Z2070⟩,⟨(R Z2838 u103 103),(R Z6831 u40 40),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4183 u14 14) u78 78),(R Z7733 u40 40),(R u1 Z195 1)⟩,⟨Z1369,(R (R Z5197 u84 84) u96 96),Z1369,Z1369⟩,⟨(R u45 Z2301 45),Z6194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3022,(R (R Z7014 u40 40) u123 123),Z3022,Z3022⟩⟩,⟨⟨(R Z536 u12 12),Z4720,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),(R Z5385 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6444 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3341,(R (R Z7187 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z941,(R Z4886 u72 72),Z941,Z941⟩,⟨(R Z1814 u103 103),Z5666,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,(R (R (R Z6628 u40 40) u64 64) u128 128),Z2660,Z2660⟩,⟨Z3633,(R (R Z7369 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u72 72),(R Z7638 u24 24),(R u1 Z42 1)⟩,⟨Z1231,(R (R (R Z5138 u14 14) u78 78) u96 96),Z1231,Z1231⟩,⟨(R u44 Z2150 44),(R (R Z6028 u64 64) u128 128),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2882,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z296 u72 72),(R Z4264 u84 84),(R (R (R Z7775 u40 40) u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R Z1412 u123 123),Z5252,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2326 109),Z6242,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3100 u123 123) u128 128),Z7062,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5416 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3424,(R Z7249 u40 40),Z3424,Z3424⟩⟩,⟨⟨Z998,(R (R Z5069 u14 14) u78 78),Z998,Z998⟩,⟨Z1848,(R Z5735 u96 96),Z1848,Z1848⟩,⟨Z2731,(R Z6694 u123 123),Z2731,Z2731⟩,⟨Z3726,(R Z7501 u24 24),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4135 u14 14) u78 78),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1307,(R (R Z5156 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u44 Z2197 44),(R (R Z6100 u64 64) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2959,Z6911,Z2959,Z2959⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4418,Z7834,(R (R Z350 u72 72) u103 103)⟩,⟨(R u76 Z1455 76),Z5312,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2382,(R Z6288 u123 123),Z2382,Z2382⟩,⟨Z3183,(R Z7105 u123 123),Z3183,Z3183⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4797 u72 72) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7320 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z1091,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5774,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,(R (R Z6763 u64 64) u128 128),Z2772,Z2772⟩,⟨Z3769,(R (R Z7563 u64 64) u128 128),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4163 u14 14) u78 78),(R (R Z7696 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1347,(R (R Z5180 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u44 Z2245 44),Z6148,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2989,(R Z6976 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4534 u96 96),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1489 93),(R Z5354 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z6404 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3261 u128 128),Z7139,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4834 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5624,Z1755,Z1755⟩,⟨(R Z2626 u123 123),(R Z6572 u40 40),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3575,(R Z7338 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z1137,(R (R Z5103 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1967,Z5857,Z1967,Z1967⟩,⟨(R u39 Z2795 39),(R (R Z6805 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3829,(R Z7586 u123 123),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7610 u40 40) u123 123),(R u65 Z27 65)⟩,⟨Z1183,(R (R Z5125 u14 14) u78 78),Z1183,Z1183⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5998 u40 40),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6839,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4188 u14 14) u78 78),(R Z7743 u40 40),(R u65 Z233 65)⟩,⟨Z1382,(R Z5205 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z6204 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R (R Z7030 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4753 u14 14) u72 72) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),(R Z5397 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6450 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,Z7217,Z3357,Z3357⟩⟩,⟨⟨Z979,(R Z4903 u72 72),Z979,Z979⟩,⟨(R u44 Z1820 44),Z5690,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2668,Z6662,Z2668,Z2668⟩,⟨Z3642,(R Z7386 u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4036 u72 72),(R Z7643 u24 24),(R u65 Z62 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z5143 u14 14) u78 78) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨Z2889,(R (R Z6873 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z308,(R Z4278 u84 84),(R Z7794 u123 123),Z308⟩,⟨Z1418,(R Z5264 u96 96),Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z6250,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4771 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1594 93),Z5438,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z6498,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,(R Z7269 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z1005,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1856,(R Z5742 u96 96),Z1856,Z1856⟩,⟨Z2749,(R (R Z6708 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3733,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4142 u14 14) u78 78),(R (R Z7664 u24 24) u40 40),(R u1 Z99 1)⟩,⟨Z1325,(R (R Z5161 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨Z2973,(R Z6947 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4444,(R (R (R Z7848 u64 64) u123 123) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1471 29),(R (R Z5329 u84 84) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z6356 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3207 u128 128),(R Z7112 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z750,(R Z4806 u72 72),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5570,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6540 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3512,(R Z7324 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z5090 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨Z2776,Z6770,Z2776,Z2776⟩,⟨Z3795,(R Z7569 u24 24),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4167 u14 14) u78 78),(R Z7707 u40 40),Z141⟩,⟨Z1351,(R (R Z5184 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u44 Z2253 44),Z6160,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2993,(R Z6984 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z489 76),Z4576,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),(R Z5360 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),Z6412,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,(R (R Z7144 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z906,(R (R Z4838 u72 72) u96 96),Z906,Z906⟩,⟨Z1761,Z5636,Z1761,Z1761⟩,⟨Z2644,Z6586,Z2644,Z2644⟩,⟨Z3589,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z1143,(R (R Z5108 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1973,Z5956,Z1973,Z1973⟩,⟨Z2809,Z6812,Z2809,Z2809⟩,⟨Z3848,Z7591,Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29524 ok29524)
