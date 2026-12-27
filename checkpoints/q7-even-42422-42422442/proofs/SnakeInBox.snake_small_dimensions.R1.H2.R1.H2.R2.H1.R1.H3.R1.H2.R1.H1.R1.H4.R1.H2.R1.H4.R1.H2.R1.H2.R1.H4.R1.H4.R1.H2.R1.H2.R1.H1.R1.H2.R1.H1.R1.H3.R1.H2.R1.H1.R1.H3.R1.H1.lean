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
private def s34334 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1135014320159031342) (lf 1351843) (lf 1351843)) (node (lf 954875284410613892) (lf 7822194193255813709854) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6510338079) (lf 1135012667535769664) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432583) (lf 3490127) (lf 127556637229126) (lf 84122371432583)) (node (lf 11745468587) (lf 138546787237955) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 8264925063722461151272) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927719) (lf 6789149491433807593480) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206245908614) (lf 711647910458277904) (lf 9003056050843736145988) (lf 783713206245908614)) (node (lf 134702322573461) (lf 864770297587744784) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 954857684640268332) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040935598) (lf 130851279847436) (lf 16040935598) (lf 16040935598))) (node (node (lf 87421443301511) (lf 864780749256523806) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564851) (lf 9297933715856727310360) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 1008905279020384308) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 91269531746326) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 872488965) (lf 3211559) (lf 134155988795496) (lf 872488965)) (node (lf 8412526037914533249156) (lf 10939383862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 810734799580200990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457315920) (lf 1135024762163740744) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 3473755) (lf 129757942218856) (lf 11476787339)) (node (lf 130303739125901) (lf 7895891089861657165840) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 8265006128515753967656) (lf 61028197523471) (lf 61028197523471)) (node (lf 860263) (lf 7674674271766769500168) (lf 860263) (lf 860263))) (node (node (lf 114358941237388) (lf 918813493921603600) (lf 8707908146763358076998) (lf 114358941237388)) (node (lf 65424767508519) (lf 1008885487811231760) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007239381) (lf 810743594062610478) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986896979) (lf 82472901722126) (lf 7986896979) (lf 7986896979))) (node (node (lf 48929945346057) (lf 774711505823563816) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 7896017195049270280216) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 9298077846437966217268) (lf 6510288969) (lf 6510288969)) (node (lf 16980549869) (lf 7969822184643240591382) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 107763280150566) (lf 11074183301)) (node (lf 1035920284480454790) (lf 918839882200670272) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 7822284265248361283614) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 76974940848136) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3285391) (lf 7969930289725995352120) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 756683905859649552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 783720896786710572) (lf 53331750412305) (lf 53331750412305)) (node (lf 1071986469458493610) (lf 8781541966586139164680) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3556974613) (lf 783709901133471768) (lf 9076870055333542608976) (lf 3556974613)) (node (lf 35737953558553) (lf 6346391613663047041048) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254343) (lf 864786790799114286) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 8781695092272004923406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007063) (lf 783720904101576748) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 9298023787849274884120) (lf 12953575599) (lf 12953575599)) (node (lf 778315) (lf 112155286896694) (lf 778315) (lf 778315)) (node (lf 16913268928) (lf 101166210285606) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 114361557975096) (lf 11208302727)) (node (lf 101716168335497) (lf 123151745351747) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 1134993975838097438) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3391869) (lf 8781541999571487998020) (lf 43432789794827)) (node (lf 1089970077883973778) (lf 6641611572038928285712) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15034097808) (lf 864785690750533676) (lf 15034097808) (lf 15034097808)) (node (lf 130307497500845) (lf 9076842994153359736840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 954852741401444376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288604825) (lf 7084306412609045069848) (lf 106115288604825) (lf 106115288604825)) (node (lf 122610110881943) (lf 954858784151945262) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986896951) (lf 8707601874500905631764) (lf 7986896951) (lf 7986896951))) (node (node (lf 1288063580368977934) (lf 810743601377476654) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 581699) (lf 9298113859841822457880) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 1008923970718318646) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 108863999754296) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 135253218738246) (lf 1335429)) (node (lf 1351717) (lf 918841538447507508) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 6641611579735509680158) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 9298122889031309770816) (lf 778319) (lf 778319))) (node (node (lf 92919001325701) (lf 3342675) (lf 135253218738246) (lf 92919001325701)) (node (lf 15772016811) (lf 1135024762163740739) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 810740297138339880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 774708755769425936) (lf 9076897070334237114436) (lf 44531361898509)) (node (lf 134702591025317) (lf 954842291477331984) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 918828887218683948) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449976913) (lf 7305793435686459179020) (lf 7449976913) (lf 7449976913))) (node (node (lf 118208171532423) (lf 918823944785068062) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 783709902878392344) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 7822284277342989189172) (lf 53332287348809) (lf 53332287348809)) (node (lf 7047159865) (lf 114359276273686) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 91270471270436) (lf 1409392645)) (node (lf 56627600613383) (lf 117653516083254) (lf 56627600613383) (lf 56627600613383)) (node (lf 40136939708425) (lf 9297969747952281223198) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321425) (lf 1008918473160114252) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3375457) (lf 130857722298476) (lf 1155085)) (node (lf 1062952877763674276) (lf 6420178585559972954128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 963862685005971496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047028777) (lf 7305793433487435923464) (lf 7047028777) (lf 7047028777))) (node (node (lf 5570207763) (lf 107212048023568) (lf 9003083073541012045894) (lf 5570207763)) (node (lf 65424633159703) (lf 7896125277042280857616) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 810743595673223214) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 130851414065166) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846101) (lf 810740302842593320) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091053) (lf 83567715991576) (lf 16980091053) (lf 16980091053)) (node (lf 123709622509781) (lf 1135006070466002996) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139544861982818492) (lf 8560172038198548529174) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 127554489745446) (lf 1006706695)) (node (lf 22542605918217) (lf 954868679756505152) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 86866653675550) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315))) (node (node (lf 774698310208405636) (lf 3482023) (lf 9002947957855609290808) (lf 774698310208405636)) (node (lf 131404458745999) (lf 9297915697060171284496) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223437) (lf 7822203208151649861676) (lf 6510223437) (lf 6510223437)) (node (lf 7315693645) (lf 8560226073697495678984) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704687637) (lf 83566507876376) (lf 9076843038133824847960) (lf 5704687637)) (node (lf 35737953542185) (lf 7084261376612771282968) (lf 35737953542185) (lf 35737953542185)) (node (lf 47834326425623) (lf 7896071250339426730030) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 90169885884436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007049) (lf 94568939175980) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581121) (lf 1008889885857742872) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 123151745351734) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 127554489745446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 130854232637496) (lf 13355835527)) (node (lf 128105521160357) (lf 112161125417036) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 8265105202209998159902) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 8560226106682844512324) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 7895990169053459496976) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 954857684640120876) (lf 5704933395) (lf 5704933395)) (node (lf 1067481769849749676) (lf 101164465455116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17044108140563) (lf 1008895936929988632) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532782744) (lf 8264898033328603856920) (lf 105565532782744) (lf 105565532782744)) (node (lf 135804116164807) (lf 7896161322331974303790) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 8707691946493453205524) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960982613777367054) (lf 864786790463569966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 6641584558137745408030) (lf 1630403) (lf 1630403)) (node (lf 1024093) (lf 105558351347776) (lf 1024093) (lf 1024093)) (node (lf 3408145) (lf 129754720993336) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 130855843250256) (lf 1335431)) (node (lf 99517413531813) (lf 1008905283517022260) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 783713201815928862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321375) (lf 116553870327880) (lf 15101321375) (lf 15101321375))) (node (node (lf 756683911430455428) (lf 3473749) (lf 130855843250256) (lf 756683911430455428)) (node (lf 59926403964965) (lf 6346364587667236257808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 9297969753449839362088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851340) (lf 89619861782544) (lf 8781587036667273412678) (lf 1225023080250851340)) (node (lf 9002857885867424759972) (lf 864770298124697616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 954857684640317484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 202317522370664) (lf 7674737324360576057356) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 963853893275631750) (lf 86866653634590) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389140541) (lf 7895990173451506008088) (lf 8389140541) (lf 8389140541)) (node (lf 48934106505241) (lf 954862082686779444) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693418338057388088) (lf 135249997512726) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 108862657576996) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 123151745310774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 86866653528094) (lf 57730333745223) (lf 57730333745223)) (node (lf 1013431976714764496) (lf 963886874261880910) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3020038157) (lf 3490145) (lf 7305793459875714990136) (lf 3020038157)) (node (lf 1062952877763625100) (lf 711647910793822224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 8265060171711282511912) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638249640) (lf 8707745983091911983112) (lf 15638249640) (lf 15638249640))) (node (node (lf 12013723795) (lf 1134986279256612880) (lf 8781623070961850581072) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 963849490866487312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 864786790262161454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019665060905138) (lf 118756785979406) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84628054252196339615170568) (lf 107213658587176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592287) (lf 1008889885857595416) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905638552) (lf 9298122882434240004148) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 210014103650366) (lf 8560262110191096102934) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 7674728331454972461094) (lf 1543626759)) (node (lf 57727112241161) (lf 112155286896707) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1134993975838048286) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401540) (lf 3252619) (lf 9076770962947600744504) (lf 918828891648401540)) (node (lf 1071961176664260750) (lf 7084324422609508073488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 7084360466799689891884) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792429645) (lf 9076734907762302648328) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283283) (lf 864774695835664408) (lf 9076897090125446414440) (lf 117110136283283)) (node (lf 3825639465) (lf 7822131139562495524888) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 954858784151896110) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 107762072190996) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 972878684850667656) (lf 94563235029036) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223028284) (lf 8265060162915189489688) (lf 175926223028284) (lf 175926223028284)) (node (lf 1728715) (lf 963882476215304246) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 1704016) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 118760409858116) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 1135019264605519939) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082885) (lf 774711499716657192) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 3408255) (lf 9076734940747651481668) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 7084360451406527102992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 864785691287486508) (lf 16309199059) (lf 16309199059)) (node (lf 909419) (lf 118756651761676) (lf 909419) (lf 909419))) (node (node (lf 47830836387863) (lf 1134990677303123992) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 774702702415675416) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 9298122879135705120814) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577872086) (lf 8560172037099036901396) (lf 16577872086) (lf 16577872086))) (node (node (lf 122056462221454) (lf 107214061289518) (lf 122056462221454) (lf 122056462221454)) (node (lf 46734412161093) (lf 756691604051656734) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1135012667535720512) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 130856380121176) (lf 1597579)) (node (lf 125906229436549) (lf 105557613084726) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121538) (lf 9297942726354516951070) (lf 126458200121538) (lf 126458200121538)) (node (lf 12986944728738600517712) (lf 963886874261880904) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3424599) (lf 129756868477016) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 7084234350616960499728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 963862685005824040) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 89619861930000) (lf 8707836089169320017990) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 7896071233846752313360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 7896161321232462676012) (lf 119311307530389) (lf 119311307530389)) (node (lf 1990771) (lf 8560262104693537964044) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 1008893184392585246) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 7084360455804573614104) (lf 499757) (lf 499757)) (node (lf 53332287332377) (lf 918833285265195060) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585663037500) (lf 114359276273686) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 127005338427527) (lf 105557948629027) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 1134993975837900830) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1135024762163740750) (lf 1990885) (lf 1990885))) (node (node (lf 5167751181) (lf 3260771) (lf 8781532985775163473976) (lf 5167751181)) (node (lf 61026049777679) (lf 7895918111459421437968) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 7896161319033439420456) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 7674737322161552801800) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 756694357796782104) (lf 8781695128555888640080) (lf 1220629)) (node (lf 31339772813353) (lf 9298113855443775946768) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 954858784151748654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 7674674275065304383502) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462613) (lf 954855490918711336) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 864774696573861912) (lf 516151) (lf 516151)) (node (lf 778333) (lf 105558351282230) (lf 778333) (lf 778333)) (node (lf 2064576) (lf 114360215797796) (lf 2064576) (lf 2064576)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 9076734924254977064998) (lf 4764917767)) (node (lf 57728185999369) (lf 116553870278723) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 9298077834343338311710) (lf 15772246155) (lf 15772246155)) (node (lf 7852630117) (lf 6124994647185017716744) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 3539321) (lf 7674737355146901635140) (lf 25840603766799)) (node (lf 3691421747) (lf 7822194185559232315408) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 7822230229749414133804) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127639725) (lf 9076770936559321677832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283269) (lf 918817891968114712) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825541145) (lf 6346436649659320827928) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 7822338317239982850094) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 127553281785876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 156136825651220) (lf 963864889196724268) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559225) (lf 1008889885857792024) (lf 12953559225) (lf 12953559225)) (node (lf 6510321741) (lf 123151745400886) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1949806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 134153572876356) (lf 40133852274697)) (node (lf 1400875) (lf 117653516173379) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 8264916056523206393896) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 9002983993249698086980) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 7822230214356251344912) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 7896071249239915102252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449731119) (lf 114358605185036) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414164371881738282) (lf 774702704026288152) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9076770979996205891734) (lf 918833285130797108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 8781623037976501747732) (lf 7986913369) (lf 7986913369))) (node (node (lf 303139) (lf 1008901980485435427) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 774706000950558750) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826911) (lf 8265060184905422045248) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 129755660517446) (lf 1106053)) (node (lf 1368227) (lf 98966985687092) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 7895981169550786134046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6376054863) (lf 7896161332227578953792) (lf 6376054863) (lf 6376054863))) (node (node (lf 92918464454791) (lf 3539279) (lf 129755660517446) (lf 92918464454791)) (node (lf 11611234443) (lf 138551552344142) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 7084360464600666636328) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798663) (lf 7231871349203642138632) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 878288798419763216) (lf 9076843027138708570180) (lf 783713206178758790)) (node (lf 103916265447589) (lf 79169669480464) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 963864884029227052) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040902830) (lf 7969822179145682452492) (lf 16040902830) (lf 16040902830))) (node (node (lf 118208171548823) (lf 864777994370547742) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 6641611576436974796824) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 1135006070465806388) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 1228822) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 135255768875116) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 5235040310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 7822230222052832739358) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401323098192) (lf 1135030259721961544) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13624270987) (lf 3490139) (lf 130857453863016) (lf 13624270987)) (node (lf 130304812884133) (lf 8264825971336519286800) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 918826688061177896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 860233) (lf 7969822176946659196936) (lf 860233) (lf 860233))) (node (node (lf 114358941237384) (lf 918841536031588368) (lf 9003056051943247773766) (lf 114358941237384)) (node (lf 65424767508503) (lf 1134986279256653840) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237781) (lf 7084360467899201519662) (lf 121510599237781) (lf 121510599237781)) (node (lf 13651122103080490516530) (lf 7674521152677973508110) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 48932092846103) (lf 878296496611885096) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980123837) (lf 8264952076524132401176) (lf 16980123837) (lf 16980123837)) (node (lf 53332287234073) (lf 954862082686828596) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549821) (lf 9076626829067826954262) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 108862791794726) (lf 13221666949)) (node (lf 1035923583015338118) (lf 105564055650368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 7896071241543333707806) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 3375473) (lf 8560226100085774745656) (lf 112709673787525)) (node (lf 96218744414351) (lf 7527028265980833103888) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 7084333445201925619756) (lf 5436465169) (lf 5436465169)) (node (lf 1941613) (lf 9002902895471056437256) (lf 1941613) (lf 1941613))) (node (node (lf 5704458261) (lf 783715955561054232) (lf 8707908156658962727000) (lf 5704458261)) (node (lf 4362543159) (lf 6420178589958019465240) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 7527136368864564609070) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676543674628493180980) (lf 82473304375316) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715094446217) (lf 878297596391964716) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 83568118792216) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 5235081270) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 118759604551736) (lf 13355786375)) (node (lf 128105521160359) (lf 123158389325896) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 7896161313535881281566) (lf 59928820162629) (lf 59928820162629)) (node (lf 6778560549) (lf 91268592222216) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 3416479) (lf 9002902928456405270596) (lf 25840603750407)) (node (lf 1482805) (lf 783705503623921680) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 94562832269356) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 9076870015751124008968) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087049461892) (lf 954846689523949592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532881064) (lf 756688305114120216) (lf 105565532881064) (lf 105565532881064)) (node (lf 135804250415303) (lf 963865983540903982) (lf 135804250415303) (lf 135804250415303)) (node (lf 974951) (lf 127553281785876) (lf 974951) (lf 974951))) (node (node (lf 1288081172555022350) (lf 878300895061114926) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 8265105198911463276568) (lf 614467) (lf 614467)) (node (lf 761941) (lf 1135024762163740726) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 114361557975096) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 118761215164496) (lf 1597573)) (node (lf 29140078370853) (lf 954862087988478004) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 783713200205316126) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 112155421147208) (lf 6375989279) (lf 6375989279))) (node (node (lf 92919001391241) (lf 3375445) (lf 118761215164496) (lf 92919001391241)) (node (lf 8633859947400709554314) (lf 1135030262339436640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 7822230227550390878248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 783715955024183312) (lf 7969930297422576746566) (lf 44531361898505)) (node (lf 134702591025301) (lf 963849490866290704) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 7822338316140471222316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449944145) (lf 7674728317161321299980) (lf 7449944145) (lf 7449944145))) (node (node (lf 711652314142883974) (lf 918821190502998046) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575925) (lf 7527055291976643887128) (lf 4362575925) (lf 4362575925)) (node (lf 6510288983) (lf 7896071253637961613364) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 118757322850326) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 117660831105078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 864777994169139230) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101305049) (lf 1135019264605536332) (lf 15101305049) (lf 15101305049))) (node (node (lf 1140957195) (lf 3408225) (lf 134156391448686) (lf 1140957195)) (node (lf 1062944631225090188) (lf 6641539514444890226704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 1008898681950765096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638249700) (lf 7674728314962298044424) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 954842291477438480) (lf 9076870049835984470086) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8265060158517142978576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 7822230230848925761582) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 91268994875406) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846089) (lf 92369915920424) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 918817891968008216) (lf 1564735) (lf 1564735)) (node (lf 119311441764505) (lf 7896161325630509187124) (lf 119311441764505) (lf 119311441764505)) (node (lf 210014640652382) (lf 7674737329858134196246) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 135251071254566) (lf 1543577607)) (node (lf 57727112241189) (lf 963875879145463872) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 954849988058873886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 6789068426640514777096) (lf 1925283) (lf 1925283))) (node (node (lf 918813498284261508) (lf 3539313) (lf 9076734934150581715000) (lf 918813498284261508)) (node (lf 855780147877691534) (lf 6420241635954756255760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 7895990184446622285868) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389501005) (lf 8707800026287440527368) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 107212584697880) (lf 9076870059731589120088) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 711652308840333336) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003799) (lf 8265006131814288850990) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 91269397528596) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828746454143238280) (lf 864785697394393132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 1134990677303164952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810635) (lf 138546787188790) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 1507384) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 135252279214136) (lf 11208417415)) (node (lf 128104447385737) (lf 112155421147203) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 9298122870339612098590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 3539325) (lf 8707800059272789360708) (lf 87420906365067)) (node (lf 64325255864357) (lf 8264925050528321617936) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151123) (lf 963864884029079596) (lf 5839151123) (lf 5839151123)) (node (lf 1135037413930401964) (lf 107761535320076) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238247673875) (lf 1008889885857701912) (lf 30238247673875) (lf 30238247673875)) (node (lf 864792845361676440) (lf 9297915701458217795608) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 118211661586583) (lf 8265096203806836424750) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 9002839851673342902292) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014031999119) (lf 107214061240366) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 756691602441043998) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 954868679756546112) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 130854232637496) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 134154378182736) (lf 1597575)) (node (lf 95119098552453) (lf 1008905279020490804) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 7822203200455068467230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967038111) (lf 117653516173384) (lf 14967038111) (lf 14967038111))) (node (node (lf 756688309476966532) (lf 3539285) (lf 134154378182736) (lf 756688309476966532)) (node (lf 59926403915789) (lf 6420151563962208682000) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 864783491727278120) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851336) (lf 864770297587589136) (lf 9002947965552190685254) (lf 1225023080250851336)) (node (lf 9002857885867424759956) (lf 7527136352371890192400) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 963864884029276204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 202317522370640) (lf 7969885229540465754124) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 963857191877664902) (lf 107212987547678) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094074925) (lf 8264925054926368129048) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 963869282075738164) (lf 5973401625) (lf 5973401625)) (node (lf 1693417238545760312) (lf 91269531746326) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 127554355527716) (lf 9463472261)) (node (lf 96218610196615) (lf 123158389325878) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964745) (lf 954849988058726430) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 1008922871206674510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167521805) (lf 3514795) (lf 7674728341350577111096) (lf 5167521805)) (node (lf 1433647) (lf 7526983229984559317008) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 9298077839840896450600) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638233256) (lf 8781532959386884407304) (lf 15638233256) (lf 15638233256))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 9002983999846767853648) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1008885487811280912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 95662343897134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 918826693899681832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532543) (lf 1134990677303017496) (lf 532543) (lf 532543)) (node (lf 119311374647448) (lf 9298167918430513791028) (lf 119311374647448) (lf 119311374647448)) (node (lf 1720439936224313406) (lf 9076843001849941131286) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 7969930279830390702118) (lf 2617368583)) (node (lf 31338833158153) (lf 112163272884296) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 918821190637289502) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3375481) (lf 9003056044246666379320) (lf 1171471)) (node (lf 1071961176664227982) (lf 774698305577123856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436416017) (lf 810742495758942252) (lf 5436416017) (lf 5436416017)) (node (lf 68726792233005) (lf 8560262102494514708488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190661) (lf 83567715835928) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 7895918115857467949080) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 963865983540854830) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 108861583835156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850651272) (lf 107213927071788) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 175926223028280) (lf 9298077831044803428376) (lf 175926223028280) (lf 175926223028280)) (node (lf 122060556353738) (lf 1008918473160097846) (lf 122060556353738) (lf 122060556353738)) (node (lf 3416479) (lf 1769560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3391821) (lf 127556503011396) (lf 1122313)) (node (lf 1044928033423917192) (lf 1135019269370642508) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 7527046293573482151976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547845) (lf 129751499767816) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 3441023) (lf 8560262135479863541828) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 810727102596153360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 7527136367765052981292) (lf 14295916691) (lf 14295916691)) (node (lf 909391) (lf 129751768203276) (lf 909391) (lf 909391))) (node (node (lf 47832447000599) (lf 1135014318682636312) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 7084324427007554584600) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 9298167915131978907694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 7674737328758622568468) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 122058542669974) (lf 954858789453594670) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681079912863791333380) (lf 7822176178857304195102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 918839882334961728) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 114362363281476) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 134154915053656) (lf 1335443)) (node (lf 6641602578041397330052) (lf 4832280611) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661100425350) (lf 810734797969588254) (lf 117661100425350) (lf 117661100425350)) (node (lf 12986944728738600517712) (lf 1008922871206674504) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3490135) (lf 130856380121176) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 684626313029550096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 1008898681950617640) (lf 61028331806735) (lf 61028331806735)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 79169669586960) (lf 8781623065464292442182) (lf 114908697059465)) (node (lf 31339772796967) (lf 79170072281104) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 8265105209906579554348) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 9002983962463372509196) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 1134996726899245086) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 810731500642664472) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 7822338320538517733428) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585662906428) (lf 118757322850326) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 783718705347707014) (lf 105564055601216) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535120437257) (lf 864777994706092062) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 1135030259721961550) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3309923) (lf 7674737348549831868472) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 8264852992934283558928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436465225) (lf 8265096200508301541416) (lf 5436465225) (lf 5436465225)) (node (lf 15906726059) (lf 7969885227341442498568) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677893651) (lf 774702701744513048) (lf 9003056057440805912656) (lf 1677893651)) (node (lf 31339772813337) (lf 8265105194513416765456) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834291348) (lf 963865983540707374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566517) (lf 7674728318260832927758) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280507029) (lf 963862690173468712) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 7822284261949826400280) (lf 4228243487) (lf 4228243487)) (node (lf 761939) (lf 954868679756480566) (lf 761939) (lf 761939)) (node (lf 16913268928) (lf 127554355527716) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 9076870032243798425638) (lf 4765048839)) (node (lf 10920940896786378440740) (lf 116561319460936) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053954476615417994) (lf 954849988058923038) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315693637) (lf 6789077433839769534472) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3187075) (lf 7969885260326791331908) (lf 43432789811215)) (node (lf 12148170899) (lf 7895981161854204739600) (lf 12148170899) (lf 12148170899)) (node (lf 15034097868) (lf 7896017206044386557996) (lf 15034097868) (lf 15034097868)) (node (lf 130307900154029) (lf 8707908112678497615880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810731505810817156) (lf 918841536568459288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703145) (lf 6420223625954293252120) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441748119) (lf 7896125293534955274286) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041811574325428) (lf 129752305074196) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 156136825651212) (lf 1008900885470511148) (lf 156136825651212) (lf 156136825651212)) (node (lf 106115624304824) (lf 1134990677303214104) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389402717) (lf 138546787237942) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 1998964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 135253084520516) (lf 40134926082057)) (node (lf 3154485291) (lf 123151745400867) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 9297933724652820332584) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047274567) (lf 6789140484234552836104) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 13086818339) (lf 9076770969544670511172) (lf 711647915559436422)) (node (lf 101716973740181) (lf 7896017190651223769104) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 8265006130714777223212) (lf 1744981) (lf 1744981)) (node (lf 16040935654) (lf 118756651761676) (lf 16040935654) (lf 16040935654))) (node (node (lf 84023517546404981246148614) (lf 878297595452440606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 7822194189957278826520) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 98961281433652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 9003056024455457079316) (lf 7986913337) (lf 7986913337))) (node (node (lf 319523) (lf 1008901984982138926) (lf 319523) (lf 319523)) (node (lf 125907840311429) (lf 774706002158518302) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338135) (lf 954868679756595264) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 130855172161606) (lf 1138821)) (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 8264916051025648255006) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 778327) (lf 8265096213702441074752) (lf 778327) (lf 778327))) (node (node (lf 84122371432581) (lf 3178833) (lf 130855172161606) (lf 84122371432581)) (node (lf 15772000427) (lf 1135023662652096579) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 810740296735686696) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798631) (lf 7305658325498614562824) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 756694357259911184) (lf 9003083072441500418116) (lf 1187857)) (node (lf 103916265447573) (lf 918813493921497104) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1008900880974020652) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407344877742) (lf 8560117989505461846028) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879239) (lf 86866250981406) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 783709901670432792) (lf 1466539) (lf 1466539)) (node (lf 5973401685) (lf 864790089333997620) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 101165136543766) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 135255903092846) (lf 2483101701)) (node (lf 1368103) (lf 13086867510) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7896017198347805163550) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 954875276826361932) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624500363) (lf 3539291) (lf 134155988795496) (lf 13624500363)) (node (lf 130303739076749) (lf 9297843639466133225488) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 92364211814440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 860201) (lf 8560117987306438590472) (lf 860201) (lf 860201))) (node (node (lf 114358941221000) (lf 89619861979152) (lf 9076843028238220197958) (lf 114358941221000)) (node (lf 30239992635415) (lf 918813494055895056) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 810743595270570030) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 1163278) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 783718705078321192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 9297969744653746339864) (lf 12685058221) (lf 12685058221)) (node (lf 6510288921) (lf 963869282075787316) (lf 6510288921) (lf 6510288921)) (node (lf 16980484317) (lf 7305793441184017317910) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 114360350015526) (lf 13221798021)) (node (lf 1384489) (lf 105558351306816) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 8265006123018195828766) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 78074452492296) (lf 1892515) (lf 1892515))) (node (node (lf 112711552868493) (lf 3408241) (lf 8707800052675719594040) (lf 112711552868493)) (node (lf 131403384971407) (lf 756683907470262288) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 783720897994670124) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742797) (lf 9076689871766028861448) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801155093) (lf 878297595049787416) (lf 8781695132953935151192) (lf 46732801155093)) (node (lf 3825655849) (lf 6641539518842936737816) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 864786791201767470) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 6789077440436839301140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280490633) (lf 810742501865848876) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819226783) (lf 954846689523990552) (lf 12819226783) (lf 12819226783)) (node (lf 1558297154291384394) (lf 116553870278710) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 127555697705016) (lf 10134610055)) (node (lf 128104447402121) (lf 138546787188803) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709733) (lf 1114120) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794823) (lf 3441021) (lf 9076689904751377694788) (lf 43432789794823)) (node (lf 29140480991253) (lf 783705504831881232) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 918828887084285996) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598604) (lf 78074720927756) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087250813060) (lf 954870333587488792) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565532881048) (lf 7527028270378879615000) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441649815) (lf 1008901980485697582) (lf 119311441649815) (lf 119311441649815)) (node (lf 974935) (lf 130851816718356) (lf 974935) (lf 974935))) (node (node (lf 1288081174635470870) (lf 95668450803758) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 680003) (lf 9298122867041077215256) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 1135030259721961526) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 118759604551736) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 127557308317776) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 954862082686738484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 783713201413275678) (lf 56630151028807) (lf 56630151028807)) (node (lf 778271) (lf 954875276826345544) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 127557308317776) (lf 6198790635083801870468)) (node (lf 1417261) (lf 5829855753602429288464) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 7896017203845363302440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 8560226107782356140102) (lf 44531361882121)) (node (lf 134702322458773) (lf 1008885487811084304) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 7896125292435443646508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7315726417) (lf 7969876222341210996748) (lf 7315726417) (lf 7315726417))) (node (node (lf 7895918115861830975622) (lf 918841536971112478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 783709903281045528) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348761) (lf 918833285130944564) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862825528) (lf 127553416003606) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 123151745204259) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 86866250874910) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101305041) (lf 8265105227498765598796) (lf 15101305041) (lf 15101305041))) (node (node (lf 5167489035) (lf 3440993) (lf 135255903092846) (lf 5167489035)) (node (lf 1062952877763674252) (lf 711647909585862672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 1134999473396187176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108541542568) (lf 7969876220142187741192) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 9076897071433748742214) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9298077826646756917264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 7896017207143898185774) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 107761669537806) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 107213658439720) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 83568118644760) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 9298113875234985246772) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 8560181045397803286550) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 7674674288259443916838) (lf 2617319431)) (node (lf 31338833174537) (lf 1008911876090257472) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 963857187447832606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 7231790284410349322248) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401546) (lf 3391859) (lf 8560262128882793775160) (lf 918828891648401546)) (node (lf 1071961176664260774) (lf 6641602564839673528336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 8264925065921484406828) (lf 5436448785) (lf 5436448785)) (node (lf 8389500973) (lf 8781587002582412951560) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 864774695634100248) (lf 9076897081329353392216) (lf 99516071190675)) (node (lf 4362543157) (lf 7526983234382605828120) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 918829986596061230) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1212436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972861642219094152) (lf 107213927022636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702584) (lf 918817892102406168) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827027) (lf 112155421147190) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 1605700) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 108864805060676) (lf 13355901063)) (node (lf 128105521160329) (lf 112163272900684) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 9298167906335885885470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443613413) (lf 114358336749576) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387275) (lf 3359103) (lf 8781587035567761784900) (lf 96216999387275)) (node (lf 64325255864341) (lf 9297942718657935556624) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438002440724053245970) (lf 1008900880973873196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135037413527748780) (lf 108861046964236) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 17044108140551) (lf 1134990677302861848) (lf 17044108140551) (lf 17044108140551)) (node (lf 516157) (lf 6420241640352802766872) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 9298113871936450363438) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259798) (lf 7305793440084505690132) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 122606218043535) (lf 95668451000366) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 756691603649003550) (lf 1728707) (lf 1728707)) (node (lf 15101305037) (lf 963875879145504832) (lf 15101305037) (lf 15101305037)) (node (lf 3522833) (lf 134152767569976) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 127557845188696) (lf 1204363)) (node (lf 125905692598437) (lf 1135006073083625524) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 7895990176750040891422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123160269340830) (lf 123151745400904) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 756688309946753158) (lf 3359063) (lf 135253889826896) (lf 756688309946753158)) (node (lf 11068316684945203691532) (lf 6641512492847125954576) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232238784583) (lf 92363809013800) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250834952) (lf 864780748316999696) (lf 9076734941847163109446) (lf 1225023080250834952)) (node (lf 9002839869819446395028) (lf 864770298527350800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 1008900880974069804) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317522337872) (lf 7969930265536739541004) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 963857191810515078) (lf 954849988058832926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499765) (lf 9297942723055982067736) (lf 499765) (lf 499765)) (node (lf 53332287332425) (lf 1008905279020531764) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 130852890460196) (lf 10000343173)) (node (lf 127005338443943) (lf 138549404860470) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 963857187447685150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1135023662652096590) (lf 1892581) (lf 1892581))) (node (node (lf 3020005381) (lf 3539297) (lf 7969876246530466807864) (lf 3020005381)) (node (lf 25841409253391) (lf 711647911196475408) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 954855485617061928) (lf 5436465229) (lf 5436465229)) (node (lf 7449976939) (lf 9002893888271801679880) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 734173610880778264) (lf 9076770976141740277840) (lf 14161436819)) (node (lf 1515577) (lf 1134986279256702992) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 918829986595913774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566579) (lf 130851414065166) (lf 8389566579) (lf 8389566579))) (node (node (lf 10330573028832560971784) (lf 92369916117032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309039) (lf 864774696171208728) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687640) (lf 105557948629046) (lf 123159866687640) (lf 123159866687640)) (node (lf 16980385985) (lf 1343524) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 8707800042780114944038) (lf 4764852231)) (node (lf 57728185999397) (lf 5235081283) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 7896125284738862252062) (lf 15772262603) (lf 15772262603)) (node (lf 7315726437) (lf 8781316786604770230280) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204107) (lf 3424633) (lf 9076843020541638803512) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 7527046280379342618640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 7527082324569524437036) (lf 6510223377) (lf 6510223377)) (node (lf 110016824868412175078228012) (lf 8707836055084459556872) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108257235077) (lf 83567716098072) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543145) (lf 8264852997332330070040) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215052822) (lf 1135002771931070510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513849524) (lf 114359142055956) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 156134677839884) (lf 954857689941966892) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223011896) (lf 954846689524039704) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 116553870327862) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1900648) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666164743) (lf 3457357) (lf 129755526299716) (lf 22541666164743)) (node (lf 1044936279962468488) (lf 116553870327875) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 774711500119310376) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3473791) (lf 8707836088069808390212) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7527082309176361648144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 864785691690139692) (lf 16309215443) (lf 16309215443)) (node (lf 909359) (lf 107761535320076) (lf 909359) (lf 909359))) (node (node (lf 30238650327059) (lf 756694358199435294) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 774702703623634968) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 864790088797044788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577773782) (lf 8560181044298291658772) (lf 16577773782) (lf 16577773782))) (node (node (lf 122058542669966) (lf 954858784151855150) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681115941660810297348) (lf 8264898036627138740254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353229) (lf 7822338327135587500096) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 118760409858116) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 129757942218856) (lf 1597587)) (node (lf 8412526040113757855906) (lf 4832387126) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457193447558) (lf 7084360459103108497438) (lf 126457193447558) (lf 126457193447558)) (node (lf 1585320401457348696) (lf 1135023662652096584) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3359067) (lf 134154915053656) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 684626313432203280) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197556295) (lf 864783492666884136) (lf 61028197556295) (lf 61028197556295)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697043081) (lf 107212047974416) (lf 9002983994349209714758) (lf 114908697043081)) (node (lf 31339772796951) (lf 954842291477479440) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 9298122878036193493036) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679251) (lf 9003056020057410568204) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945346069) (lf 1134993975838007326) (lf 48929945346069) (lf 48929945346069)) (node (lf 1024061) (lf 7527082313574408159256) (lf 1024061) (lf 1024061)) (node (lf 48933972287513) (lf 7896125296833490157620) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711436585126035516) (lf 135249997512726) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 1035923583082487970) (lf 105557948653632) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57730333745221) (lf 7527136360068471586846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3342691) (lf 7969885253729721565240) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 9297870661063897497616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523123217) (lf 9298113868637915480104) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943819) (lf 8560181037701221892104) (lf 16040943819) (lf 16040943819))) (node (node (lf 3556941843) (lf 774708756306296856) (lf 9076843033735778336848) (lf 3556941843)) (node (lf 3825655861) (lf 9298122862643030704144) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1008901980485500974) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8707800029585975410702) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094462601) (lf 1008898686447255592) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 7896071238244798824472) (lf 516143) (lf 516143)) (node (lf 761931) (lf 963875879145439286) (lf 761931) (lf 761931)) (node (lf 16913268928) (lf 135250937036836) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 107764488110136) (lf 9597689991)) (node (lf 101716168335525) (lf 117653516124227) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 963857187447881758) (lf 1679437) (lf 1679437)) (node (lf 7315693605) (lf 7305586267904576503816) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863553039) (lf 3219847) (lf 8560181070686570725444) (lf 43433863553039)) (node (lf 16308936883) (lf 8264916043329066860560) (lf 16308936883) (lf 16308936883)) (node (lf 14027423888) (lf 8264952087519248678956) (lf 14027423888) (lf 14027423888)) (node (lf 139104127590605) (lf 8781695088973470040072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954846693886673028) (lf 83568118751256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703129) (lf 6641584554839210524696) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 8265060175009817395246) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 130851816718356) (lf 2023543) (lf 2023543))) (node (node (lf 1279072875734794252) (lf 1135001675037114412) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1597507) (lf 7896161310237346398232) (lf 1597507) (lf 1597507)) (node (lf 794717) (lf 963886874261880886) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 2015350) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79790579942186610048679940) (lf 3440975) (lf 114362497499206) (lf 79790579942186610048679940)) (node (lf 3020251147) (lf 123151745400899) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 783718699374067752) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986864231) (lf 8560027915313891016712) (lf 7986864231) (lf 7986864231))) (node (node (lf 783705509597364358) (lf 734170311808974864) (lf 8707908145663846449220) (lf 783705509597364358)) (node (lf 134702591025331) (lf 8264952072126085890064) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 918828887084433452) (lf 48933972369477) (lf 48933972369477)) (node (lf 131407344877742) (lf 127552744914956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301523) (lf 810737553727979550) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 7895981166252251250712) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 954862082686631988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815065) (lf 9003074038853966594068) (lf 7986815065) (lf 7986815065))) (node (node (lf 352291) (lf 1008901980485607470) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 7527046288075924013086) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510338127) (lf 963875879145553984) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 114362497499206) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1204357) (lf 3522845) (lf 134153707094086) (lf 1204357)) (node (lf 1466531) (lf 107214463893556) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 9297933719155262193694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054815) (lf 8265105220901695832128) (lf 6376054815) (lf 6376054815))) (node (node (lf 92918464454789) (lf 3277139) (lf 134153707094086) (lf 92918464454789)) (node (lf 11745452171) (lf 1008923970718318659) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 7527082322370501181480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 6912794663) (lf 7674593206973476683784) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 878294295977984016) (lf 9076870048736472842308) (lf 9346855575561)) (node (lf 101716973625493) (lf 79170072133648) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1135001672419442732) (lf 64327403610133) (lf 64327403610133)) (node (lf 7449976937) (lf 9002839847275296391180) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532435) (lf 107212987498526) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466222563498) (lf 7084333434206809341976) (lf 104466222563498) (lf 104466222563498)) (node (lf 48934106603545) (lf 864790089736650804) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852466233) (lf 108861718052886) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630585349) (lf 3375401) (lf 135256305746036) (lf 4630585349)) (node (lf 30239724216359) (lf 116559171977270) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 8264952079822667284510) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321433) (lf 963882476215320652) (lf 15101321433) (lf 15101321433))) (node (node (lf 909820592747806859) (lf 3318163) (lf 135255500439656) (lf 909820592747806859)) (node (lf 846771849111306380) (lf 6346391609265000529936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364581849158054887438) (lf 954855485617012776) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7047028777) (lf 9076626821371245559816) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 79170072240144) (lf 9003074066341757288518) (lf 1543675923)) (node (lf 65424633258007) (lf 7822338300747308433424) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 7527082325669036064814) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 114358739402766) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 878297596123529256) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 864774695634255896) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 1008905279020580916) (lf 5973286937) (lf 5973286937)) (node (lf 16980484285) (lf 7674728322658879438870) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 118758396592166) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 954868685058244672) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 918821190503039006) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 5534689829625983565832) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3457393) (lf 8781587028970692018232) (lf 112711552835717)) (node (lf 131403384938639) (lf 8264898028930557345808) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 783720898397323308) (lf 5436448841) (lf 5436448841)) (node (lf 68726792478797) (lf 7969930263337716285448) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3556941829) (lf 810737553325326360) (lf 9003056061838852423768) (lf 3556941829)) (node (lf 3825655833) (lf 711652307632373784) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 7822284274044454305838) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 7969669061156398088212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007061) (lf 878300894926897196) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565935485086) (lf 963853888912949272) (lf 105565935485086) (lf 105565935485086)) (node (lf 1827037) (lf 117653516124214) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 118758396592166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 129754720993336) (lf 11208351879)) (node (lf 101716168319113) (lf 138551552344136) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 9298113863140357341214) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3473789) (lf 7969930296323065118788) (lf 43433863667727)) (node (lf 64324987412517) (lf 783705505234534416) (lf 64324987412517) (lf 64324987412517)) (node (lf 7718215763) (lf 94563234922540) (lf 7718215763) (lf 7718215763)) (node (lf 1135037413930598572) (lf 1146892) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237015) (lf 1008889885857439768) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 756688305516773400) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 1135002771931119662) (lf 135804250415255) (lf 135804250415255)) (node (lf 974903) (lf 7969822183543728963604) (lf 974903) (lf 974903))) (node (node (lf 1288081174635470862) (lf 107214061092910) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 9298167903037351002136) (lf 1614019) (lf 1614019)) (node (lf 761933) (lf 918839882200711232) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 127555697705016) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 129756331606096) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 963869287243235380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 43435608825863) (lf 7527055295275178770462) (lf 43435608825863) (lf 43435608825863)) (node (lf 15101321431) (lf 1135019264605519944) (lf 15101321431) (lf 15101321431))) (node (node (lf 684626317392527492) (lf 3424597) (lf 129756331606096) (lf 684626317392527492)) (node (lf 24741897609229) (lf 6198790635077291409424) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8264952085320225423400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831))) (node (node (lf 1224988445433233416) (lf 810737552788455440) (lf 8707800060372300988486) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 1134986279256506384) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 9298077842039919706156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657385143260479568) (lf 8560172032700990390284) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 963857191877664914) (lf 89620801503262) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 532541) (lf 7822203197156533583896) (lf 532541) (lf 532541)) (node (lf 5973401673) (lf 98961281581108) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862694456) (lf 129752439291926) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 101166076067876) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 123156241842230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 918821190502891550) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101272273) (lf 9298167931624653324364) (lf 15101272273) (lf 15101272273))) (node (node (lf 1140957189) (lf 3473761) (lf 135256305746036) (lf 1140957189)) (node (lf 8707709974640019669132) (lf 7084261372214724771856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 7896125290236420390952) (lf 1712209) (lf 1712209)) (node (lf 128108541542568) (lf 8560172030501967134728) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14161191059) (lf 1008885487811190800) (lf 8560262142076933308496) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 954842291477528592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 108861181181966) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028832560988180) (lf 864783498371137576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 963853888912801816) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493337) (lf 8265105214304626065460) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640521278) (lf 8560226081394077073430) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 8560118003799113007142) (lf 4764803079)) (node (lf 57728185999399) (lf 1135012670153392192) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 1008893184392626206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 7305577260705321746440) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3277173) (lf 9002983986652628320312) (lf 918828891447050372)) (node (lf 1071952929991475342) (lf 774698304369164304) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 810742494550982700) (lf 6510223433) (lf 6510223433)) (node (lf 7315497005) (lf 9002947931467330224136) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 864780748853870616) (lf 9076870068527682142312) (lf 117108257235091)) (node (lf 31339638497305) (lf 711652309242986520) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215151174) (lf 95662746697774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 101165002326036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972878684850667668) (lf 94568939372588) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047702584) (lf 7896125281440327368728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 954875276826345526) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 1622086) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 114362363281476) (lf 13356032135)) (node (lf 828755251310133384) (lf 954875276826345539) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947084) (lf 6420241649148895789096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676933) (lf 118756383326216) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 3383707) (lf 9002947964452679057476) (lf 87420906365063)) (node (lf 64324987297813) (lf 810727101388193808) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1135001672419295276) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 114358605185036) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 1134996726496591896) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 6641602569237720039448) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 8265105211006091182126) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577872102) (lf 7674728321559367811092) (lf 16577872102) (lf 16577872102))) (node (node (lf 104464276177038) (lf 95662746656814) (lf 104464276177038) (lf 104464276177038)) (node (lf 1613893) (lf 7527028273677414498334) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 1008911876090298432) (lf 16980386013) (lf 16980386013)) (node (lf 3178773) (lf 135252279214136) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 129756868477016) (lf 1335435)) (node (lf 99517413499013) (lf 105564055535670) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 8264925058224903012382) (lf 127008023044231) (lf 127008023044231)) (node (lf 1843297) (lf 138546787237960) (lf 1843297) (lf 1843297))) (node (node (lf 756688309946753156) (lf 3408215) (lf 127557845188696) (lf 756688309946753156)) (node (lf 11068532865973856059428) (lf 684626311821590544) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 61028331806791) (lf 92364211666984) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 864770297789153296) (lf 8560262136579375169606) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 7822284257551779889168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 1135001672419491884) (lf 134704738771155) (lf 134704738771155)) (node (lf 202317388120144) (lf 8560226075896518934540) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 810731499434704920) (lf 8389107765) (lf 8389107765)) (node (lf 6510288981) (lf 1135006070465953844) (lf 6510288981) (lf 6510288981)) (node (lf 1711436585663037532) (lf 101165136543766) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 127004935774343) (lf 138551552344118) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933703852101) (lf 1008893184392478750) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 1008923970718318670) (lf 1925349) (lf 1925349))) (node (node (lf 5167489029) (lf 3162467) (lf 8560172056890246201400) (lf 5167489029)) (node (lf 61026049810471) (lf 7822131135164449013776) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 1008898681950814248) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960235) (lf 9076680864566774104072) (lf 16040960235) (lf 16040960235))) (node (node (lf 945853788350218387) (lf 878288798956634136) (lf 8707908152260916215888) (lf 945853788350218387)) (node (lf 35737953558581) (lf 8265096187314162008080) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 95662746550318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679221) (lf 135249460641806) (lf 7852679221) (lf 7852679221))) (node (node (lf 84122774184073) (lf 92364211773480) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 7527136356769936703512) (lf 4228309023) (lf 4228309023)) (node (lf 123159866671256) (lf 918839882200645686) (lf 123159866671256) (lf 123159866671256)) (node (lf 2064608) (lf 101166076067876) (lf 2064608) (lf 2064608)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 9002947947960004640806) (lf 2617434119)) (node (lf 57727112224777) (lf 13086867528) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 8265060166213724373022) (lf 13758980235) (lf 13758980235)) (node (lf 7047258181) (lf 82472499068936) (lf 7047258181) (lf 7047258181))) (node (node (lf 17043571204103) (lf 3449251) (lf 9076897063737167347768) (lf 17043571204103)) (node (lf 1466419) (lf 774698305979777040) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 810742496161595436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139104127639757) (lf 8781623031379431981064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136316053) (lf 107212584845336) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 9297870665461944008728) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 918829986730311726) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 118757188632596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 156136825323532) (lf 954857684640227372) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575609) (lf 963853888912998424) (lf 12953575609) (lf 12953575609)) (node (lf 6510321749) (lf 117653516173366) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1933420) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 130855037943876) (lf 22541666230281)) (node (lf 1044936279962452104) (lf 117653516173347) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 7895981175048344272936) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3506559) (lf 8781623064364780814404) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 810727102998806544) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 7822284272944942678060) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119))) (node (node (lf 30238650327047) (lf 774708756708950046) (lf 30238650327047) (lf 30238650327047)) (node (lf 417835) (lf 7527046284777389129752) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 98960878780468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 8560226080294565445652) (lf 7986913385) (lf 7986913385))) (node (node (lf 999903581552427150) (lf 954870335063883822) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377247941) (lf 6641602572536254922782) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135030266232471756) (lf 7896125303430559924288) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3375385) (lf 127556503011396) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 13086818358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 810734799177547806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348688) (lf 1008923970718318664) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 3391835) (lf 135254426697816) (lf 13624254603)) (node (lf 130303739125925) (lf 7822104113566684741648) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 7822284270745919422504) (lf 61028197556239) (lf 61028197556239)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 918813493921341456) (lf 9076770970644182138950) (lf 79724123619464)) (node (lf 31339772698647) (lf 963849490866438160) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 9298167914032467279916) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679219) (lf 9076897039547911536652) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 1135014319085289502) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 810731501045317656) (lf 12953559221) (lf 12953559221)) (node (lf 5973385241) (lf 8265060178308352278580) (lf 5973385241) (lf 5973385241)) (node (lf 14020088509751603462204) (lf 7674674279463350894614) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 101166210285606) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 107215269199936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 864777995108745246) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3178861) (lf 9076689898154307928120) (lf 112709673787531)) (node (lf 11142328850567594852366) (lf 6346436645261274316816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223439) (lf 9298167911833444024360) (lf 6510223439) (lf 6510223439)) (node (lf 15772246187) (lf 8707754990291166740488) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677893637) (lf 878296495538143256) (lf 9003074071839315427408) (lf 1677893637)) (node (lf 35737953558569) (lf 9298167898639304491024) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106587207) (lf 1135002771930923054) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 8781587005880947834894) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307280507017) (lf 1134999476013858856) (lf 119307280507017) (lf 119307280507017)) (node (lf 516127) (lf 8265006119719660945432) (lf 516127) (lf 516127)) (node (lf 778323) (lf 1008911876090232886) (lf 778323) (lf 778323)) (node (lf 1835200) (lf 1359910) (lf 1835200) (lf 1835200)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 108863999754296) (lf 10134560903)) (node (lf 92919941079177) (lf 117660831105096) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 1008893184392675358) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852564549) (lf 7969669054559328321544) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3375485) (lf 8707755023276515573828) (lf 25840603750411)) (node (lf 16308920467) (lf 9297933711458680799248) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734800) (lf 9297969755648862617644) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104127590573) (lf 9003056017858387312648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087250813074) (lf 107212584894488) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973658265) (lf 756688303906160664) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804653084887) (lf 9298077843139431333934) (lf 135804653084887) (lf 135804653084887)) (node (lf 974963) (lf 134150351650836) (lf 974963) (lf 974963))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 8265096191712208519192) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1008922871206674486) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 107764488110136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 118760544075846) (lf 79791760605869319544422404)) (node (lf 7181033515) (lf 138549404860494) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323533) (lf 7895990182247599030312) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927751) (lf 91268592222216) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908618) (lf 684626312694005776) (lf 8781695121958818873412) (lf 783713206245908618)) (node (lf 134702322573477) (lf 9297969740255699828752) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 94563235069996) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407344877742) (lf 129751768203276) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 89620801306654) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 8264916047727113371672) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 963869282075590708) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 9003083046053221351444) (lf 7986815033) (lf 7986815033))) (node (node (lf 417827) (lf 1135002774548742190) (lf 417827) (lf 417827)) (node (lf 1026937276964839618) (lf 774706002561171486) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 794719) (lf 1008911876090347584) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 118760544075846) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce8bd88aaa463225444dc8ef11bd2266459889a90bf1f5444c481d90be229c40e522f8bea123a916c3a123e148ae41e88d7100148a614091c88223044491152278d4a428a911c7012446489637a8fd8a447353c3798fd8a4431bd490fc7011fb1487639d83970f35486e352820b2065486635280771d251f663b387d8a42f31c438952158d22483c3b7521385020b32908c68b0d5540963b39024916f199c3a986410d551f7631a876e8d671acc3c187851fc91ace7f3878720291ac635886350d651f6635291f284ff3fb480d87892041044608887b504fe136431784af0fba22dc3ec86f31fa63f64906920f0ea63f6c3bc878323e5483e32086470df5483631a86370df547d616b82f28fb30e5470b8b1b0bd2459c39d88e90fb220140ec81db028202c45e18cff07420f6c7ed836123e9482e3049186a413456c47448b79b1e22dc6cb520783b61e7405486c323e122de37991fb19a60e841408fd31fb20e1c45b87830efa3f6c7ee872924071a443b748b7a3e61d9c6bb47dd82221ed425788b706da0e741cc8e171a0e182437991cb0f6232b447686a50fba230c38a48b782220e7c13f88b707b547ce37991d523631c54638c8ed11de230a45bc5ed0c5218bc26c827f02221ed4257835d06b622dc7ed91f505fa46ac8f98fd50d4a32b46388ad38de647ea45bc39f0e662b4c0fa80f5238e034c04a88b724061ce48d886f31fa63f643c18fd5240b1a243585203995a2f2c8d9c0771cc92b4e5698b231c2e31448d9917495a71ccc39c91b115a647e490051b196362f0c6528e1100ee47f404b8e6495a717a43ce86c3235a480447687dd0ffa076c05491f117f645d48d88ad2a4031bcc30491d50f621d9c8ffc3bf185947f60ac83f90a7547ee8d686cd11ce1c4c463c7d7118d46b61cc91aca3430ee419e91a0a3f345bc46f51f791e247be8bd9166a3ab182437987aaa3770e841ed5167872a475251fc3a114770d841ed491986ba459a45bcb1b1646182437988b70f561d9c58148b7873a246448e84af11da45b43ee86c30d9a237c569919f074247c4399873908fa031c58e853109e6007a3ffc205040e0e1a088c7b904fe136431484af0ffe2c446f488b72376182437981f303ea03d407b8a3b19e20e6405891590222220e2de87ed09521f6c4414a3b947e28ec1d486e305020aa48f88387007a04c400f51e98c1247861d986f3107747a41e747ff8bda18bc26c827f0f7247841c78fdb0f461e848f583b307a2214c3e9883b23ea1ffc67f82810552472c1c382091b1e0b5c8f751f5994a1a947ea91f38cce1aca8f8c281055947be1a682f28fff0e3c58d80b107660f4442888530fba1f4c47687ff03b616e43d791ed8ece370a8f5c38f22c547a68af87b0a3cf2c6c8b1c6f322c547868f087831fa547868f08fd4a3cb1dec3bc8fe4a3c7115c2e951e18e663f4c3c387791f963f7434586b10d56098c31b86650df61ea48efc37f059947761d486e30f51476e3528714a3b31de43bb9014a3af1f74420832ea3ab17a439d879aa3a71f5c3f58110a3a3214c8e7c8e30ffd47368d383cca3970e941408211239211fc15451c984220e9415351c781ee07d28e2c13303e5470e471883aa3830fac1f685d2a37f0b6417a51bd8b0a139428751bb81a6036c0fa8c3aa37313942a951b785f246aa8bed17d0e2d46d60ec879b02721ccc29a51b39c2e036c62851b197f6036c67f51af8d9a0a6a8d6c5e90d9a1e728d5c281074a0e1a8d4c5e903b1469e8bd8852a34b0e6c3668713118623143ee87d310f223843ce85b922d5468e3ee88950aa5468616c832ea33f17a43cd519d82ae074a8cdc6670d554666339840495cb205440fc8db103d09fe26c862f095e09fc58d83ab0de618243d888ed0fba214457283c116222c0c1a1838f079d2b9658d83ab15ca1c048cc8b1107862ac48cbc0e722e909fe1d585ed08ba09fc8cb83c50e0246646a78dc30dea1d9c1a188cd0f59466637986090f62406447687dd10a2230c1e987890e29465e1d58a399472312461686f30c120d0c46687b0947304046e1860d0ece0d0c3d788cda2be0f4a381c6f51e511c06380863f0e0509fe13f88b70782233213fc1df078609fc6da48cd81fe23346068c4901ba3c92466c1011a9e22fe06c8f24916f37a461d810181b645d207fc0ff001a040242cc8f9106b0f34391c7db10b11b5637a87670f59195637986090ece1eaa13fc3ab06f637a451c8a3d18760f146a087b901ba1bdc30487670f2a1ec447688f111ea1f743e987d71186233441a887f0e261c5415f84a90d861954350827b04fe0ddc2e187a90daa1ccc45f87230f8b1f1445b8632a32b232447a51938f62464615f918f91ea46364648834a3171bd48c4c60d0f61461e37987b0a30b0afc461883191de20c28c1c12b003d46062778534a2ff1c4c3ce917d918a45ee47188e0a2f321448bbc8ef101145d630586f3077e1ec48b9c1e722e323dc408c8b3102145be47788eca2db23b447a87dd0fae237c43f879d22d716f4254516986b6459e1cf83daa2cb0e941545163876618243d8916187a2457e47688ef10a145761c783d10162215c0ed915b8fb220128acc0b103b604443f4c7ff11c61fa28abc4bf07ab17f430f43d387aa0db41e951558bba0e3c0ec51538dee1c52311c455090d188631185b90c41) (ReplayFast.packedGroup 6 0x13e61f684f88437080410d519f873a467a201c3e708050ffe1f383fea47701ac939406f80de48ea931c3e724c547762fa91dca69311f42015347803e190c11f534589de15ca158c17d003d0aae155837f05614d0e03193418d264972425c6b70dc90c163378304900b20141bc88b310954cfe130933d80c209061018695048120964278824a677115c24648d18072234299cc0a301f949fe2ff927ea66f023400280fca66b080c34c823c911b238c44643cba3a20f2a91ec06f24794b8609785d28a5b14b4970533383f60ae411643f587be0fd2117c1fb045d4c2e336930aa66301a4920532f8d72174a42ec7a10dc901fe42e807ea65b070c99153118ade4c4298bc06d262d4cae28c85d2a65317c429a53278d1a10761f4806308394c9600a8102a64700d4049484791de211c1bc53218d1a3eda98fc31f26094c7601a808ea6371c943b7453b836e024a29bc5370b9214ea98cc3a1054d10161f38404a62b1a2c356430587ce4c5217dc30505f60e1a95dc1fb25754c5e346841ea6034c044325315807e12142015313890611dc2e953118ad2174a987c20304814c360fd804d25771a1495d526b837249aa983c3e7260d197e32f86e4a6171c943d08750a613473c405488585120e1a42ec88510b94c1e0218404a60b07ec343822ea4e71a3c939523787ce19a4202468387c21a0c2a0841290c748dc43153038006003c294830b02c14c064538822a5ff173c24346918d22480c3238704a5fb15842ad85d28cbf191c3a8457b87be197c28183f48af315e42e6857aa4a701bc92952fb8b564be62778576a5ef19cc29292a4a3330f9c8cc48d1837e017c04947e791a21f9a97ac0070006062a979c003031910661f484188feb23043fa431980d2107218ac31906fa0c52978c5ff077e1ebc977d17103c94bb62f592eb8c1e18c2974c1830c2615da7dbc6690d55064e0c98f4f034e3f920c9c1a503563d5a0c7c193001e063a730ce611f6e3eec1298fe69f6f095c12c8fb69cc339c473382551cc14b9e1ac835517313be677c8f571fca066c7c54ef99df23d3c0d18f429df306a40ce8f848eb704ac0ad47559dfa3be43858f008ddb1d6c31c87548dd71bb431b86eaa5cb239c416c8c910594b8e33b8222a5c314742e951a58de6130c8d248e1857e23844718832a5bf026c06452dd8e4a19cc3a94f0586f63c0e30881f48f1317bc3dc47838f123c0c3c18f049e3b18d478dc6370df93c1e33784850dd91e263c48f1b0f0a3c623c4c7890f0e3c723c1c7831e0d08360fc802b0526083296dc72524051dd604d80f88ee31dc43208774a5b3423c848870721194b5e37187b6a38b47142e9424384061a6412152d587824912969c6f322614b4637a9284a59f133494252cd81fa0a0c04d82aea5970e0c154484d91f20de442d884ca5930cbc479884591ae2112963c6350df94b161e086fca587184431852c18136032a95fc4f10e614a9e04d80faa4f34a9c8465277a4ee49e295ec2050506007a95dc321045d45361e083daa1af004432844118d0e0f8420850d1a1ae1e143c190d0a1af435c3c4914ca5731a4c37d52b787c2016c20948cf9182233a95ac77b0ef24332959c04302b94ac610186950ca14abe099855b09f14ab613382a6a5574aac57f873915f14aae39d873f1671237628a92a4910b23743f0486190c22212476c8ed11de222a954c2810595142e28588e5111f235c44752a7a1261ddc84a52a587ce00e420252a38d121ab2950c3af07991f4e47087d311ab22ac30e47d58faa2352430c8db10c14a7e7da8fd504963efa94ec1f904194a6e02f808e90331a24355465784061a54328801304810fce1ef865708720fca3f2c7e510314a6639385d2a52f0a0405080f8a52b07cc1e2870081a3114c2ec846c819b033400280d0a5134a2430e5293876e05bc0f252918776039c0f35271875e49c2947c7490e8a1942946c7650f551b4e1cd86d30f394a2e30f928987a24a1e45888b310ad4a162f286cb22fd059642f880c82bf057c0038164812f080401b86750612099c1104095812e000c04a5283808610023e4c4f7003a003c2bb85750d2e10723e3c0010f921f1a940c6bd08b510860368420a4ff187c93ec7b124f745bc45447fb91ae1fea210c3e90ae21a5c2105279a12e41943c090a6a4ef49dc831877f213d49de3c4877d20d549d633483fea4e7080c1318240883f0fa420f452b8a3614ac2e9527187220f42937d26f2182430c3be90caa4df49bc8978781227949be3c4877f226949b600a818ca4d704ac0c8441b87d2106a934c4ef0ba5499e3378481080d499614082a6a4c719dc0228402902f237440b441b8aca106a930c68d24b9107e2b2841e913704b41c348099136202292fc3e9083549761f4841c8d371a4c34d82cca4a70fa492947db9026187c3ed88b4a4b700540ca524ba496202292cc6ef05a146563eb880e90ff465443f52578d6e1bea92ac87911bd494e34d841ca4a3080c121524f8262062a926c12b0315492e47788a8a493053c0aa801ea48f191c3a9524585020b42921c5f10a6549061f48420a47f48cc30f523d87d21a6c210523b84061a6c121523989de14e23f2c8d10fc9196e32b865b0e2d21e647788788fe323043f8483f8fb620fa91bc8dd10b922564778894a46b473c45547d78fae21fa415c8e31055)) (q (ReplayFast.packedGroup 6 0x51d63a0944ea8e7237c8b794718c1a4f6a9e4c5e10f1e4f243cd546f879a21448b793d8a34f469c3ce53bfa77e11aaa36c4d9018a0492a35c45308d551a622986f30951519e112832ca89f0e5ca2754658ce6100aa31c6950479518646f88790951517e3b387af27da1e32a2ec4f3026d516e1249048a8b31c8c46c54578eca1ebaa2ac8df2439514e15394518ce20882a27c2f5107a23943cd544d8d4a1c5aa25c39d0bd21b0c3ce544984225114a23c7a1055151161088310a88713bc2ba544182ae50fe3998312a87b089c196543b85b21d9c113832d108a23cc9ed54398eca50de3b38dc6a86b114c2545433a56a1232a18c5e50d9650be1ce879ca85b1a943c6542b80ce007aa14c7390e763642a13c05d0205509647488810c31508e1a3876727b61ce42cf93eea78b099c9e25421818a0ab2a0fc5e1243950763b3832ea42f485c3d8541b90e611baa0cd18d05794f9e3b582d927cd505e1de83bf18194f3e1e293cea82b162c3105413877e45cc3d754118d2e1062a07c87f0945503630484532801502e37c87b0a7e74fcc251540982820762a03c63f0d5550164789403a2f64872a00c7b110fe12a29ffc2ad014a1afc22d53fd862e0e1415453fb82720762965d2cb07b54fe63b387390c120ee43d791f9233d4fde2f087390f354fd639c919ea7e721fc3d953f1a3f21e6a9f7c78f27db1f5447953eb89c621229f4c88711ed4f9e42687b2a7cb163c88f45178a2e174a9f1c60908161dac2c184e50a9d4f863b587aea7bf1d9c0b9832ea7bb45bc9edc3b927b31d9c3d753d78b9a14c29ead3c708d94f4e1c985df01724f460a481dca79f03cc78153cd81e60b429e5c22505994f263ea88e4835b4ed40d653c790ea200a9e2c03701254f0e045811e9133226447b53c18d2e10729dfc84f11d14ef633a821ca77723943ea8792a7730e5c90e814111d2456c0ec53b788b6174a9dad1cf0ff14ece15382850dc94ec629a8531274b010c4714f9580824e92742c66d0ea6191c37245298a521bb272ec66b04393966036925e80b33e5472e805b00b2396272ecf951d0a015c72e4f95809601340278f94a75f2a7454980e715194eb633593ab806e087a8c1c065230508b6343822ca75304b417053a780ce4caa992c065264a06529d2c12f02b515ee034934080ff01fc2bd5393807a087a33bc67727254e2e020938aa747184c0fa53a18e520b829cfc03b02c54e76035930ea73700fc20053998cee01142035281813e4a029cbc853079d4e5632386370ead4e4e02284048abb15742ab85d2a72311c42e9538f8a4e4a0a9c6c6691165471e02191c6916700fc459489d88de21d444e538b84d219ac9c4c30704414e161759384a70f01b493053858cc2083a9c1c4550d814e0634683188fc71f0c3f180baa6ff06fc94d537d80ae0c7c117537b8cea08829bcc5c70aed4dde1d291f0a6eb0314245537382ae46029b8c17f026d4dbe02f81bd01254db61e09168a6d71734318481d8cc64a7440e83f4a6d319dc110536787420f6c9b2c38305594d8e42687aca6c319dc10f535f80be06f40464491902e083a245c48b0b9612429aec01503214cae163869524a1148e291932a813b0a8435d809ca6b7151c9acc61d109222aa9abc70b20694d561448650a6a71d945eb48618a5e101a145c63f0dc9027604e828a89af1a249a844118822218426b53518cca1ab29a7c5eb0a654d362f68486a697054409b43f387e631340b78dc687e705cc0b88c2c81d30fcc074502f8072230633484028fcf0f0c0f747cb95ee0d3458a467b918240ba1f9c7e70f9500b6016867b07e6218c20953498a664c7e2e88488a56b173c318481390261712946c61103e147f604c87c6a38f14bc8cc503d80c6497a45ec063117940e622b80a690471f3c41148ef91de40f421c9038a35f162c2d28bc6a2b31a4c920503b8cca1aaa1f9c46507e523be21684232075238e337840291b7100c29c48d7a41a2062464c8f122f646b2460d033049e40a23f8c7f1000122f6346924091771a643b748b987324562359c39b235d09fe359827e91670f9c9a448b180b64c7a453c77725692296302928c81a312cc06848a38be247f2107c1f9041d08c60fd8230845707ec115441387c2104a116c1fb0459216e1e291c6882b0f8420a481390b6204a403c85b100d1fb642d87ec910f22cc4434881916622c243bc8b31101213e45988768fa3213c3e847cf914e1f3a432c8a710c921d6464887490db232443647eb91921faa41ec8d710792126471884886f3238c1bc487391c621ca444c8ef1111210647788408f9b23043e647c391b61f0a319c8bd0c65228645d8632913f22e431945c5914a171244ec8a10b89222644e85c4910f228c2e24849913e1712276c88909d91f3644384ec86f321241bc40018f9a00023e5c7cb00011f0e3e180008f9f1f3c00047d18fa20002981c6930831071e0e39302a5db16a4976530580b64c1218cc3e906314b8e10092e2841b197410652af87da4aba208c05b08214a061f59280a523182c948528387ce4a0a93ac3c12375106e036841aa4cf0f9c933527387ce49d220fc06d083d0a2e102828a847f080c11f423d840608f222dc3eb08b5088e100822284430804110421d8402087210fc201043d08ee101823a88030f9c200440787ce101a170c20705c1) (q (ReplayFast.packedGroup 6 0xdfc18855cf81ea007aae6c1f3238a0642ae5cbb11bc205c461b473185ba1cc2ae4c3110626010410f55c785b6007a41bd291077620da15dc2bb064a0782ae2c39b0bd2561c904879cab7f0b34adf82d0ab8740347dc824b1f894d563ff9355070d57066ec80db186d56fe033930eab7b47441e955bb844e3efaadcc10d1dcd56de16e8386ab6b03640f355b38c7218d43b955b1855e0c5aad7c3870ffe0a143285599874a5662ad6d5ad1aca036c60b55ad81b2037462f55ab850603f2ad4c1f303ea019407e55a7807e101aad2ce652b423efaad1c4df1fa15686030823aa36f0a041d291b7054d567e1bb82bcab3b036c30581e6ab37085c15555998552565e17c8386ab2b13c42985383850a4e0aac9c3b103cd56462618712ab1f1c8c1e846c1850a1b02ac6c1790c0e0792ac5c5d1090d52ee36594baab13055c29b55878bd253aaac2d1ad0bd24824a7542af870a0aba14cc2090531552e14082a8a8bf0ee4a2f42d38b7a0b4a995c06b265551ee2f7947a805b10b40165481877a52028dcc5fb23715476330954aa9cb03c4a7241e38c0e078a011c0232a3952ce1a894b2a8271834a095409872a5022a22c3a528892076018881caaef04c40c851af8b4246ba3e6c3e50f9913b61f284ecaaa30e64a8753e18c1a55da9d0c3b927c143461ce9550845b016c11650cf87863c0a3bfd0d10eee1dfc3be90ce86030c049d048618ce621829b0c04526c14eb613593aca5c701149715581877e45dc8b79580ab070f0ca7b55818c1a55dc0f2875d02ce15daabfc5d90992187aa87c5e72a1d55f62f383cf23a2543aabdc5dd072a169430e92352a1155e69318305054d55de1df87aea87f0e742f491cf22f60764a1f919eaaeb17840a1839d03b155ce1d381570e9a0c4a9f0c60527c155c6243848b0ba202a429c813903a9535e30283b30eca535cab1556f8bc653aaab6c60d22ee45bc0f283230f5d151e2f38546aad717fc30e556991521872ab3c5fb2acb177430e556386ae0f4aab0c38306f60aa23f8c09900521fc2aafc60702e20792aaec6010c3e49fc45486ef22ee4b5406981e6a3ff0ee48ff555b8c3a556693d87aea37316048dc555788a6177c2e25555870a0df410882a8a8570b34168809b2855554e1c893f6aaa317a40ed554f8166379a2a3c0b303b512062a38848866711d424085d286630ccc1b98330a74304b49d04861808621821fac0310cc60fd2aa6c05f025606dc0c845638ac61dc232fc66d0cbd552e177820eaa931bcc69b554780064972aa2c0650205550e1b0826eaa83031437250d78026435aa9fc14902862a5291fd23f0f3954f601e8671054a087aa9dc033012554e605889c095cb2b9494e553780760322a9ac5ad083154ce30681e6aa63000c081552f80ce040aa17c5e9285d54b68bc83ceaa5717a43ce55298c1a51c48b892928dff03c437f47f18fe2052a561cac301722afaa93c68d0d55491e92386e6a90b1774a03d157290a22a23f2c665280e1ba205dc7e501755496081811eaa4701040b155218d6e4ac2a8fc217054d5476025819900f9546e13686b0aa331a247db54ed8c0253b2a88c6432a21545e322864b0df554561d883ceaa27191431e86aaaa23192437d41e382e2078aa87c0b903b55436337866d0a61542e35e85d2aa131774a045507830e062400f55058bfe17744245503850e0b42a80c3e707d6121aa7fc5ff291e49ec30e54fd8c8218d43ab54fb8bba53aaa7cc613030607c2a7bc613030607caa7ac5dd29d648d430e54f3898217f4a78c5dd29d653be91a861ea9db079c14ed24b0c390a6614e8371053153ae1cc80b103b553a68748ec90852443274fc42308763a7aa73c6b908b5539604181228b0f13942c3850ea5034a042e9445f81160492169c5c308be1432167c2d307060b3aa44c6072911538e94c84f8a9c3044426e54df8eca5292a6ec89729b745ec9fa54d98ece36d2a59c73b07361b343cc88e511ce20f441694b2a9af457c3d753cb908e0cb413c93caa9ab183c2d68630a9a71cec39f8e1ca3231be48c887b2a9a30f0416654cf89ee04daa66c3c11475532e25f8b1aa9931a9465654c791e246220f4c60d077e1dac0f454c580ce08eaa61c27b044e0af2a51d4a311c946261df9188a9830d84653518b8776462a17bc39304160d4417b52178992485aa5fc671043d52be2f486cd295e1e72a1fc139287d52f61e08918a97717943ce54b98ece0b6442687ae83d305e43d9917103d149660699258906f20dc15f54b78ce2087241bc811106d52d647988e527b616e43ce446f88de170430c54b384160a5c1bb82f2a9631d9c60694170dea1eb2a57c27b11be239c418882d118e0af414b824b0e2152b610e86750ce21ea2a55c27b053552a68b7920a8da7179436954a788a611baa52c4e50b0a154a46cc609242d20fe41f88d8a947223c28754a1810a0492a4fc3b328af1814a2b549d8e66467aa4dc3b30f5d526647593f4a92f22642a95495a42e1c4c2e0941b1189524e10882db061d52468b7948f8bfe4f6aa46c7670f1d23b627285850eca143c47687aea917181c8b79489877e515aa43c4d90bda18c2a3fc0c128fd52168b791878c160efc8c3434986920f32a41c68f0d55520637a87b0a8ff02f400f547d842209baa3dc4d9018a1b8ca1954798cde1012a3bd1cd0f35) (ReplayFast.packedGroup 6 0x57961d983d0905323c436a429587321ff441481d52bca0a52aecc39906220c4c10481392bb157b616b83bd108d0ade1da916f10820adc42355d9abb20752af2c1392bfd56b601f92deab43184c0fb42bb85761efa8c9c3bd232552662f19498a93b0ef415fc6f5057d52660a1859f0a25525603b8c80a8c70f0c0fa52198be2121a812c14329310aee1cf964f05753a0637a902485773a0415d48378dee20da740ce810e9a0be4b28962b243230da740ce810e9a35acab787fd22ee305c1df94629d030be460296511999154e3b484e50b0a05e42a942bb873e593c15d4d73a2b623da636d5e52b0d0aee6b9873305f20ef4a4a95ad2b4231b4740839b04f60aec46f949c98db599c63655d9abc60a52ad0d62d102223dcafa4d738e660be46b94e898786246212ac25520911e7e403879e9ae735ccaf295ee9d035794af84d1f8162347a73bce811cee095474454959bca57b461b87fd1f830ef48bb95b49cc7398c7338fc104a23f9aa31d5ad2a65516e27b8574a89313341de86f529294ed69da81b49943178c6505033871e583273cce792066516c7494e799cf2094412b9028a8371e342838790a8031824a0051ab8bc60e3c650c14303b11dd602e806105950be617c87be8d331334ad142ff870a0bfc1544657abb232841ac8bbe85f30e943db82f906b60f6c1ad83a507020e0ca2442f98f6e59ec3ba83c10502566436186e3236e02a417c8c9b196213341dc8cb72c52114c47885e728350be63db967b0eea0f0414095990db21b7c8d582f905ba1a649518657253d1a66b3d877507820a048db835d020a0b3496a95bf00ce1a64b348e6500ee2ec49afc7671fb91dd63ba8c81252f326c3b386f51fba1a447ec52198ffa46ce8b786d5876a1b523bad67b06ba1dd411ed46304791dd6b3d968306ba1edc1d2918f23661dd43d082f9006a58c43f6423d847a56843479681243146ceb3d968306ba463c3ba821700660aaa8c7ce65236601dc5c94775acf60d74082935f231e1dd290cd21917250be61d282f9252d39e673c824b1cfd161e0a18586ad070f5cb3dd2752cf51fb61d282170fd95a0637a9226acff184c0c481f6acf70e94b27967aacfb003411d567bacaa592cb3cc3451f9559de05981d6aceb0e742a35673873a46a2b35cc172a522e4a977c3bf0c1a4bbc8c456398eca3782b04cbf5020232daae0cc371bb257048ba54a9877252a2afdc4271d7145c61df91709b7f54a46df55bb873a57ea3cfc8eb0f3d4a5e14f83868eeb1dd41ad835d252e58e4b3c805d1e4a582406c95bb186d4a5e02f80652ce91dd61d2835b06ba0414b3b966b0eea0a9c15592972ce658e669e8b932c72305ab39d66d1e4a135c94f96088eeb04143ba96692ce6320469e8b93182e01dc0b78e56acd70d741ad9677020a085c046966b2cf346cc5b48c9b2c722fd2b3bc10525ea062c046801501f259d6b359673a366582479251b3ab7646cc5d8567183e601940fa55abab560a9ab37c8df22de4e82b36cfbf1e4a0ae47ec566b990246cc5c9566980660232160c3bd058120264048796a6c7017c0c5431b86364d8ab33c767282559961c282a6acc700cc047503b8d1640eab30d16f0f594cde8c7935f00be001400393370321597e09c830ea9330e748d48807293159760ab85ab039d596e3518714acab595469e565989f2174ab2bc607077e4e840bc92eeacab594461b4e639cc6093c1268e709cc73f2412c8e62ac97320464d8bf5076a592ab29d01720321c1c80a41ad873a06b48d45363876a0c8415a9362a66f184cad4518f83de017499b42c18df21824160918f0f6559461dd964a9197017c0c847ed80660a9a089c1130e2a1fb4465517185020b2c90980d30dde45c4a99564f87860f6a99ec2d1267a0b2ab26c061261d592e37a95b522e345c48c4564980ee32dab23c605290159161e291aa85831be4160564382de0cbab20c0790b4e06d2b1fc60d252558f6001823aa66b4cd4037823b00d615e2160c0dd058158ee1d68341079d58e60b78f82ac6f05cc3b58330ac6b0b6c095830eac670e3c1e85631870a0c5ab17c3910f3558b660295b5199958ae602956f18c90ade15b87acac5332dc3b386090f5d589e0c181ceac4b055c18a42af874a0abc187562384220aaab0fc4c32c3d58862668e2cac3f567406d880e8577036415d561d874e5122b0dd5db0a8d58660588ee6ac2f4c24ace56158dba1ea2b09cced2ade377ab08c6a51fa90a661d38ccd016255bc0ea8d6b02721d343d483150d860a62b07c38f0a8d58362f181daa8171824a05560b9936195465b5609990203645fa560780ba01940e65605838207cab01c287070d57d6afa8cecac0317242e8848eabff082418a55fd840e571aaf9c3b32be549668c492592a6557ee2f4879d2bf3482486855f7850a0e1a15dd17710620aec42355f5a8e23012adac60d2b6957ce46f88eb2ada20d2158c1810561474e02e8090901f474c40755f1ab0e3012af7d587199957b6ac38cec86ef074c0e7805f01210ade1bb82b7065957ae16d91aaabd317a41ce95e503b1573e07b95ceabcf085c0a98314a7931ce42cf93c8abcb48248cf55e3905a200aaf0c1f5013656a2aefd17903c157761ab83431761576e8e883d0abb30d541ab8b68abaf541c0f955d5870a0dfc9aa55d397c605e45aa55d1870a)))) (q (q (ReplayFast.packedGroup 6 0x20eab6dd4f70ee15b661e286450c961becb4856d785be0e1a92cd17722de4962b6ac6050c1238dab69c38b2d89592e302964a856f0b6415b561b871e586ab5fc38f2d7d5b462d58534ad9f0e5ca5d56cdac264824a0f42ed873a0bb241ac34b07965022176c8f111f20bb441a56cb8402080c13844b788a612dc2544ee982923ba2b64c6f50de63592b63c033019528ee1e18a3aad6b05ccb5a42b78ece0ada9dcc5e927715a6eb4d8850ad8b0eccb5e56c390a25b068b79456a8cf1d9ca33432b87c20caab24c4c30945519e1dc833d05b218349f09413297223cc0698279108a519c165473d8d861ccc3d447378e6e1cf431955e382921cfc17a550f8e665922411d4ab2bc6543a195c05b104608b20f0c3b7108245dc19581e1044a034c16555d9abb22002b5fc3b323df47bc42996bd869a0f3a176c39d05d95aee27984f105c15ae61da86f50c0a4f9ab5bc37f07b55ad61dc876b25924e82b59c13d028e1f42923c66d248d5aa615396858ce25a12b4ec28123e20aa401e866b04415a6e8bb9532ad0b00dc11056818502481c478880b24b1592610482f2ac73459c8fc9456ac571c243ce51a98d86122a176d1cf22f646a4176919eac5352a48b35613872a178c0a481d8a8eb17a40a49474ac130eb41e75207873a17a48e7917b240d49661df9258ac070b6447888f3238621143ea82f5065e06743c755ff806a056aae0d675241252eaac6c3b72b1931b639d8c6cab2318d43a9553d8bd25014a38544f82620b829c9d1cf03b14da60229368a5b7199c3a94ee9a4560bd2046c007001e023265dc5e9289d1e7e2f4839d0f3e434263cc2ad05520be601e937a847b08f43df42bb9ae6554211ec23d05f25a6c1ad8ee7016231e211ec7bf047a0aec08282f9019a17d41d3969b06b65a1463c8e652d3a59242618fd108fe1ea43b386f31fba4b6c7ec480f878a0f6a11ec23d0576203c1e283a705f253dc1ae94cd0ee23ba465d8fef266f1d9cb1c4cbb997631e2774c74d02ae5aa4b0c4cbb9976584c6ec8de10ffa398637986090eca45bc3d54cbb8772398447891cf2ade0d1465d4e61868a58a2407c80f0f7d38ceaff8850901f203c17c8e331dce02c4b464e3385f25a6c1ad80a9101e0414b4296811cc9203e3df82f9057608f41d394cd06ba38ccae093371dd2203c1a28bf4901f3ba44078345196d38ce3df82bb047a0d741d394cd1c664e4c019803d0d623984b044e33820a0be411e82bb074e0d74a6680cd0bea02a4377962b0f521b0ca9e831518f257040ab8e330ffa200c8b788c72b22580ab15c6ef05f202a415d874d18f2570471987fd100645bc4639603101e130c8ed8bf4a727041415d82f90192003496f823d074e0f041ae94cd27260e1406685f501520b5498786350d1e087cb1587a9062a11fc0ab8c792b8238cc3fe916f2c06203c2618bf52d631a94806562b85f208f415d83a7299a02a43a68c792b8238cc3fe916f2c06203c26187d917e9580ea388c5e9c6738ccb155393ac064e4ab57c3b324155ab62cf81ae853720ac14d5681ad0259244078b5500ee2fd2b55c00302b946461d391910f514e4ea9b9392a563544495856a9aa7a0c52b51c2d1059a019c9534e33901e53ac2f18e32a66f02c499b56978032002c0645337a66e3012ab6c3b92ada1ff2b41c60d077e0792b0cc3a70e9a17cc3d455a5877e55b2a99c3bf2a65347e352834528bd1ef63b391f285771ef4ad296a305f20d741ad82bb1a3e399263ccd1519da31e426187d8ac170fe40ac9242ab4b1efcb4196a306b60d7417c81052c16569403b9618ab4b5694b4b5683ad460d6c1ae82f9020a5a0c04a8e64ad4f17c424785d10a715a962698e14ad475a6c3df55c9ab9200dc1875619ac323992b50d6a10b4e167c70d56a197be166c5e4569fa5ea023ab4ed6811cca0414b0cd6852c3145e61e791792c7d5a6e11e9699873e4532b24d64917b15a5e5d8865517b151be1d9860928dd5a560b9816f18d15a4e37780d3059d5a46102820305995a3e4638710a2e746241df860d22e5572618795c9043d5a365bf8c052a5233b2b45c235059d592e3b587b291b31bcc26188d8901f036c261880f2c955a2631f86e6864f45bc19386ef23110c9e1db917722de54cc19380d3108e09e4168566b91760b3ab2ad29700d60b2ab25c3b72b390c9e1dc860d27c20c9c0f2560bac1656966b99586a95352a446f549589de064299bc1011a294a5e16882410595347e08296851a3e3b9a934c5f124d1463e002808e852b000c07e423d8f7e0a54082835d06b60f5c11e80732b4a4cdcb2a964b044e59aa11ece65292a4a5c11e918ea92b52545c95687800a56a215dc2bb17cd5a16b348033001a0322b41cb7f00ee31e2b40cbb100ee326ab3dd1cf29d5593e27783050a7158b644c854eabeb13dc2e955f1871a0f42af6c80d2bb31fec0d75393ab924e4c18755c9861e19d4189483784f620da8c8c3110ce2572265fc60923210aee03b8cbe85330efcace42958f7e1edc1d382bb053257c41cc80b104f60a54af695d8abe30a6417c87b72ca230141d3964e85331edc17c8ccd020a0aec1d380b12be257d43d2829911e234f43b391d51ac90a6617c8ccd0732473c4158298ac1b23dc408955eabff45bc9f055f58f5217d40668ef2abe31b0c36787a90bea3572af7d5e30535) (ReplayFast.packedGroup 6 0x9ca98fc5f1263e14e2be5c1432bb23282bcfc3b30bb65e7abe4c5970bae55aabe3c6f524fd20de0738836af8b0e6c366923eaf870e84903573981b61304b9c57c186865822bdfc611078607ca17cc30905f114ee02f80350a7515be2b79410af7b017404752b78d0e4ada33fc67f0f895eee17590eeaf7323c48bd942eaf6f1604ab357b58be2123abd9c5eb0a615ec63798bdaaf5f3a2c2128e8caf5b180430f927b27c15eae2e885cb0a615ea63079442aab317fcaac57a78be214c2b55c00f2d555e9606282aa98f71b3c63d57a38b4a1882aebc3c32bad46062f585a9230156c61d282112b6154362f486192466467a8d4c8ab239e45ec868942f015246a2997d50d265e1b92984d30903c95e8616c96b4ad375a6c1e9579f872255acaad88ab116a45ec391962f0ef60f3abcec3910d9a469caf8579b8d1a1062bccc6dd0e921ea2b5ec38b2d795e5e30b87be909b09ec4269480a94717ec2c5861c8e83507c3a094a2af2b0e540ec45558eca1552bc0c3bd2ab55b56bc08441086a41b22a9c6070aa559de2f39676aa3b17fcb6a540b877a502a017c02f2a3954261ca9508ad2300947dc555d877e5572a15d691285523b630288eca7cf0ee49f354b9877252e291fc5db247d5e4e1dc8d30af1b0e3cbc6573b877a25ea93ec5ff24fa1872756cead08723b4ab9ac5a52e69411e798973b208d5e461cc81daaf1f003400180cea68f080c9a3578d8796076a827c14d209d5d76334975caf1719cc203573781b25cda369d2090da55e261d8955eaf0f473c86880a9074a0ab41c2943eaf0b0f1c1c35783801a000c0644e7b890a39eabc0d07308524202b9fd73f08015d56ba98ead2eaa3b4abbfce931d16109c7465371a6e214e2bbec5d10b9614d2bbdc3a70f515566aac861eaef317fca4d577788d23f32bbac77b21255dce1c0837b06215dc62ff83b325155dbe310976da50e0f4abb5c4691ddd5da6097815caeaf0804bab5767876649fabb2c46914a54afe27992beaec713cc0ca42519cca3f541288fbe8a430b7429057618882439abafc03f0a6d5d7601f8404aeb702a4bacc38f03b55d4eba990f30852445ababc20505515d562138ebaaea710d422090daaea30e44af2504f89ee413aba7d26307fe4a0c3398314ae974e64188573f808a5d2a17fc3a505fd596616d8194aafb0e64abe555b8bfe556aad7d5b70ea1121e2fa8486ab4f0b6c16e9658ab2f14cc29a874f08054ff60b3829ca05b08048165371a4c60c529a5c0c3003d4afe16d934aa09f0b6c9b84747860e5cfa290c747257d145e2908516a06f0e94ad7502d840609ba815d1cf2aa13b96885912f086a3b1a752c3a527f939f633783fe9cf719bcad34e7787020dec18b410d85b60c5a085c035062d0426086810902163bba721c5a51ced042e0838e6c821304240858e3e821b3c9c772810d1c850a76300829d03c939de2c5859717b90c0e01b91d284b30c0cacb4257839a0c1c0e8425396be0d0c5b0424f84a6093c73d824b04ae39da127c25304b2093c73b4e7b9cf6094481542539cfa3a9412382531ced3a9682782491d4939f681b902d049a39f2ba6c5a50b422d8aba5c3a5007e010cad85749870a0dfc18b5747aaaa0d7ca2255b99fa256e473257458c8213e2ba1c2471f695d06ac68b00ae7f498c1848536ab8f1ffcae38386ae7b018c091573b8572426aaa9c6410c6a1d428e6d55307224732b9cc6010762187c92581e6ae6f0eeca7657358b162df2b99c343152d5cc61a38b00a6bb00349ae5635842258d2b97c00f0006058ab96d55123a257c242cc3b310b2515a411c0b90d9e208ab47d68f11e95b9637a94c2a8770ce4a1d54af99025c9c64d52a38dea0e64a574f1ba5461a2478d552b873a473c8bd90d12a5602a4b7256f18e7e5bc2b21d64305b25bfc42155ed8b2605c4af6955eae5752048fc94ba99771cec65d57298bce5022b93c6f50c1a0b641dc96ff04f623c440588330f66079419482bcae4b47e43ce57238ffa5022ae9c2d92dfd572eae995caaddf0d6c17050d7adde435c3285695a5c6088c3388486aba75a54ae957219dce5c7e73281071e490a560028294ae3b06f40f9571b800a000c07d408d811a232ab8cc7770e29435e86b801901f15c5e3558270ae2b04c4b06c72d05c1567e30480dd2c194f461ca85e327a150f611383452b3e50f2a2ad16f11490e5e1cb9454ae271a94b5c57118daa5ae69f68790918b09ecb5c429b85362312b87c18500ba0742b86c339077a50eaaebc6132bad07860b781e0ad030e841e09680ae170e54a33564b8772592aadac3bd2b695c268ca84b6ae0f082c7da47998d9a1e62b82c38b05e95c0e1c8879c872f0e5c15b5701a6361c94ac856fd9d223a4c2188e8c901b58fc40688452df95bfe13d839306f15bf63b396428f331cec3cc56fbaa523602b21c2d90676590ab06c6f9096d20ae1c9946685cf0efcb069456852f20ac1bc82e7052d5b8610996e0adf30ea41c351ef872a47bab7bc2a70d6e19c437256f58282056c7a656f1872a5bc2b79cfd90e0e3f52b78cee92c255bbe00b801101f15bb6b5d8386add7005400780fcadd30cec19756e78be2174c23b8538adcb1b0c15547298e521d4a915d22b28115b8e1ce95c0adc3031c15356df8e5e13dc17056dd87521b8c63c91dca2f30efc8bc483b8766)) (q (ReplayFast.packedGroup 6 0x3aa2c11d823121a036c4bd582381ce037448158218dea1bcc4f8424ba07e092c832573ba3125cec3d8581f8bba49f2c0ed0c32166109c85d44818902128a4f1c9e31289606e2ff957ab0330ee493f57e3afc65422c0bc3a11475294e0798a52ae4b5c948c4581581520482232c46508c63bcac07c6490c76603c37457b587d60f9cbda576b9fe65dac8074a2b8ece28aac09c3bf24f9604609c80a903ad2826324863b0dd25864504533fa5524cfc93a56c587d60f9c1f685230a2e5b12411c39910455a5e324863b07d60f9cb4b84890916603e2fa86e6a353126451991a92a1958ce1d896329e8f06947a357b389925ecac06c3912975297e52f895691f723ec1f483e730173fcc7fe84272019602603a897294bf163452f580782e23e22c02c4bf09aa24a2500c0751401600e21a8eaaa76b32840a193b4b003102c25157ff8b6e46a2943d287079d5ff681588aaaff712cc30f49658b4a165c4b24a09941255444e349e3aa12278aa01c619280622aabfcc5dd11715fde2fe860113255fd62f88538a37b178c39f91bc88c307648e7885308c1529e25a94a69ff73fec7ab4e818ede3a02bf9d4590f255b0e1d996c2afe30f9c1f6874d2d8b17cc29c54778e7251dab61c38b2d865b128fbc76523ee4f82519c64d0c8628ccbf7c7672fdb1dbc7ee57eb87d60f9c37180c5245d51de1c89476afd30f9c1f697e78be614cab1dc3912c755f96aa897e3a46a1882bd9c4d512455e1e1de927c896f12dc43c87fcaecb240c49492911219132e265861eaea745bc8ea56a7a4f61862aabc8072aad58c6135822094af183c2b94a0791be14068b796ae893358c42f785012352295c37986490c861bec9618a0709324042b18d1a900ea299a7cdcf9b20fd57ee3078574aa030edc40653a387864e8a818d08320620a4c77b52cb87424b2a9eac6fb059d4aa61e092a8a35346a4a80843127aa190c31d83e70d563fdaa80c3e727aa0fa47f853d5a352109421e83e90fde40029dfd081087a41b29a3c3c529ed46a631d93470c860f9c35591a8a6fb1a049be534787d23ffa904d07f235340542138ff4a04f5d4c2198449087e4372741c42508623aba541c43d1d7929b67fa8fff085239ba531c0751505294e1e281f4940f192432183e90df6295c37990048933295c4c38499092e45ca4d8c6270c56174a48ec62d0ba501d603a83e71f9901d603a87ef123a109c7ea491d87d23f3a47dc3e907ce23ec7f8842d1fed23ee21184392001227e0a18f568fdf190c31d86aa8f9b1104afd479f874a0844b1891c8892b1254b3946d38da6554238ec1fd03fe0de2368c5e9277e50ba363c8c70e1d17de1e281f28a0f02cc9ea45058f2a1eda280c6290c5a4702275c801111e1432230c3b3079d052e2338ff8825312fc2648a6c80eb04a453180750bd2118452d814b0a0e22aca86861f095e1e7c52984b314ad1256904942e829701d41f483e71fea3ffc24a88ab239e45ec0a590d1285e17c4bb244958252298c2f486210c3a125452b44618252298c03a85e90f2a0f9c27d84611fea13ac45586210c3a12bc2fc95010bee4702275d1cf22f659cc284919e88c304a42cb8a62825301d40948a5b0e7201d40948a5b0f2a18ec32683e7233e23a48ad96730ea2141480d412987ce0fb42f581290a660f7639981392bd104a61f383ed2f6501d61ce857f2352294c03a8129123a151c8e788ab2ace298c114c62b0c4e4702094c0750252296c29e87950c8618ec32687510eda1ce43b29026825304a403a85af0bd6255c0a588f105ce591c4c393cf13d5052e1f383ed239e45ecb39919f02721ccc29c412980ea14f42bf91a914a65a9c47d85e907d20f7400e801300160064531861d1156473c8bd967321a255448cf942f027200a40548461015a273439986c31092139427585b5032e1cec503814b2b625e1c9bb87ef268e07240e080590f8501d62bf91a914a65a9c47d85e907ba0074009800b07ce006452f97e314c6187445591cf22f659cc8689551233e50bc09c80290152118405689cd0e661b0c23486d10d8e2124280871d02521f3452d889f000216ac4ab9409140e56c49bb89b1268e024c03a82291d055a9ebf28a5f2fc65a9abf2c60314ad5f8e2d685a912ae409452d51a9a352540431796a6aa0354042f696a794c654362fe8a56a35354342f483e72a0217b453191a90c395436a86862f14c5543625783e70c4254344558733239e45ecb3990d1285e04e405486c32d4e1ce452d550187d60f9ca80848924331b0c84fc0a92b751e7e1f583e707da17c4298921909121ccc36180a90f3d141e8bd91cf07ce467cb3987330272141c29b8a5a9f37427c2a68f9aafc31adc35d82d0afbf18d431f86e8a65b0184996577f820e01f2b6ad6d52efd5f761cd86cd0bb61e72804d7dd1f0e151480457dd8a8615047c84ffb8a0a3d442818f5e8a0b141c2828ffaa8cb14cca328534a00f132425f8e0a8f0b3f843c29006afb73f4cbed900d08623ff2bedc44308564002becc5eb0c614e261ed83a30f6d4b1e35b92c70dc932ae35286a319554c360e48092893b1274444432b80824e22126c24d261907ee0fd832a8c6707ec38d83290c66209411857d78cd61aaabeac68d04e95f4e3b28d3a94571d9451547978e661b0c3cb57d18ce64602be7c6cf0d9a2cb2be6c6890d2a) (q (ReplayFast.packedGroup 6 0x2c328401f8016007a025c04b033e01f233fc3e10cfd280692e89f78c7e116a3c2c785200127c6195827e93d7046c8e949e7806e58c24f1d7af087e10cc7f849dfa8f2123420044998bb617fc24c49d38242023a3a0c5e10e81273601c8400938f4f042ba49c38dda4b7429949ad935a1b343658cd4935b36843678cde934f0d048bc4161806a017c095819125da05824d1c6650dcd267e34782652c99264e0db875a931b0984986497b8de61bd46b1495f8dea1bcc6a7495b823a598a4a5d4d32852365a1eac4c107a92516aed81da927f13bc2d48530926f050c0eb493389aa4a2a496c38506fe0c3a477c8ef1f7124a600580bf2695248e7c28e6703323d3a486c90d16c20d345ae490d86a60d5c6414903aeee3b9a47dc00b0ce2548244ac00725e51f0670f85851c351c0e2679006898b117426290068c9b1dec89f434987160d22321c38f2f8118ee3b2849d8c0a13942eb8619115245bc44a87ab093a153a243d011090e3ff203ac5a506ae177403a44a181e60f1492243ed8be61f021a5c38b06960f3a1f5c3c527990fa626796a7290108a63098a52843f10ec2118e6a8017002c1148a328017185c00587be8253185c3e04075aeda55aa00ec0d32cd9002e09488fb045228cc00e97f70c3e22a48b7821f001601d44cf94812aba2802005c12911f608a4519801d2fee187c454887922de002c10f95112fd60fa44c6948112f64b54069946913250fa609488fb045228cc00e97f70c3e22a41f4812911f608a4519955d043d0fa68b798212e7508fe2a68fce8253002c10f8229025228ca00ec00b043e08a4519801d025304a4bf584bf14c500761148a330bfe0f0c10f83a107b6177430f88a9115645bc8e79481047e0d841ad801d13c508fe0058229146617fc2ee861f115245bca4095110c8618ec35684a113e2269c3799226801708a4519800b07d2248c2ec823f043e54442ff861f115245bc43c9481121a4b54069946912510fa600583e9045228cc2ee823f00ea24cc2fa91c10bfe184c30f8929125a398445443e98452002c4948a33290a240a11fc229300a28ca00cc5dd12e5002e005823f003208a4519895f0b4a1774a7f8a24803308a451985dd045228cc2ff98050c3e5d4c454400b80160fa41148a33047e5fdc2ee83eb0b4a006430e43eb926e59444a243e9847e0fa43b3894a87d308fc1148a3300161d741f483ed0b4a28ac1f586130ae64704b6285d50bea24fcbd986210c9322a48b780138bfe5202005c23f043e5444321801312ca4c3c10f82812a224b541e083a1045228cc1f5800b070d00761e0821f07420f6c140801d0c9a5bbc1c3423f843e544411f895b12c908fe381823f2b0628aa11fc6430026268c11f95110c9218ec32690d72cda190c31d86ad2c22269a4d1c21f074208a45198a3b0bba268c4bd940713e1268e1148a33130f13544b9c3bd2f8d1c0e4ad870280170074005864d05c24724aaa86e32581256e10f83a12a22190c4ad83c105025334adf495b8c86004c92847039fba25cca88821f12ca1c0c4ad49738c861934ac1876c8e07544410f89650c92190c31d864d21ae25cca88870292e7608c06c899292cb0f04909495b845228cc4bd84d50bba5eb24abd04b057242b249fc9e713ee165ca7f4019915245dc8b7821f2a22004c00c80fb25aa5d9449f89932b6a27c249fc299281625ea47dc2290bba28ca265c5ff0995186eb53948e87d71774c0485a529fe01d451b43e78c3249ec452421f8c3608a451983eb095e087c47d85dd12ae22a4455916f239e0f9c49f9509138e5fc409c89d303b20db490543e7845228cc2ee861b07d612bc10f88fb12ae22ac8e785f307ce0fb41cc979103b202a409c853912b61e84bda495b91f617741cc81d902725fa42bf955114125f8c4ad495787d612bc1148a330c3e18842bf91a891f71774324863b0dce01d44ef897311f6473c483c8ab2f4523eeaa8979114e602a4bda47d38de6229230dc229043e1f4c30d97ff14b51f4e114821f2ffe255a30dc229146617741f584af0bfe087c4b2861b1156473cbff89cd0cf70e646504255877e557a125d67b1155091e33d824b048e095210fc21f2b06190c326876d14563f7210fc8fb07d612bc1148a33130e08a451986430c761f4c356800b043e23ec1f584af2a22004c98782cf253e034c4d197f9120d21361de884c930f270c2ee89ad12060eec48647d3930e1f4c47d822914660eac1f584af138717744d697c712191f4e1b083db07461f4a4d6c5ff0c3e22a4455916f239e53eca4089c2930f1f4c1d194cc91f71f4c47d83610116190c31d80130746533492886ab04e923ee1f584af045228cc47d85ff291e23dc44085dd0c3d23ee3218013261e18ec356800b043e4a7c4d647ef839206f42bc44a1aa22190c07987e7273a0b3a243c4a11e4d0fae847980f0fde2734b4b80a9045228cc1f583e70bba0e6403a81db14ce1ff440185f50746121c41688fb0d8652ac4f591c114be261c1e08327143d297e1148a3301e6184c8a681230fce06f452f48fb815208a451985dd0732076c8e788ab045228cca86861c8fdf1fbc47d580f87d60f9c244980f0915609e2d2861ca11f08a451981290c9218ec374908f0fde1b0ca8892d88fa708a43db479d877a1be406e940089331f4c3ce422984521262c12c42d088e) (ReplayFast.packedGroup 6 0x191432789c913aa46043b989d912af1da47ee493d840224f44b790d12a4250ba49cc20704020c441d3893892875f642f593d6927300743dc4935aa5a3bcc487d5211dcd20a61d683af105216644f249098bb658ba47ec5a529fd1e3e2c987690f1d01361c7804c917f54ccb4991889087165c793482987620eb44bf480d8c021694382c5db0c391abe09c91808b33080c10283c52bf90ce62ff87b0864302c40ea431f8b323c9a179c6ab04e50afe15f8a6d12c10afe0a18141141503e61e794590f21007632789a30c8a1dbc07c801d07820f0c008801b057e0d6c1ae818b05e61d9c101904b1f3a089c4bc816f12850bce4ba895712710afe32789a30c8a1dbc07c801d07860dec101820704020c3c15f82f3205a0ce4357831f06423e5a18fc329063e40fa357d06b063e3e7219cc011003606dc0c542f38c8a18f4101876720d60c7c1a38f9d127206ec3569276857f1d9c1a2906a81f300744d180f91356544c98640f98c8a091431e820304020f5c357401d857e268c1e083c3075600744bb897d12fe25e413d82d9072603e44ba82f3126a0cec42388390e090bce1b0963081f3080c1008227041640a200ec2bf13460f04179801d101a270200ec2f3003a006c4d180110786062c1e0801701f20eac322864f0ede20a4101833901b23cac79b83291e410ce6487890911fa1d9cb2142f3803a0bcc4d183c10022005c1e180f9067220a645f89108673268c00e82f307560ce4487890905b25bfc41443398c9e268c322876f003a0bcc1e08011002e0f0c07c80d90ece3cda179c9a3078227044f083c113ca191431e82030c9e08043b787671f7a082c4d283612e2d007630682bf13460f041d5801d138227844f2839305b220344cb89a504160ce4179883922de4f644f2480d878227944f082d90756250c0b7833b101a210ca0e480d8782279419d82d90726470c382c14105e900764d1801d0e0a20348cb8a20901b006c00883c30316193c322876f075620344a389578ece05bc7c8480d85b25bfc406893c8e0b0074306870512ae280a4cbc08b2a851c1632786452fdd00764d183ab0c1a202c0f383c10c9619141018705003907a637c80e703d1255e4d183ab07ae393c4ab94751355255e16c96ff28762682402c80527a50afe4d183c10756191431e82030402266c3da82bf138a27244e089db0bfe50ec4d083d72e2d0afe399899b0f6a268c1e083c307560dec15f87a90baa17cc4ab8996857f266c32789a30c8a1dbc36182be92af17fc4ab8a0314161d9c2cb955a92af0e4c39f89f32cf6289a15fc3c307821ed44cb83ab0c9619141eb92c50bfe0afc50189e529020e4c13d829711e10afe3b3948f11ea46344ee820313c209ec4ab82be93bb1d9c19e906a932f265c51789fb2e4e28424cdc9a307820f0c4ee899b142a1b0c1e196c52dd21834bdc93da942b193c322876f07820f0c4cd86cd14295ba639d8a02ad97145498956c58e7625f2b4bc3932cf52856811873b0ece280a4cdca15133628d4b9389feacf709eca5c530d86b65b2a4d1d5cf13453e6e8048f9a9347268c102820707b20e1a4d1c6450c7a268c355930caa231ec4384861ea61b080c100930c934754444d186cd137e58c6a8996caabfb03cc16549a38ffe268caedc2450c8a18f410182010d5a4a7a4d1c39f0c7a193c4d189a9137e3da63a9873b1fb53d867b48f7d05d63d824d1c3d90c965b2c4d18fd6aa87080c1009542abaf081410383a1070d575637183a92ead573e1d187fe94db05244a349e393c629b2ae3c9810202290aa19c5ed286555ae4bf8101144151d6322863d04060804357c6af048d394616c833728e9393e045902c9c9b39347278f7308763db2727c429085e3dba726ce4f1c9a108c728539786f24e5a41ac3951069557e2ee8a1093bb271439d89dcaaab27140a0893caa2354447e5552d9fae54861498fb4aa23080c10097431f7d543616c96e8a86b12d4a1a53738e9a4dcaa83c68d2661532e26794caa8ff1d9c5865469af9e2b543658adea857135425f8a9ca7cb12fc2648bcca79b0b4451982caa6ab5f0c455534b847a2c82754ce831d514c36138824713414bce006800301954b76a9681e484bf097cb2651a7801a000c8d352bd8bce02ccbc6528f8222497c945c40b27c93fbe7f78fe50efa3f9a925c3af2e5949261e28f02896f12dc2a352458c0612f48e0c40b095546d60b8858d053946a61e280f303dd23b639f88eca34f184415880ef03e1460e14c924b07a918ee2c0863a892f1cfc28744938926125c42488f10f5545e6465800726fd423e1c891a707a123ee14082cb23e223ec15350378d865862230c38f08c1401e308885a9f270ecc1c585e910693e168e7917b2369328604581d295cb45dc94843cb871e0d5c026c3cb194100960128249009a2b9411742a3853e0a8c1c3431f86460c7c82543219f3a0c847c94f4f813600ec00547e98e9a593cb0c404980d2497a010c04900425dfa087c10f0fd2076a793c5d70c391fc6b3987f121a1398630793449c3f19cc3d44e1b8d72337e04f845a8017002c8c14c838016575a5aec00b206d29ce00595fc94cf002cae342b180160ac2531c00b2b9d297e005935494b7002caea4a37801650aa519c00b2a4128ae0059506944b002c9244a1f801651fa504c00b25791946005928e80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x28aa05dc009144901f60048a1e805f0024328402b801201f200fc009003d0076022807e8013576c004401b8bb616842fe84b92805004608e82728013192c322863d0406193c004801d25120e8401780a92eae1b0c48889c5078600ac96290d72cda25da004c0bb040e0b9417980cb040a00241eb8996801300bc004801b04020f5c0ad8f4d2aaa0044a96978d057e557a008c7a700210f5e1d3801180221ffa15fc38f079e214c8e7978d03aa17740a08968840b081c17980cb0f7502ee10382f30175032e15f80bb87ae2454065894f017624540658a4f040a08048de91c92432459205dc0bb149d0f5e1eb859900560e944ed4599949e192c31e820113961b9c366952d2b750f5eb1880110ffe0e9c1b242bf8012006c100882900223ed43ff87a3074e3f6c0ad8f4d057e0bbc8c08a0f29ae251a179c20707ae20a4179890a87af081c1eb82070402293c1ce85990152434440388eb22ce467c9fb881b0e66291c1af96248b33293c100859906be1c6c727890f2b8a24522ccca050c7a193c7b48a4e87af00bc00e80cb05e62452172c3b305ca0eac48842e58772285a103c207120a032c492420792ea26bc1eb8599134a0ebc1c789b5137e00bc4d0924b04f657c44d9885110a645bc42391cf040e17742f189bd1372136497694571375081e100802f1f6a268410381db03b254b409c82e50f4e1e8418b89a8936b25d44d78795105125d61eb83c312210f5e492897507ae26ba4bac975071e0ec410183d110a245dc8b788bf134a465c4da529daa56214a492d29d137e0814100892500394a7641489aea51308141009319003945fe36684bf0bb645fa943c0e71dd709eca4e446588ca3baa00bc099002d052ebb58465029546f641489cb122a561452751798bb60f52825c5db284a507a816c35528ed40a63b68fbd8eca3f727cec5db211d15de27785a90aed3e5e1e296f8842b0854aa54f91a6c2010429b4f678bea1ea279bc76528ae164cb5c40e980a20264074465f8f42197a795c1bf22f13c9e02188c09e43074c5084ea384d61ac2741c00324bd01fe184937a804f009c21f807e9d03001c00181909cc3163493e4e1b866e118265fc5dd076218042d2861d053a22ac8e78cbf13470e3c4d14cbf83364552572cf6703323a8a2aac6050aa92a2e1de92a294ff16ac9b947e98be61fa249bc5e3126d29b60a491bc94d310cc74147cd88721f3252dc33b2f41290e2d48e60927f17ac49f4a3584c24cb2517c5f52f31289e1c18a5a944311e470d49e78cd6279a36dc6db27050a5e1c98296942b0cf4b01431b85720c6a508d6712b99282e2f8957094070ed4a1e48c5872623124ffc60527cd27ee73e973e93e70ed4b72479987261e624f6c34727bd27961de8cbe93c350544eed48b11512766279853293474a1c30e498995ca22a24c0c3a90dc650824bbd5bb13fd24961d082a701525d5c36195ba805f0814103802e81774ee4502402f875200441c3402b8c9618f41028201054e5504bab4017805602ec94e40119216192c32280110b321bf47ec9225124900464c095db002226241e98853239e080c32586450df60b3c0698fd91f9625dc00b95d5071e0f5c48586450c7a1efc26c8fd10e161c247ea8fd70d5a09b43d082f3024a0d94054802f03a925de1d5837b04060814100838f135655f41e780a910a20a9c8bb916f12ed26264ec89a2802f26248ba8a688023192c32286fb0406004400b81032cda192c32286fb124a3f624c0c3d71302290c325864504061bec1e382cf01a645d2179c6450c7a080c100808b05e5276e502800900365bd44a749d9866a58c24eac117054d25de45f89769357179cbc649258de627b21ebc6450c7a080c1008925048a1ab448883d7048d249648887b507460f041eb801d2eae1b8cb1889a5137a26ac4d986f50bba1324c0c4911abae0072485c0cb121624541c789249217032cae7864b0c8a193c1e092c512163a044884925a2c624923edc33705b25c1207dc6012b6a13543ed40cb819603ec3df49cf8bfe53ba4e4c5dd22b927161e095d693830e542a349a3868626aa4cdc4f9276d265e1ab834d128d263e8af86d485ab16b4b1340cb8196081410083a3054e007207dd5170022005c082899701f6080c102899b05aa0eac1e095c72ad60e3c1e8885122de5abca38898e9337265c4cd87b52b8d266e1d9838f07a221448bb916f2d5e263cada89ec932f032c0829517040a004410080172db203f478282a704063b9cb36953881970414004801701925754065497f8d461ef24bec1c106d125e60de81c90aed25be1c785e703b12586352893dad1e462240dc82914091c6e40d871b073e272a49cc5892acd238632188cfa9222142414c3c90f711abe39986ae90370e9438d474384f61bdc47091ac8e3f1364a19471b840e080418883dd061d198630881f2852348cca51402f92720d7c19a8207040204e418b8389074e00bc7da83d310a6473c8bd893d05222a2c51a85a50bba0eb494485fd14fd0a462f490d1285e0a4c4e489db0b4a0eb494485fd139d00be103820102720c5c1d3838912720d7c19a82e3048a3ed47ed83d3005e2144429881b239e45ec467893d1fb608047da866102721914327814312c20a44a1787430e365fb2148c6610012080400b82930522243c86880c90e8620a438f884692c3) (ReplayFast.packedGroup 6 0x1d941ef8c82897b1a8c3c5444d89b24b0a0b2c3df02ca292c3da8a891b0617a41f283e3109223c49ed8a2888970f941f083e30c0a144a1efc44d0da2112c2d685a90afe0f7c1f284bd125623fc2f181430a1a224c40395750f6a24c225ec44b0b5212f452c850b132a13ac53a450b889616a436884bd14b215fc86793cf01a627d453a86f90aa112f622585a90da21ed44df857f07ca0f8c2858813111622243048a80889b112c2d4886f14b2113425e8a74889b112c2d4886f0da211343da8a84889b112c2d4886f14b215fc2d68963089a21ac8bd91cf0f2a2964351896300f204144df94092ce64344a75919f285e283409c80a913ae1ccc36195b1012a1ac4738486f889615fc2858813112221b422585ad0afe21bc532897109a61132437c7b50da1204e2f186d1089616b42bf83df07ca14340a187b512e11b463688165147a12ec52246d182ca29140b286d11306112c2d689510b5229242bf8a190c1205941ef83e507c20f8c4098f0301a6129443d888d112d204e1f083e307560f144f487670df24fca368c165089615fc51e860b07c20f8c8de886910f2243a275c60d07c20f8c25d89a0889713ac307816514321b4452085ed0c62291426c844b122d1b460b284eb14320ee44cb8a4489d7204c275886f0da213ac30787b50d46262c2cd85a7150a25c4741895c90df1ed440984eb0da22992409ca2b09d71ed430784eb0bda48fc31884d90d46262c2cd85a7102624c44b88a812b0604044ce48138c1e204c49588ff124e3a0c35786f3298e2402409c95907ca0f8c2f49585122a221c2e288f110f623a44039481137650bc86889ef13a21b0c054922c89d71ed45288a7109d61a8c4c58a510b36169c537886f0d5e18341df881311e2059c9f0875d0aed262e1ef83e114a925764ce89a5150125663048a05137921be4c5958312b113ae0b284eb0f6a179c52044eb8bd2179c538444b8772283a0b2c165144a112c30789a902ca29d497685a914d6249c52789b312ba3a0c4c8444b876626a441485ef02ca1a8c1ef83e10b360e3c275895d29aa12bc225958f10dd26a64d48164944b0ecc4d48a1714f1144639f85108aa30f841f184bb237a129c43c886888d71364976416588d629440b289850c2248fc2bf8a63144a15446c84165a49615fc0b289550b5a289452e524b88d6294491f860f14ba255c50e523f8bda044431846afa2f6473cb3986af233d46f61ef83e10d4612ec22545778c1e15da8d3c0bb003e0fe429950d78e9a47724d4c4bb135129ae23584af09b226a45354f9d8a8a4f826c8cd9114b126a630483e107c626a2527c197149d3da620c925f0c6a000c2014f4f880624fa527c5a7149d285e2c78a16937b18344de4e83a9f2060c97d84ef1c9f15d434b8318938b0f941f189c4949f04141ef83e100f239bc7fa8a4f1ffd36462758954889b0f7c1f080790899360e3048a7899071dc47ee4a638afe16b43b88fdd144a1d9c514446b8bce11aa52acff5202a4c847ff446b87c60f94235860d11122144b194a4f8072018c04741658afe13ac0b28a590aa316a452e41658c0e15440b29788932f0f841f184b50c12265c90549b9896a128a490c3e507c618149f493a09207060c52e446b9456179c23583b313220f941f189028a0f04e44dc446b8a0e11741e489210bce0f849e78701149e11ac37a9004949f0f941f189ef0766240e304896888d70e3c2f383df07c60ebc1e88853239e21ccbac846b0152240c99096f2948f3a0c2004a2b898e28aa368c3df07c61b42515c4b514a924864938609124128961d98a168a0f133428344eb87be0f942f1814309d646aa4abc77112ad285e1f283e1142d287e3b2962d28ad285e3b294570c0a58b2507d20b10fe26ea4bbc84912ed2816ac1895c93b70ef44e5c4b528012716a05860927d126fe2f485e31509142e2f483df07ca4fd439c850a937b18244c849bb8c120f841f186f32c9126e63a691808a0f0f7c1f1960f0bce141a4dac6f3098650024d9c60d077e0f941f1963310a245dc8b7888903ca4f84a2b85e302ce1d7453c92f914e926be3799400934b18341f083e3134924861f083e3124e245c49089a9932e5aba4d2c4b51343461c4cbc6f3281d204e1f283e3102525de478945692eb1b0c916492192ea12d4261892092eb29ac26689269027204c0f24969a7d2482a487c6f309451b4636586d08a27212428948978bc6050c286455187ca0f840b885508a27225c48745118a2216ec289494f840207da4a3c23d167d24a62d2976e924b0ecc13d838d272d24561f183e5109124462dd85b9121f1d942a7490b873a48fa36bc6d70055241637c940090c71c54638918890af0d0c1a3833d17311a0e7ef8fe7084e3f82232c5ef0f51052e0a5846487eb016c212868310c60fd240dc47b1cf91ffe39c873f1b051eee1c683cc8f47176ca02948e8e370ecc1c8979f0bb60f3c3c0878727e25de2373c5ff0c3d1b1e1de84c10df249fa265c5d909951946740936e8c9f4d2c6ca464b90ae2204428916f076617fc2ed95111f391916a038ca48c7b03cc16745998d8e239a1ebd20b098646c2179c2f3028205245e242f39736050c6c842e5822e59a215fc66d0d7200aa004c0091e9d0ac600491a6840f0024494400b8012002a102c0091905080e00482b08403002453140cb8012)) (q (ReplayFast.packedGroup 6 0x5040d6833b1b7925561818d491bfa037426186f71bda044e03c86a302252546794893381b2036c6b14921820237f248dc62f1fe91b1e2f4940886970d2c3634903875a34ea1a5c34b0606240c2ed891b12422ef248dc34b1206246c1814927abd6064248dc5db09aa249c48d88b50e4658ec4498dd6924f13542ed8dfd0de660646de49218bfe249a481c34b06062f944818e08922f222c6f0434b86961b1e3638e3c8aa31544acf46c786062f8c11e93b91b5d13062fe8bd686971b1c48b830306961302483c39b22fd13065eb94f322f24d545be434b8d8e245c1a584c106052356ac396751a1913062ed83c3120e130449085ff0b4a0e8446a4907926625441d0890692a32484a7993b919b524ce1cf893305025a6412c82a924320a9a499c5db124253ccb9a94ff19d5248668985ff124124c68bd944a925f16d4bbe4929ab0a344a363c917060624a45c889170bb61b1c181492989aa176c2d294ff12e634ea363c6c717ad246e2ed86e6922f2f942ee85a529fe378a406c88b1bc50d2e1818917101a2f8c7038c69047a36bc1d8834b10a245dcace8e36901b24bc48d85db122e0c0c494973917ae246c1818917125224bc498880c912f176c44b4931916a1c8cba8492f8606245c48d89290bfe176c5de84d50c3e22a48bb963f1b7924a62ff85db1886249e1c883b31265246e63589171235240e26a8902923738245f2838f134e378a48bc303122e246c71e8c692d0238f468d823d18da36ba48dc9271add235690388d4922f0c0c48d8929122e2f94300968116fa53c42688bc69257390c2d88fd2922f0f0448b82810c02177492c85a52ad1245e300891712431694a7a4907a40e241a48dc303125224845f2891b172124861818929124224a46b891971c7124a65a98c6b0bb61694a7f8c34924f31a48cb8e36924324848bb88a910192486ada963f1a75246e7e088a922f22f5a48bd52919d524563b38c349223167c39c93bb27e908eea62823b00d61f9a487c3c5249207cc0be820092131be4259940c8fe7182c37b80e725224654a1a4497899e596a0a2c145092d0c0e181860916610c0e3f98b3b06061ed458c838f16162cc4379834310751e661d99161290114368bd879886072cf41818b1910fa2c2a181cb3d0fe62cec4878b3107420c0c574920711e22422181cb310a1a2ae41e183a10c2259c4867839d0566502caf095a911e2028c05091cf22f659cc8cf942f297604e4399873b0d862ca457d92cd0bda123412c95b1060618bc790490f967a2b6c8d688df22de2cc4484c6551615240e1ab8928919b04c4466490187660e348b0940a91ff4fdc9198842919b01ac0c84897873a5dc2449c4bf0de65d9a448c4bf2f89221e02880df0fc7473c8bd87e28e0b214445488df079e1c143c389088a1b1434574919716611f8e0b2839d0bd259cc0ed94bb024e00a43f1421b84364ef47c8487d872217169ed915f2f8113aeb4184eb2a6514362868afb072a17144438b3b10fa1ed459e487dad0221f2445c77126bd221e2ee94071661192e32597508b8b171458c487d95b646b446f916f230e2cc23f9c5dd0fe6168458f47f3a9fe2c2a303d7fd2afd14362868b19071e17168b18b308a1b5a641ae850d1541144e2f383bf135655b4bac450daa522c2a275c1650e7601449dc91672bd223a4093814722b605ec86891fd0fe5117e35184bb22a50f962f8820707f24d221f1c0d329f10f8633983fe82cb0f941f181652a0a23c41f0880b231217fc2ee88ab0c3e54cc24d948f14450f8622f83e102ca17741f283e30bfe4d64286958309d514360b285ff0bba0f941f1950511564d64a5185a114b913ae2d0898488bf117c0b285dd07ca0f8c2ff93590b42255222fc1650bfe17741f283e30b4a4d621f0c1650bfe17741f283e326b20f8422f85a512a10f861f0845f02ca17fc2ee83e507c65414455861f101623c44c191892a66126c522445f82ca17fc2ee83e507c654149ac885311e20e3c1d997790f020f3a1f0c1650bfe17741f283e32a0a22ac30f83e108be0f5425c891a88bf05941f283e32a0a214c522844b871e57921f0c44b02ca17fc2ee83e507c65414455861f097228740b285ff0bba0f941f195051156187c25c89c512420f844f4822914950f860b285dd12420ee41f283e30bfe4d642bf83e1100e5414429838f079e455419a81391206073a225c1650bfe17741f283e32a0a22ac30f84af07c2201c4298a4514460e3c1d983cf2eb20cfc054845f136d0f860b285dd07ca0f8c2ff85c482cb05942868165146205941f08a4d06861d9c466949a87c305941f0896b0896560c4cc84eb14f9112e0b28a8714620ee450b8a6087c3059453e83e10a262a1c3b2859323aa112c44c891089d713ac530451382ca29f437985130c120f841f1920b11ea1f5c25184bb14c1144e2898165077e0ef44cc822913f9144e0b2892f0a2625ac11e8a1302820d4c53e89bb10fa1fecb208a608a2705943038a872b0626641df85128c0f05943b28a7d137621fc8ea4179871e05e430392dc90f70ec4bc6486f8ef21e6a435c14106a646fa0fbc613019607da409c38b2f811e2e04d81cd2c0e00cc00f46d184f6464a2a8c7d711ea502a289c165141e29f2286c60914f9142e25f861887bf03bc075801e8523176c148921c8663089c198416582ca) (q (ReplayFast.packedGroup 6 0xd1c6494a3d85c219049874a318de650d2515c5c926f115f627a857c945353a43e6980321b128961d983bd2f25288e50480a6929f0f144a74a1d9402174a50cc3f72f4d285e929857b2425284e00a84f7276d27460c289d0941f16942cb8bd4941b04046f94a0588b6191c31f876e93fb224c61049f5870659c450441f58c260f140fa81f3030e08024f7c767140527a6348906893af12fc82549d182fe007a4e4c73f1323523c3b3833d27dd25462298b06926701a400f49178ece4b24a47473da7824be2265c88b008a1ed448b84cb06061dc47ee89990dcf135449944cb911601143da891711161b9c02284cb297a0a041d194cd2dba1ed418184df12a1132e3738281111649d41e080450f6a0e8c18184d50996566437195a28dcf222c02287b506061b9c9108d6e8dcf1dc42ee8fdd130e265a265c4cb0dc647c405489910bba1b9c45488ab22de473c050873c931749ecbd144cb9316132c45489c922de523c6e849c9915222ac8b791cf13821cf24e2c92d288e0c524dfc21123920aac3d095d0937b28842e9499189aa26424ddce43201525464c58fd09117222c1c791630ee225424d9c3572b7a46aa4d3c59b134b1cfc3c949458766586a44ec0db0c160a64379970889c7138c44e48cd919a0b2a3fac38f12891cf6a478d7e8997132c31085a5179d05ee352944d0e7a1e32000c17b0fea00024c8c4c31c6d05162cf814492b30ecc4e449338bfe53c2395c72b026613e2494c06b124d0bbe177879292431b7c36c802a90b738cc32148318ece36f238bd20f05c11b86a388dbc8c370b6419e96f089af1d9c64c41ad8bfe186a0b2d69d26a2135c3478964808b011440640a1872a076a022c045060602840b2892918062b4c62e41138bda18a42e940a1835a01143dc80a107821edc08983a1050252f4a6686e1018e269c2d796a3241e48343a98221055211fc24289428dc30e8493a94cd078252f4140922d054e1b84151945106561ca44d989a6835b0c0c41887b901420f043db811307420a04a5e9275299a1f644d385af035a4bcc94b809b258202ecbaf41ad85020e8491682a70ce20cac9b48536808b044c3db87b9014206b42f697bf0c22396402290cf01ea080c0be885b07821c5c2d791a701760fe44d9923f0ba213c448c924725b6123c01996d48e2f0c0c3db80a10f72044c0d681652f7e396402283c12db624644d286ed233e42bc843909311ce26643178111118e1b3484e84310e2d011630897bf219e03d410183c107420a0493a9817018e5814b8e86b1054e48fc02296d4835b0c0c0d68831819a1bac4c889851dfd06b608987b70f720284c0b927507821844b0296db03591f667428c78835b0c0c26e81650d624254845877d21190286050830301fe1c04499897b1e6902863db81ad02261ee41818611219e034c05087d90b5e48fc4bd816523f6344c4bf8cea8fb31f6446f88e522de20c43ea89211ad2265c6a987390b3612f2490c6d51dd633aa3ecd3f5235a3462050c1130f6e1ee40d697bf02ce433c1e183030742605c49087d90c2217b4ad480a301425bb42e947d9934a467c46f88e722de210446387d91a7634b44cb91a08fb31bd43ec86d523b6134c6e34921b02e18442f690cf07860d7449085af233a5a1c8e9492187420f0cad480a30142569c1c347d9997232649fa91f90da906b618181ad12b213346ad965118a906b63dc83c302265b6c2f48303035a264437589852046265ca248994835b1edc3dc83c302265b6c86780d30c220e741818e89302e26ecaf0897b035a4b3c2d797d91ba2389c25787d8835b2694376919f11be45bc0d680b31242265c78f41ad835a356a4ddcc7f124232ba4acc39d137659444ac49bb982a4b4462a49b7a3f2461a4d9c5af07f214da4d5c5af2fb126a61f8846c9117222c6de49a78dda3f6c4d2c73b0e7236aa481c3af120526868d692e50d6526763e788a093331d9c67549339266305406e8c5c932f1d9cbe949958ece37424c8c0b3016234324c5c4d52c41261636586cd1a19044e089880c9307182441d41139052044a4b8d6af18b925ae09b801e82cb134c2618e1281d3059407447f182ca1fc2319c1650c651cde0b2873692c70594b59400182ca00023e8c1650fa11f0e0b287c29143059445047c582ca1f123e7c1650f9d1f1e0b287c692a33f7446ac7671bad0d2e0698167251906b636a8dd082270d2c1818113177a06b446a8b7d016246b446f88e722de20b4359837524162f5a46ac8d52d022d4a46ac28107420f0486797bf01ee55dc1c341ad82260c0c5c883bd0dea2f1c35183d717ad044e0d6834b11aa2544089495d8b4e2556351879092a32544181958512aa24a46014955ad020e8490388f118ba195461a4951af7e396486780f707820c0c3b88fdd286e3a0404786110bda01e42698e6d0c5e3a04508808f08e2278a494c1011251044e181834b12ba03fc4bd870112a230546268c5d01ba044a0a5c14b2ed52356181834b12c625ac4aa9681077e2354b0b892892d70f0486797bf01ee5b8cac293b91a1a249c6ce496386060d2c4ac965112aa257630883c32f7e4d74ad44959adc6356a4aad6e318a9044e269811292431bd436584cd250a1c4c1b8836d230906b60d68c4312420c0a0d6c34b06062554ac28cf90c220f140f98167200e37b403c89271b16) (ReplayFast.packedGroup 6 0x5134907920d14660974aa54c43a89219546b146e181ae17fc2ec93bb25b6187c454916f0dc246d49d08c2a8dc31b84621535b88a64754379935b09454d269d09348a89b03ccb2a91a8a8971dc47de51b5877e46d2a24cd3b2816375a9a4d64718154b963b2978090df458c5e6471b90a257c2382c391076617fcbcf871b0e0a214c8b7917b10de5de2467c6f325dd131646797c081af035c68d449b89aa53c206bc49b098a08a42ee80d7169a501c5e6449b898a126c1148d1a8937035c97293492a52126c6e652e581ae4b942ee9448a5cb0efc2d28621115245bca94920b1b9913ae8b388df22ee13aa24dc5dd077e1694972849b29d9512647e8c2e8497092c3105447affa4cb2a12cbb916f21b3ca1240d781ae346aa1dc6bd2876116a06bc0d70c26294c26246e98d721ba2a12c38d2e5a0dd49f840d7a84a035c26485ff0bb2511c9c18618a88f22a48b7948f168d1ade93a83a105024274338922d186a0d9c372825d0d6e259206bc4c9284a1764300861f115245bc8c380d6a87b0eccaf85425a84a346a3e1c7c30fbd50ee14482cca86f03b4078801ea84b4eecbcb434f921a0d3c97354218caa2faaa0ed4071a215056a7f8c32a7774eec262941d0bb217fca0a94210b4a53fc3038bf8a84317fc1e085d907420a042d294ff2af6508460d54158bb2505461c541da83a1312a10d699236f57acacc86df236e56dc03e80f12799507630083c10bb2507445488ab22ee49648e7929305025544a038ce6a83f501c66b541d8c021764c1353bb8f2a2d9630b87b6920f04840918033019d213e37b8906905f4eec90e446f873202e436784c908de20bca5543b5876a530a198d1670ece2e741cf916907b62d9419a833088df1764440884f08dd50562649284a81f12cc0d654058b421862a01c4b325114fce2ff96a70f554fc6aa880b92bdd4f9e0438272a7bf0ef4ae9486590ca2282262c4c527be2e2c6ab84bf2f4622a48b7948f1a694f7e2ee83bd27be1be493f92e527c94f7e1de8bcd27b31bd497253d78df212e493f53bd81d608127cbd4071f2d4ece0d68c0aa72f084c7e053838b4216945a546bf8d7e116a9bdc6cb0d9e2e029bcc6cb0d9e301a262c5d9098a13244b985a50b422e229accf1d103113162ec8617098a136c380935920214dce1de8b428d7f1afc1c34c118de630429acc9730de63e5a9aad40717194d2e2d285a10b2e2f129a4c4cf188d3c7e0218f1e947b000c51e4909877a242248bc3b9122d05e61db81788ca306f4328532d8bb25fea319c0570c654c6626a94ca90d70e54435530d874a524a448c5fd11214bfe1c69162931b0d541e949578a7a255a030c06113190b9602e82e4a13b49d414083c107424272249c60909254b761d892dc893b160424e4161836e0582319c6850c651e3e1a3878ea5d3030409249a38bba268a962c34125894b962d2927ca5b712fc2648df2a5a31b2cb8152cfa32e2f32966c12701d14b26141828508b5201613d8804a58b0e3cb0452b182863622951c035023d4a46a5d9255a4aa50d2402c39905b22012944c3bd0df25a9c3d852858b4a06b293dc6f515cd492e8889139084e43b2919c74d0a7148661388275006e023a12cc2592d3147f6b708fc0a3a71a342b94f91a98a3e423f6c0370fd9471e3bf91468fdb00d449687eca37f00e420351bd877a468637a85a5303d2c662ec8b189f2359f47c851958dea5e1a68dcd1b0c2e532c2708fd0a327498cabc82a8845b4c0411651858be20fdc29947cf94120a9a336c66d062d1056343841481af523c5d640d581ae03543e7517f86c209d251ec007042628f28bcc7a50db24eda8aac065249d42be39f8c66a13b0964153504b8de62e32803c4ef2fcd3f6e2e392fe8d231a447ee4fc18786560c1b383da8fbb18e43ee4f97a9fe34da7c8d63d03ed0c8e1918d369e6b084449691c89e5313bc7428e83011d3c8614180a69e3f238c8e387a89dff1e8452e4e85807200d42994e8380be018ca214e0784222712037c06f1c0d393e9298e069c130ab433886e49c0f5f546c8c2752fae09ba4e1c9c30a69346e68d8d838c2e138268dc4d51fa131a606c8c68995f00e4bc54c9385020e84a29922c8327064c7248e67035239ba145c635051531b61e08281074248b433897e10dc931a606d8d66986b4ecc1554b3d842257448e4424380de090c2bc4b3b81b203745a7471787820e8496a92a90e2e483c906888525611c5e1e08281252e4b5400787168ce30ab433882a696635b7c1c34b29889210f47554b1f897e25ca58cc4c912e50c7e18f92352ae926264c4915694ff17cc53f4b0b8b92562a4fdc3ff0ce627ea57dc0a30ba528663a78a1895d313bc2b9806d25f12b6e2d08c0c95a71a342bc4ab99572584a252c5fd08a612cc2524a95aac62a5255cd1cf1156210a550d1cf10a65b4a544c14908c12a1e33b82aa950b060c3098e4f25d12a061408f9694fb00e44714a79817614d253ac03900860732538d53f153e050457c4a6f87625af2535d2630cd2093a532d7331531298e1ab973094c30d9442b8fe494bb0ab415580411411296606c80db1ac1295633a827294a3215c1b28fe28d7b1af4526c0a308b5215e5268856949357dc22d485790ae2922527c5971a8d293642b8357069a2e5a525c7391b3529265d383531ae92916ae882a69483)))) (q (q (ReplayFast.packedGroup 6 0xa048c98239015202f428984c71fe6016431f845b0e4a0be47fe868f0d1210a416781171cd91c962ae8b6a80b30ea4353805905f11a9e92e83192e790be6263980a84730a041d491f1054e048409286d901da03c401b9179003e13cc10aca130b65016635886ab004f1b7c10a4011a79e0ea414091930bde016431f80110d621a3c344868d059e03c411c80270152045c4f185128473063c0c5860f1425004602c8011279e0ea414091930bde08e4054851305f25b543498b6b0d4e4baa17cc11d022e24ecbed423987520a048f882a70cbe08e417c405980224f3c1d48281232617bc02c86df0db2197c35586fb05f208e415380a90a261a9c31894e52fb6183c92046a78232047416792532da90be61b4827e847308441b2827e80b300449e783a9050217bc3d491f10552466c05480bd00b20be498d85131fba08e47e986a70f023f9a11ccb6116be0d0c7f740598cea08443ab93950e4a116c94c851306ca18a4263926e80230ea41409193279e2a4c31a80110d621a3c34492110d1a0b3c521818f01e2009c03e8119022e4afc52889e3096a2f0a013c24505020ea48f882a723921e844f3826910ae298402c8fed1fbe009c7334011952618d49e78281075217bc51887a1127e14dc29885cd09e62dac318801113e20a9c03e8119023a08e40c7807080230a0411a8b6d054a00425b6c2a723923e525b5c04912752a4e2f78a931461144e5da8b4b0a262ea2549c7a12b2a2482518d61906ca276e42b8fca936f131c2668a9a92db5d548138ea8928b10fc87f493b8d26494c167490d921a0d44973489d975a0d0c5dc4331970e0ecc19844b7970e2e0cb618b9086632e1cb0d8a9283af075c3db42ed817255444018875294e2f620ebc2ed03ae0cc437584b716ee1b347eb44b785da075c19886eb113a1b2c25b489d8d9650c436995bb016e237c474917722de456cb39889d16da502c5bc489d9276041415993cf16821adeb419533230e4b3225bc0cd1de602cc05c8a908663075c19884b724422e2a25bc3a1240e2f34478865517550cc60eb8331096e1adcb71943111be45bc36a8a968d6f5b8c54945498dea412a25bc1d70d9656ec05486b68663075c25b854917164b3c5a683c32f7e2f340b3940b11e223cc8bd884506622eaa2a4d3cf2d022d3225bc1d7096e152444e494188a6272a44ed43111be45bc43c889d28161b545d6489d9686433c5c680d30c1228c22a4c1d7096e041430686cb073a50c4add972b11be23a405b894122ee45bc8ad96832a66461c9669672896f1b2c1d083c105024f3c93a83352d020e74a1895bb11ca02a441e922d213a0a9c5a2820905461cec8fa41d797a6075c375937b1fad075e5e981d7154a15245ab90cf01a613345ed97b10c12114ca00836d096d15265e9889d1549075e5e981d716ae4f3c8678bdb2f622e5406984ff88a6276a0ebcbd3128a2f4c4b681d688db4cfc96a41d787820a0492c88710ffa0e848a6860d17a6179c5ed97b108a6461c8ba92ef11e223d406988490fae4b5463684a3241a483c0548549279a075c050846d17ca0aa45d283ef09fe0c2449f8be0913b22745ed496d896a2f6a336cc35070a19b2209c6a10d46104a4a2cb950fe62f6a3f8c1270fe121be5c092ff17b5195e0808bda8bcb2ddc97f8bcc867f059c2bb42ed85da2f4c5db839110dd0bb6176833f17822514552433f867e26da176c2ed0bca2f045f3838f279e2e543cc860917b51796176943111d61c8c2f28ba7176249c49e78b848bcb50c446f916f0caa2ee4a1888eb0e46237c8b786550bca1b2cadd80a90da60f4c938896d16fe195c9148b9292db4f3c5c645e59772204c9388ba3279e2e0a176d3bb12da0bb41df85e51782586c55245e58bca5b8c54b45e58bca26deb718a9885db0bb44b6cb4916ae0cfe36583b312d90bb6176833f174e2ecc36583bf12db179c847433f820a26dc5e0896d0c1a0e3c2898799015202e405b8b9517020a048e48b6b067e458c96e969b02ea03a24dbc5e51772461c8fc943085db0efc4db8bad174e2ecc5cb82ed230d26de30689b717822e94bd8838f066e20ea4dbc5e517322ee44db96ce8bcb17941c895f325a14eee5e98bb717562d34306887ca3474eeca0445bb8b76468aa48c17302e230baa3bc1410286366aa3ac58d0bfe0ee43b586e10b76556a4c5c0d700ea512c6e88e27097e262c32a5459897e1bcca29c76527e551462ff87fd239e201c8b788ab11d64624b15861e8dc34e840b986e0a8930a1c00f53bb82825762169c7fd10020b4c444535b8552543c3d452a98c7e56fa621c38506fe0c4a2a3c2112cbd01d603a854685a7223c1694929a7421b863b594968a8f1b8426489290a8e17fc2c685d90c3222a48b793a110f222ac2408b068a8f17fc2c685d90c3222a48b788ab239e151a494c0d70995151e2a3836d28ad1b8649486e1188616342fd85d90c3a22a4455916f10f24e842648db90903114c379848123a9310e2c680d70c2e310c07991a9146646d69ae84db120d310e2ec85fb0c3a22a48b7801309924e8443c935b1a6d24a637085d901ae17fc62184c90c0e187c4b98cf9115635248e783c501e646a41409409059624a46c54c438dc2035c2ff85d9099255fc4b988a9115645bc8e78c431466554467586551a2528ce07983c307420a0493a92d52552) (q (ReplayFast.packedGroup 6 0x504c0bb81750ffa4bac53d804b02724b52105c02326e60a3c6228c270746082c60b94cd05762fd2105cc27064e2fd4352820b06a230dc113825b2366209a193c3611f960cf461b428f80460a3c3df83a307824534a6683350a1217d41938d81191e18343b386a51fba517c7ea87332c2a4c52284c3271b7e367a193c393064e0aee35282bb2e0d0c9ea338c9a857739747ea428f9a960e8c1df8327057617d4a5685091b020a3c6974509ae0e52ba193c0231a960d849bd870127760cf4192d6c91fd50aee4118ef32e4e1d9c6ae82bb27c1008e011968c8457345466640238456008c61b8b5518be1bcc32a88f111ea473c463867b18ca58643618b6b189d08ae0118c2707262d541a98c370772317c32a93e911e1008e5df8325078208ac01195291bb21bcc8c388f111ea473c463867b1bbe58643618b6b1b91008e5d88399064e1ff443488c311a62f6437980232c321b0c5b58bc880471d9ca0980e127c223dc408968307322f7c2f1979103b202d40118b69097b0d14847402397be05d43b38967020a09140118bc92d4212ec35184bd0a12113a192c3252a524eea192c3bf17622e4c147c39904631bd413d860d0daa4bbc42688f5064a5062115cbbf106e20ac51896fb07260f0415983bf074654a41a98a2d02823764379920b22ea4bbc47880d301ca03840b491cf2c2607546ef80a9016a28bc3e3882104620d9c122822b023e09847df423187260acc834828f241e0b5c52f86790d2a08c481f4a3190565beca808dd314623762415c3c1174620ac5d84837a7de4b9c41b86f525de05bc6ec53ef97462ec4b938b92a5cf34f4a808d2e9de73bcc6e94dff86a636025b5c4bb16d536fe1cc86cf2aa24fc43fe827924b1208e6cf88231a5d2efe9b98bbf1b7e31126a5d3731bfe352a8ebc36f23ad3e167c292e69bff20dc6ff53e982820b64147537ba6f6309a973cc5725ce35729e3d2e3296e123a8e0c4bb238112362c78954852f122c24683f908ae007a147d1c3239e075417882f505260a3c14b471b83ca45dc38d4a7b81c2037c6b249f993f220dc53d53bb9a7a20dc6ec537b9a5e20dc6d3537387921efa41ac5e710694d6e43f8b3ca1ff2a14a7c4379a3860de413c90fea68b1d949f79646a67f1dc499b8fdca5d7072c2b381d293ff1be44ff4d15a32e3452973c8371c514b5605a81d4a3eb0a048fa52d1817a01f44e8808103a140d61059034a59f13949f4964aa4e327bc36a526f81a6272a920c07d023d1fd62f387f4a4631d9c4f882d9056b0ad419652298c1a0e3c1d983d31076214c379871d0c1a0e3c2f383b307a65e3496e846110a202dc093917701d2079a910c3952bc53ba61ca93d10e7e3ba28fad1a9078a03cc0be8181289a01f49e151d98102007a8b8c4b528d543fe1d4935a8fb705243ed508f8d4a506a810c14d02a6007a3edc73f0fb53fbe3588fd49fbf17cc1ca83a92f2a076c09c80a90a6a1e848f84f859f0a208c5188d649f0b34543f98ccc9de733b44118d3c9d5316ac9a247c387060e041af961c88cf1a94233404b8f8e1f8402542af862a1e84157402382ee1f0c0114179868605e20ffc1fd03fe211a498c93111e10e5e19e839696772cec5c680db168531b63028765294a48c49fb4bd3877e4dca5e8c6f32e492f36302876529ba52925dbc6f513dd2eae302860917ad2dde78e840696db034ca0043718ee242b21a5c3430daa23e439188f5231a23cc422876725420dc41b7949d06960cba4e5c4530de6272a536c88d14d92dae351870e93531bd4b9244b18bbe114c25889a896bf177c0eb4a518dea114c25a8a508f2f08441ad91692ac21e5cbb94b3d8c06114c258980095274f4c272955694a3039ca0049ef91ea4634479884513dd26de3b28b9092ef17ac29a492580fa0aaa45dc9b7170d1cb61ce8f8487bb08448e48b3d07ba24b2000d64700011a6615282728d235c6cbde42ed96d610620ebc4e512ed038e19b82d91249004600880e315461a645e840e381c600445e881d717b2114c25a8a3116fe28cc5ec86f317260ef4a0080d327462f8c4ab8bb083af00440eb80e317a22d541768b7f0d220f0414091712df22ec43b38fdd0e5a22ea348cb930dea3f643488bb09463179c36780b92aa24f1ca5349f1872a52e2176c6cf05d9279e4df98111c0d1c4646696f885db179c17640e380222efc1c78bd90c121bccaee883a8023075c3da801101c51a463b3869081c7038c5db8b730d9e179caa880b9100621d4a538bb88bcb2d0497f8b4e81c717948f5942480035a0ca9993e1024e038c3b3800088cf1c4423391da936f465c5dc485b8a261024251477d8ece216a008c011176e2f34304838f0de620ec1a18baa802300440eb47259fba476480d877d2041144e2ba857909ea480cb3544b78f4209fa198c3a90f52586463c42f985fe31e202cc3a90dbe199c3d440118022016417c84c71fa1016600882f9096e0cc43518fd500b21a2491244b78c5e18a41d485ef0e02144c35880590d1e1a3431f868b0e4a464c9318f1f24e60e149648a430a560c5c91284b68e4b0ea44f1811d023609b41358083010e59b44df82a71412284c25b45138d463f5217cd221171108e6874912f087e3b2202cc3a90d56466c36f84648023004402c40278752009a02cc9b709ba3f42008c5ef279e0044313862f0752) (ReplayFast.packedGroup 6 0xef49ec4a5f8bba2c7a528c3bd0bba1bd493e4a3d89a253c2518c58b28a527a666d8cd50b161d942ec89e8945b162c9724a159af20ed46434a038bfe1bd4367921693ff1dc44cb8fdc931f17d44c749f9810e04924f4c4b327e527162c5940e931f1d34b0c84ef066648e2260c5fb0981054e4f4815313d2060c04281cc92d700cc96f496187925e5a4a7d4a32d8222a249ec76b274222648dc47c380764a8a3e0c5f1234d1e9604281c312d51d6e1d885e92f390dc633c83708d2b001c00181948cf319e459482388cf310dc22184451d5d171e032926d2a89157e7ab8f4303423922281cec91dca10c475c43719d5a3b1a1a8c0430805096e807901d08723fe2011c0052a610076011801d0dc60ea406291f104b50be64c0838307520f6a15bc2b7035206ac72a42b79ef2069476b401d80460ea415b801d04b60a041f580f3078a2a04adb88fb059657ac060807d0d2a08cc0358921129e0be42e3977a864f4ef49d1431b8182566a11bc98f2589007615b802307521efc00e82812d320f048db401d80461efc15b801d032e08dc193831b206e0d42193cc17064e30da1a8d5291a7a326c37a896086370c6ca948c17064f208c5fa431b9a7a377c64d86f50d4a0d440a18fd90abe010c5bb4237875208441ad89bf138a030418d82db046d0c6e1ad961d070645a211bc15d2c321d344df944500fa0b740418921046e51f215bc023056e0c6c14083eb150246a4907944e86370074193831b1b010c9e00e87bf056e0f040118281064e0ee4a808c5718be179c281920a864f374c61b85e724b25c8a15bc7bf003a0adc6cf8d2f1b020ef43b386f506361c046d389cb01a64e8c1b8431baa52309a15bc0230f7e00741d483270cf20adc1e1861327463f040f9967101d6061c065807d010e27fa15bc327056e4b9c60b42b786360e5415b95010ffa5ca462b431b9ba60c6c61b4679803a4cdc33c8d3d14b635ba33cd51d077a1ebc47988f5108a1f5c33c8de11c5a38dc4bd9231286919e652d8f370d46372231ece810eb5157e7b28f1b1ec5140e6b9940888cf174c8bc93fe88c74b242e9431ba31623c48e7972886230e2c41d417783a20c2c0e6401d80461efc0bb80c50dc647744c082ab07060074188807f86124e2200ec02313020a0c1c186e3018a0aac8ee8675075247c49b38a3f012e01fc00e832b023e000c91796010d62040c2e78cab2b06581499b87710092490c8a48ee1204e1f02188c02302ee260413c8bd917460e5430494b9176105de01187bf002205dca5e835d12320e041c183ab07861f0cab98701062245949cc83510ece5b243d6846306362fd2231c8f30faa1d9c1a286a508c650b485c87910a0635aa188c3a90d861e8418882a50e02119c50a8c1688c723d48c688f3108a280a1a8cdd3186e34f464d86f50d4a218c49e846320e63c6c83b417780460ea43df801102ee03042af835105020f04a6682a90442142631a920d2b7d0d462af802301520ea41a886790a1228b41dc96c90ece1eb447891cf0c1a0c6c352834528be1ccc3d485f30c7a34bc9e88d6a8c7b18341dc970d0f4914266e98c371a7a1fcc6ec435180460d84c0b8a3f07565b2428487670f5a23cc47a88450fae0d4462b8c5f184e305c3049435067a48c21a8d6c90e020d4431e8fea86a35b241a887a59b3e29446d34509986e14248c4455f804602f405483a90d860a8436f82a50f4a1e844fc91f5078253348a696f90e2e0cd416b80f1022e01f409a889b026245e40e686150abe593c7ee87671b023ba46ef49f993f228c433cd583266e19e2518ca15186e28b662f8bf5184e305c304970c942b5b244b0831a93f30d84045896584de520c13b494180d60742411cbb70da90cc62f9833086a31d9c19e83508a1323c48e78d811ba60e542f381da82ef008c1d487bf0022259401183a90f7e00442849367055a0d8413c81770e02119c60b8d3d1a5e18344f84467ad92119a284c7bf002205dcb648023075214246ae8c171aca34f4697860d077e25044f880d304f2047c153808b2d091426b648701142a119e4fc96c9231623d4463831b0a12119c780431b90460c6a50ac08b13ff136c09249f9986e49c45fa496585020f04a668c93054e5be40038a3d05c2483c4b2483fa44220fc4d349e9a9f2413c1ef49a58396259e04595c891870e4c13d89fe90d324ec92e43d39c660f4a41bc5e3151120ae5509612904f57d410348239902039c65b47c789164b8c49a4297840e0a5a025c141035e012c8d14679ab061c04b6483708c7b34bc19e8d3c8b77481491d863c8a1335749388dd289ff5f7c9a8431bad92320465884ff196d0af615e831b06a327a48354327867637fa118c27b04610c962cf89a485771834a5c428f942a1eba0bbd583267d008e011817704b71c04b648fd8846318244f8422b86b2082e3528f3682ef08a499f404b8b761fda011c04b26e633ec011820b297a05da105c04b19ba4dcc67d8c0504160f04b858cec8417012c0bbc22b1809012e025820b00464dcc62294bd182e1bd4a5e921e8097082c011804b02eb52f43df404b8416008c6a5835d009618347c285f5077e0e640ba91910e664eec3068d1f190208c464d417585ae213469e96791901012e011820b1a960d74082824501160e6499f870113f24eecb6483250ece4bbc73a95a51fba))) (q (ReplayFast.packedGroup 6 0x1d34b0c94bf062e553423fc12308fe047a407c39f1d02299a0f6c0f703da0e7c2dd853d078a185c1ed926b03221cc43db85f10e9a24bc8e247318b7614f430b892a835f0b8c03a936d073e16ec2fd853d05c601d41e28617144e203c19a94630fce17343db877102ce3a049ae808d0e9a586486b8a2f019252fc39891af279a5c841c285dd062e187409c926b115a01ac3fd82cf035e48141288a8e944f16ec29e86170b62390c6c193192015203e1718075073e203a466c385119916eebcb82e300ea0f1468d9699045245a48d485bb0ee23f74b0884d6942b494c90c44d5951e13545ac48fb8596483c9068693144d128607983c505020e9425080c52b6e23ea507c281074a547a4d2c28720712656277960a93132cec9d740fb9e8e397a028c05118cd01d600c8bb710110146bee8c008033202403f97970032185c07d80510f6e346c48c838313021dc47ee8b191329014603a8a0f0bba262468d8105235e38e453b805080eb283c4d2845d00ea1fcc5eb49a595122e0c4bd85dd2f0d03ee03f88092f2e00645078a1501f6177453d40fb86ba0e7c2ee80fb06060e642ee86010dea004c42692ef11e20b5c0b391cf27f6269250ac8090032285253dc9891a2528562ee91af2329283e2ee91950b42313200cc01911ff2c64404464991565f2217cc123024202041034019af2e192400c8809141e2d9453f82f90bba262447f8e2485f30d7417c835d0bba26248ca857f0dea462c4b992ef11e2133c0b391cf039e04e40ec839919fd283e30b87b7003219244048a7f0bba2d6c2cb80fb13122cba324c0191012035c50a85db0c9215fc8cb8a0f09de17c4009872d11e12946a2881d88c93176c30086490c39285606b8a7b14a228545c1d0d7170529ee5c580e714a228542bf80d700262e0c47884ef0e9a17748e79329027207641cc8a7b16f12e2e1dd860103ce204447b8012942b169450a4b83a32e283a5adc3bb2e6e53b4073927b30252b6e04291d895531be425f927e954300240e84019901201fc00c44b98bfa12e49444019909e0062544c98b179d297e2cb85a11c1928568cb8bda93e7465c6f449ef81ce036459a49a9824a04844b3c05d01252586090942702491f8e478940a81bf1b341cd89a880a317741dd8601053a53b430e805101be22ac8bd91ad0fc523fe2cb9194909f12fc2678c4890131774094807f12c230222cac5810b2a354a33dc08b28f904a6427812906ba0e7c33d85db00fe27bc3008d1b11fe055c4b3891907020eac187831313fe085c399904f0b564b440e7936702ce1b0c40481e492cf0d740ab839f123227fc1c085ab12ce467247fc60106ba0e7c48c8381073a50fc47f88f128e234e24eec9dd294527be2ed8c0b15b653fa4f4caa915b653d23f8c0510fe20762094c67b0f2a04a233dc84f00fe5e5c1ae867b0c0227a469f89ff291e1d9c47b92f11102059c421965d1ad927a64f489ff0b2e29fc2ee94071ac127a62ee8919075653fcaa4927c8cf730644f4867b182a1774a5188a922de4d2233dca7f1826175c33d49e99832162c2cb8c1514fe304a4b0d4071a51213e03f884f168624162ee9354909f213c2d285dd1f2d213e2ee85a50cf753fc605407f92c2213c03f867b1a46560c69687650b1634a437984bf0bba4fca33dce890cf523f647e84bf1a6e31f4a4783452e2523f60d6954927e519ee698948f11ee22042ee8d45163e350203fc5dd109e346c03f8d29097e2e0c9428d2080ff2414bcb86170f6e0f0c8b4807f171a2d6c25f86a50f7a2e1203fc3c30c2e01fc4f485dd0cf623f24f4ca8913fd19ee2d285dd0bfe187445591cf0cf653fc69c490581ae262c5c58b910bb213242c587650a924fca47ec8fd198121de3209590909f309c43b9583154217fc482884f302e17744f486f9281623d425f88c72512162c8ed8c8c93d332246bd86f513de004a427d58313e61be44f4940b11ea463437c83bd1406213c6d08a5f142927ce1de8cd714063662482caa1184e21dc1de95831a360f0c30b89f30742605c06283db066a1edc96b91dd2f4a1ccc04b9369023e049491780d3095e11444828da50b164d124f9caa11a36309c43b89f30bfe560ca0588f5231a12fc2ee9289173a162c66d4b9d8786185c77580d30fce05f40c08207271206f408f49f399ae004c47888f522f646346bd91ad13e636a46448a5f874628ea43bcaa10bfe21dc06b898b173a4f945d08b9f0bb2305a43bc3bd0bfe309c5508d1b14be0e841e183db0c2e0314622940b0df223dc3db92d723ba5e9404b811f024a034c257940110ee46bc9a584510c2649a2622c3bd23422e7a52fcc4514be315a622c5ff2746034c622940b0df223d447b918d097e3bac43b85a516dd315e1de8b9f1b4a1bd42ee8e60988b335c37a86d0984f2a844b085dd002623dc4408d87163e361260bc58b251113562ee84d485c31cbc1704c05a9e6361a5fac2952f7922e61d2835f1c0d135626a88b8977f53d46884b77899e5f12550caa11d125e5a5b5cb6b193120c63b28830893b1774272858116ee12725dbc5dd14592dde249854e930f17744c34877910221dc8b5861896d712fc8ed4b29868e523203fd1dd0dc601fcbd24aa194be2a8258fc5fd09725012550c961237a2ee41e191690dea004c5b389ef17592a26309898f274605640a883de94f7) (q (ReplayFast.packedGroup 6 0x560c06880e315b22c5c97f8b2e88c3038c23085ff096638c42c58bbe89671774a7983d51a3222a48b793a119d1127667b94f31bf51186068823085a7162c5364231a8960c0a071c0d101c617fc55c8231011a560c5788c0519a108c6046823105a6336ca798da485a717fc046858129ea335c24e8cce84632edc18140e381a2175c0718149069a1182071c3b3071e175c04680e322ba131466740e3871e02342628aee81a313f403f80d101c6560c1698ddd1a3238c41188d6885a703442ee82d3096612e2169c0d109fa038c2ee8a2d0b29038e03f80e305a61f8c6a342d380fe0b4c19b864885a717fca7b83ab0702060ca7c85dd08c2268c09c857f299e0b4c0e640e380fe038c4618d4681c718ec6ee8d1901c635a231dc63b0c9333a469c89011ba918ee9d0915f102513f6068808d268e07b407985ff0bba2e0c27e8123023e12bc054861f246a028227ecd7d1b4636ac4e28d9a81a3034403f83e3ac26473c32442d3810a0f7a068c5d703da03cc2ff80d117060b4c1f181232c2612bca7740d1a35205f40c093470bfe03cc0f685d7011a2d6c068863b09fa1d04b0991cf10a622ac409932d1bad1d060468cdb288e369231dc5d709fa36746e881491c3513f62eb97b71156473cbad811e8967162c27e84b31a2211bc6b044b38bf612cc30c88a9115645bc43c848089fb17ec0f680f3024612bc30c88a9115645bc43c93a10902375225cc58b1c4a13f46ac84b91c1913f62fd81ed01e6373c09193a1095e5a9a1f1d583011a36746d28d7f0b2e503a169c5ff0b020b4c1f184fd0992052425f8d57077a23b227ec5810c750f8e0f680f30246047c25780a90c3248d49e842d389ca16042ff808d00fe07b48d480f302ce048c2578619115624f4a828d7b08a635e2068c2d30bfe03440468741144a2a4c1f184fd0966201467a43e3811a1d045498a4f19ea33e41f18cc2949f28949e987fd22de0ce452788059b7220146a24a4f8df2293a549cdf31b6e33cc1188d4289fb17fc30c8c151156350c6048cc281a302343a093471bee33e46fe80b927a612cc22987fd1006473c44488751156034427e86188e8301fc9a38d8a85a72fc40468bcf029213942c085fb152630543a08df319ea0b4c9e94741811a1d045e74c158c324a244558df319ea30268e793d29527350c6618a931a892fc60468bcf0bf646a40b3893d1b6e36e45498ce0979f17ec6c3849d1ae90f8e1f18908976f17ec577849d15ed29b625f86f327e5275e68993df1bad1d06a058a6d11e118ee30c8a6d115516565c18b9d0b2a35b46b095831ad2332437991ad28aa237a2cacb9d170601fc0a495830bfe165403f863b1ae2275c6b1463b80fe13943a0863b1acd2e765c19583074628ec5ce8d391ad235842c584bf03592e762cb8b8b932e23f23f1cdfb17161f8a461ccf71bf6380c4618dba8c7712fc31d4b8b99ee4f7c6dd4b8383da46a4079818102fa2d6e103811e96b3168c2c48bbc967737a432a8db4951f1a54bc7925b019d2a0e3b3879094f747e49fa449d8ece4e8444c849c85f302fc17c80f1040e528400f41298de6218a046c5dd05c6023400c8a2d025129de1dc89ca82eb45dc0f381ff0fe10236046861702e929a661c93a118d529460e981cb0afe4ff24c2c9851a3928d626497e4944f501c5974a19a80e5a0c074953293770e3c96e49a58a2a0cca0f6d1a9030205f407983c5010a022c0f6498f81e6048c08f820709b525b6a25888a811b5e5c0468d1b05c601d45b2969907820e9414091b6925f3f747c4854d1ff924ae5a985891695249ea038b788fd3176c1ce8a508bcb133c30f45b7a6a61eba23fc5e516910236046898b01ae0946250877126be2eba046c6170f7e185c04691af08fd023617180751a365a649b683c10b6e17c430b84ef011a15fcba686b1143209443db96190e9a1fa429882fb146a11ec1618122817f0a1c0768457017e029a2ddc123024a03c410345618942135a23fc5b51fa5023617180750c2e02349b687be811b0b8c03a86170b6e346c04687bf0f6e0e7c1e096992c3228bc3588561257e1fa40ac82fb050e007c078847f146a09442ff9565115245dc8b788bf0b751fa63a696190be21fa491c83f926c211ecba4812511f71dd40494561ac324bd49b78561249a03c423f45618e9a13bc4c78561265116de9a585b6919b0e64be5480fa67a048a128d29f27560942311c6230df51cc625080448b7750845f845b78c2e16dc7e9423382b20864ba44071810608cc03845b1a72622aa27fd75512da409c5348a8289bf1a6c99841f7885e445a085c0370215062607983c52b4206240c381f7040e269226ac6f31bf5128629e944a83db512494b41af873217740ec40f7a47a23ec167408d8c2e1efc04682e326da01d2046c6170f6e185c3df81af05c601d40f680f309be262c9f285bb0a7a1dc42508fdd2c3202347c4854d05da3ff2046c2e300ea07b407b80f501e6034c0d7898b0b7614f41e28927101e023426a84ff05860942250c6170b6226ea0f6c6170f7e0e7c3db81af0b7614f41718075078a1f9c46688852c8a1cc4b0c97df273a4f520d7c6170f7e0b8c03a8617035e07b41e287310be24afc100815907f207cc2e692330f6d07b63f381af85c601d40f6839f0b7614f41718075078a185c0d7916909421edc74088cd0e62) (ReplayFast.packedGroup 6 0x47022cbc6050dc1041e001810680e303c4038458781ae2a22275c35f0cf512ce2f18586893b1814a6f44618afe19e2227d3e500210f969a596a084671d3c11943d78182283a03ac2e300e90066171801885df04d41704299832e262a123c53d251d06be1d28e06820f001c1f240d58de60f5a01ed1f500fd006e0d7803d00361774a428d0909925eb43b38ce680af17744ee401b8036118402b803d17f61774259918319fd006e23082470be2015c01e849d01aa011427785ab003617742ff85a10c3a22a445591770e5a0a6206ac08d007a1774275941f099e180430f88ab239e5e5409e8147014222bc463886d115245dc1ca85a10d460efcbd698132a660bbc0ff867d0ebe1bc408380d5089e196c45044ebaf2e1184267861709c2091c1d18a2f093a015c01e8bff180616ac2d086a3225e2064969449d80ae00f42678939115245bc4f087d317fd0a6656f82991a2d126ea9e84ea88c306bc2ee803d08c2501c67f44618bba06bc30084cf0c3e22ac8e788a9020a00f4046941f072a5e540508147027a0bbe4b9849c835f00f402b8bfb0bba2ffc58f88a922de523c5fc406fafba11840934067a2ce363a01ec06f00ce00f4300849b0bba17f2033c03d0c0228f4033406f80de022cbcb8361007a185c9c483ab0bba0e640d78a510afe04e4285406f80de2d92174c11b267901bebcb803d048e02341d185f30d6252b42ee839900de486c32285dd0c021684285861d115a1f543518fbb05d20bba037c10500ce1774a038d8e80cf1684093403d807a015c03384cf00de17744e785ff29f62ddc55e406faf2e015c01e80670bae133c1d185a10c4222a48b785ff290253344f440678dce2ac201ec5d701165e5c1b08245048e015c04686170f6e4e241d183c100de019c01e92e30bba13f44f1857f146a165a2ebc6170f6e023402b9797048e1ac42eb83a30be652b4b838beb17da1d9c1dc85dd0b42556a2ebd61117d1019e045827704de1a3c9288067023e1aac517978e8b6317fc26783e9276500f604583a3145e088c0028003007a5492123c24700ae16c460085dd283916c612385b107c618040468843115245bca478cce89a30e5426845b180ae091c04683e317ed092e71a921d1b45091e02b82470496175c2d88057048e092c2eb85dd144d175e2eb8ab68c0f1bcc59745d7a9e6316a2e7c6f51821165e5f79195299a303a125c597048e092c046805707c6173a268c5d70292142a125c6070bae13441254607848e015c046812707c62aaa2fed4071635173e5798c1f0b63180424d45959542074a27ecc471632303217bc8ff1b19091ebcb82f70b2a16c4123808d0dda15fc2d094d31c3a57a4a598139298209fc65086b0848f16c42e7859505ee5e5c123836107461804046860714be17d4a5684fd0b423714b938d5089fb17743008105056602d4b83861f099e329a123d797074645342e785b10c0213f417b857f011a0efc0d7808b048e181c2fa8a5e835f17743008a5103a204e40b39309035d091e2bf93350d6252b412385a1194d173e17b80570b62168462545b18b2e0bda27ec2f70b1613f22cac2f700ae02342cb8c230bba501c6d1446188c2237a2c0d4b317e5142e30085b10c390bde17b8b6488ab4964ab442f78b02023402b97970bba142ca0a83a30e7e27240a482f708aa30c217bc8a9115645bc8e1801305ee302ca668bea8a17306c3b3850a8b030414093450b94da308200dc08d17ee301c00d8bfe89fb165c2d08e18898b522c42844b9897e335a259d40715ad12964f98d4089430ef49eb41278c02177430e9195016b22a48bb96831156473c2ee8399035e5e4405a8127093b45dc1df81ff143111bea038d8688c345dc8b78f9d2d0511562fe850a84fb605405041fda5c2058a0f6c5f10ba6115c3e04057af2e015c2509583099506ee2d584ef0c26060c2ba92fb0d2e49a422a802f2f4e2a1419995a106f63d9a071c6f3146103462c5945881730cf43b4848c80af06ec06883390c2e015c05c81ed1ba233ac69d83bd140502e602b81bb08c217742fd80b90eca162c0fe846f01c507f65368d3681731d942c58a6d1b99015e0dd80d10672255c2ee85ff07722384230807f05b21274259833d0ece523c4f883e711e223cc47a88f702ce473c42287d711021f9c19680d300ae02e466589091a2502e60fe8395017209f413d81dd12c6358c4338b1f256e1292259cd0d2d2e356a24eccf92d2e3522230c61703d90f9e19e82d9122d07b68d4817d030207b44c743398b5612720ddcb6508c2023406881bb00fe185c1f385ff077a1efcac183a312f628ec19c88f111ea231c4eb8b6b27be5c3463b43e7811a03440dd870100fe185c29e87710f7e0e8c51d823b07ce17742fd87650b160fa45368dc287cf17749d088f127be1dac37a905b044e31d42c585fb097e1bdc1f34461811a03440dd807f0c2e1c0423087bf2b060e8c4bd8ccb145e28ec63f821d20691186068808d0376185c29e87bf074628ec2ee84611a6e5f4c1694461811a03440dd85dd0ed6162c47e41bb8be2294c8d480f303da02fc23085cf030205f410181bb040e0fe402393c3278d127627790fe88c3294c8d480bf0b9a06040be87c087ab1bcc93d40e399ce500c67240d188c2560c07180d1093a1774046895919b234441ea88b50e46204c67440d188c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c669407f80de169403f85dd1a36041400d8127283d01fe2ee94071a36015c00d801303ae36a2037cd1b0002006c5a28d1b0002006c2ee81ac80a3006c2ee805100de27f460e406f8bba006c65f846e80a3006c68d80010bba0bdc5cc401b81ae177468d8057027a15fc009806f0b1a168ca848141239e57a44558733003617c402884ef0a6a14c402181890bfe187c3f4884e80a354248e788ab0bba455c709401b81ae01bc09e8d1b2d9a54248e788ab00fe3e4c40388eb285e1b0c0a080570036004c276822909921fa4028407faa12473c455858d2d9a177422a406f81ae177468d8057003604f42bf80b50be201bc277872d1156136c2ff85e480df015c0008013098201bc2c484cf16ee242c44b8b7d0d8613245ac406f800204140098bc7028e24ac03f806f176a5a045ba40b581ae5b3468d800117aa00042ff85dd00ae004c25f88911126242c5bd80b51775035e68d801b027a16942ee8001002617fc5e584cf0c3e22a45ed916f280e195406b40b58d86132200dc13d0b4a04f468d80570bba004c0eb800107ce08a42ff801b27061774000810500260acc05a94070a7e187a00dc92700350f9e68d8001235e04f20a3c58d01a1035e0008b4701ae08a45d7413d8bba17fc30e88ab239e542445788c711520e5409e8d1b0002004c0a383b905b249f442386ef04f20fac2a54147968e08a4128413d9a3604143008013056617741ca84d10a1618740a3813d115222ac07083e68a9700045a78b4b0de6125a070d16f22ee0efca99968323124f840ff80e08993031491644a1ad5e2cba193c65716ad0bde4498b9e80ff192c5e540138bfe01fc009418186a65902009c0130b0e17745c6904b097e60645c241078de63512009c0130bfe01fe2a5957b00fd004e4c381810b0e0bdc25085ff002623c447b91cf110217742a5805700fe187c30e84af0afe5e5409c8107064e46ba250c3bd0bba2a7437c942b24fd0bde2a5807f0b0e1c0400988f711020b8c0af84a10dea40447ae84bf05ed128625784c88303152c03f84a10bfe0602250c587177217742508bb48b0f000468d454b9a3600042a585871012606c5a14587a37a152c68d83bd000217745548b4e8a97152c40486012af6152c68d80011209152e68d854b0bba0eec9ec454ba32e177400089730a7f133c5e14511ae822aba27ecb0f301a2c12276c5dd22ae37ea227cabd089e30621f1cc6907c5136e2ed800122ae2f0a264d34b0c41006e00d8b40893f023466d88911b49120625f8da888ab455c718444f81ba036463043e9af06598a1f3d1cf01410f8e4f78aec85ef05040a48bd480970d4c02542d382824ac20f7d25f1cb201a40f7429d8a7e212214cd03d24be0a46034811e84fb170c251423b8dc64dd2068c00101ae02342ee80d1173d035e14880d683af031437183a923e1035e2c585dd00021d9406b8a6d17b5035e02b80010eca29b45d683e71322059c39991a923ba2e344628b7880eb22ec5a4405780ea000406b829900ae161c2ec83bf099255643b38bae80af015c03a41ada80e2e7a0c0c38b0f3101d6000829900ea2d3406b8b530bf655fc45588a910f245bc26485d903ad01d6bcb81ad00020a6403a81812f2d075e2408b4e835b185c3db8001235203cc1e080d70c2e06b48da41818002177414c844f01ae075c0c0858717ae242406987e702ce0f9c5d741818bba06020ebc0d705322e445c689b705a506b614087108303162c1de80d70532130430c88a922de4a242db407580ea01fc5a240e5a2f6473c1ce942f03ba1b0c0549366807b005430a402f8306073200cd26f29f1000600d86170002006414091f5005e1edc4c085dd007a1c0caae403da3fe30b4623876709925562017c001003600648fa82810bba00bca03803d130213b43be8de8807b177401e877d0ece4b6cbd6403d8bba501c6e084c9077e47b4aac402f8bba30ec4498c48803317fc00d80010bba00bca0b894f00320394a038181093e26046c7803d1b8506062ee82f70302523c3b388f12f5a504c8e784af01a609f20c0cd3316323702072d4170bba253c00c85ff003613f460f8c2d01ca260401ec27913e100be2ff801b2f2e0e8400085dd0c2e00f4ac18a3b03021c044af87710f6e08ec35880ef24be1a740d680c525ae3d9c4c086db055609e4017867713e22e749178dc51b8e0ef422881d6835b185c38184db2272450435285608003000430b97970f6e006c1408981078252f42ff91f50bba185c2d0829d099e06b430c8c2f183622ac44685110bfa30ca14ec5ff0bba1152074c5f30a6a3c7c2984001af2e065c08285a101d20f8c2ff85dd077e0a74a76861d115222ac8e7800087c716842ee85b081d316842ff801b07421774ac18a3b07d216845c54001800246544044001a2de4f848c491770bfe17741ca83e301425e540ff8099005204f400080e181c203a2072c0e5183d13b66e587051b69127ea0b85dd129e006424f8c1f1012465c6c7449fa82e17744a780e5093e1e8c50d849a893f35548cb8e1681cb31443d18c2c81c3127c07280e111121f442a5872109d906061d083c307b61f9c0c0817d037a4902288c14907e2144230ac35f20424c322fec28113020f041d094cd297a17cc19887a12df21c5c17780ed01e245e405d96d10c290a5e2f88296864b0d4c19245d78c06) (ReplayFast.packedGroup 6 0x12c4a3580b7015a1b14364920b0de6182447888f510921c743eb84e709d2128c206840f13391e968d585010ff9175e06993cf0c22077c1d982392d5e1bcc47888f511f2470c3eb87230f4a357c2f78d4d0976175ca008d5b08a2174c69a84ef258a356400885ad02a61f6c69347b3a35600423d2c1df04725abc47c872311ea1f5c37980d3279e1ecc6ad85d71a991e663d288f122f6603447c872307221e643d947a58766482c3d247b3a79e34d496280110b5a0ce40a98d591ca2349a3d2d3cf07221e94a18972b11be4f7469b47a583be0ecc11c834b1b99079636581e48f474fb49d0479b8d463cda3bfc76707721ce459493c923ae234a2cac1170b2909f63b2827c8ebf1cec39c8cd88e2759344a0930e85371c4c1ba829a8e9f45f4a1741ab8c6a5a220d4cfaf2186066c7bb41a59246395c0d28f4281f71d3c07d81ab0352391a3a7ce5b1f42069c7a24623a4ae188a3a0d37917fa1b3462c4645a8d21ed432286cf0b411cb63668ac88e4314fc33c8a5b0bc91c467f48e73034a3d6a0f3c765251507961ce9431092a56ec46f802922ee07fc0f292cd03cd011e03e801f0556206c023470586fa5992381c1bd0f490a5e20c923d2fa9007626c82968003000400e401180020042378c001128d193e000864e8dcf0004a3f46e1800232aa36dc0012b95104600084108cfb00045aa467b80022dfa33cc0011619196e0008aea8caf00045c9464b800238ba324c0011c5119160008b2a8c7700046c046218002374a30fc0011b9118760008de48c33000459b46178002319230ac00117bd18060008e048bff000462745fd800230da2fdc001157517e60008df88be300046f745e580022bf22eec0011745176e0008db28bb300045f145b180022ec22d2c00117cd168e0008bc88b43000456e458d800233b22c5c00116d116260008ac68b0f000471d454f800237622a5c001166514fe0008aa28a17000459f44ed8002359226dc00117b113460008c5e899f00046d344c98002388a262c0011c2913060008b20897f00046ca44b980023412190c39906410cfe1df860d0d5e23c440593e103ca1d7419f449f8fba484224cd5532335125e0ab874d0a6909f6379840b0b1e12ec13e44818e9a03a2237cf6f08c33ddc2138f7288bf3f744f182f31e923d447a98ffb1eae0fd47a544558136045cb63444d85025bdc8f843eb8ece1a8cb8843e7800a000c1eb8102871b102c25d911087170efc379876504fb180c3d988f311ea217c3eb827d0a9d0dc605880b318e50c7e1bd9364847b000411e43118002130cb5242f780024cfa159c695080108e66ab93cf18a508a6045811d2d51075eb23920b03674e8469b41898bda113209fd437023d04ee000813f027600746d796bf1c7904ee09f818902764f3c0d9834d1206038c0bc41b3920606ca0c4c13f02760ecc0c4834d03ae038c62e41d7869a1df40718dd683134bfc6d2413f80024cfcb61813f0ee24f3c158925f031104feb61813b027e0e3442c8343183504fe1d884c52be104ee3dc813b027e000400e81d7289630943be8d7e83af0ecc15891f524be1dc40c481b39afe0d2c69641898e020ecc3b2945711e61f540c486f32256102c6bb834b1a4906266c78d7b028f0d0c246413f827e000400e81890b5e51ec1c5834d2d86075c30681b3056604140a341d7869a0e2c8f48c5c835b01f40924189869a5b0c0c481ac836725ec41d4189ad8606220d6c8371c3106261a68105031206b44bd86f30dea075c9148e26835b18341a6831083131a8c1a68c6312e24fb44d341478efa48a46e8413f800200748fa96c3027e17bc4bd81790976051a0bcc3b31bae0d2c6b141478d460d341d9838b241623c447a88c708be1c3c69d86c305b20de209fc3b31b8e0d2c6a9413d81163b8a09dc13b19b60ecc3b2860528ae23cc42f813d19b213942c2854f19ae102c669413d80020ecca2b88f50fae00742f785af19ae1bcc09e8cd509b24b0c5fb8179199d04f666b8b3d19a504ee09e813f105604ea09fc001003a13642d797d90bf20e2c1a696c323c2344a09ec001003a04f49e796c3076633ac1a58cca827b0ecc09e8c030eca515c1a688f30faa12345fd413d820a04f41a696c31a261fcc914413dad86343209dd6c31a31049e0938c230e7230a2093c73b215d041e07991c70efe434c3c0915081e71ccc453877f22921e1c86a40e3a41623e439187ba81c30dc423080e1047210ec87940e1888e5d8206bc0d7197a1cec64540d78e721cfc64840d19bd235042a88de6816b1844487408dacde1e6a03fc27b13c9015e9d4978480a303746fd401b80d201b43f340138dea041a000c08d0026346c0289797146608a4000801b093e00041ce801b1a36014400997970452177402b814709321b0c36684c90169000668d8051002608a42ee801b000236c424080e31b5100060098d1b00a25e5c8d48167045201fc07985dd00ae000400d81d70746453419a80b5073203448ab88ab115a473c3fd81db0152047c03991af0365034600d8da528ea35ea05accd70972038c66d407f80a2346c000801b002603441148ba080df1b0c36684c917ed014600d80510bba30843799157115e231c24b8c1e80a301bc028801300fe5a042ff831f073a177468d81050036004c15987e928a204fc09d90d101c222a446f861d2fba)) (q (ReplayFast.packedGroup 6 0x11740c482070afe159409288d1006e02dc37b8147244e2d8c6538c95081a32b205bc6b1016e1a94ae1904920e642042118410816f2d9c6528c97068e0faa016c1dd25da4f3c38086b1219e03ac06987b52f7e0064016862b0aca4bf422d86b90c6e0ffc0d886a321425b5496c84c7097603ac102958305ca00dc05b875511de0a4c68441b18e021ac44af922704f900b6ac1801101d608140c387010d6203bc06981b105ca14ec01b802d0dd6197c1d08c350ce25d247e0402d8e020aacb2985a712be00b20d8c12500fa06c20eed3cf07863e4486780eb040a560c35887b52f7e184426c8119023618b4317804f03ba08641ed8107073e1bb210cc1dd00221c0435880d307b20d9c11c845b0ba613d42b5869d0056086473c827d0b4e13fc73e965284fb328c64a8a77194908e638086370c7e0ffc18c84ff12be00b410b8c34805b1bacb29859f1c1a00b468041dd8ada28142e941b18362075e1de89cb281623c447a917b231a3bac68593f51a1d06c60d8859f0dea426a0d9c03f024906c665a8d11151638d20a3c6f70976492a05bc3a106364e5c15540ad9cfa2a1a016c6cf2151006605b802d0032013e2f590cf01d603bc30892ed09de13642e9845b1402191c31f876f1485006605b93cf0e021ed4bdf801909b202b4027897b03ad013e3b2833723aa355447885e922f646b4a179167198a1b0c0278d24815b359c6b185e9028e46b4a179167198e1b0c694804f818a1e5c9b386510249006605b83c303de1ed486780d32f7e00649e781df0022013c05682391ac650c40a3c8df22de06ca056c0ad1ab625eca1884b508a61824a3040ad8e02164c30180ad1a9a257c36584b5073a45b445240ad88161bcc19b862f2235013e6b38d551ae21d941c68d5e805b051c9e780b7219e034c13e802d0032004402780ad0de6182469a925527e9051e9e780b7219e034c13e802d003200440278d39015b02b453b8d58815b1824a11404f803200b4008827d279e35842cf804e805b00649e780ad005a06c40a38143171906c6056802d00324f3c0a18b84828f02b49fc827c815b062426c80b7279e1c04bdf8d61015a1bcc6b485671a7235443b38146805b06242bf827d00324f3c0168b8d009f4fd439c88e50faa2ca469b402d84fa00649e7802d27ea237c8b78655170900b6379827d073a17840c4857f016e433c06997bf02ce4fd439c88df11ca23a443c87fb111e456c259850f293207742e185bf095212b425d8341068e24440d8804f00590d069e78d3284fb02dc3da90cf01a65efc0b38019279e35b45ca8d6702861c0405686f30b3e35c469f834714ee19543b38d5f11e606243fd87d50ace15940d887911aaa10d489540ad84fa02dc3da97bf02ce4f3c056827d016e103cbdf427d816e1ed430290cf01a600649e78d611ada0e74379827d2522356213ec53d0b66062205bc019068202dc9e783b308d62e445c6827d171111ae1d9835708d65abc47c87232ac511ae6b1879b1a9d0d069e78d41016e35243b283411a8635141c6c6f326b647521a0d3cf1a8202dc6a484d90e02004c6a2838d04fa0eac0f743378de61c0472c838c816f006405b846b279e0d046a385a91a82169c19b4341803202dc1a0846ba79e00442358b8e86834f3c246857f0b5234e46b08d5106825abc3b386a32d7112369e783b30312123469c8d371a6a13bc30489cb0f32034c41a8d3f1e0a1204690448d83120ecc9e781df258a2144429916f239e19546b082390d5e20d44b78d670a0e34a205bc019279e02dc2468011170a06242bf8b890d460d0c3b3879111a645bc32a8b8c891b02dc9e783b3091a0d04026448d8f4a34da207c1670eca127444c91d4816f00649e78b870c2234c405b81f101a6351453b86551a8623cc0c487d50afe35041a3876712a910361a3877e816f4f3c6988019170e167c3b380b71a920cdc31785671a8235143808013028d0cde9e78d310ece1c04009914b1a82127c3519144816f13942cb4019a79e1c0405b82b1003217b426c94d524be0cdc69b8d4f1ac64e843b588f111e645ec3ea93f5091a359c1a187b51a890cde3b886f303ae13941c68d330ed6178c8a084932255075e3b88d53132e051e25d9140803300649e781df0472051c6ad958329f2175c6a141478de64f3c69a80b72c9623cc42f93e31a99006605b93cf0bbe006469b84b50c12114c0a38d3b09ca075c512896883af34ecbdf87b502ce2f3469f4147ab0653e451280d3135d00669e780b7003210346a281471ac616b40a98d29066e0b646a786a3107d051e9e78019016e10346a283b90ed6075c47987d5028e353a206d7bf2b061ed40b38d63015b2f346b34019877202b400c926f219d02b622986090de60ee405b85df1396034ca7c92cf016e4f3c0568d5280331bcc1dc80b7279e103400c8d48881b114c30485df259d02de9e780b7081a35849e780b7081a34e41dc827d1ad216b4a7c818901a6272c6ac440d85624f3c2d7833924be1dc42068d371a765f4c945440d8d461c0414e8d630ece163c8a486b101161e8c24680b9066a4674694429d8d461d9c379912b2296453c219813d827a1ac205bc2b1279e18446998d5107721d9c4d585af067213643b88d531a9a1c0492f895f1a9e44ac30294570bce452c229829d11e102b61c784c707e2114c2f3850110e2) (q (ReplayFast.packedGroup 6 0xf642978f07248e14c2297d2ed0ee23f6c29783f712ca1ac4083412d87821e2409680f10eea047a096c78907824f3c3cc8011249a04b4284864726460492323d3cf0c5e18a4174876b0d620d44a2183f389fe09c2096c78907821e649e7924d0f6a1bac09680870082049431786290ed6510c3b88fdd056f24d40a5c765133104b69b685eb0f120f043cc879b01da1ed4a1b812f025a049431786290ba6116c32386370ea61d0a096c5eb0f120f043cc879b286e04b49b693cf249a00443da86eb02364bb41c3877107b2088c16682650296149c15b414b829610347c1427187e63e0a111d3a7241a206411182708f370f0416582d1252e048408f823526da18a404386fb02b604bca854799829e0554a1b93c3252d1e261e087b5279e00ecbc780cf002a03b4a81929726da056c1b085af01160744906920f151e1d4c31e477f8ee21c923b5c69b24b91d7e165826102451d5601c88fa88b3116421c842d1f49103620694911ba11d0e1a885308e3b057c0c947158b2a048a37bc7651b611b760a081431b591b5e35194c88da3428438490a28ce317bc000466dabf2467a328c65118f632ca328c6cd0d9631ca31ec5c31e9d177e34093328baf383c3678d068b8724fc02191808b7f2c7470696e31c3916661ff8e7d1c3d165e2cb8599227a108c8814599885a109c8784597a22a439421c912488c342cc85d84291d4106a60d484611ede066c7d34461884e10e4230819b1f5516162d48a432e2a510a2afc7670c3d150e1ee89bf0a15150636e86d68a7714ec85990b5088642da29dc53b218210e4866453b887a10dc861429b8536236210bc3a50636085c33682a688bf1664a1741e5873a117c0f2450f8d4a5fcc4c642af86d20aba283c6f523164bbc8b9888711e1079630685e70d960e745e881e48a071bd45c6450189d210b476944e9896607dc221842b1d7907de223844503ed12ce2818ee5089210cc88644b190c204b495f974a895b17249b544a986ae290224dd2ed0809124e97b91dc891b15042a18fb2866f0cdc51487cd304911ae7c78e7303323d6a22fc60d2e5511667d78fad08463ea2208c7710ac23f72207cfc51f023f247e1843907e51036a48816f18a90fae2af83eb0332069c7c543eb9cde067472b43af8bc240b21c6c67308c90d2e37a86f31aad0d066aa87f31c2d0cde51483370876108c75e43379d5e10bc86e42e587be4a3215bc52f020d0ac62f49724853b51e420091991ecd0a4e2e592b4851b28aca6a40a7850602f405384591c11079e140811d023647c4153844d03cd09f60408085023a046c5118ada84bf167c206424b936600420c5c4ef03164bd49268a130a6618dc2014239a3ee126a0f3c2cf0516097a0bcc58509ca287a0a3d4d7060504f60eb82390b5a013c0f380190ee20ac49e78701028e497c37a824b02f2591c47a88c70e2a1d94895914f085e04f2125c4bb2d5e31c48a94239809e00b400c81470dea4f3c380909b056208e492f93cf0e02428c358808b210a10cc74b4243adfa090c83f84492101090e2198435212d079e016823904860ac40168019279e013c37a8701028e497c0f385af0ee220c48a7912b0d6249cc045910708523b8a121c2b1005a00649e7804f0bda1364a6a86f50e02051c92f877104961ac404582430ee212ec05b912b085e3b8a125c7711062453a121c831228108e62d6815283cf4f3c380802d00321bd4158925f009e1dc40f38dfd0eca163c8a541e78ee2079c3b8829d1b79013e02781d684331e243184153a79e0ac4a7c818302a643fc075824309ee007c56d802f03a201041b193e72702127c2bc41dda95246b20ebc0010f6d06c66f894311bcd05861d7834a828f1a8c027d3cf244500b600c90cf07861ed4069802d22d206c4351804f2b06605c0a3404fa79e1c040d886a3078600b48b48245219e03ac07780d30f6a5efc00c8611009e045c08d808702c2257c0eb820507be13ec2f58131028e284414683a12bee0f6c22d93c5055611d40ee9357103a41da0eecfb9103a43b2027d3cf03621a8c1e1802d22d21ed4bdf804f0c7a07740ebc6ed0e02257c4a581d683bb5efc86780ef009e064409881b10d460f0c016916901d6034c3da80190c2217ac0a38a11074251b4524404fa79e1c040d886a3078600b48b487b50032013c4a586ed02be1bd40ebc2f31efd06c61e1802d22d2433c07580ef2f7e06c4ac18187040a021c027815f03ae01f4109804713f1075e0d89583078600b48b4804f02be433c0758205010e4f3c3808019077a1bd406987b52f7e07743ae85670f5a062447988f50022075c3ea918d056e1e34775875f1a2d077637a86ed1fba1d9c0ee8eeb0da242ac41985b90c121ffc8bd824a83bb2dc46748ccf19de0d4c48841b1a79e1c0400c86f5005a433c06987b50ee207740d890ac83bb4f3c38083c322d2433c07580ef0f6a5efc1d0981707b655dcafb81dd04da407a0eec63d1d0207bc3b893cf0e02184480f88b704d248eca36845b142217ac315840108bd06c61de87650ece266405b87431bc5051e1de8147281623d48c68eeb1a06341cb1c8cd2828f385c70996391b1d00b601693cf0e021ac400c87710dea3ef480f86a30d4a32a205bc76511a900b60ee92ed279e0f0c7c890cf01d60814bdf81872b061c0435880ef02ce1ed400c8105005a) (ReplayFast.packedGroup 6 0x49d41b0800902be0314015803b0c720044140838705de5bbc007813103160fac313862b137900ae93a801d06c2031400880c100124db40af828107424f3c1e082a904ce097416682cb0d7a03c4a1b8387249e04d4015403b80224f3c37297e10d7222148aa811705de00ae4d883ea803b0a041e0801d297a00ac01d933c80570074a5e83c10502142493a83a100124f3c01580f1142e0e1c177806101ee0734098971514ae065207bc89b06564e7c153406181da0a0431786270c5604942e980c50d7a4aa422d402b85024a5cb2a81232e5e18bc0e6401d87820a0428492750f6a0d9caf583d7213a031451b884b2b3100261e08009050249d401585af0c5e00741b395eb07ae50dc407401d805616a4313862f0b5e0074004927505020e842f583c126da53943af818b01da137c1c3946d2d76464c2e9833704c650ea015c00924ea0a041d085eb0f6a4f3c015860f09de521c8c985330a620c2c43b931b0fb215dc5748361249900ae2f5801d00120a041d083c10f6a4f3c0158061031e052c9b68071070e5aec0c5946d01ee464c45b8530831749d414083a108da4f144ea40f7a8da03da0a5c061003a002493a828107420f041b386b12bd6427403e80c50eea03da030c01d00120a041d083c10f6a28fc358806109b2079c07bd19309fd018600e83c1001228fc35894bd027e11b401dc085022e324a00ec3c100120a0400e8a3f0f6a0e84a5e85090b5e17ac1c387172d761ca407680f114f100760048281074217ac1e0801d0c1e16a42779487232614cc2988301070d00ae26f80f6803b4f3c0a54009a79e0074976803b031e14bc00e92ed043640f41e0800906fe0f6c0c5821b2a3601cc313857f003a4bb49e7803b031e1dc419a8287070a1ed40158121120e00cc03082cf241a078c2cb821d26da02fc3cc945d081e04e47c181b50eca0ca43fc8999101a14346bf421d8ee2165c9d58765253e135a0f1c8dd262500aea8d82c5022e0b0c069807325da1dc419a828705120e149e7869d03c650dc04383670a4208cc01541e38afe4bb40c787710bd64afc279945d0ba604e4293845b0b2e088c3cc86c3036a12543fb880d22ee45bc0f18a688437007497682ed1fa23f3c2178e6483ef4044802842f1ce906a672b8f89085e3e1a0c5c03b003a4bb49e7814b25da09442d38fd28297063c297403b803a4bb41e0800906fe0f6c14383850f6a4f3ca5e85af299a12b401d80810e0500ee10d812305860bb4358803b027f12cc27481f70a023aea01dc7711fba4a7c26b8c85195a47dc5f6401d80120a1c14485eb279e1364317862908b6174c27984ef003a2b6c01d869502aa073201dc0cf027d00762f580090c520a2414384d908b6174c27782ed0ee20f043da86eb0c5e0dfc1ed93cf0022063c00e86b106ce1d1c7ee803b023a052cba4851b04e224d490490091331052e358851f0e4900ee1f5852d07e500762f580090c520a2414384d908b6174c27793cf031e0044176877109e61ed4375862f26da01c400f80871fba0fac7ca803b056d00262f583c10f6a4f3c004801d09b218bc314814b002206a49b6818b07d6046c16582611df1062e2f5818f2302062c43b8207a6362ba20d4c01105d20fac0c7965501e2062a0a5c6290c5e4f3c1e094bd025a0ba40e681d32caa0f6407883870ed604c42c28194825b0d84650401d801217ac1e087b5003a52f42d784ad0a6a14cc43b86730e521d4c1c3920f07b23284adf401d803a4bb400485eb07821ed49e7818f025a005400392bf09e65174067837d05be04941ed836704c20b34906875311b504b697693cf031e007400483c10f6a17ac096936d02960f643af84df286e021c092803f0c8e22dc1c382e10a71052e9e7818f00221bac0a5871112460d4c4d6414ba79e063c0088087286e0b2c1688265247a4834201827102961164263840c829706a4c0e412d878214240968259043904b697693cf031e007400883c10f6a1dc409681250242137ca1b80390d6209c42cb814b0dd624d2096d2ed279e063c00e83c12f1e4a5c26f8117286e00fc3588646803b4bb43b8800907821ed49e7812d297a4db4290818f257e00740618207286e1dd4091401d8bd604943ba8755003a122498f81ab057d04b614980090bd60f043da85af05f212b429a812d230a1d4c38f96d7241e0f642ca82d0852700241e087b5052602fc2dd87750eaa081c00e9247263d02fe05f94e5040e27e400f4293a5da4f3c0c7800907821ed4a2e84f306fa0f6c1b3875f09be04b4976818f0ee209447ee814b0f8e045c149862707d50a4e0c796e7262622dc323412da48e4ca4bfa8627066500263da8139025a1364976877100120a4c3618fdd092a1d944064293817e0f043ba8035003e054405d84d925da1dc42f587b50126226c1ec8223022e0b2c168823504ca483490786230ea6149c083422389b2122c293871e80df1d9448a4009825a13649768771024a0a4c31381230a4611e407882070782226c1ec815100764f3c00484df017e02ec29386470d62088c3da81390f120e242948a0b0ffa201c475879b0dee125492c806e8f3745bc9e7925922ce29a23ccc765175e2d4c5d0953d17c91e268118743a15a1c2484a4647866e14be1388250852704b426c812301e20494103812f02a200ec1e085eb0f6a521c14996951136)))) (q (q (ReplayFast.packedGroup 6 0x12fc8e7917b21a246b4a1780a909721b0cb1182868223041405540c7818e03ce3da80010155031e105821b2b060aec06384c90c225efc0278167274223cc42f849d1c3a53844d540c78436560c15d820b073a17a40a586112f7e059c1dc94572c7202345e682b711e245eca1780c701e650a4a1889ab02223632063cd01056a031a079c35d073e1cccbdf817d07865b6c86786112b06605caf386b1040627d407980a3070e18ac2d795a68577013c02242b79192515a15ac1111355086e15a82b70992383c2f6811104350ade15a87b70416060430785ad247e311ca38833f11e2536c70642b5856a0a4e369839d04161edc1498bfb2dc652ec55888df003a45bca5842b584161324628876727c223c48e795511a0e0ad4591801d06810ad6b2889c11aaa52f46cb4293877e5b8c0f2421d8c1e0872144c0670be20604a6a81fa850f1b847f74169aa52082a063c5d70d961b3467e406780ce0ecc0b4828705120e3c1e88853239e21448b7916303be4dcc2f680c723ba1ccc08883550a1e15fc9614289871e019c1d983d110a245bc42991631c2e0f24144888b2742082a144d3730d5e0ebc7084287850e0a241c791e685130ecc51c406780ce47ac6524067876605a4149844b10a2214c8b791cf2416019c063c38f050e0ecc9b983c918922c6c67f956f29d602c470885b903aa1ebc09c875d018e1d9444540c78c2249a427785a90aee115c92183f90195019e06383b3089621448b7920b10a645ec8e78e1721a259cca17919f015204e436187332b62019a063c3b3089621448b7920b10a6470c8e7829307920ea4a2b888b0512031c10992651a9e1b541054289a6e6044437183a918920a24708829d0bc65d6c2454289a3ba1ccc86b81bb1b1e2f0c435820a82d30a1c1058343071e190ca378853239e05a458d42878526013c1c78c490de6260c1a1820a847b182c262417582ea1ed41438293047a37b2143c45d09de16a4143828905271df4105428999e236141d48480850f16a4277860f2b0221443fe8a6f19e2179c7ef84a4844b18341df917722de5a0c3d7948902ce1d742bb888a82eb40ac478860d077e08943d7416d9aaa37c40048b2282d3583c1c791631c1502661c883b3079e21448b791890c1a45dcac992dd10a645ec8e791cd2ce617a4a17919f23de434432c873500520f4c0ba816d02d202643b186b5133909d60278b1084e3497c006800f133509861f5801084bb3be4008425188de09447ba84231ee10946216825084b311647d78fa7084e3eaa128c4391ed905960b293bf241108f6b2b820a8467059c12f42258ece082a111ca4315d24d02105c223041636d2111c2251b82088c30f8105009e30b48ff87b503ca372a112c61f044617b426c821b1752060497687b51b8a40946e54223841636d430f82230f6a372a111c39d1606088cae08dc08447088c61685e9041636d458191ff1b8656748cb880b1a66473cb4094eb19c5088e30f8611247e079c0c08ba90b5240946e2421d8b5248fa0f3c61103ce060210dd4d50301082e8f58dc283f72ed46da95291875076e20197d10801062e17996731b2d0606a1c8c8282f74f3c0eb416b847a02e20b2c4092412109421890728297075c05540d987420592057c715024902ae06c80b9047a02ac31d87bf029616c41a993b902821874057837302d623c43fc81810a9e157c8ea416b847a18ec1ca91cf238627040ea82f50c4202c439991dd0b1902be11e863b0f7e052c2d881410a9e482c47987fb0302187a055c7bf01b202e4055814b047a02bc2ee414bab060bda057c3470ece08f4267865511e61f544ae864e8157036417b833d0c360b643b383b9078602e430995830156136c00886150c121ebc4798845065e168c0b3926909a61bccad0845116d902ae19e82d9072a1d9c1dc83c3017205049dc814b074602ac05786d50f5a1ebc27686ef0b7207643fe8841279502be0a088f30ff6060426240ab82820cf416c83950ece0ee432a860909861bcc47888f311ea473c42287d50fae231ca0481d5065a0cbc2de85d5015e02ac0b5879d094605ec0fd40d981b217f405c84d10bfe0c444bf40d981720364080854e81b3599c05c80d901b613b405c87bf01b608f41e0970b099d02e63df8679017217ec0c585050a160e8c37395290c1a595c41194810dea504c29f83030b1223c447992ef06c2473c422821b0bca29fc30c85e303b60e644f385a083b7178ca4088f30faa23c48e788230b1207640ed80a9041613042d086a3109a0c74a0d421b876e0e5416c833d056a0aea105c35b0a85062e05c85fb0cb60f04a94970b0a7e52f42f240b98f7e19e40c5876707721ebc47987d501720c0cac1853f068e257426040b983160ee43b387af11e61f54422853d0ee2082c74485e501721302105c53d07721d9c29f8721068e27b4b1b878f02e60e7c1058f3705ae089439985890d3e0d6c13a8fa32a9a0c4a013c281074a084401393cd2a95037e2f480df0a0d079e2d6923e83c71d34ba441e1873a4a741e6418b8c12152a052c0a5070d052e3b383b90a161bc42ed81410b0e18243d788f30ff6176c0c084c8826b48ac43540f7876e211c13c81e080c30f2409d403b92761072015c71d002100761e087b507420a0493a801d00560a9c133825d28da1134166402b87821ed41d0801d26da) (ReplayFast.packedGroup 6 0x12a0e3c671034604c413e810300d2039c02c952f2a8a08ec13380e700961ac4a3e84eb038e00440c5ce4d0352062c0cc8e6c84fb02f40924275826200043da83c684cf53f43554253802a003c0814131834608ec000867107521ed430880eb01de049403e825302620e040f582670f520a948bc812f062e072c09e83648397072c00888571245099e33883a90f420aa433a81370ba64a64097875704220c240e5801102ea248a09bc5d108b604dc186939482630004b7c81310cc1094e1c192c9238908f63da800083c703040f141a38346049210fc21303c7499401141a383460ea433883050f51068e3398125018a030420140e181c2012a0acc15903c5067e263804a8337066c0d1819f1ca5086e10d8fd4843b3f5c7ec87091fa1086e3868fd08317087c0c542178aca039a105c18f00e1082627985388407238c1c6840282d700040b5417d8ce217bc0b540a78ba213dc790801e812300dc03193c1207a4c9c307820302fa0e94108809101260484a43904f003e09f450480a70ba20ab44bc87a1020d080e31785ad13a505f620e8635006e08841338641207a183c0319327278205f431882090416080c31a86410eb2041a0bec5cb0c5a28ac790812113a205f2105c5eb09de15dc4c985328413498c33b847124d1080e1d480370442080c3d08757055a15dc803812b1411080e133810683f75b5402541e78816012a0eac6a3009506c61e2869b0ed60bb418c967e831739a42178ff08303425474d842f211102ae0bd80aa82fb498450a417582ea0d641aa8345174d05d6254825282e7118474f8e9d085e42c20b6ca6314c904fe52197010b8501ee03d804a822304fc02540e7866e012a06fc4ff009503461f8804a818f028c49940679fc23f8c2168fe6809f169c025c067009e37a402780670096361407380c71622044467880df01a2435c3dc4111809e019c0638b1109861bcc0258d8501ce0e6405891fb1be25864361829a81bf013c03380c71622040461d86090222012c6c280df0e66039c1d28b3b11e245ec0b68de7036203a42f3845327d505b6033804f009636141e295eb0222037c39985f101ce228c1008f0282d354dcb734111809e019c2f880e70b52060207bcfd10e163f62025c067009e17c407380f70afe16bc2d48bb51bda18143b2804a81ef037c39980e7009e019c0638b110be203dc6f881111bd2182437984c302da33c41d491dd08ca03a46f3954f0d8605a20b6c3210ffa200c8b788c72e321eaa0b4c5e708a6138a088c04f00ce037c39980e70be204e48c0818081ef1cec06fc04f00ce03dc6f885f101ce17ac06f8611030216a427785d302d253646c2811121fe2ed20b4c4ef0b521d341d39619127e11d4074411184160e5409a85b907720a3a025c04b02e6082a06fc067009e031c06f8c3a81ef03dc033804f0be2039c088821d1bd904462f4839d011a082a07bc067009e031c588954f0cd9039e0c08067009e17c40738c3b0c22031c58880f70bde044410594d907723f742b38559251a174c0698451136a37a2088c04f00ce17c407b85ef01ce30ec30880c70c6248fc26e40f7809e019c6f8804f00ce039c61d8deb018e2c442f89025176a079c9a380d081cf013c03380c701bf2c440808de8818f031c0c040db8e720232063c10500ce013c06382751875031e033804f0be2031c2d4860f290e379c0ba87b8818f013c0338deb03be17c40fd85ad03be1834033804f0be2183c10587672cce4f8406988f111ea23dca43917b0fae20446f393f52d0637c40b385ef051212bc6f487f30de6114c42d8d40809f044406d804f0302087410d92ec809f044406d86110406031c07380f72aea037c2d9923f1c1a59d40278b1c81bf039c10180f72aea434405496730272037c08880db0f6a433cbdf818702d23834b3a9551163a340410b83de82d3036c088820b2f7e184491f856726bd03de08880db2f7e18440638011047a48fa073c0df0222036c3da83c322d21b5c7f740df82221ed406386ed05e6057c0be40db82221ed406f82930406036c1ca86c702820d4c0ea80a901ce0c8468383a102d235541e08281245a0a9c10482a305ae0bc441c80f7041505a607396510525039e06f820301b61b1ca0485e71c1e584c70e835302820a4c088806702da0eec10e95ed1c41036e0b4829304060444063818b1b2e036c57980091a4a363c073828681b705a41018d97018e062c14981111b1e036c143d4130eca0cfc6c940df818e0a4c0b48b9b018e037c54d80c702022f0a06fc0c70406584c5e28953022204140048b8901be1ed45e5416985260a1c15a80c702d22f2c5e293f528e6082a0b4c16905250ad614982030222031c10582b7027259cc3da82b4856f0604149820b0222031c8c0874d067e0ad6a948bca844716a4307920304450a4e08880c71696080c1438c512aea312c1498181043a311a101c1110f6a080a143c7b50221080e3fe916f050e080c9008c48840705a41014287856a044410197bf02ce184440087fb03024bb41058287068e48fc02785bf02865ab215ac111009e5382143c1112f7e031c11ec5b30ace4d7c105421b809e1372101c80711d60444063801117960e749fb8bc5043a06020bec94b1ebd044606385a30222130402785ff041605f4405823d252505f606385a30222130400084c92772)) (q (ReplayFast.packedGroup 6 0x57405d80c100e20a9c1c1818103e50466025818107d50276ba281ac80af04bc09981a0806f000400583a90ce2011c31487a909b21b6407885d30c5e1b7c11e863d09e613c4490809d232614dc01b80bb054e046403e805702f60da449d820a81770c1c7ca405789b2464c02580c102b60bec02b8e5913c5015e17283c6806f464c0c5804b02ae04ec0aa81b901760b9402b979b05da004c3518036813b19c41d480470f52000400584d90dbe18f411e8281013a0a7c08f8299038e238c0ac81e3039604f400841cb832e0d920e3c62f0079011e000800b0c52011a038c04103c61f0a02bc1b9009613fc358807100ad062e025800d017a497c153938b09fd011e3d080470ce205340d1818b0002002c26c83a908c6464c0258331055a0aa413480bd018213fc0e384190c7e4eda0e3c1c70c7e105c509801e838f081c92e41a38002002c26c867107521b7c33a82a90c52118a0c5c6710002002c1d484d90b3205340c5860f035a53f418581a3007906b602586ab083213fa0c5c6710002002c26c804708c6174c000800b09b20ea43d082ad055202f4184939508b5011e000800b09b217342e880470a560f82023c047029a00f2023c04700160004393814d047a136492981ad0eae062c1b141ad89de147c0d1ce5903430734130418b8ce2016452a40478016000433883a90f421c9c2e6814d009613643a689fb05fa0c2c184874b05520aac1c18283050a04645ae8f0303161ac427f8271082e284c023418b86be00441f5818f030315ac4f1414d800218bc00540f19442116c051811e806f1c0476e89452029002e078800b006e022c00086b10ce2535481e81a3075206842cc804b0d461c04c0590a3098e0d2a078c00b006e022c00086b10ce2535481e81a3075206842cc804b0102021400e81c7002a1dc42cb88310276053453980f103920c4c3d0821b04b503c604586b100cf5f6c0254037834200040058037047a019c078828106620da43d08181128640bc13f4181806e019c078828106621e8411e83a906d2000497681a10022002c0c0804b207a1ac40f5919303160d3c34140f18e02019c35880f680cf000401b92ed0342002c33883a9010e080c03392c3095a14cc4a1874d2bfe03c41298701207a012cbed80fb84ca59b44ff40f18002002c033803707520684043820312861d343a4804b047a03ec40c836510ae14ea033c3a90342002c04380370106019c0e380fb09e619c400086272502040a033c00b006e019c0008701035a0ea40d080870406020c33887a10302082403e80f1054d06b600583a9055203c675180f680cf002c0418087034219c40008a0909e6189c231403780021ed401b836902ea3f2a01bc0f101ee0ea4000800b0342004433880370c62183c07880fb2586019ca8d8265031e3be44ff815d04a659b207dc0f71d4609949328455059d03c6000800b006e19c4318860f241a03c4041915900962064bed40f18002002c0d0920d237e0ea400880370ce24b0c318860f00ce481407896ab012503c600081a1002219c496186310c1e03ea033c03501e100de0d08001001619c41d485b30c1e06b407b870102f6072c03380c1006e078c09040678096024c031836902ea019a0f5c007001e024a0e5c0870106071c50984f72a15071e03e9437024106b6000860f0342002c33883a900b21ac475186ab010e020c31f8a13035103de07b8fd4835301f43e741a38342002c3388001075226ac2d7808b010a02042e6820301d2125c29987490f4208840a789248343002c000947b092608ea0c5c0010ce20ea43d487b5001606843cf818b006e0aba0d0c2a500fa0c540418368831704843cf89668303000431385190a4645e451081738146048209bd179055904c60af976908c64722081c67107520054279846681f7000433884ad0a6603ecb088cb905ce2fca07dc59f113d03c60608087006e00e444a82a7009640f4358828104a20964380819d0262426a077c0fb15ca06740d08e4a81db541c091400b801619c40d180e100b2549c0d1800b007b278c025400b8246068c000867101de007407680f125d2007c00594d50ee2012c02480e70d6200f409d88310301002e00580ef000200740bd81a30476040c1b288570396063c2b281730095040e07780f101da007c0c5810307520a040d1823b0ce2299c53982c9042a03bc08180ed050205ec0d1823b00020ea431b863f0db2119415486c1026e08440c786ad042d002e0c5810301de03c4076828102f6068c11d80010ce20ea40d4815f07ce29cc00f800b2ed2174c22d86b908ca04dc15441a98316040c07780f101da068c11d80010ce2535481081250092030407381fd00b227dc355418b8c4e0002081c0ef01e203b400081a3047619c42d482ed01ce0164355863f08b6189c0d186710a2e148c10481ac81df068c11d80010ce2040c2d785a90092039c02c86ab0c7e03bc03285c70c2203ac0f5812508b6471403e40ef8ce2068c07380590002040c355863f047603bc0c5861101d607cc092845b070201f4291945c8317012c2d780110b52062a077c1a30002040c025823b0b5e00442d480ef03171c040fb81a90263173c0b8897a8207068c11d80010ce20ea4098802304a609d413e9545020601a40e387a90db2189c22d81250ba60a84b7c872f09f25354008815d0316) (q (ReplayFast.packedGroup 6 0x308c1448c010536319c2c080e3184630cc16c83b90536319c1448c010d9a09f46208393024e52d419e8767107a21143ea832f05ea52340ce81390afe04b45a8429f8f6a185a144c61700160a24620801d1826319c2f480e318460e5c61940e381c60a6c633827d188245a41ad936d075630cc60987670daa23c447a917b231a0a7c60085e90f2d0a7e37a839b04f60af4775429b8c2e1ed4147c27d1881038e0718c41051e08f4633428f851e0a5e60082939866077462d40e3851e30045f9835501c6316a147c61700160a34609801d05123102146cbf3104630ca13ec38f04f90a26633839104f90a1e0fb81e7042e0e2a142c5ad00c10a0e35881d51fa909f68b18c5a84eb222c3b88f9a84e34a7c637422384ba088a134c2690412087c80542699fea05fc7f9426782064032130c1e71ffd097612e81cb043e3fc212ecfff03463fd212dc5c914564f04afd425980720944200425384a60964877819b226509660d4819321f1094e88e90e30206444a128c5eb28c9091e8808103228d090e30784ad138e05e211dc1d5202908a610a9014844741cc840819b212d012e21f804a84431104025421f887a012a10bc4bb009508562cd804a8423134c025420b8876012a104c4390095081e222804a8407164402541f78b1e012a0f6c583009507ae21a804a83c710cc02541cb8862012a0e3c42f009506b6216804a835310ac02541a58852012a0d1c4270095066e212804a8327108c025418b8892012a0c0c447009505fe221804a81831aa402540bb8b56030204bc0bb012d036e2f080da82fb0d0ca37412b825612c20bcc5ad051905961d9817881c70ecc071415d8c1e1612056d39b0159056e2f9849682b3045c4b5405380a6177a0aac56d0e55054e33492a4805b00b40eb40198032075a0a7c17d2ef5053612397d882770e743f841378c0a2d7a098c6e322f104be81e979b01c1046602589e324e6090a085c3e3089d040e21b804a81f712ac2e084a681df19dc07340e9a0c2419c386906481ab167402540c189de2ba497c817f03d902ee2468fb10a9a4522053c0110b5e49ca04ec28107420f041c340979f5a445c2a29124810f01744ad407d8d7e174a03cc079009501c635280d4806f4914025403588e649a2015d20f0445005696c86d125b21c2c38690a880170ea400086710016136411e802b023a046c00a903d00c61074307863f1426053404882ab0e0a0a9c3d0828308c6282401b8adb0ad600d4085836b04b900560a68014806f021c041801e802b00ac03e800100160ea426c8037009600540388011012e020c358809c812f0ea4005802b00fa005403880350126000400584d9075200ac03e801500e2004401b80970236012c05382810e0203ec04e40a78002002c00a802b075201f4038811d09b200dc008804b054e3a8c04ec5a7241101c601a811d0102055c0a78a5d141208a200ac001001618a4015807d006a00540ae802b012e01f400a80710f42022c0e186b104fd0056005802b023a000426c8671075200540978466812f00ac03e80350016046c08e800109b219c43078097013a5aac0988092813b00d404081b7014e15d204bc001001600ac30783a909b200dc08e8e83127e040c77f407d8002002c26c809d002200ac1d4803702360474025807d0b4e02ea03ec001001600ac1d484d9006e012c03e80972a36059203ec09d0002002c015867100fa183c08d811d09b20ea48f8851326c61b6450940bb80963c0c1c182a71d46482204bc0010016136404e8011005619c403e860f023a046c11e8ef900be02ec04389bf014e025c2b99715078e5be205dc0010016136404e802b075200dc11e804b02ea1ac4341409d8002002c015867100fa183c1d484d902360474045808501021ac405384630aea0ab40de84b680fb0004005802b09b2047408d862900fa0274781831f027a232c9ae813322f10276015805f0002002c314811d09b219c41d4809d1196225400a8133012e04da04ec02b00be00040058629023a136433883a9010a025c15687a100be02140de809704525964189409788c604cc504407d8002002c01583a909b2047411e804b00fa004404586b1012e0aac15387a105025d24380813b00261a8c80f409781161ac40e780970efd01f6015804b1df2546c35185a7202901c6005802b023a000426c86710752119415692c929c6118a01bc039040500ae015803700e20a5c929979b1cc61042038c6710752000400584d9006e05340238f1f0079011e0e9819300210106077819b034900ae000800b0c5e000430780370016136433883a9005613bc074846303461d348c980411c9e1e8463c4041809615cc90884fe805719c4000800b075213642cc860f009600ac00a800f142657d431b863f14021aac27f402b8002183c3388037047a0ea4015815303a60744023807113a24b4457d811e805700dc000800b09b20ea4008802b03260574060804106361e845224047800219c400583a909b2166401b823d0096054c0e981d100e215ac0b192d109fe26fc3584037847a0004005804b09b219c41d480470f521b6436f86290c5e03c42e980370b32015c04e84f5124202ec0a98119039a15ac0c284ff00fa1ac408f8269043e1f3a08cc04b00e2058c1af83070d6213fc20b81a8817718bc26c8057013a18a402580110232) (ReplayFast.packedGroup 6 0x62c88c42e19db6450c0f1912085bf0b7c76a8eb1043e3b6a16fc2df21ea062c87e42df8442012c8a142d78d9a1b2c68440a5814a174a16acfb92d2200c4755420d841a438c0e38eb4841b082c10642cb8ee23f7473c8560840b184407381112e9e0814b0242c9a1963a9c0e390be858b07ac73642bf8c6e0fdc22d42b1845e39b213dce6f039639aa134ce71055e39ba102d26307fe4e3c3398e7683d34e6c4e68124804b0094838908b04163a420eec62d04d208aa0b5c0ab02d6063e7fb8193200105ae10481ad1fe104060278792818b085c37981d510c502ae7fe8ff30346403204ed681171900de055809d006e2f5cbdf8b4f2cae2eb201bc0ab006e031404e97bf02021b341ce86f302d6130c8fd416b85622a32080c0ab018a0274bdf87b5057d031601b80ab0de603148c488f111e623d48bd885f231a4a1c080816b001246b45f28bb30aa62f820b5d1ad172904063da80aa818b02ac01b809d2f7e03143da8b56818b07745a3403781560274bdf80110bda00dc26c810116821ed400e80c516ae2f4c4b0920b12624cea080c0ab002200dc37984d9013a5efc2f6918911e245ec1438b7d0f6a00740628be512c250bc361933a806f02ac04e97bf02d61ed40228037050e2a3201bc0ab013a5efc3da804507421bcc0808b57114a23c447a87d7006e481c4c4416b952204045a040ab8b6205ac33d85d909b6180c9d088f5231a02ac32b827b0df207a41da867d0b160f0c8b489f10bb902ae2d885d9274223cc42f80ab0db6079c0fb855482d7136c2ec80110a0a16940b585f50dc6177437988a511e20e542d883b905b20cf41bc40dd8df20374b25887f006d027604e85d9040a136a04ec09d05921ed4022409d8592081454e818f05962de41e186112ce2027416242cb8f6a2f6c8d680b10f6a2f6c46f88e722de20b4359837528ad0b26016818e858b063c9ae83c3005a1844ad442c3820201da102c1f703ce396483f85b5042e18bc83e413fa19e1ed430892ed0b5249a422b8471040a5eac4ca8877063204fa15fc32715490276abb809c857b084410b8a9c85774dcc2fc42b782664d8a15acfe11fc6071c73342af843e39a2156ce6b033639a2154c919073e0e04bb9830f02ae1262152cf0b1e2e087c78a42a38fba041a150c49f1fb90a7e8f28fed0f02406a14dd1812ec625da14bd20d080903be1b080ef22fd0a4e75b81931d89096e8789115034a3b4201ac09f006908be80682211fe5083676181931d9d081ead9921081df09dc91e80ee83fb07f40e5819b220507f68a481a321f507e61af828281fb18442d694f7030653e414a96eb06f60e0c07e835f018e058c0e6878b2559031e2f584ef2886031c2e940fda9ee0e0ca7c81830b5a1844b8782d503a2007c07e80a32392096c19c81fc806b11cc22d4025804a081c0818e8a804b3a3c025906e80433ed40fc80210d620914136826303ea0a4c11781e30096422401a904320da199c342938d2a323bdc842919b0c7e0a5c84190310cba083435a8025102a1d843e2422f83ea085473f8e8d1d360fd43bc8e8b1d3219a49c695192336390474b863f045e3a5414bc47b10b908be343805b03f2197410686b5102a207c33f8761045d0a4e0fa8fb503f21a2c81d82931d1a3a540cd865d1d164e34a8c8e411d2e083435a88150cfe1c643b742938d16078c0258fb720d907d60fa8e8f03c641f20fac1a9040e3a3201ad0870ef24222010c6b10d1a3ed4122826d04c6008473f93211d1600c433193811c8a1aac31b86650cce3a5474c803525723a5a01ac1f90d02014c35a8821104a1cdc248402184c6012c010932120810086122804b040e1a340278fb503f24c8483793811e5a1aac31b8665006a3bd495c8020806b1a348cd90790ef241ec355866520ea18e49c08263042a013c0fb803503ea00441f28bdd08e615a408941f59e5a09141af920320ee0b3c340805305721ad441287371a5500d62b7868d0d5618e48cd97ab006a00441b08773262224fc1f64035806a5e6a010c0210fc21f7c40b881f041a014c85440fd81364a9c0fa80fc851f183c934428d8072100c31a841c851303fc07e80652f7d09f604586b084cf075c270423980061012115cff704ce40520ced03d0092048a096c12d071e5f046724189844a2142096c85122de5abc684412794f6515a072cedf2276071c891409982ce5efa03ac075077e049c8f780e480eb02642f4839d024e077c00880c500ea2e645dc93770d862f42093c011018a136400e812101a615248b940998022031430683c910fa25245cb8099066a0f740ba40e580162f048b396cd11be2eec8b780e50b522ef4a449647169205ec5c340e58022002c5e0894d031208e45a440e395d2497203bc27d188201dc14f8c6680ef09f462080e3180201dc1d08c33024e2d441b094cd147e304c1c085e90daa0e5c4788c230a8e0392093c27d188201dc6198767068e3f749dc8c2306b6075424f8fe681c709f462086170526038a03bc28f0c2e01dc071c7b518cd01de03b829681b30ee41154077851a304c14083c1053e319c5f980e3156e03645a8807727723994611846d0eea4a9c84e40d997e6036460086a501c62adc30b87b518ce1b343a784c318b503665f986a501c62adc30b87b501b2304c1de807118b50366a5e81270dda036485240e381c6))))) (q (q (q (ReplayFast.packedGroup 6 0x17c04d424d8c0a0ecc8b0949a841f41c47b4907e825719143759022814b0e7c05c9263014a093410782db02560c3a126c5eb0a4e14542929370841f083c1cf92b3061e0c5416e86730f6a1d42107c5af2e9d029693180a5041e218402184070cd20a8a107c315195e011a052c0a510c20d4479382a2814b02e49318315008e146c12c407d814a01f2106d6af0de646c20ebc1e30396066c7328fd5205e3f3204dc5eb011e3a042d48f2881231ac400086aa80b73fe480e81a32005014e24188268043107431a811d01224eaa00bc017004244840c99136804308240d1910e802f43f486f81ad21d500060008669002e00841329253020900c61068ecc804319ac00080171f72008433486650cce18d4122809b218a43ac89f905500624e1440a881f00b6107418c8f3d241a014a02dc0210002005c332809b218a199c89f866b1f72091433490eb00624e1440a881f00b5026e906866b0002005c7dc80210cd2199c31a8653048a026c20e8319270e0b540eb820f049a014c79c8f3f26fa3c8a126d04d20ae3a1c02590530ac6099a029c0531d9a431c126804b2282158c898420fa0a243b40298f3a83af208440b820f03ae208440b820f050a43248268ea1218e3ce47cf804b0d6a0ae431990c10ac6432a142c2eb2025026e33580011f7200843348667048a0a144108817013641ba142c021000219a4122805ba0c241bc822907d0336016c458908b25763e6484a85672b65099e3bd905883af5eec8594105825a41ba04dc03120c24e148494017820a005c05c84dd0c6a0ab420e8265004219ac33486650cce18bc0eb82670172098c04d88d7050a4b2c05c8ad715962a9c14390470996085449f8ad883af041400b80b90c5e137417d8635055a107413280210cd2199433386cd03ae0aec3da82630136235c8238aec857702e4317826504cf02e446b826707aa0a220ebc0b9042a07dc265893f11ae181c144401785f618d4156841d020a19ac33486650ca6091408d811d01163ed40eb84d90c5e004449a82bb009e3bec8388469002d0c4e027901885f719943348105055a18d420e82fb0c5e41d4841819b21310ab608282ad05f7075c05c42ad8c5e0bec929866905590c460278215153d0c3602789888137098c04d42ad855a39bc48d81a51ffd0ab6156804b03c63fc217dc0210c6a3642144d08520ee066c84d409b8bda0a24051809b091d0b460df889526fd0af682e905f0336418a15dcf311e5a066c7974285a19e3c1423287b884cf235c3dc846506f6477a131c3c107b6235c8ef41058042041427086670c5e0a7c3ee8fdc843b016c20a420d85f643b2010c0011fa2078433580211fa50786317826682d34c44a0841598c6a1a9a096ce6d034a3ff2067c73b105d01861af8060815f022c02cce69038e3fc200dd5f927e9004e7fc81932005000600080130cca12bc334801b091618d4353920d213e009638483108037067c00d82bb0036004c25786690cca016405780110116048c18695070b5a0092057c217033e37cc1ab907520ce082c1368e9480b3006c0098001042e067c257866b0cd2199433386cd00b237cc06780af0021033e0459747050a0092057c3570766078202cc12d19e5006e00980010f2a085c0cf866b0cd21994333802d0036192402c82d7127e12bc067815902d2022c2d680ae82d300440af94771efa3d8452540cf84da0d6c1b081250246057c008809b08d64bd40674059802612bc33286370c6a007437e821c8037085c0cf8e270c6a18e48144013842e067c1088b2500021e543dc8211042e199433484af017217b47ed80010cd6199c31a920d00260af40b480592f36497400d893f156a2cbc3069423160d016625782110916085c10680592cc609940c9805d059e49ec88241698e762bdc1ad8159aee645a202cd1270e1244a2009c0b9095e18c43ca86350c7226aca6a9535165e01143b687390eca44b40c991088003085c1088013000202e43da8b348003067c02c81590002192a0acc0590026085c0cf87b51c5501660098217095e19ac33486650c6a122cbd280590f6a1a9c90682c904ca0564167966d1acd004e10b8211002602e402cc0010b0d004e10b819f042212bc33486650cce18d40098b1500b23f6c585934d0916115c59a91dd029e0324bc1816915ee00cc92e8b2f0e7e083202cc6690cca199c59685ef00b2053c56a8af5069a5b0c1d987bb0996214c49f94d5239e1ecc593401380261ee425786690cca199c31a846506f60dfc90686a704c60b24045826d042e0c44281870906ae419a164c30d0e1241dc1058e9684c712bc166899f04c6127c186820d0e861c243bd90688027085c0cf84af0cd2199433386350f7237cc005814f08ca122c6c3837b06fe4834353801305a20b340ac82631b72127c19e87670591004e0098311a0ee064c842430d861a064c0e38eb0861b437c1058ebe861705ac317822286133f4c7e881a91f9d0b5e16b8e2b0d9e345a183c3510a5a003631a82bf001a4972117c2b1045e39a41048e70845f060411742fd81a243a217dc1a504164442117cff7041608ba05bc771016e3f7217bc0df11c60b82106c20d22263b3c0d290ee85eb44dc1058eda85e708241108eca85e3396406f42efa1ee43840f18eb285d3206c172c7a127610b8617082e5039607ac76a42e59d7e) (ReplayFast.packedGroup 6 0xdd6bd4814a84a309440a54373a69e052a147c28f0295031e063814a85370a6c0a5402b8056052a053c0a702950896112814a8487090c0a5436da69a052a00ec01d0295076e0ed814a82bb05740a543678c7a052a004c009029505e60bc814a86b3126c0a54355895a052a10cc21902950cfe19f814a869f521c0a540b5816a052a0b0c1610295044e089814a8697246c0a5434588ca052a1a0c57702950cee521814a867349240a54337a302052a198d7bf02950cbe867814a865b54d40a5432ba9aa052a194d28d02950c9e976814a86434b0c0a5431f8c1e052a18ec62702950c6e312814a862f16a40a543138b5e052a187c5ad02950bfe2f5814a85f718440a542eb89b2052a16ec63102950b6e316814a85b318ac0a542d58c52052a160c5ef02950aee2f6814a855f040c858402180423f4a156c1931fe900860a58021290e075c7e7427184e23ff40cd8ff284e306a40818ff080434c9c0a59487010a022c0408021135618c40f481dc8043052c4f5811d2686494c20e8869029a0084b368935055609c2146c1cd047b022c141417d82fa41c41108e9082fb062c157414dafbe002c14540f18d7203c205fc14b09b24d0c14690750e0e41da03ac14b055a05ec05f814d02fa2d3c5dc80750eb62de20bec14d017e0e74156817b02fa1b348b1814b169201d45b9417d8de60e742f49725285e281c5a4414d829602fc3ca82ad0022136400482c1042e3f4205fc14b055a02fc00884d9029a002411e80f705822ecc90781d50ece085c901913c829b0ab40bd814d08fe002c5ab414d8296004426c80bf055a0b540a6817d23d658445b3417d97722d8410b86f30182218a0a6c14d17721bcc10b8ba703aa1d9c89c9215227905360a583bf0c1a00441c7886f02fa2de4a1e814d10a2059c8bb916f231222fc3d786ef24a608d415d875d002a1504307857c82fb4bfc0be8b7085ab002c3dc42d3871e260a15dcbab241616da10dc21b1fad09363b2824c817f052c05f801109b2521c307979b061102fe0a582bb055a004426c8fd91fa21c247eb862701221ac434680bf1f9e001c0c982c31f990aee0a5801109b21a247db82ba80a7052c30784d9024a030c09180e70936121423b86350c6e005437f805285872694a3c42c1805a2f545a78bdb27ea237c8b7947117590aee0a585ed0d12188a156c549243d0a8e52b814a84bf097c1518ed104123b82151c221041644f2148c6350809097e8818eb7030243c212ac1ad03d63b42119c14b083650ca0cfc211033e0192113c14b0c1e16a406341ef8d26079692e81b380c60a420c8c68d0d4d06260fa8e91038e41fa075c61301d60f7c065945a821f03740b540fda46e037601c81b280ff062c84040718cde46fa013c00b162e37ec1618071004e37d2038c07f177613548ee86e300e2037438082ff15010376300800b162e37ec26184d500fe2eec808862f062501c60af82d3272a53f437d8f5c804f01fc5dd8dfb0bce009c6c494090ffa45bc32a8dba804f37ec0058b170aa2351c1e28a8105ba36ec1dc8a7700e2034c0138c9e80a30374300810f24922c5c06e807f177601e41088d4700a203f2087cb1701ba01fc5dd80790422034c07ecdfb09aa18241cc80b1021e220c08a40dd962e01dc1df80b12c3e37ea03fcdbb1bf604f458b807f1c06079c3b4877101ba351c1e281ef211101fe09e8b171bf618046dd934729f2351c0698767058201fc1138cf701fa327a0a0d13b21de087c899413ba41a0052093d28308060afc296410da4ba047c05cc7b900165e3a052c065021a0e74a5d88df22de02e40528ab4817302e418193a1160d02e605c97bf02ce560c0088b0704be049c597410d873a52ec47388c710ea237c43c86cb0bce114c25a86f30c1251ac38781a3094502961df81e480cb0194559860d014a247c0868b2d0bd22c149ed88f111ee473c8bd881127ea54a4b33813b2d0504360c482ad162502960528b13021a20ac593410d8172019455980a501b22c4a052c0b900ca2acc3da8b2d2a7a2c12032cb0500ca2bd4052801106760b640c48b13028202e43da8cbb165901960c48b1301722c141cf80a500221ed459685e9073a433cbdf806502ce034c30883b904be2c9c2f5810d06064bb427784af164a26bc22885d2821b17ac29e808d03221ccc2798151021a498c29c40a58172062458987b5165a17a41ce9583160a0c0c1198af506ba029406d808d164e1ccc2d79588846702e4582818916260ee4ac183030f6a58e45964189871e2c140be8b24829b0ec438d409981322b441c78ad702fa2b3a09fc6090de604ae1c7883a81b30624b69409981320ab456f409981320c0c06c8ad902562a9c5678a7b28e104ae05c95832f7e2b3c1198a9081b302e404c830301b22a9c093c5eb0b524b0c09f84dc81b30cfc05c409985762b4406c8ad901721ed456f812706da0efc6368099154d036615d8ad105462b3406c8aa7291223c447b917b102204ac12a8a90825702e41ae85af02ae073c0e987b500be2b7c8cf8733053503663b282bb15a202e41e186110f6a59c406c96db0b5e04ac0a68ad681b32a441e182a3159a45a455f80d9159d0aee5678343071e2162151c2a3072a0ab456f85e9011a2b3a156c7b501710a8e05c873b0f6a2b7a142c77d19cd099e05980b11a110966069971e8137)) (q (ReplayFast.packedGroup 6 0x106c02381e100ba067c0868003000a04b453e816b0fca546c7f1809310ad04b6086812d1fe639f418b8e80821b0c4c0df8e7d05623fcc98b812c8173539c97e40ad833a039a053c19d02d501c604b820900e1002e005801d258d025e83e81a320dd017604b8047063a0b640f080b9033e029c02e80ad0fca024414587a7020a498c471830524ca0a5202ec0a714fa025c05c830b00ba1f9404886b104d60a2c22a87a724ca56aa053c0b9033e025c02381e11f12029c53e816b0cca484446b80910d621a3ca8d8fdd2cda121cb4583231fc5029e7fe812d1cda3fcc0f5938f201a3d540cc80a6815b039c73e88e30a2a001405640f1944205cca7340b982f2025c02381e1050605aa04bc04703c20e14023856303c2025c2658f69207a5e6c3b2825e812f011c0cf81e1062e39f404b8063082e02441584097808e0c5c73e830f0aae067c18e81e124c2497414597df0562463c0984089865207cc0348049078a4ce42ae40718e1641da023c04700e203cc14580910112025c20e80e0812f1374044807101e60a2c04886eb0d4e107405c8096811301c4079828b01220432038c04700e202440be868d04e101c6097865f021a01c4078819f008e06cc0708063278202220d9c0f109b904be08680f109ba0942086c047061501c6078804709ba0c2c038812e81e3011c0a6817901e2107418540f182f2053402380df06320432023d2631cfa4e94471866f060a29f402381a1000e000c14d81b304f605e40a6925d01e2008ca4a429b81e60f6461a86ea84f713740d94269a12e0a6c74842219db245240f5911e836739f417f87b906aa0b92023d3a514fa011a0d3c895253505f60bc84dc81e30b6c0f082d510360ba499740b98632494c34c811e812f078416a86b1057e069c26e814d004603c492e841906f201b40d984ef012e07441ae80b8809705f4839909700963a4a0d3c1a70022088426e41a780220afc35881e11ce240540d382ad274a3d62110c1e1057e09ec358814d0632047c182804f044209a215fc6b103c229f426e814d057b107411142b384d20ab40c5822184420d2a156d01500963fda13dc27b03160a6e0f58ffe851b407c80c818b1ce90a0e06e88e281270e943f680932c6a007a075cf0d04123c62044c095011e03ac0448011009e44d43bb912e82f30534048400d84fe3da4277831f05fe174c006840306a2000c0bc427fa4e60ffc4e684010c6a551c088427786ae2c5a136c0d101aa439a129c31f05fe3ca2076c8bd01d909461938f69025d06960d28ed6848f446c177804b1d8107760108409061e0aec08384ef1d0a0dd40ee833a820f041c0108409061e091ca8d849f1fba0af43c08fd2848f0c3c08380210812088a11ac31f03064a520eec31f13a215b40a54107861e00e4202919902a6008420487dd0fde041a010c31f061e008414180890192070c2028635083a3f3a0e1c32709de1374089c4710225032606481c327820c3c0ee841d24ee1c940fc94fc83bb0c3c18f84ef06e606dc39e41c381920c3c11140c985060004355868d093e0c3c136907f1fba1e047f0409f8192033404f836c837319a41ac417985fe09440028a1c82970aec8f14141828201942618df28283133425a8b1482530c7c048849f23a500a601486b6824f13bc1b940eb8282091c0bf820921f102f61ba93c1068102b6a7385d28147024424f8ad280e30cac16082bb015a0cac193807101460c3c07081c3036e05e4985830f04fd01c619582bb058202b4038830f064e02f4075930b24ed01c605e80eb061e073c19582bb064e01c416080ad024e0ab40a5878704a5049e2b8810681d70cac15d832700e20c3c141826d03b902f605e832b061e0aec16086eb0cde0c9c73d939901d60e8461a40eb863e086205ec30f06560aec16080e1015b199414586aa8147010c9334097861e0614b97828c804708f408880df24c6008c13b83610146025c3dc40a3847a008c146813d01be498c139806b00ae076c002803f023e54bc11a80a280af1a540ca840100ae0942051c06b02320a6c98d833a8047008c0798023047a037c931811101460bdc1708a750086053440d81d306c64e7453f82ca814708f406f802302221b0c04b81d306c658641f0814e812f0b0494180430a3a0b5409385d30146027c08f4023847a037c9318023008e0d449d2863505c2025c328871314d5025eab091bb0f71008e11e80df24c6044404b80ad05aa03ac05e82f705c229d41fe803f10960a2c9ce86e5023e30d435d837b059a04f401140bd815a498c36182ab116602f433982bf025214b414641298d8606e4752836281d708f408882d501be025c05682ff003a0f6409e870123264b24231852d09de0a3434a88e32ca61c040fb81d512f6428a04bc23d02221bac170865101be12bc04b80eb0e82030409482d681d753e4075818314e9025e04b82af86ba1ee204bc23d0dd60b8406f9263135a1ee409e80c12e0e2614157877100120acc04b42af8ee2025c9928a8f023d0ab61be82ad03520aba156d0b3033642ea138c271055902fe10f80be87133ccc10f8f2c870b0534353437da17a43040c990b4855b41fc156908a8297052c87390db035a43ca0a5c14b2216068c897414b8326082488b40d981b2052a1bcc91d0295026e04d814a840b08140a5430b8616052a0eec1dd0295) (q (ReplayFast.packedGroup 6 0x1ec54e405b80a61ac4189809503aa39c202cce71035a39aa029c0190102014c02d831d02425b2c02c408580323f447e781931f99014e02d801901020c4c3588085021e014a042c31d0032045cb6580e681030064031c3170339016e00c8317033a016a030c01902460484031953a80b71ac400c816b00320c4c06e805305fe0c7428a84030c6e337c2e9405980321ac40b5402580b2064c0124053803226a200bc019061e005c076831301fa014c05786b0802f016c1898017038a02140408677233251e40304081861e0064053401780320c3c056831300320374a3c801680ff006406e840480c30c54009405b8626006402d81e903920c3c03086b101590186189801900b607a40e4830f06be02b4189805b01220534009405b80320724092831300b60d7403084850025018602d836103920c3c3b8805300321ac412f8561018241ca02dc01903920494187807f060a02b400c8125060a03b4358820700c2016a03fc01903920494061831300fe48dc00b407f83920064029830f033a016202dc83100fd014e187810d0412064c8008193061e043413e8025841639aa00bc0050e1a006400a8e930416071c8399081004a4c0a009c0130032005c00a81230af6014c073402580320092029c019002e005406e8296804b048c0f4857b00a5005e009801911ae024434680fd008d004e00c802500b6004c00b951b093e0244862902329fa193200bc019002d004e02d80250032004c00bc01726860052009c05b004a0244346801280b7006402d40258032009402dc153002a00e414b4025803202043768025002a016c386907303264d0c840405b81021bb40128019002a4d0c02d40258032546c24f88d701221e2434680252eea4182040c0190102235c048868d004a3f42040c0f301020c3c07480830032005408f870d2682025a08fc019002a03cc040830f01d2020c08f907303264d04840411f80324032074c0190d6203a2040c0190b66020404586b1002a45640b540e986d624340744005800a047c73981c7201d0016002900282630c7407e812501ba145498988c0825f029455e411f9ce600140f0900303c6405a002c00507de038c16f81e101c6001417982f4800b0754850811f000a5e6c9308003246e0a3c2388326823f075407190fc800b3fe47b4831f023e076c002800324ba280431a83ff0a560d9a096c56f025a1a5ca08811f24ba000c0ed412d857611c40b4411f860e4a0a08ec2910631046e1878313065a497c31a82388233497c20c800f2e89043600c819c81e307f488f40c984aa3b140c09114817f02fc76281cb1dc102fe0f1818b224902e612d807f8526082c0e390e480b700640554057a25a09548a8403b8076015c81e805a80eb0d5c1a38db880b7006418440578076015c18f805b069e273202dc019064d00ee00c8057024a016c01d8075031201fa03ac01903e9016e17f82bb2735015e02b805b003201d4070405b8032016c845407f8032422a03ac23d025901c678a8f0d03263c4a036cf1103363c2a02dc01904560824838405780320644138403b80320b7418f819c806b01fc1344019807600d4175801900da102499380f105324d0c010814d062e04b4b29402389de04a200cc035023e006405c803b006a0bac07882990c7e293403840198046006431a86690cde03c40f0805c8033008c01a811f00760bac1a88403000a000c00c8a4d1402539c31f81e12efa466c02e401985d6100c0018351007601c402d81a1003204f402b401985d60d4401d84030006016c00380710342008c0c6922500310176146805d05c1016e18d851506f1008e01a811f00760bac08e86bd00b61ac40118075017e48341a8840300e21c040bd889503c20faa05fc11d00b61ac40f080de80b7235c08e8035023e0bac02d82c704e6498c0fd405b823a0bac78e81fb24c6100cbe68003021900ee01d805b00db07841758fcf03ae3f4a02dc035264e4e0408f403b83c202fc929840900da016c175811907fe00d48508efd20e603c40259049212e11a4349811b207a03241c490a3007601d415c80d51ab102fe175811907fe0784111405b85d604641ff800b00b6078408e825c80b7016c38381e120ee087cb29405b83c2016c16f80bf2ca5046631a82eb03c203c408c8091044504664e68118825b013c03a411d806a07ba03fc11d03c601fa08ece8d03963a4a086d25104e503c601a81e481c71a340484093848e0bbc0cd81a4806b024c01a811d01221a3405cc1e10079024e0f08035023a0aca036c2eb001500d617588b3273618dc17f803500da0c6c28a85d280db0474175938d273622cc31a8637006a01b2038c31f09de0de2036c2ff00e23a4c84b81e300da4202038c2ff07de01c474881cb1d1a01b692e8f6900da0c7c98892f880e30bfc0c581eb041e41fc18f931101c5017637796530e0e42040f18e9280470bac1898022808f0b24082400b808e078416c831d00ba002c4718071029a05e420f80e701e206fc2e992fd0266232a038c05d008e106c005805d008e4dfc0cf88e303c20412005c05d008e0b640f0809301e61bac14583a10122107c005807101ce498c3378305186901c600280b91e55002e02e8047012603cc145841f01221bac0f08283001601c40c7908c8127017402381e101260a0c0a68179083e05aa049c05d008e) (ReplayFast.packedGroup 6 0x32c3e44059801203fa01dc1cd14ea058a006c00909ba0032016c00909de0c5c0cb8079009e075406b81291da5008e22989b8803303244dd4015845a0872004c0190012008c00a80832682498407b400980120064117802300324e0409140238012021200ac6b100320024011830b00c215ec07b4009802a002400c80dd050604ec20140158076018c00c80dd0586002400a8059007600b490688dc80b3002403183330032086a016c019005a002402c4063863a00ea016c03b0032018c00c815900fd002600c80fd0076006418e85150172002406e88c102964c4c00c802d12c102e601d8091063a145405c8525004600643dc814f0262546c4ed40b986660532056c2fb00f500de00180368113159404440a58cde0bec2e983330dd102060528b0e80630c2c46b803b012a069c040803112f60a22018c031061502ae98293010439029ea8a83b12bbd025e399833681172a74583816f156901c60018ba502be1b747a6406bad564c7202bd63323a240ca01fc1bd0041008e01d80078046001c01f81e10836016201fc003061e005e44587650541001e003849f01c6005a003c1e1000e008e0df8022804b03340538ee680430094204802120790096011823d0006009426e81dd04e900c624f8f9a804b008c1218025093e02fa012c0030046090c7cd888a80470c3c81e81e1004605ac24f801780060c3c00b4023861e40f40f081c90626054c95292f700d640f40a980031116008cad98fdc804715343c2401d85f617da00bc0971115004e01280e3045d001e0568058800703cc00180230e61000e01f8019002e000c1898023000e022c07781230262541c24f93590062015c05c4007807e005c00c80230d621dc400396b10ac1001e35881d52279000e079803f03c2000c0038217042201c2001c0030782024435888d70d1e477ca6640038026008c01f8771000e011418986ed2aa64db48cd8003065a24ba009c0230ee249e2003c0db007e0c4c0118019002e52f417c801d063a001c1768013058606ac04880aa81b700fc18980db297a002c00940db807e067c067c1e11fa102fe81e8066811b0aec16e40718046023418140538122235c34794d0807f008c01f823d099607dc7e9403f817e014c01f802300e245fc9b482ca817f0d7405f4071807e008c01d923d00e2132a029c03f01be008c1768023007e037c91e917f19061c042b08057244d00fe358802306c2024446b868f04c600fa011c30f019e1ac402980cf0d620d84187812901221a3c27b8023020e09bca9181d280a74db402940cf81e6033c06d802108120c3c18f82ff003e13bc7548375036e270a06dc107019f0c3c7328fd303163f52060c57901be1f7498340bfad32014e1ae8701007e00ec74480ff01e6487c79280531fa500fe01f8771213641a43c090ac80af1d944bd401f81ce033c02b83f9062600ec0ab82ff01b607e40e780c100be02fc16a847108fa174c29584f31886007c81c87b926da3a2407f40bf8626039c06d80cf03ba40f405f806681cf015c06783132c32056c23d835481b7055c18982af03a502fe05f835f0d6102fe02b815706264674060826b062a1d3405f405782ae0c4c29b874d01b607e402b86b104d602fe15487b880af055c18985370e9a1ee406d8157062607e40e7805f00ae049c81e803b0996065418983c32db602fa06dc31302ae049c0e981cd06be1ac417840cf862600ec26e82ff0626002cb0c81570f720d541ae959706e600e48ce408d81e62cd41ce85e9019e2bdc1ae839f12322c1c1c080db011a510459740cf83aa07dc2f480cf067a2c1a05bc53d016d023e00c84dc801f0becbde808f03e2003c46540bf8eca02fa072c9cd01af0c5c129400d81c20034088405b89de04a402d40c98b7221ea05fc1fd01e2439410f912480e31dc43b280bf044101b6038806d0352040c78440c3854a03ac0bf81031e1d030601d81d300720dda017c30f005d02be15e804a814f0dc4561405980b2029a04bc0971fb900960128104815b0c3c08d979b045d016602c81c703024002053cffd058a403204bc23f1f0502061328691059d01ee0f881f3078a0a52035cf871f1a06b47c4405b862e012a02bc2ff02a22762029c10b042a0f542e7833f14b1010e0528b38807f1bd44ff400380b6014c001947902761012001c2d900061594187803f00f6016c46880530cee4bd497e8081000a010c4be80f3065e56e4155801501324cac73c872c8087010c03580f32b72015a040c4751cf9015e37692ab03aa0392021c0430cee5d3c18a892d07f6015c035c1750569015e07983c3073e56ba001c0530b6600fc02d88d100a619dc0e08003080251e420282330c6a0204053400380a6016c33b81c100ae01ac03d88d10006025c23a811b014e093c1208014814f1dc42b080c9214d025e33b8a4707fe18d4ad9930f049e1584064819f2279015e02d88d100a60b0415d8a4708020ffc1f080031d021a5431c8635038208143b9930f14d6015a035c03f00b6014c0358e8113bd01ae02d81c1082223440298677049e01ac98786410c6a4abc20285d305f61a5201fc05b00a600fa040d39d049d015e06b856100ad01ee02d88d100a6049401fc03f080a18e4957939b063a4c4a02dc41b02d5014e0ea86b103c2014c108900c80a7016c02986b103c20c4c8068217158a)))) (q (q (ReplayFast.packedGroup 6 0x2b441d4809b162e13bc0ae833b01b61d740b3807d07565434580409b828a0c9427384130d42219204cc009005601940068b150de6182404688f50fae008c46388f110e605048b881a30e1d0236004800d0caa2c02042c7b9001200ac0068085162e2c543798141074e00240158065011e075406880e921d2235c876408580fe222c015801e80ff0024015800d00ca18143b28b150de6475447a87d703ce008a020c02b011e00a606380070431007e0478326801b0024006802900fe2c22006c0090056007c008800d062e051a006c0090056007c0088147001213bc015801f01ae04a40064029879200a444580850056007c0088041062e13bc01581d5009e002c0949142810b002403f802b003e0044962885122de1282020c009005601942f380090056019436780990d860eb400f801106ae1d9c02083a510520d1439992c510a221548b787d501090106004802b003e004403286cb075a010441a8afe80830024015801f00220194367809900fe1b0c1d683a9068a010441a8af880830024399801f07920d9401580112a5200a4445808d008204d455540418e8a0c5c540944f060202f4020408d8012007c0158011075a019441a80090056007c008823715c102163c687070f5900a6015801f0052004203fc01f00fd00a61ab96b50c0a0dbc2e2401f818e00241e4800700520e3c1d98219095e007c1a18161010a21641814085801200ac032934729f20f5457380d32819007e00483b300520f240158065003e222ca7c926f160d007e00483b300560194a2b8085003e2c244a88136810b0024014802b11e245ec27e88f90e460ecc1c7808d010a2bbc95087bb06922b8c04c8ac1016a2a041098704805300241c783c9019200ac03287f507a2214442991cf12de026c8b7917703fe00a204dc00901750236004802b015201941d987f4810b00241a1834d15dd01fe015824a80f7002407e40678012041cb4f404d818e0232024c0491cb207c2015c02b07921ee4033802b009a021406980c7001201ec03f804d03e2040c1184085842e0ecc1e480f7020a222c228828e80cf002403d804d00fe019c54e407f801201340dd823080cf00240cb802b00fe026c1e482bb29ae0d5c44584ef01ae016c05280672c320d9203fc00900560f2486b91dd15ee1f2c39996d32d86215444587d5037607540808a9c80f70024026802b079201ec55a807f044a03644288af7287a021203fc009156a2cd419f83032cae2c1a03dc04d00fe002401596af11f21c8c47a88c70de6085c03d81d50e1e1b0cb0c96d3155501ee004802b2d5e23e4391807b017e4bfc04c90d7152902fe05f802a810b435c04240bf80120f24143888b14fe1df4577407b80560f2406c404d80f60134073800900560e3c05f877d160d02fe01586f3119e260c0b38335017e03fa073c009005602ee8f58ab4810b002404c404d810a00ac1d9813f009902161ab802a809b00240268b2e80ff20a4015407b8012031c15d809b05ba01ec0cb802b0792298c02780bb0bee059c0ea901500fe298424f91cb010a3f7205dc00900f6026c02783d50e02406203dc009018e039c04d802b07921ee405d94f703ba060c1bd807b01460a7402540ff801200ac8b18a9c81f7060c05f40e7801203fc18181e7005603ec08680e700ed0436b5788f90e4658ca07fc00901f60c0c55a948900122ad418188f71022563458340fb80120c0c04d802b01f60ecc1ea87010c0a1ec447a87d701fe2cbc0f6909a81ff031c00483030c0a026c15d821703ce128c22885d3023207dc88d40fb818e0024181809b00560aec30282dd0bee0ce4257816701a603dc59781ed09ca24a458340f783ce5abc37988f50fae03ea05dc009079205b454e8a972d5e4fb407f409b8012026c01583c901ee02ec13b8b2f0c0e0b4a07bc00900560f240038a9d0de618240b6812a817726cc015409b862e03ba045c49f08420c2a041c009000629c4004800325561bb40af8f7a80cf07540278129219900ae0048067162a1bcc3048b0107721ec447987d50056020c0048a99009e03da041c009000e08c40c1823503aa028c80f402b8012019c58a860916020ee437987b111ee204455785112a525a0c4458a9902ce001c0158b1703aa028c114402b818e001c0ee80bb0056127c146406780ce03bc00181d5013603cc0458fdd0682020a045c009093e3e3404586f3242a407a04dc0c70012059c97a810f0ece3f7424f85670842043404d8034821f002455688cf160d043624f87dd0842101418540678012000c19880f30462040c0418fdd093e159c0aa842100ce044c18540838012020c3b38b0f204a2a5a085c0c725fa2842082c217135d040e063800901360c5c0e1805a81ff00240ea876706221e4207bc00901ee2c0207ec0d700b503de0b681d51505000609480a30d62038c00092f5056e101404940f1801203fc8a2830d1e8103be00482308053462c01440bd862e02f203ac075113903b6010817681d7000c2a440e985821662073c60502c9037e003825681bb00840e640b9800602e206dc31706e902fe00380be81930efc00483b3155d031e004831f09960c7ca2540bf8042074205cc009011e1ee4160800700ca0c845068c3c810b002404c88cd010700243b38b0880ff0da47f2406380120a54b7580c70239018618f80f50402) (q (ReplayFast.packedGroup 6 0x11cc0348065066215ac072401b800a000c02680108027001c19780a9002601dc0038005000603cc00d8b568027001401b84ef0006004415d80d700b611dc012400580f2013c00280d50025005e1e186b126da020a002c197002e001406b8c83000e01ba002c00501e6001c027801700ee00c40cb806b004e0cd400680911d46554c18a90251851009e018819700d6001c00b8077032e01540278073000a050c9da8027073a0e643fc8071180e473c1ad893701523cd2018c007032e01ac00b807705c60d4c0a4873f0dda3daca8d81d51ef5005e002832f032e013c068800d002b0f0c029951b2d6d0016002888b0b26003400b800580f203540188005011e39b2002c005009e0354018819700d600cc0a1800d0062001406a87b92a360054047835720c100ce0478f54806303540278079002600c40028035275a065c0a9951b00d6036402787b900660c544ed4035809e0032019c7a1001a580424581e1025100c63dc819723ba03540278079001a001400986b10122546c03581af29f9009e0278032800f03140034015804e0142009ce6d03c239ba006c1d5202a002e0f08098800f003400980070006002c5ed4013802a001c0018013001a002e005800505ce0112009c07f16f1002e006800700060054009803100160202019c079036900c65bc90251a2d004e688807f1c69002e40188070fd623ac005839d27ee46b4688400b97b6002c68b400d81e6001a005c07901aa012c0204007802a004c047800b014a11f4003895b03c2007a003c08f08fa001c00f81dd016e222a005c013011e002c003800d1de207dc01a888b01c6077477681e31c7d003600a804b01960054142400b8026023c00a81e1001611c4018804f001a3bc4147804b019626cc68840318026023c0058471002a07845bc8bb90096015c7788bd503ee0a3c5eb400b8026023c00a81e1001658040ea803116f2012c7734031809e003409490148027002c00a81df0062001c0098085064e02640dc975d02a6032404a40138026036424580e7009100c60058015006200e424580a5013e00cc03140398086039c03680e3018500c601c82bb05fe09fa005c015019a027401c8015019a002c23d803103560244057403183be0334005847b003e1e8401f803b207a00c201dc05f019a002c051803a80bf077c066800b08f6007c3d0803f01ee017c03d8066807f008401f829f01163f7204ec2bb05821baa04cc1d501aa4032042c1e1111602141c7824c809303540248eee811b033c7e94049802201e402781e11de239bc058895a802b00540248011011a0f241d8838f06ae02ac1e583cf1c4a0894428408d802a01240089529011a03cc6dc408d802a0124008809d1be60264700404980920ec400a80b50efa3732024c0031b72000c00a80b90132380402485e70ece595c9f080bb11e223cc8e787d5014202346c3813914fe22e46fd84bd1939005600a80cd83c2029e06a8fd0810b14f400381df1772035403c980701fa39b200ac015007708ec01ac2bb0072013c0fb82150176006400f8471051e0aec01c8019003e11c4066803517aa04b4011872501da00ea00cc1dd01ae2f5200ac08503be1ac446b849f01c602447ee868f002a013c0fb82150f0202ec19d85791bf62f540b3818500ce0e3c00c80e9014d00567ee824520323ffc7e386f50eca0052042c0f3010a027607f80e0810b000c5ed8085013903feb4095291bb503860428d6705ce40946b1833f1ac1032e0258cf480a3014467b40c78ad603bc0654063807a4984070402d818e018a012c0c70ba50016016800480130024012406b801201aa056c009015903f600482d081ef00240d340ef818e052a06bc00901ad027e004809e81130024063808881d3096400240e784ce0012028c00900a10396063837881b70024ad640d980120fa206ac211000901e603c800481a300245fa40cd818e57d2064c0092e3502fe00496ea817b002414a40bb8012132a022c009008902d6b0d80048167469400240b180124bca055d2bd000902960049782813756e40024099adc6001204ac10900090236b3b8004810b594400240838012031cad44081aade001203fd585000901f600492c080cb0024953405580120252025c0b1000901260598004808700240664041822a001201cc0c705b9003e00480c705760b7401a830b08e200e42e997bd001e15b40f8400d9116080c006402b818e0122011c0c705760b7401a804b0ad64e4200fc03d01c6012a006c005001201e40ef81711cde069c7c54005801a03cc0778009000a0c5c29e802b033e003403281d50016078400f8023093e0244358927311ae1a3c122804101a2010a020d0ed21e2436482886f30ece02aa011c0090056067c0068065226e1b2c3228b3900820bf200fc009000a07840ea802b033e003400180110aca038c1988faf025e05bc04040058012003401580030016008c00f800501ae010a00fc00900560194365801f1671008e004802b0016067c00680030022019427d80230c8a0754020808f04d90106006802b24e627ec0414023801200ac03280d1001a000c00880d5000a039487a400d801200ac03285e7018e00240158065001a2c543798609011a23d43eb94350046015420488f30faa2114478888d00820044042807f11161ee41608af11226026436786c90d8a) (ReplayFast.packedGroup 4 0x400180291691000e1d9844b000221448b7949f11161ebc2dc88550faa214c8e780030de60e3c0ec800702720754618834328361e3404b80768007112c1d9966110a100060028003006e004415d80010026003419883c30112156c08580ef0106005c005809111ae0054347809b2426036c23c8046802f0784000400d80020784003800500060032005c00b0001004e00081e1000e0014001832f001b2d3c37980010afe004c46b800c802703548484001800e001400b832f000600dc5a780130252235c27786f30001004e00280070006005c1978b4f03aa035400980f316ae1bcc8fd845f16821b0c916870101e1005e00280370036000c008833102060aec19080170e0202f407580d1018e024c23d923700b9005e00280370036000c198810301e603d400b86ed002601840128031004e012c1bf83d900a61e0a00bc00500360f0c1988003002200dc8b4801700aa008a013c0050026006c01b800300c2009407983310206061c1e1802704f200c402589a11df608545f04031800a2e045b88b792c522dba013c1b1070e2cc4b0682a2804b00140018011006e0e8484e828123f9006e00280070006075406a80d300262d3c02c80f316ae1bcc059845f12ea2d02009c0050026000c008801b010e11f401e80050026000c008801b006e))) (q (ReplayFast.packedGroup 3 0x12007c001000a53dc001400d800200140c180028017000400294f900050006000896c800b001c0028010800f029c0f08003000e002c006800f002653e40c181bb268e00bc051802d0181004e0008003111600ac0fb8261016d003e005801e801b0004006888b0eca3f74001800d0056127c007400d8006000400280a703aa12bc0068bb900ea2eb41d981610ece2e3400e810317aa0e3c10a80f8801b0004002820d0f7a2e9a005c00b014e12bc046400b800200140fb82151116077406b801923d62eea003c0010f71000e000800700061d9c61591eb1861000e0008007001612bc00181d523e630fa005c005000e) (q (ReplayFast.packedGroup 2 0x406680132669000e001800506be0042006c003000a005c00680de8007006400a8003003a058a005c0030016001c03e401d802a002c00680010006089a007c383001d006e1bd800e8033003400280cd01b9000e00680ad0005005e00680210009005600580bf00270004002934700050046000800301f6) (ReplayFast.packedGroup 1 0x680010016000c0038005001100060008fbe80170924005400d802e3992005c00d1f690016005801b001e003415340018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34334 : (runProg 6 (evenMask 217) (s34334,get4 s34334 0) p34334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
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
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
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
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s34334 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R Z7455 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4416,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u100 100),Z5215,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u45 Z2386 45),(R Z5730 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z172,Z3686,(R (R Z7654 u24 24) u88 88),Z172⟩,⟨(R u93 Z1070 93),(R Z4643 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,Z5335,Z1967,Z1967⟩,⟨(R u49 Z2588 49),Z6807,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3983,Z7756,(R Z351 u103 103)⟩,⟨Z1343,(R Z4838 u91 91),Z1343,Z1343⟩,⟨Z2146,(R Z5466 u100 100),Z2146,Z2146⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6978 u24 24) u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z543,Z4210,Z543,Z543⟩,⟨(R u93 Z1489 93),Z4964,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,(R Z5593 u91 91),Z2243,Z2243⟩,⟨(R u60 Z3062 60),(R (R Z7294 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7476 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z933,(R (R Z4482 u91 91) u103 103),Z933,Z933⟩,⟨(R Z1817 u103 103),(R Z5239 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5777 u100 100),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R (R Z7673 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1131,Z4745,Z1131,Z1131⟩,⟨Z1996,Z5368,Z1996,Z1996⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6831,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4015,Z7782,(R (R Z403 u80 80) u88 88)⟩,⟨Z1369,(R Z4863 u100 100),Z1369,Z1369⟩,⟨Z2174,(R Z5509 u91 91),Z2174,Z2174⟩,⟨(R u49 Z2907 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z574,Z4254,Z574,Z574⟩,⟨(R u93 Z1528 93),Z4985,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2259 60),Z5623,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u128 Z3195 128),Z7346,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7568 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z986 u91 91),Z4519,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1834,Z5261,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3823,Z7705,Z285⟩,⟨(R Z1173 u24 24),(R Z4787 u91 91),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2039,(R Z5419 u91 91),Z2039,Z2039⟩,⟨(R Z2731 u125 125),Z6852,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u14 Z471 14),Z4065,Z7813,(R u14 Z471 14)⟩,⟨Z1419,Z4922,Z1419,Z1419⟩,⟨Z2197,(R Z5532 u100 100),Z2197,Z2197⟩,⟨Z2965,Z7159,Z2965,Z2965⟩⟩,⟨⟨Z601,Z4314,Z601,Z601⟩,⟨(R u93 Z1581 93),Z5010,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2303 45),(R (R Z5663 u91 91) u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7412 u16 16) u80 80),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7635 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1023,(R Z4571 u100 100),Z1023,Z1023⟩,⟨Z1934,(R Z5290 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2531 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3874,Z7737,Z315⟩,⟨(R Z1304 u91 91),Z4813,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5443 u91 91),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2779,Z6872,Z2779,Z2779⟩⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,⟨Z1456,Z4941,Z1456,Z1456⟩,⟨Z2222,(R Z5559 u103 103),Z2222,Z2222⟩,⟨(R u60 Z3003 60),Z7210,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4370,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5040,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2335 45),(R Z5693 u91 91),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R (R Z7435 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R Z7459 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z883,Z4436,Z883,Z883⟩,⟨Z1765,Z5222,Z1765,Z1765⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5741,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨Z181,Z3706,(R (R Z7658 u24 24) u88 88),Z181⟩,⟨(R u93 Z1083 93),Z4687,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,(R Z5344 u103 103),Z1972,Z1972⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3990,Z7766,Z357⟩,⟨Z1348,(R Z4842 u91 91),Z1348,Z1348⟩,⟨Z2156,(R Z5473 u103 103),Z2156,Z2156⟩,⟨(R u56 Z2843 56),Z6992,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z556,Z4218,Z556,Z556⟩,⟨Z1500,(R Z4969 u100 100),Z1500,Z1500⟩,⟨Z2247,Z5601,Z2247,Z2247⟩,⟨(R u60 Z3072 60),(R (R Z7299 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R (R Z7489 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z946,(R Z4491 u91 91),Z946,Z946⟩,⟨Z1822,Z5245,Z1822,Z1822⟩,⟨(R u128 Z2469 128),(R Z5791 u103 103),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z247,Z3758,(R (R Z7678 u24 24) u88 88),Z247⟩,⟨(R Z1143 u88 88),Z4770,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2001,(R Z5376 u100 100),Z2001,Z2001⟩,⟨(R u60 Z2648 60),Z6839,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4020 u103 103),Z7791,(R u1 Z415 1)⟩,⟨Z1380,Z4870,Z1380,Z1380⟩,⟨Z2178,(R Z5513 u103 103),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z581,Z4262,Z581,Z581⟩,⟨(R u93 Z1535 93),(R (R Z4992 u91 91) u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2269,(R Z5630 u103 103),Z2269,Z2269⟩,⟨(R Z3209 u125 125),Z7356,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7572 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z992,Z4527,Z992,Z992⟩,⟨Z1838,(R (R Z5269 u100 100) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2516 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,Z7709,(R Z294 u78 78)⟩,⟨Z1194,Z4797,Z1194,Z1194⟩,⟨(R u56 Z2044 56),Z5424,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2746 56),Z6857,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4073 u91 91),Z7821,(R u14 Z478 14)⟩,⟨Z1424,Z4926,Z1424,Z1424⟩,⟨Z2204,Z5536,Z2204,Z2204⟩,⟨Z2989,(R (R Z7188 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z611,(R Z4322 u91 91),Z611,Z611⟩,⟨Z1606,(R Z5016 u100 100),Z1606,Z1606⟩,⟨(R u109 Z2314 109),(R (R Z5667 u91 91) u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R (R Z7417 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R (R Z7639 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1030,(R Z4590 u103 103),Z1030,Z1030⟩,⟨Z1943,Z5298,Z1943,Z1943⟩,⟨(R u113 Z2551 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z323,Z3878,Z7742,Z323⟩,⟨Z1321,Z4820,Z1321,Z1321⟩,⟨(R u45 Z2090 45),(R Z5447 u91 91),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2783 u120 120),(R (R Z6935 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z513,Z4102,Z513,Z513⟩,⟨(R (R Z1464 u91 91) u124 124),Z4947,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨Z2229,Z5566,Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z7243,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z750 u13 13),Z4379,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5195,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5709 u100 100) u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3393,(R (R Z7439 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R (R Z7464 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z920,Z4450,Z920,Z920⟩,⟨Z1788,(R Z5227 u103 103),Z1788,Z1788⟩,⟨(R u109 Z2412 109),(R (R Z5761 u100 100) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z190 u100 100),Z3712,(R (R Z7663 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1102,Z4736,Z1102,Z1102⟩,⟨Z1976,Z5350,Z1976,Z1976⟩,⟨(R u113 Z2612 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4002 u91 91),Z7772,(R (R Z377 u16 16) u24 24)⟩,⟨Z1355,(R Z4849 u100 100),Z1355,Z1355⟩,⟨Z2160,(R Z5481 u103 103),Z2160,Z2160⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7001,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4223 u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1504 29),Z4973,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2251,(R Z5610 u100 100),Z2251,Z2251⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R (R Z7503 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z962,(R Z4495 u91 91),Z962,Z962⟩,⟨Z1826,(R (R Z5250 u91 91) u103 103),Z1826,Z1826⟩,⟨(R Z2483 u80 80),(R Z5817 u103 103),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u14 Z261 14),Z3762,Z7688,(R u14 Z261 14)⟩,⟨(R Z1147 u88 88),(R Z4774 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2031,Z5385,Z2031,Z2031⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6843,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4043,Z7799,(R u65 Z446 65)⟩,⟨Z1384,(R Z4877 u103 103),Z1384,Z1384⟩,⟨Z2183,(R Z5521 u91 91),Z2183,Z2183⟩,⟨(R Z2942 u125 125),(R (R Z7111 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z589,(R Z4276 u100 100),Z589,Z589⟩,⟨(R u29 Z1556 29),(R Z4997 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2291 u124 124),Z5641,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7377,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,Z7589,(R u1 Z99 1)⟩,⟨Z999,(R Z4555 u100 100),Z999,Z999⟩,⟨Z1871,(R Z5275 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2521 113),Z6756,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,Z7716,(R Z299 u78 78)⟩,⟨(R Z1198 u88 88),Z4802,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,Z5432,Z2048,Z2048⟩,⟨Z2751,Z6861,Z2751,Z2751⟩⟩,⟨⟨Z495,Z4079,Z7840,Z495⟩,⟨(R u60 Z1428 60),Z4930,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2211,(R Z5544 u100 100),Z2211,Z2211⟩,⟨(R Z2993 u124 124),(R (R Z7192 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4339 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5024,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2322 109),(R Z5674 u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3671,(R (R Z7645 u24 24) u88 88),Z139⟩,⟨(R Z1037 u88 88),Z4615,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1951,(R Z5317 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2555 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,Z3882,Z7746,Z332⟩,⟨Z1328,Z4827,Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z5454 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z6939 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,⟨(R u29 Z1470 29),(R Z4954 u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z5575,Z2235,Z2235⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z7251,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4392 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1723,(R Z5200 u103 103),Z1723,Z1723⟩,⟨(R u109 Z2360 109),(R Z5715 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3417,(R (R Z7444 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,(R (R Z7470 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z929,(R Z4471 u91 91),Z929,Z929⟩,⟨(R (R Z1812 u100 100) u103 103),Z5233,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2456 u64 64),(R Z5768 u100 100),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R (R Z7668 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),Z4740,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1984,(R Z5357 u91 91),Z1984,Z1984⟩,⟨(R u113 Z2616 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,(R Z4010 u100 100),Z7777,Z383⟩,⟨Z1359,Z4853,Z1359,Z1359⟩,⟨Z2166,Z5488,Z2166,Z2166⟩,⟨Z2893,Z7016,Z2893,Z2893⟩⟩,⟨⟨Z567,Z4235,Z567,Z567⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4980,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2255,(R Z5617 u103 103),Z2255,Z2255⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7335 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7522,(R u65 Z65 65)⟩,⟨Z981,(R Z4513 u100 100),Z981,Z981⟩,⟨Z1830,(R Z5256 u91 91),Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R Z5826 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3771,Z7693,(R u14 Z267 14)⟩,⟨Z1167,Z4778,Z1167,Z1167⟩,⟨Z2035,Z5397,Z2035,Z2035⟩,⟨(R u113 Z2713 113),Z6848,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4058,Z7804,Z459⟩,⟨Z1415,Z4887,Z1415,Z1415⟩,⟨Z2187,(R Z5525 u91 91),Z2187,Z2187⟩,⟨(R u60 Z2958 60),Z7120,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z594,Z4286,Z594,Z594⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5004 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2297 45),(R (R Z5655 u91 91) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R (R Z7403 u16 16) u80 80),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7610,(R u1 Z103 1)⟩,⟨Z1009,(R Z4563 u100 100),Z1009,Z1009⟩,⟨(R u109 Z1917 109),Z5283,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2527 49),Z6766,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,Z3864,Z7733,Z308⟩,⟨(R u29 Z1255 29),Z4806,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,Z5436,Z2071,Z2071⟩,⟨Z2769,Z6867,Z2769,Z2769⟩⟩,⟨⟨Z505,Z4087,Z505,Z505⟩,⟨(R u60 Z1433 60),Z4937,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2218,Z5552,Z2218,Z2218⟩,⟨Z2997,(R (R Z7196 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4346,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u128 Z1645 128),(R Z5031 u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2331 45),(R (R Z5682 u91 91) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,Z3680,(R (R Z7649 u24 24) u88 88),Z159⟩,⟨Z1042,(R Z4627 u103 103),Z1042,Z1042⟩,⟨Z1960,Z5322,Z1960,Z1960⟩,⟨Z2575,(R (R Z6794 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z347,Z3886,Z7751,Z347⟩,⟨Z1335,Z4831,Z1335,Z1335⟩,⟨Z2133,Z5458,Z2133,Z2133⟩,⟨(R u63 Z2807 63),(R (R Z6974 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z531,Z4198,Z531,Z531⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z4958 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2239,(R Z5589 u91 91),Z2239,Z2239⟩,⟨(R u60 Z3055 60),Z7274,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4401,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z5210 u91 91),Z1756,Z1756⟩,⟨Z2382,Z5720,Z2382,Z2382⟩,⟨Z3433,(R (R Z7448 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7456 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4422 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u100 100),Z5216,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u45 Z2393 45),Z5732,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z173,Z3688,(R (R Z7655 u24 24) u88 88),Z173⟩,⟨(R u93 Z1076 93),(R Z4644 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,Z5341,Z1968,Z1968⟩,⟨(R u49 Z2589 49),Z6808,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3984,Z7757,(R Z352 u103 103)⟩,⟨Z1344,(R (R Z4839 u91 91) u100 100),Z1344,Z1344⟩,⟨Z2150,(R Z5467 u100 100),Z2150,Z2150⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6985,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨(R u93 Z1490 93),Z4966,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,(R Z5596 u91 91),Z2244,Z2244⟩,⟨(R u60 Z3066 60),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z934,(R (R Z4483 u91 91) u103 103),Z934,Z934⟩,⟨Z1819,Z5240,Z1819,Z1819⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5781 u100 100),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R Z7674 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1139,Z4746,Z1139,Z1139⟩,⟨Z1998,(R Z5373 u100 100),Z1998,Z1998⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6832,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4016,Z7784,(R (R Z404 u80 80) u88 88)⟩,⟨Z1370,(R Z4866 u100 100),Z1370,Z1370⟩,⟨Z2175,Z5510,Z2175,Z2175⟩,⟨(R Z2916 u61 61),Z7060,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z575,Z4256,Z575,Z575⟩,⟨(R u93 Z1530 93),Z4986,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2260,(R Z5625 u103 103),Z2260,Z2260⟩,⟨(R u128 Z3197 128),Z7351,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R (R Z7569 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R Z988 u91 91),(R Z4522 u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1835,Z5262,Z1835,Z1835⟩,⟨(R u113 Z2513 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z3826,Z7706,Z286⟩,⟨Z1186,Z4790,Z1186,Z1186⟩,⟨(R u56 Z2040 56),Z5420,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2734,Z6853,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z472 14),Z4066,Z7818,(R u14 Z472 14)⟩,⟨(R u60 Z1420 60),Z4923,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2198,Z5533,Z2198,Z2198⟩,⟨Z2971,(R (R Z7173 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨Z605,Z4316,Z605,Z605⟩,⟨(R u93 Z1582 93),(R (R Z5013 u100 100) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5664 u91 91) u100 100) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R (R Z7413 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R Z7636 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1024,(R Z4572 u100 100),Z1024,Z1024⟩,⟨Z1936,Z5292,Z1936,Z1936⟩,⟨(R u49 Z2532 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3875,Z7738,Z317⟩,⟨Z1307,(R Z4814 u91 91),Z1307,Z1307⟩,⟨Z2083,(R (R Z5444 u91 91) u100 100),Z2083,Z2083⟩,⟨Z2780,Z6879,Z2780,Z2780⟩⟩,⟨⟨(R Z510 u78 78),Z4095,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z4942 u100 100),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2223,(R Z5560 u103 103),Z2223,Z2223⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7232 u24 24) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4372,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5042,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5696 u91 91),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3372,(R (R Z7436 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R (R Z7461 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z894,Z4442,Z894,Z894⟩,⟨Z1770,(R Z5223 u91 91),Z1770,Z1770⟩,⟨(R u45 Z2397 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z184,Z3707,(R (R Z7660 u24 24) u88 88),Z184⟩,⟨Z1091,Z4702,Z1091,Z1091⟩,⟨Z1973,Z5345,Z1973,Z1973⟩,⟨(R u113 Z2603 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,Z3994,Z7769,Z360⟩,⟨Z1349,(R Z4843 u91 91),Z1349,Z1349⟩,⟨Z2157,Z5474,Z2157,Z2157⟩,⟨(R u56 Z2846 56),Z6993,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z559 u91 91),Z4219,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1501 29),Z4970,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2248 60),Z5602,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7300 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7490,(R u1 Z41 1)⟩,⟨Z957,(R Z4492 u91 91),Z957,Z957⟩,⟨Z1823,(R Z5247 u91 91),Z1823,Z1823⟩,⟨(R u128 Z2473 128),(R Z5794 u103 103),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u14 Z249 14),Z3759,(R (R Z7682 u24 24) u88 88),(R u14 Z249 14)⟩,⟨(R Z1144 u88 88),Z4771,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2002,(R Z5377 u100 100),Z2002,Z2002⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6840,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4023,Z7792,(R u65 Z434 65)⟩,⟨Z1381,Z4871,Z1381,Z1381⟩,⟨Z2179,Z5514,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z585,(R Z4266 u91 91),Z585,Z585⟩,⟨Z1553,(R Z4993 u91 91),Z1553,Z1553⟩,⟨Z2272,Z5632,Z2272,Z2272⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7362,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R (R Z7576 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z993,Z4531,Z993,Z993⟩,⟨Z1839,(R Z5270 u100 100),Z1839,Z1839⟩,⟨(R u113 Z2517 113),Z6753,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3832,Z7710,(R Z295 u78 78)⟩,⟨(R Z1195 u88 88),Z4799,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2045,Z5425,Z2045,Z2045⟩,⟨(R u56 Z2748 56),Z6858,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z483,(R Z4076 u91 91),Z7828,Z483⟩,⟨Z1425,(R Z4927 u100 100),Z1425,Z1425⟩,⟨Z2205,Z5537,Z2205,Z2205⟩,⟨Z2990,(R (R Z7189 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z612 u80 80),Z4326,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5019 u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2315 109),(R (R Z5670 u91 91) u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R (R Z7641 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1031,(R Z4591 u103 103),Z1031,Z1031⟩,⟨Z1945,Z5301,Z1945,Z1945⟩,⟨(R u113 Z2552 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3879,Z7743,Z328⟩,⟨Z1322,Z4821,Z1322,Z1322⟩,⟨(R u45 Z2096 45),(R Z5448 u91 91),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2784 u120 120),(R (R Z6936 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,⟨(R Z1465 u124 124),Z4950,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2230,Z5567,Z2230,Z2230⟩,⟨(R u63 Z3018 63),Z7245,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z767,(R Z4384 u100 100),Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5196 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2356 109),(R Z5710 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,(R (R Z7440 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R (R Z7465 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z921,Z4451,Z921,Z921⟩,⟨Z1789,Z5228,Z1789,Z1789⟩,⟨(R u109 Z2421 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3715,(R (R Z7664 u24 24) u88 88),(R Z191 u100 100)⟩,⟨Z1114,Z4737,Z1114,Z1114⟩,⟨Z1978,(R Z5352 u91 91),Z1978,Z1978⟩,⟨(R u113 Z2613 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4005,Z7773,(R (R Z378 u16 16) u24 24)⟩,⟨Z1356,Z4850,Z1356,Z1356⟩,⟨Z2162,(R Z5482 u103 103),Z2162,Z2162⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7002,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4224 u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1505 29),Z4974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2252 60),(R Z5611 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7320 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R (R Z7506 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z968,(R Z4496 u91 91),Z968,Z968⟩,⟨Z1827,(R Z5251 u91 91),Z1827,Z1827⟩,⟨(R u49 Z2505 49),(R Z5818 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3763,Z7689,(R u14 Z262 14)⟩,⟨Z1148,Z4775,Z1148,Z1148⟩,⟨Z2032,Z5388,Z2032,Z2032⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6844,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4044,Z7800,(R u65 Z447 65)⟩,⟨Z1385,(R Z4878 u103 103),Z1385,Z1385⟩,⟨Z2184,(R (R Z5522 u91 91) u100 100),Z2184,Z2184⟩,⟨Z2946,(R (R Z7112 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),Z4278,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5000 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5645,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7386,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7605,(R u1 Z100 1)⟩,⟨Z1003,(R Z4556 u100 100),Z1003,Z1003⟩,⟨(R u45 Z1873 45),(R Z5277 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2522,Z6757,Z2522,Z2522⟩⟩,⟨⟨Z300,Z3858,Z7720,Z300⟩,⟨(R Z1199 u88 88),(R Z4803 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2049 56),(R Z5433 u100 100),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨Z499,(R Z4081 u100 100),Z499,Z499⟩,⟨(R u60 Z1429 60),Z4931,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2212,(R Z5545 u100 100),Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R (R Z7193 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4340 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5027,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z5675 u91 91),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3331,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R (R Z7646 u24 24) u88 88),Z141⟩,⟨(R Z1038 u88 88),Z4616,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1954,Z5318,Z1954,Z1954⟩,⟨(R u113 Z2556 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,Z3883,Z7748,Z334⟩,⟨Z1329,(R Z4828 u100 100),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z5455,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,⟨(R u29 Z1473 29),Z4955,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z5579,Z2236,Z2236⟩,⟨(R (R Z3049 u91 91) u124 124),Z7257,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4394,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1735,Z5201,Z1735,Z1735⟩,⟨(R u109 Z2361 109),(R Z5717 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3424,(R (R Z7445 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7471 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z930,(R (R Z4473 u91 91) u100 100),Z930,Z930⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5235 u91 91),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2457 u16 16),(R Z5769 u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R (R Z7669 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),(R Z4741 u100 100),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1987,(R Z5358 u91 91),Z1987,Z1987⟩,⟨(R u113 Z2617 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,(R Z4011 u100 100),Z7778,Z386⟩,⟨Z1362,(R (R Z4860 u100 100) u103 103),Z1362,Z1362⟩,⟨Z2170,Z5494,Z2170,Z2170⟩,⟨(R u49 Z2895 49),Z7019,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,Z4246,Z568,Z568⟩,⟨(R u29 Z1509 29),(R Z4981 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2256 60),Z5618,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7336 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7525,(R u65 Z66 65)⟩,⟨(R Z983 u91 91),(R Z4514 u100 100),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1831,(R Z5258 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2509 113),(R Z5830 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3773,Z7697,Z270⟩,⟨(R Z1169 u24 24),Z4779,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u56 Z2036 56),Z5398,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2714 113),Z6849,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z460 14),Z4061,Z7805,(R u14 Z460 14)⟩,⟨Z1416,Z4889,Z1416,Z1416⟩,⟨Z2188,(R Z5526 u91 91),Z2188,Z2188⟩,⟨(R u60 Z2959 60),Z7129,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z595,Z4290,Z595,Z595⟩,⟨(R u29 Z1567 29),Z5005,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2298 45),(R Z5656 u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7405 u16 16) u80 80),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7628,(R u1 Z104 1)⟩,⟨(R Z1011 u24 24),(R Z4564 u100 100),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5285 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2528 49),Z6768,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3866,Z7734,Z309⟩,⟨(R u93 Z1286 93),Z4807,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5437,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2770,Z6869,Z2770,Z2770⟩⟩,⟨⟨(R Z506 u78 78),Z4088,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1450,Z4938,Z1450,Z1450⟩,⟨Z2219,Z5553,Z2219,Z2219⟩,⟨(R Z2998 u124 124),(R (R Z7197 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4350,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5034 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2332 45),(R (R Z5685 u91 91) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z161,Z3682,(R (R Z7650 u24 24) u88 88),Z161⟩,⟨(R u29 Z1044 29),(R Z4629 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z5325,Z1962,Z1962⟩,⟨(R u49 Z2578 49),Z6795,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3934 u100 100),Z7752,(R Z348 u103 103)⟩,⟨Z1336,Z4832,Z1336,Z1336⟩,⟨Z2136,Z5459,Z2136,Z2136⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6975 u24 24) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z536,Z4200,Z536,Z536⟩,⟨(R u93 Z1484 93),Z4959,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,(R (R Z5590 u91 91) u103 103),Z2240,Z2240⟩,⟨(R u60 Z3056 60),Z7280,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4402,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1757,(R Z5212 u100 100),Z1757,Z1757⟩,⟨(R u45 Z2383 45),(R Z5725 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R (R Z7450 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7457 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u100 100),Z5217,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5733,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z178,Z3689,(R (R Z7656 u24 24) u88 88),Z178⟩,⟨(R u93 Z1077 93),Z4667,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,(R Z5342 u100 100),Z1969,Z1969⟩,⟨(R u49 Z2590 49),Z6809,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3986,Z7763,Z353⟩,⟨Z1345,(R Z4840 u91 91),Z1345,Z1345⟩,⟨Z2151,(R Z5468 u100 100),Z2151,Z2151⟩,⟨(R (R Z2839 u103 103) u127 127),Z6986,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z547,(R Z4215 u100 100),Z547,Z547⟩,⟨(R u93 Z1493 93),(R Z4967 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2245 60),(R Z5598 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R (R Z7484 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z936,(R (R Z4484 u91 91) u103 103),Z936,Z936⟩,⟨Z1820,Z5241,Z1820,Z1820⟩,⟨Z2466,(R Z5789 u103 103),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R (R Z7675 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1140,Z4749,Z1140,Z1140⟩,⟨Z1999,(R (R Z5374 u100 100) u103 103),Z1999,Z1999⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6833,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4018 u103 103),Z7785,(R (R Z405 u80 80) u88 88)⟩,⟨Z1374,(R Z4868 u103 103),Z1374,Z1374⟩,⟨Z2176,(R Z5511 u100 100),Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4258,Z579,Z579⟩,⟨(R u93 Z1531 93),Z4989,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2261 60),(R Z5626 u103 103),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u128 Z3198 128),Z7353,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R Z7570 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z989,(R Z4523 u103 103),Z989,Z989⟩,⟨Z1836,Z5263,Z1836,Z1836⟩,⟨(R u113 Z2514 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z289,Z3827,Z7707,Z289⟩,⟨Z1190,(R Z4791 u103 103),Z1190,Z1190⟩,⟨Z2041,(R Z5421 u100 100),Z2041,Z2041⟩,⟨(R u56 Z2737 56),Z6854,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z475,Z4068,Z7819,Z475⟩,⟨(R u60 Z1422 60),Z4924,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,(R Z5534 u103 103),Z2199,Z2199⟩,⟨Z2978,Z7177,Z2978,Z2978⟩⟩,⟨⟨Z606,Z4318,Z606,Z606⟩,⟨(R u93 Z1593 93),(R Z5014 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5665 u91 91) u100 100),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3318,(R (R Z7415 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R Z7637 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1025,(R Z4583 u100 100),Z1025,Z1025⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨(R u113 Z2549 113),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z318,Z3876,Z7739,Z318⟩,⟨Z1315,(R Z4816 u100 100),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R Z5445 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2781 u120 120),(R (R Z6886 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4096,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1462 u91 91) u124 124),Z4943,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2224,(R Z5561 u103 103),Z2224,Z2224⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7234 u24 24) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4374 u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5045,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2337 45),(R Z5700 u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,(R (R Z7437 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7462 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z906,Z4443,Z906,Z906⟩,⟨Z1771,(R Z5225 u100 100),Z1771,Z1771⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5754 u100 100),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z188,Z3708,(R (R Z7661 u24 24) u88 88),Z188⟩,⟨Z1095,Z4734,Z1095,Z1095⟩,⟨Z1974,Z5346,Z1974,Z1974⟩,⟨(R u113 Z2604 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3996,Z7770,Z366⟩,⟨Z1353,(R Z4844 u91 91),Z1353,Z1353⟩,⟨Z2158,Z5475,Z2158,Z2158⟩,⟨(R u56 Z2852 56),Z6994,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z560,Z4220,Z560,Z560⟩,⟨(R u29 Z1502 29),(R Z4971 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2249,(R Z5608 u100 100),Z2249,Z2249⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z7495,(R u1 Z42 1)⟩,⟨Z959,(R Z4493 u91 91),Z959,Z959⟩,⟨Z1824,(R (R Z5248 u91 91) u100 100),Z1824,Z1824⟩,⟨(R u128 Z2475 128),Z5802,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u14 Z256 14),Z3760,(R (R Z7683 u24 24) u88 88),(R u14 Z256 14)⟩,⟨(R Z1145 u88 88),(R Z4772 u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,(R Z5380 u100 100),Z2003,Z2003⟩,⟨(R (R Z2676 u120 120) u124 124),Z6841,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4028,Z7794,(R u65 Z440 65)⟩,⟨Z1382,Z4874,Z1382,Z1382⟩,⟨Z2180,Z5515,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4268 u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4994 u91 91) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,Z5636,Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7364,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7580,(R u1 Z91 1)⟩,⟨Z997,Z4535,Z997,Z997⟩,⟨Z1840,(R Z5271 u100 100),Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6754,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3835,Z7712,(R Z297 u78 78)⟩,⟨(R Z1196 u88 88),Z4800,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2046 56),Z5426,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2749 56),Z6859,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z488,Z4077,Z7830,Z488⟩,⟨(R u60 Z1426 60),Z4928,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,(R Z5542 u100 100),Z2209,Z2209⟩,⟨Z2991,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z613 u80 80),(R Z4332 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5021 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2318 109),(R (R Z5672 u91 91) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R (R Z7643 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1035,(R Z4592 u103 103),Z1035,Z1035⟩,⟨Z1946,Z5305,Z1946,Z1946⟩,⟨(R u113 Z2553 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z329,Z3880,Z7744,Z329⟩,⟨Z1323,Z4824,Z1323,Z1323⟩,⟨Z2107,(R Z5449 u91 91),Z2107,Z2107⟩,⟨(R Z2786 u120 120),(R (R Z6937 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z517,Z4113,Z517,Z517⟩,⟨(R u29 Z1468 29),Z4952,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z5570,Z2231,Z2231⟩,⟨(R (R Z3046 u124 124) u127 127),Z7248,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z768,(R Z4390 u103 103),Z768,Z768⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5198 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2357 109),(R Z5711 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3399,(R (R Z7441 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7468 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z922,Z4462,Z922,Z922⟩,⟨Z1791,Z5229,Z1791,Z1791⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5763 u100 100) u103 103),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z192 u100 100),Z3716,(R (R Z7665 u24 24) u88 88),(R Z192 u100 100)⟩,⟨(R Z1116 u24 24),Z4738,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1982,(R (R Z5353 u91 91) u100 100),Z1982,Z1982⟩,⟨(R u113 Z2614 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4006,Z7774,(R (R Z379 u16 16) u24 24)⟩,⟨Z1357,(R Z4851 u103 103),Z1357,Z1357⟩,⟨Z2164,(R Z5483 u103 103),Z2164,Z2164⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7009,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),Z4227,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4977,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2253,(R Z5612 u100 100),Z2253,Z2253⟩,⟨Z3158,Z7323,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R (R Z7508 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z969,(R Z4506 u91 91),Z969,Z969⟩,⟨Z1828,(R Z5252 u91 91),Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R Z5821 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3764,Z7690,(R u14 Z264 14)⟩,⟨Z1160,(R Z4776 u103 103),Z1160,Z1160⟩,⟨(R u56 Z2033 56),(R Z5390 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u49 Z2682 49),Z6845,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4054,Z7801,(R u65 Z452 65)⟩,⟨Z1413,(R Z4881 u103 103),Z1413,Z1413⟩,⟨Z2185,(R Z5523 u91 91),Z2185,Z2185⟩,⟨(R u60 Z2947 60),(R (R Z7114 u24 24) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4282 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5002 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5653 u91 91) u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u128 Z3306 128),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,Z7607,(R u1 Z101 1)⟩,⟨Z1004,(R (R Z4559 u100 100) u103 103),Z1004,Z1004⟩,⟨(R u109 Z1905 109),Z5279,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2523 49),Z6760,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z302,Z3860,Z7721,Z302⟩,⟨Z1200,Z4804,Z1200,Z1200⟩,⟨(R u56 Z2050 56),Z5434,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2759,Z6864,Z2759,Z2759⟩⟩,⟨⟨Z500,(R Z4083 u100 100),Z500,Z500⟩,⟨(R u60 Z1431 60),Z4932,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2214,(R Z5549 u100 100),Z2214,Z2214⟩,⟨(R Z2995 u124 124),(R (R Z7194 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4342,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5029 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2329,(R (R Z5680 u91 91) u103 103),Z2329,Z2329⟩,⟨Z3333,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z149,Z3675,(R (R Z7647 u24 24) u88 88),Z149⟩,⟨(R Z1040 u88 88),(R Z4623 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R Z5319 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2557 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3884,Z7749,Z340⟩,⟨Z1330,Z4829,Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R Z5456 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z6972 u24 24) u88 88),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z524,Z4190,Z524,Z524⟩,⟨(R u29 Z1474 29),(R Z4956 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,(R Z5587 u91 91),Z2237,Z2237⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7259,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4395,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1736,Z5203,Z1736,Z1736⟩,⟨(R u109 Z2363 109),Z5718,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3427,(R (R Z7446 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7474 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z931,(R (R Z4475 u91 91) u100 100),Z931,Z931⟩,⟨(R (R Z1814 u100 100) u103 103),Z5236,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5772 u100 100),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7670 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1121 u24 24),(R Z4743 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1989,(R Z5365 u103 103),Z1989,Z1989⟩,⟨Z2626,Z6829,Z2626,Z2626⟩⟩,⟨⟨Z392,(R Z4012 u100 100),Z7779,Z392⟩,⟨Z1363,(R Z4861 u100 100),Z1363,Z1363⟩,⟨Z2171,Z5497,Z2171,Z2171⟩,⟨(R u49 Z2901 49),Z7024,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z569,Z4247,Z569,Z569⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4982,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2257,Z5619,Z2257,Z2257⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7341 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,Z7533,(R u65 Z67 65)⟩,⟨(R Z984 u91 91),(R Z4515 u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1832,Z5259,Z1832,Z1832⟩,⟨(R u113 Z2510 113),Z5855,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z3774,Z7698,Z276⟩,⟨(R Z1170 u24 24),Z4782,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2037,Z5401,Z2037,Z2037⟩,⟨(R u113 Z2719 113),Z6850,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4062,Z7806,(R u14 Z465 14)⟩,⟨(R u60 Z1417 60),Z4892,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,(R Z5527 u91 91),Z2189,Z2189⟩,⟨(R u60 Z2961 60),Z7147,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5006,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2299 45),(R Z5657 u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z7409 u16 16) u80 80),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R (R Z7633 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1017,(R Z4567 u100 100),Z1017,Z1017⟩,⟨Z1924,(R Z5286 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2529 49),Z6770,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z310,Z3868,Z7735,Z310⟩,⟨(R u93 Z1287 93),Z4808,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5438,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2777,Z6870,Z2777,Z2777⟩⟩,⟨⟨(R Z507 u78 78),(R Z4091 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1451,Z4939,Z1451,Z1451⟩,⟨Z2220,Z5554,Z2220,Z2220⟩,⟨Z2999,(R (R Z7198 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4362,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1659,Z5036,Z1659,Z1659⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5687 u91 91),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3341,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z162,Z3683,(R (R Z7652 u24 24) u88 88),Z162⟩,⟨(R u29 Z1050 29),(R Z4631 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,(R Z5332 u103 103),Z1963,Z1963⟩,⟨(R u49 Z2586 49),Z6800,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3974,Z7754,(R Z349 u103 103)⟩,⟨Z1337,Z4833,Z1337,Z1337⟩,⟨Z2138,(R Z5464 u100 100),Z2138,Z2138⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6976 u24 24) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z539,Z4202,Z539,Z539⟩,⟨(R u93 Z1485 93),Z4960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,(R Z5591 u91 91),Z2241,Z2241⟩,⟨(R u60 Z3060 60),Z7284,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4403,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1758,Z5213,Z1758,Z1758⟩,⟨(R u45 Z2384 45),(R Z5726 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3451,(R (R Z7453 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7458 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4432 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5220,Z1763,Z1763⟩,⟨(R u45 Z2395 45),Z5738,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z179,Z3703,(R (R Z7657 u24 24) u88 88),Z179⟩,⟨(R u93 Z1082 93),Z4675,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,Z5343,Z1971,Z1971⟩,⟨(R u49 Z2591 49),Z6810,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3988,Z7764,Z354⟩,⟨Z1347,(R (R Z4841 u91 91) u103 103),Z1347,Z1347⟩,⟨Z2152,(R Z5471 u100 100),Z2152,Z2152⟩,⟨(R u56 Z2841 56),Z6989,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z551,(R Z4216 u100 100),Z551,Z551⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z4968,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2246,(R Z5600 u103 103),Z2246,Z2246⟩,⟨(R u60 Z3068 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,(R (R Z7486 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z941,(R Z4486 u91 91),Z941,Z941⟩,⟨Z1821,Z5242,Z1821,Z1821⟩,⟨(R u128 Z2467 128),(R Z5790 u103 103),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R Z244 u77 77),Z3756,(R (R Z7676 u24 24) u88 88),(R Z244 u77 77)⟩,⟨(R Z1142 u88 88),Z4769,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2000,(R Z5375 u100 100),Z2000,Z2000⟩,⟨(R u56 Z2647 56),Z6837,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4019 u103 103),Z7788,(R u1 Z408 1)⟩,⟨Z1376,Z4869,Z1376,Z1376⟩,⟨Z2177,Z5512,Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z580,Z4260,Z580,Z580⟩,⟨(R u93 Z1533 93),(R Z4991 u91 91),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2262 60),(R Z5627 u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u128 Z3199 128),Z7354,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z87,Z3589,(R (R Z7571 u24 24) u88 88),Z87⟩,⟨Z991,Z4526,Z991,Z991⟩,⟨Z1837,(R Z5268 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z6748,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3829,Z7708,Z292⟩,⟨Z1193,Z4794,Z1193,Z1193⟩,⟨(R u56 Z2042 56),(R Z5423 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2742,Z6856,Z2742,Z2742⟩⟩,⟨⟨(R u14 Z476 14),Z4070,Z7820,(R u14 Z476 14)⟩,⟨(R u60 Z1423 60),(R Z4925 u91 91),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2203,Z5535,Z2203,Z2203⟩,⟨Z2982,Z7181,Z2982,Z2982⟩⟩,⟨⟨Z607,Z4320,Z607,Z607⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5015 u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u109 Z2313 109),(R (R Z5666 u91 91) u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R (R Z7416 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R (R Z7638 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1029,(R Z4584 u100 100),Z1029,Z1029⟩,⟨Z1940,Z5296,Z1940,Z1940⟩,⟨(R u113 Z2550 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3877,Z7741,Z320⟩,⟨Z1316,(R Z4818 u103 103),Z1316,Z1316⟩,⟨(R u45 Z2089 45),(R (R Z5446 u91 91) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2782 u120 120),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z4944 u103 103),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2225,(R Z5564 u103 103),Z2225,Z2225⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7241,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4376 u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5049,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5708 u100 100),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3385,(R (R Z7438 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R (R Z7463 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z907,Z4446,Z907,Z907⟩,⟨Z1772,Z5226,Z1772,Z1772⟩,⟨(R u109 Z2409 109),(R Z5759 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3710,(R (R Z7662 u24 24) u88 88),(R Z189 u100 100)⟩,⟨Z1101,Z4735,Z1101,Z1101⟩,⟨Z1975,Z5347,Z1975,Z1975⟩,⟨(R u113 Z2605 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3998,Z7771,(R (R Z374 u16 16) u24 24)⟩,⟨Z1354,(R Z4847 u91 91),Z1354,Z1354⟩,⟨Z2159,Z5479,Z2159,Z2159⟩,⟨(R (R u56 Z2861 56) u64 64),Z6995,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4222 u103 103),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4972,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u60 Z2250 60),(R (R Z5609 u100 100) u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7302 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R (R Z7501 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z960,(R Z4494 u91 91),Z960,Z960⟩,⟨Z1825,(R Z5249 u91 91),Z1825,Z1825⟩,⟨(R u128 Z2478 128),Z5809,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u14 Z258 14),Z3761,(R (R Z7685 u24 24) u88 88),(R u14 Z258 14)⟩,⟨Z1146,Z4773,Z1146,Z1146⟩,⟨Z2030,Z5384,Z2030,Z2030⟩,⟨(R (R Z2677 u100 100) u120 120),Z6842,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4031,Z7797,(R u65 Z441 65)⟩,⟨Z1383,(R Z4876 u103 103),Z1383,Z1383⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4270,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1555 29),(R Z4996 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2281,Z5638,Z2281,Z2281⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7371,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7582,(R u1 Z92 1)⟩,⟨Z998,Z4546,Z998,Z998⟩,⟨Z1844,(R Z5272 u100 100),Z1844,Z1844⟩,⟨(R u113 Z2519 113),Z6755,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3847,Z7715,(R Z298 u78 78)⟩,⟨(R Z1197 u88 88),(R Z4801 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2047 56),(R Z5431 u91 91),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2750 56),Z6860,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z489,Z4078,Z7838,Z489⟩,⟨Z1427,(R Z4929 u103 103),Z1427,Z1427⟩,⟨Z2210,(R (R Z5543 u100 100) u103 103),Z2210,Z2210⟩,⟨Z2992,(R (R Z7191 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z614 u80 80),(R Z4338 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5023,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),(R Z5673 u91 91),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R (R Z7644 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z4595,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1948,Z5313,Z1948,Z1948⟩,⟨(R u113 Z2554 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z3881,Z7745,Z331⟩,⟨Z1327,(R Z4826 u91 91),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R Z5452 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R (R Z6938 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z518,Z4114,Z518,Z518⟩,⟨(R u29 Z1469 29),Z4953,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,Z5572,Z2232,Z2232⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z7249,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4391 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1712,Z5199,Z1712,Z1712⟩,⟨(R u109 Z2358 109),(R Z5712 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3412,(R (R Z7442 u16 16) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z7469 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z926,(R Z4470 u91 91),Z926,Z926⟩,⟨Z1811,Z5230,Z1811,Z1811⟩,⟨Z2435,(R (R Z5766 u100 100) u103 103),Z2435,Z2435⟩⟩,⟨⟨(R Z193 u100 100),Z3718,(R (R Z7667 u24 24) u88 88),(R Z193 u100 100)⟩,⟨(R Z1117 u24 24),(R Z4739 u91 91),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1983,(R (R Z5355 u91 91) u103 103),Z1983,Z1983⟩,⟨(R u113 Z2615 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z4007,Z7776,Z380⟩,⟨Z1358,Z4852,Z1358,Z1358⟩,⟨Z2165,(R Z5486 u103 103),Z2165,Z2165⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7010,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨(R u29 Z1507 29),(R Z4979 u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2254 60),(R Z5615 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7332 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,Z7516,(R u65 Z64 65)⟩,⟨Z972,(R Z4508 u91 91),Z972,Z972⟩,⟨Z1829,(R Z5253 u91 91),Z1829,Z1829⟩,⟨(R u113 Z2507 113),(R Z5823 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3765,Z7691,(R u14 Z265 14)⟩,⟨Z1161,Z4777,Z1161,Z1161⟩,⟨Z2034,(R Z5392 u103 103),Z2034,Z2034⟩,⟨(R u113 Z2708 113),Z6846,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4056,Z7803,(R Z455 u77 77)⟩,⟨Z1414,Z4884,Z1414,Z1414⟩,⟨Z2186,(R (R Z5524 u91 91) u103 103),Z2186,Z2186⟩,⟨(R u60 Z2950 60),(R (R Z7116 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z593,(R Z4283 u103 103),Z593,Z593⟩,⟨(R u29 Z1565 29),Z5003,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5654 u91 91),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R (R Z7400 u16 16) u80 80),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7609,(R u1 Z102 1)⟩,⟨Z1005,(R (R Z4560 u100 100) u103 103),Z1005,Z1005⟩,⟨(R u109 Z1906 109),Z5280,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2525 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z305,Z3861,Z7730,Z305⟩,⟨Z1254,(R Z4805 u103 103),Z1254,Z1254⟩,⟨Z2052,(R Z5435 u103 103),Z2052,Z2052⟩,⟨Z2768,Z6865,Z2768,Z2768⟩⟩,⟨⟨Z501,(R Z4084 u100 100),Z501,Z501⟩,⟨(R u60 Z1432 60),Z4935,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2217,(R Z5551 u103 103),Z2217,Z2217⟩,⟨(R Z2996 u124 124),(R (R Z7195 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4343,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u128 Z1639 128),(R Z5030 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2330 45),(R (R Z5681 u91 91) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z158,Z3677,(R (R Z7648 u24 24) u88 88),Z158⟩,⟨(R Z1041 u88 88),(R Z4625 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,Z5321,Z1957,Z1957⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3885,Z7750,Z343⟩,⟨Z1333,(R Z4830 u103 103),Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5457,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2797 56),(R (R Z6973 u24 24) u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z529,Z4194,Z529,Z529⟩,⟨(R u29 Z1477 29),Z4957,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,(R (R Z5588 u91 91) u100 100),Z2238,Z2238⟩,⟨(R u60 Z3054 60),Z7266,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z776 u77 77),Z4396,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1755,Z5209,Z1755,Z1755⟩,⟨(R Z2381 u78 78),Z5719,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3432,(R (R Z7447 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7475 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z932,(R (R Z4476 u91 91) u100 100),Z932,Z932⟩,⟨(R Z1815 u100 100),(R Z5237 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5774 u100 100),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R Z7671 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1128,Z4744,Z1128,Z1128⟩,⟨Z1993,Z5366,Z1993,Z1993⟩,⟨Z2628,Z6830,Z2628,Z2628⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4013,Z7780,(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,(R Z4862 u100 100),Z1368,Z1368⟩,⟨Z2172,Z5501,Z2172,Z2172⟩,⟨(R u49 Z2902 49),Z7034,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,Z4248,Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z4983 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2258 60),Z5620,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3183 u61 61),Z7345,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R (R Z7567 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z985,(R Z4516 u100 100),Z985,Z985⟩,⟨Z1833,(R Z5260 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3810,Z7703,Z277⟩,⟨(R Z1172 u24 24),Z4784,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2038 56),Z5410,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2726 113),Z6851,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z470 14),Z4064,Z7809,(R u14 Z470 14)⟩,⟨Z1418,Z4896,Z1418,Z1418⟩,⟨Z2191,(R Z5530 u91 91),Z2191,Z2191⟩,⟨(R u60 Z2962 60),Z7148,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z600,Z4306,Z600,Z600⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5007,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2302 45),(R Z5658 u91 91),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R (R Z7634 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1018,(R Z4568 u100 100),Z1018,Z1018⟩,⟨Z1925,(R Z5287 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2530 49),Z6772,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3873,Z7736,Z314⟩,⟨(R u93 Z1299 93),Z4811,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5441,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2778,Z6871,Z2778,Z2778⟩⟩,⟨⟨(R Z508 u78 78),(R Z4092 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1453,(R Z4940 u91 91),Z1453,Z1453⟩,⟨Z2221,Z5557,Z2221,Z2221⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7199 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5037,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2334 45),(R Z5688 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R (R Z7434 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z165,Z3684,(R (R Z7653 u24 24) u88 88),Z165⟩,⟨(R u29 Z1057 29),(R Z4642 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1966,Z5334,Z1966,Z1966⟩,⟨(R u49 Z2587 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3975,Z7755,(R Z350 u103 103)⟩,⟨Z1342,Z4836,Z1342,Z1342⟩,⟨Z2145,(R (R Z5465 u100 100) u103 103),Z2145,Z2145⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6977 u24 24) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z542,(R Z4206 u91 91),Z542,Z542⟩,⟨(R u93 Z1486 93),Z4961,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R Z5592 u91 91),Z2242,Z2242⟩,⟨(R u60 Z3061 60),Z7287,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4414,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u100 100),(R Z5214 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5727 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3452,(R (R Z7454 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34334 ok34334)
