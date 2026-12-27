import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s20977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660629778496) (lf 57349) (lf 57349)) (node (lf 98967590576260) (lf 135249997512726) (lf 98967590576260) (lf 98967590576260)) (lf 1044949476249747592) (lf 17248821441)) (node (node (lf 7379382255801213173892) (lf 1269848) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7010555477762724118670) (lf 114362497499206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804116066455) (lf 3260743)) (node (node (lf 97316511015053) (lf 1130537662458789992) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362543129) (lf 936856486444400708) (lf 4362543129) (lf 4362543129)) (lf 1585320401323098192) (lf 105562780467216)) (node (node (lf 118208171548823) (lf 140746615881736) (lf 118208171548823) (lf 118208171548823)) (node (lf 9445602264933595545776) (lf 1062977062656868440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906717924) (lf 6641611579735509680158))) (node (node (node (lf 4630618117) (lf 138000521560072) (lf 4630618117) (lf 4630618117)) (node (lf 7046897703) (lf 140747555405846) (lf 7046897703) (lf 7046897703)) (lf 1071978771065159878) (lf 3260681)) (node (node (lf 24740957888517) (lf 1130504672680280102) (lf 24740957888517) (lf 24740957888517)) (node (lf 434227) (lf 135255500439656) (lf 434227) (lf 434227)) (lf 12691792317210438565960) (lf 3514795)) (node (node (lf 5570224147) (lf 7305586267904576503816) (lf 5570224147) (lf 5570224147)) (node (lf 1564851) (lf 130853695766616) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 94568200896536)) (node (node (lf 48932092846103) (lf 96766419206156) (lf 48932092846103) (lf 48932092846103)) (lf 125357748953220) (lf 16577896691) (lf 1294366))) (node (node (node (lf 1543577607) (lf 16845537300) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 114360350015526) (lf 59926403915789) (lf 59926403915789)) (lf 5839167571) (lf 3359007)) (node (node (lf 17043571204107) (lf 138005219508342) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973740197) (lf 8707691955289546227748) (lf 101716973740197) (lf 101716973740197)) (lf 1826971) (lf 3391869)) (node (node (lf 83418980840614172431630340) (lf 17180983304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074909) (lf 1153052358839484472) (lf 4094074909) (lf 4094074909)) (lf 16443547813) (lf 8265105198911463276568)) (node (node (lf 101165338640520) (lf 1153022669206519822) (lf 101165338640520) (lf 101165338640520)) (lf 48933166964805) (lf 1103514964915290292) (lf 1409068))) (node (node (node (lf 13355901063) (lf 1130531059885998102) (lf 13355901063) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 107764488110136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 102762974726246480931749908) (lf 3391803)) (node (node (lf 10671480971) (lf 1130534361507938372) (lf 10671480971) (lf 10671480971)) (node (lf 7986421799) (lf 8707745999584586399782) (lf 7986421799) (lf 7986421799)) (lf 14832803997) (lf 7822122127965194256400)) (node (node (lf 6641530511650192507012) (lf 7674728314962298044424) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516127) (lf 936857580050448454) (lf 516127) (lf 516127)) (lf 9076870068535266164902) (lf 7896071240443822080028)) (node (node (lf 8117414155484147122316) (lf 135249863294996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 48933703852041) (lf 16443580601) (lf 7822320306140008218676)))) (node (node (node (node (lf 1138821) (lf 116561655005256) (lf 1138821) (lf 1138821)) (node (lf 385063) (lf 8707610882799672016918) (lf 385063) (lf 385063)) (lf 1925323) (lf 3195139)) (node (node (lf 900803498022609028) (lf 16846258284) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8781505959783715618958) (lf 135253218738246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1108003719927611542) (lf 3539285)) (node (node (lf 114908697043081) (lf 1130534364192292972) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526425) (lf 1071964475265761348) (lf 12953526425) (lf 12953526425)) (lf 140752589668572) (lf 117657408552976)) (node (node (lf 711652314142883974) (lf 1153055654153191432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1153027620096901296) (lf 140753998102616) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906668716) (lf 95668115193886))) (node (node (node (lf 9463472261) (lf 137997836812296) (lf 9463472261) (lf 9463472261)) (node (lf 7046733833) (lf 11812503588) (lf 7046733833) (lf 7046733833)) (lf 1071978771065127054) (lf 3162383)) (node (node (lf 95117487743115) (lf 1130531060959739942) (lf 95117487743115) (lf 95117487743115)) (node (lf 133052988022930) (lf 135255903092846) (lf 133052988022930) (lf 133052988022930)) (lf 778333) (lf 3408241)) (node (node (lf 12013723795) (lf 1153003977105915912) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 1108013063494090856) (lf 1466539) (lf 1466539)) (lf 7315693637) (lf 7084360455804573614104)) (node (node (lf 48932092846089) (lf 1153049057351761932) (lf 48932092846089) (lf 48932092846089)) (lf 1468229559387750471) (lf 16309182643) (lf 117658348077086))) (node (node (node (lf 2617368583) (lf 1130504671472320532) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 17181229094) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16309215443) (lf 3195173)) (node (node (lf 9961448974183116652550) (lf 138001058037816) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 1153030367264423972) (lf 103916265447573) (lf 103916265447573)) (lf 2056395) (lf 3506557)) (node (node (lf 99516339626131) (lf 792724803009429512) (lf 99516339626131) (lf 99516339626131)) (node (lf 499741) (lf 8707755023276515573828) (lf 499741) (lf 499741)) (lf 7986798663) (lf 7822131141761518780444)) (node (node (lf 1286299) (lf 140747018534926) (lf 1286299) (lf 1286299)) (lf 57729796874311) (lf 1684411689229664342) (lf 98967723868206))) (node (node (node (lf 1677860873) (lf 140747891458070) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 127555697705016) (lf 1433647) (lf 1433647)) (lf 1098999269653364932) (lf 3408193)) (node (node (lf 11745222791) (lf 1130517868967493702) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544570687510) (lf 1153035864956862502) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 6376054815) (lf 86871082516496)) (node (node (lf 7822230220957683957892) (lf 1153029265873731592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226783) (lf 1044943972181147718) (lf 12819226783) (lf 12819226783)) (lf 15638241481) (lf 109961632350236)) (node (node (lf 10551960982613777399830) (lf 7305739396888977145876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128106595147973) (lf 135256306679992) (lf 123157382692916)))) (node (node (node (node (lf 1204363) (lf 1835104) (lf 1204363) (lf 1204363)) (node (lf 15436464295) (lf 1153022669743390742) (lf 15436464295) (lf 15436464295)) (lf 14966988999) (lf 3285391)) (node (node (lf 11476787339) (lf 16846340214) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783057) (lf 135253889826896) (lf 106114751783057) (lf 106114751783057)) (lf 48934106603545) (lf 3359067)) (node (node (lf 936828446616682632) (lf 140754334629998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516139) (lf 1044943977013116998) (lf 516139) (lf 516139)) (lf 1594336947366314084) (lf 6641530511643681980440)) (node (node (lf 963857191877664902) (lf 90169349013516) (lf 963857191877664902) (lf 963857191877664902)) (lf 1459221259681832964) (lf 131407344877742) (lf 105563719991326))) (node (node (node (lf 10000375941) (lf 1130537656016338952) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 11006574628) (lf 11745468587) (lf 11745468587)) (lf 53331750363153) (lf 3522833)) (node (node (lf 95118293082253) (lf 138001058758712) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 17181884534) (lf 29140480991253) (lf 29140480991253)) (lf 1827037) (lf 3195253)) (node (node (lf 29139004465171) (lf 101164197019656) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056347) (lf 891813887195267128) (lf 2056347) (lf 2056347)) (lf 15906709733) (lf 7822284261949826400280)) (node (node (lf 84122774184073) (lf 9530179598) (lf 84122774184073) (lf 84122774184073)) (lf 14430052551) (lf 7852433461) (lf 98967589650476))) (node (node (node (lf 9597689991) (lf 1130533258775068692) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 13960085584) (lf 103915728511141) (lf 103915728511141)) (lf 1744981) (lf 3309867)) (node (node (lf 9731956875) (lf 1130537659237564472) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 1153051257985663012) (lf 134702322458773) (lf 134702322458773)) (lf 6510321749) (lf 6641512492847125954576)) (node (node (lf 99516339658901) (lf 936845488643768328) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 8707800059272789360708) (lf 12685058221) (lf 12685058221)) (lf 15638257863) (lf 94568469331996)) (node (node (lf 10478164980977407000588) (lf 1153003977911222292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 57729259986953) (lf 17249001717) (lf 116559910174766))) (node (node (node (lf 84122371432583) (lf 1441819) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015240155303) (lf 108864805060676) (lf 105015240155303) (lf 105015240155303)) (lf 1098999269653250196) (lf 3522881)) (node (node (lf 9346855575561) (lf 1130534361642156102) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 1153051258119880742) (lf 4362543157) (lf 4362543157)) (lf 1827031) (lf 94567664025616)) (node (node (lf 47830836387863) (lf 8707754990291166740488) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047702584) (lf 1153049061244076102) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726091) (lf 1277980)) (node (node (lf 999903581552459926) (lf 8707908119275567382548) (lf 999903581552459926) (lf 999903581552459926)) (lf 128106595147913) (lf 2056427) (lf 109964048269376)))) (node (node (node (node (lf 2483101701) (lf 10402988040) (lf 2483101701) (lf 2483101701)) (node (lf 3825524773) (lf 1153030366324899862) (lf 3825524773) (lf 3825524773)) (lf 13624729743) (lf 3514795)) (node (node (lf 15944059559947) (lf 1130511269615927332) (lf 15944059559947) (lf 15944059559947)) (node (lf 864788446912544912) (lf 16375513176) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332287332425) (lf 3408225)) (node (node (lf 936845489248239752) (lf 78074452492296) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1548467) (lf 1062963873080770640) (lf 1548467) (lf 1548467)) (lf 1925351) (lf 8264852997332330070040)) (node (node (lf 31337759301653) (lf 129751768203276) (lf 31337759301653) (lf 31337759301653)) (lf 117111478853765) (lf 7315726417) (lf 109961766567966))) (node (node (node (lf 13221666949) (lf 1130512367516958732) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 11812519974) (lf 15772016811) (lf 15772016811)) (lf 14027399313) (lf 3391773)) (node (node (lf 774704907479523466) (lf 138004279984232) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987297813) (lf 828759099465728036) (lf 64324987297813) (lf 64324987297813)) (lf 1810587) (lf 3449251)) (node (node (lf 46732801155093) (lf 9127526408) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575917) (lf 8707800052675719594040) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 109961363914776)) (node (node (lf 828746454143238280) (lf 7674593210272011567118) (lf 828746454143238280) (lf 828746454143238280)) (lf 14430036103) (lf 134706483601589) (lf 109962706092076))) (node (node (node (lf 10134610055) (lf 1130494776001740822) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 15973351534) (lf 130303739076749) (lf 130303739076749)) (lf 64327403610133) (lf 3424565)) (node (node (lf 96217938927759) (lf 1130517868833275972) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 1044931881714122790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241820701) (lf 5829873768000938803216)) (node (node (lf 117110136316053) (lf 7674674271766769500168) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 1107993268392230980) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 98966515908636)) (node (node (lf 846763051944411276) (lf 114359142055956) (lf 846763051944411276) (lf 846763051944411276)) (lf 57730333745221) (lf 17249001657) (lf 105565196386356))) (node (node (node (lf 110510650499205) (lf 13154607172) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458762415) (lf 129755526299716) (lf 131404458762415) (lf 131404458762415)) (lf 65426915254295) (lf 3260741)) (node (node (lf 1225023080250851340) (lf 138004682096728) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362543129) (lf 1044936280431722552) (lf 4362543129) (lf 4362543129)) (lf 12986944728738600517712) (lf 7822230214356251344912)) (node (node (lf 5838725143) (lf 1153035862943596552) (lf 5838725143) (lf 5838725143)) (node (lf 106115691389105) (lf 140751447720016) (lf 106115691389105) (lf 106115691389105)) (lf 1941613) (lf 7084324430306089467934)) (node (node (lf 3557138469) (lf 108861718052886) (lf 3557138469) (lf 3557138469)) (lf 128107132035209) (lf 208914994790460) (lf 123158187999296))))) (node (node (node (node (node (lf 155655) (lf 116561655005256) (lf 155655) (lf 155655)) (node (lf 125356406571173) (lf 17181098006) (lf 125356406571173) (lf 125356406571173)) (lf 1044949476249731208) (lf 17248813248)) (node (node (lf 900799099506311300) (lf 2056280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 13288276038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1108007568553951430) (lf 3342663)) (node (node (lf 97316511015049) (lf 1130538761970434152) (lf 97316511015049) (lf 97316511015049)) (node (lf 106115288703129) (lf 107763951403076) (lf 106115288703129) (lf 106115288703129)) (lf 141302345474257) (lf 109960827043856)) (node (node (lf 118207768879239) (lf 8707908112678497615880) (lf 118207768879239) (lf 118207768879239)) (node (lf 1153027620231151800) (lf 140753058463832) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307833233580) (lf 95668115193886))) (node (node (node (lf 2483200005) (lf 1130504670667014152) (lf 2483200005) (lf 2483200005)) (node (lf 7046750217) (lf 8707908120375079010326) (lf 7046750217) (lf 7046750217)) (lf 999913480043151502) (lf 3326217)) (node (node (lf 9887580933094851559428) (lf 1130511269750145062) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 17181769832) (lf 12148170899) (lf 12148170899)) (lf 12691792317210438565912) (lf 3539297)) (node (node (lf 10134659219) (lf 7674521149379438624776) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 17181311064) (lf 1564843) (lf 1564843)) (lf 7852597349) (lf 95667712540696)) (node (node (lf 31337759285257) (lf 1153022669072302092) (lf 31337759285257) (lf 31337759285257)) (lf 1026937276696404100) (lf 16443662547) (lf 7896161313535881281566))) (node (node (node (lf 2617319431) (lf 1130494775867523092) (lf 2617319431) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 11140792358) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14430150867) (lf 3408159)) (node (node (lf 17043571204103) (lf 17181925552) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973740181) (lf 1153022670682914852) (lf 101716973740181) (lf 101716973740181)) (lf 1728715) (lf 3416479)) (node (node (lf 86321931657363) (lf 792723703497785352) (lf 86321931657363) (lf 86321931657363)) (node (lf 499765) (lf 1153055657374416952) (lf 499765) (lf 499765)) (lf 15369543845) (lf 6641539521041959993372)) (node (node (lf 101165338624136) (lf 882783598196326414) (lf 101165338624136) (lf 101165338624136)) (lf 57729259987013) (lf 2023543) (lf 116559775957036))) (node (node (node (lf 13356032135) (lf 1130533258909286422) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 108863999754296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 134704470319301) (lf 3506491)) (node (node (lf 11745222795) (lf 1130537660042870852) (lf 11745222795) (lf 11745222795)) (node (lf 7986421783) (lf 1153029267886997542) (lf 7986421783) (lf 7986421783)) (lf 123160135106716) (lf 85771570872336)) (node (node (lf 7822122132367603810436) (lf 882780299661443080) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243487) (lf 8560226107782356140102) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 105563585773596)) (node (node (lf 34636696838159) (lf 17181081620) (lf 34636696838159) (lf 34636696838159)) (lf 57729796874249) (lf 17248886969) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (node (lf 843815) (lf 7305739397988488773654) (lf 843815) (lf 843815)) (lf 1663115) (lf 3219847)) (node (node (lf 1006739467) (lf 16846274670) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 17181491270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1108007568553853078) (lf 3178841)) (node (node (lf 114910844559501) (lf 1130537662727225452) (lf 114910844559501) (lf 114910844559501)) (node (lf 105565532881048) (lf 140750643134532) (lf 105565532881048) (lf 105565532881048)) (lf 140752589668560) (lf 1179664)) (node (node (lf 7895918115861830975622) (lf 1153056753664835592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 9003074085033454960744) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 7084360459103108497438))) (node (node (node (lf 10000343173) (lf 1130531058946473992) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 101166076067876) (lf 7046897673) (lf 7046897673)) (lf 1071978770662473870) (lf 3244303)) (node (node (lf 95118293049483) (lf 1130533259983028262) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 17181818990) (lf 1482805) (lf 1482805)) (lf 761883) (lf 3457393)) (node (node (lf 14161207443) (lf 90169080578056) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 1071986465498316908) (lf 1466523) (lf 1466523)) (lf 7852564549) (lf 7379508360984463310872)) (node (node (lf 10330428896601853558792) (lf 81373390077966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1468220762355195910) (lf 9224480056519836713138) (lf 95669054717996))) (node (node (node (lf 4764852231) (lf 1130511268542185492) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 12349472824) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 14430134419) (lf 3309861)) (node (node (lf 9961448981879698046982) (lf 1130531062167699512) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 140748494929956) (lf 101716973625493) (lf 101716973625493)) (lf 1663131) (lf 3539325)) (node (node (lf 117108525670547) (lf 8707610875103090622472) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 1153030369411907652) (lf 12953559221) (lf 12953559221)) (lf 6912794663) (lf 86871887822876)) (node (node (lf 1302683) (lf 8707908115977032499214) (lf 1302683) (lf 1302683)) (lf 44535120453641) (lf 16577880279) (lf 98967723868206))) (node (node (node (lf 40133852274697) (lf 140754333909014) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049777679) (lf 129754720993336) (lf 61026049777679) (lf 61026049777679)) (lf 990909030104334484) (lf 3440961)) (node (node (lf 11745353871) (lf 138001997561926) (lf 11745353871) (lf 11745353871)) (node (lf 11437512781245633052694) (lf 140748629147686) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 15101321431) (lf 7822131135164449013776)) (node (node (lf 7822230220957885309060) (lf 7674737322161552801800) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565935485086) (lf 1062958370959065158) (lf 105565935485086) (lf 105565935485086)) (lf 128108541542600) (lf 116558702215196)) (node (node (lf 10551960982613777399822) (lf 828743701202665492) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 110514274869385) (lf 140753999036600) (lf 1474612)))) (node (node (node (node (lf 80273610948740) (lf 117661971955796) (lf 80273610948740) (lf 80273610948740)) (node (lf 126455515504774) (lf 882787996242837526) (lf 126455515504774) (lf 126455515504774)) (lf 16040730823) (lf 3293443)) (node (node (lf 13624270987) (lf 2097307) (lf 13624270987) (lf 13624270987)) (node (lf 106114751766673) (lf 17181573200) (lf 106114751766673) (lf 106114751766673)) (lf 53332287348809) (lf 3490139)) (node (node (lf 7674638247921714299016) (lf 140754334679156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 417835) (lf 1062958375522631750) (lf 417835) (lf 417835)) (lf 1892581) (lf 7084252369413516525592)) (node (node (lf 963857191810515078) (lf 11812306956) (lf 963857191810515078) (lf 963857191810515078)) (lf 11953940565910847266820) (lf 7449976937) (lf 7896071241543333707806))) (node (node (node (lf 11074117765) (lf 1130538755527983112) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 127554355527716) (lf 11611234443) (lf 11611234443)) (lf 5436416017) (lf 3178773)) (node (node (lf 95118293049477) (lf 138001864065092) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 792724804888477732) (lf 64324987412517) (lf 64324987412517)) (lf 1810643) (lf 3342709)) (node (node (lf 46731190509587) (lf 107761266884616) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150015983770) (lf 8560181064089500958776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443580645) (lf 8265006119719660945432)) (node (node (lf 101715094462613) (lf 135249460641806) (lf 101715094462613) (lf 101715094462613)) (lf 13490512007) (lf 13724904574675183108148) (lf 105564659515436))) (node (node (node (lf 10134560903) (lf 1130534358286712852) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 1441880) (lf 97318390243469) (lf 97318390243469)) (lf 48933972369429) (lf 3375405)) (node (node (lf 87420906365063) (lf 1130538758749208632) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 828759099599945766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 794717) (lf 83572547584016)) (node (node (lf 117108525703317) (lf 1044931879700856840) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 1153035866970128452) (lf 12685058205) (lf 12685058205)) (lf 15638257831) (lf 95667980976156)) (node (node (lf 10478164998020038606868) (lf 11812372500) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 48933703852101) (lf 16577896681) (lf 1425454))) (node (node (node (lf 110510650499207) (lf 1441947) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524477583) (lf 114362363281476) (lf 97318524477583) (lf 97318524477583)) (lf 1761367) (lf 3547567)) (node (node (lf 44531361898509) (lf 140754334302278) (lf 44531361898509) (lf 44531361898509)) (node (lf 466997) (lf 1153055656166457382) (lf 466997) (lf 466997)) (lf 14967038111) (lf 94567664025616)) (node (node (lf 5838675991) (lf 1153030365385375752) (lf 5838675991) (lf 5838675991)) (node (lf 1441187619047702584) (lf 1153056757825585222) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726059) (lf 116558702215196)) (node (node (lf 999903581552459918) (lf 1153049057888632852) (lf 999903581552459918) (lf 999903581552459918)) (lf 128107132035269) (lf 7852630109) (lf 109964048269376)))) (node (node (node (node (lf 4630585349) (lf 16845438984) (lf 4630585349) (lf 4630585349)) (node (lf 2617548809) (lf 936831191771381782) (lf 2617548809) (lf 2617548809)) (lf 16040681615) (lf 3547567)) (node (node (lf 24740957888523) (lf 137999715860516) (lf 24740957888523) (lf 24740957888523)) (node (lf 105564995960976) (lf 16509747288) (lf 105564995960976) (lf 105564995960976)) (lf 53332287332377) (lf 3440993)) (node (node (lf 1204243) (lf 81372987424776) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 1071971072335528016) (lf 1548459) (lf 1548459)) (lf 1990887) (lf 86871619387416)) (node (node (lf 48929945346069) (lf 135249326424076) (lf 48929945346069) (lf 48929945346069)) (lf 125907571875973) (lf 202317522337872) (lf 116558836432926))) (node (node (node (lf 13221798021) (lf 1130531059214909452) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 101166210285606) (lf 1417261) (lf 1417261)) (lf 15101206673) (lf 3440925)) (node (node (lf 774704907278172292) (lf 138004548419692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 96768029818916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827027) (lf 3187075)) (node (node (lf 29139004465157) (lf 127552476479496) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575901) (lf 1153035866164822072) (lf 4362575901) (lf 4362575901)) (lf 15906676933) (lf 123155503644696)) (node (node (lf 84122707067016) (lf 747675609374965774) (lf 84122707067016) (lf 84122707067016)) (lf 1035945575462789254) (lf 16443547861) (lf 116559775957036))) (node (node (node (lf 11208351879) (lf 138000521674774) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 16376004724) (lf 130304812884109) (lf 130304812884109)) (lf 64327135043605) (lf 3359031)) (node (node (lf 10671497359) (lf 138001863344196) (lf 10671497359) (lf 10671497359)) (node (lf 9002857884217955877012) (lf 1098975077242667046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 761885) (lf 6420169578360718196752)) (node (node (lf 99516339626117) (lf 8707691939896383438856) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 140750642413636) (lf 532543) (lf 532543)) (lf 16577781959) (lf 98966515908636)) (node (node (lf 990878240020267148) (lf 9932832788) (lf 990878240020267148) (lf 990878240020267148)) (lf 48933166948361) (lf 16577798329) (lf 7822284277342989189172))) (node (node (node (lf 110511187370117) (lf 16845930564) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221903) (lf 134153572876356) (lf 131403519221903) (lf 131403519221903)) (lf 65426780905495) (lf 3293509)) (node (node (lf 1225023080250851336) (lf 17181139032) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 466969) (lf 1062950678941237304) (lf 466969) (lf 466969)) (lf 1585320401457348696) (lf 98965710602256)) (node (node (lf 87421443301523) (lf 1044909887320686600) (lf 87421443301523) (lf 87421443301523)) (node (lf 141300197744817) (lf 8707908152260916215888) (lf 141300197744817) (lf 141300197744817)) (lf 893035) (lf 94568603549726)) (node (node (lf 10773348927599370608644) (lf 10067050518) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1044949476249747652) (lf 208914994659388) (lf 1572928))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1638472) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125355869642884) (lf 8707601875600417259542) (lf 125355869642884) (lf 125355869642884)) (lf 1663051) (lf 3162371)) (node (node (lf 900803497552822404) (lf 16846225512) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781442908838841073806) (lf 127556637229126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 999917328870719638) (lf 3162443)) (node (node (lf 114908697059465) (lf 140753058881640) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526453) (lf 1044942877501489220) (lf 12953526453) (lf 12953526453)) (lf 1153045214564942032) (lf 109960827043856)) (node (node (lf 118208171532435) (lf 1153049057083326472) (lf 118208171532435) (lf 118208171532435)) (node (lf 1153027620231151792) (lf 1099008059235991640) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906717868) (lf 7822203200455068467230))) (node (node (node (lf 4630683653) (lf 1130511267736879112) (lf 4630683653) (lf 4630683653)) (node (lf 3825508361) (lf 1153049058022850582) (lf 3825508361) (lf 3825508361)) (lf 1071971074081079438) (lf 3178765)) (node (node (lf 9887652990688889487364) (lf 1130512369261789222) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308936883) (lf 135255768875116) (lf 16308936883) (lf 16308936883)) (lf 12691760790363645214744) (lf 3162467)) (node (node (lf 12013707411) (lf 675614716802023432) (lf 12013707411) (lf 12013707411)) (node (lf 1564827) (lf 1062977067220303976) (lf 1564827) (lf 1564827)) (lf 7047258181) (lf 8264925054926368129048)) (node (node (lf 48929945329673) (lf 140746884317196) (lf 48929945329673) (lf 48929945329673)) (lf 125358554259588) (lf 16577880275) (lf 116558836432926))) (node (node (node (lf 4764803079) (lf 96766955577364) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 127554489745446) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 16309199059) (lf 3440927)) (node (node (lf 25840603766799) (lf 1130511270958104632) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 8707745998485074772004) (lf 99517816152213) (lf 99517816152213)) (lf 2056403) (lf 3441021)) (node (node (lf 99516071190675) (lf 8707601867903835865096) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 7674737355146901635140) (lf 4094009373) (lf 4094009373)) (lf 7047274567) (lf 7084261378811794538524)) (node (node (lf 237595) (lf 891790797451083790) (lf 237595) (lf 237595)) (lf 40136939708425) (lf 7986896983) (lf 117659287601196))) (node (node (node (lf 7305658333200028598407) (lf 1130537656955863062) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 114361557975096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 134705007206597) (lf 3350935)) (node (node (lf 96217938911367) (lf 1130538759554515012) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986274327) (lf 1153030367398641702) (lf 7986274327) (lf 7986274327)) (lf 6510338135) (lf 6641539514444890226704)) (node (node (lf 7822230220957885309074) (lf 8560172030501967134728) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953575599) (lf 8707800060372300988486) (lf 12953575599) (lf 12953575599)) (lf 860233) (lf 109961632350236)) (node (node (lf 52228882882575) (lf 936845489449074708) (lf 52228882882575) (lf 52228882882575)) (lf 57730333745161) (lf 140753999134952) (lf 116560312827956)))) (node (node (node (node (lf 1138823) (lf 1736788) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 7674674279463350894614) (lf 127005338427527) (lf 127005338427527)) (lf 14027415751) (lf 3227907)) (node (node (lf 9597722763) (lf 16846323828) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783085) (lf 13959364688) (lf 106114751783085) (lf 106114751783085)) (lf 53332287348821) (lf 3211609)) (node (node (lf 114910844559497) (lf 1130537662861443182) (lf 114910844559497) (lf 114910844559497)) (node (lf 499755) (lf 936857585956028486) (lf 499755) (lf 499755)) (lf 140752589652176) (lf 116557896908816)) (node (node (lf 963857191877664914) (lf 78074720927756) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1459221260487163973) (lf 1153055660595642472) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 16040943791) (lf 98966650126366))) (node (node (node (lf 11074084997) (lf 1130533257969762312) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 108862657576996) (lf 3154485291) (lf 3154485291)) (lf 1712209) (lf 3408145)) (node (node (lf 86321394720901) (lf 1130534359494672422) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 135256305746036) (lf 31339638579237) (lf 31339638579237)) (lf 778323) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 91268592222216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 8707746009480191049784) (lf 2056371) (lf 2056371)) (lf 7852564517) (lf 98966247473176)) (node (node (lf 10330573028832560988180) (lf 11812323342) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1468229558448218118) (lf 2007157) (lf 7084360466799689891884))) (node (node (node (lf 4764917767) (lf 1130512368053829652) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 13154779204) (lf 97318390292645) (lf 97318390292645)) (lf 16309182611) (lf 3326245)) (node (node (lf 87420906365067) (lf 1130533261190987832) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 8707908128071660404772) (lf 134702591025317) (lf 134702591025317)) (lf 9224371956932425629850) (lf 3383707)) (node (node (lf 117110136283283) (lf 1153012773199069192) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 936856480538820676) (lf 12953559213) (lf 12953559213)) (lf 16040927463) (lf 6641602571436743295004)) (node (node (lf 1269907) (lf 82473304375316) (lf 1269907) (lf 1269907)) (lf 57730333745223) (lf 16577781975) (lf 105564793733166))) (node (node (node (lf 4899086345) (lf 16845668388) (lf 4899086345) (lf 4899086345)) (node (lf 97318524510375) (lf 135252279214136) (lf 97318524510375) (lf 97318524510375)) (lf 1098999269653364884) (lf 3473729)) (node (node (lf 6420178585566483398790) (lf 1130531063107223622) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512784544570589206) (lf 8707908129171172032550) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 1843423) (lf 86871082516496)) (node (node (lf 1237015) (lf 891787498916200456) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 140750776631366) (lf 1581121) (lf 1581121)) (lf 7315742763) (lf 117658213859356)) (node (node (lf 855771350710796430) (lf 8560117993903508357140) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107132035271) (lf 140753864818872) (lf 116560312827956)))) (node (node (node (node (lf 872488965) (lf 1130484879457419272) (lf 872488965) (lf 872488965)) (node (lf 15436406918) (lf 1153029266813255702) (lf 15436406918) (lf 15436406918)) (lf 14027382927) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 2097403) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995961004) (lf 15570108504) (lf 105564995961004) (lf 105564995961004)) (lf 53332287348761) (lf 3318163)) (node (node (lf 936845489248256140) (lf 76974940848136) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11584834534455200006170) (lf 114361021169744) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925349) (lf 7379400274593406222360)) (node (node (lf 1253401) (lf 114358605185036) (lf 1253401) (lf 1253401)) (lf 1459221260487139332) (lf 7449976913) (lf 105563719991326))) (node (node (node (lf 13221601413) (lf 140747891343368) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 135250937036836) (lf 15772000427) (lf 15772000427)) (lf 6510223377) (lf 3277077)) (node (node (lf 702640716170477700) (lf 138001998282822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 8707610890496253411364) (lf 64325255864357) (lf 64325255864357)) (lf 1810635) (lf 3252619)) (node (node (lf 29139004497941) (lf 108860778528776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 1153030368606601272) (lf 1548349) (lf 1548349)) (lf 15638241477) (lf 109961363914776)) (node (node (lf 101715094462601) (lf 17181032462) (lf 101715094462601) (lf 101715094462601)) (lf 118210990497927) (lf 16443662549) (lf 7896071249239915102252))) (node (node (node (lf 11208302727) (lf 1130537656821645332) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 15570698344) (lf 130304007577765) (lf 130304007577765)) (lf 64327403610181) (lf 3391789)) (node (node (lf 96216999387271) (lf 140754334187576) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 936845490657034278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510321693) (lf 7822104113566684741648)) (node (node (lf 99516071190661) (lf 1098975075229401096) (lf 99516071190661) (lf 99516071190661)) (node (lf 12684992669) (lf 1044942872669519940) (lf 12684992669) (lf 12684992669)) (lf 16577847527) (lf 7084360458003596869660)) (node (node (lf 10478164998020038606860) (lf 101165002326036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 57729796874309) (lf 16577896633) (lf 116559910174766))) (node (node (node (lf 110511187370119) (lf 2056368) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221927) (lf 13154058308) (lf 131403519221927) (lf 131403519221927)) (lf 65426915254343) (lf 3178821)) (node (node (lf 44531361898505) (lf 138002668650576) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 936849889374634040) (lf 3825639449) (lf 3825639449)) (lf 1826975) (lf 95667175669776)) (node (node (lf 2080563219) (lf 936823495189987336) (lf 2080563219) (lf 2080563219)) (node (lf 175926223028284) (lf 1044949469739286608) (lf 175926223028284) (lf 175926223028284)) (lf 16040943819) (lf 117658213859356)) (node (node (lf 8191210140077751713934) (lf 101165136543766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912455598217) (lf 7852630077) (lf 116561118134336)))) (node (node (node (node (lf 1409392645) (lf 1130493675550572552) (lf 1409392645) (lf 1409392645)) (node (lf 7046750245) (lf 1153035863883120662) (lf 7046750245) (lf 7046750245)) (lf 14966907023) (lf 3178761)) (node (node (lf 15944059559941) (lf 1130537657895387172) (lf 15944059559941) (lf 15944059559941)) (node (lf 105564995944592) (lf 2097240) (lf 105564995944592) (lf 105564995944592)) (lf 48933972287513) (lf 3473761)) (node (node (lf 1543675923) (lf 1153002877594271752) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 127555160834136) (lf 1548443) (lf 1548443)) (lf 1990891) (lf 6420241640352802766872)) (node (node (lf 31337759301641) (lf 17181016076) (lf 31337759301641) (lf 31337759301641)) (lf 125358554284229) (lf 202317388120144) (lf 117658348077086))) (node (node (node (lf 7231862348606289805445) (lf 1130512367651176462) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 107763280150566) (lf 24741897609229) (lf 24741897609229)) (lf 123709085524113) (lf 3490077)) (node (node (lf 774704907479523460) (lf 138004682637422) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93091568025198314593337364) (lf 1044931881579905060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827019) (lf 3219847)) (node (node (lf 46731190509573) (lf 129751499767816) (lf 46731190509573) (lf 46731190509573)) (node (lf 532541) (lf 140749837107256) (lf 532541) (lf 532541)) (lf 15906676901) (lf 1245208)) (node (node (lf 101165338640532) (lf 7674674275065304383502) (lf 101165338640532) (lf 101165338640532)) (lf 1646665) (lf 16443547829) (lf 117659287601196))) (node (node (node (lf 13355835527) (lf 1130511268676403222) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 16510222454) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 102762974726248130400632900) (lf 3424567)) (node (node (lf 11745239183) (lf 1130531062973005892) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 8707691956389057855526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101305045) (lf 6641530507245635469328)) (node (node (lf 117108525670533) (lf 1153022668803866632) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592303) (lf 1153049061109858372) (lf 4362592303) (lf 4362592303)) (lf 16577781927) (lf 105563585773596)) (node (node (lf 990895282651873428) (lf 129752305074196) (lf 990895282651873428) (lf 990895282651873428)) (lf 57729259970569) (lf 17248985321) (lf 105565196386356))) (node (node (node (lf 110511187435657) (lf 16845946950) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458746023) (lf 135253084520516) (lf 131404458746023) (lf 131404458746023)) (lf 118211661586583) (lf 3162439)) (node (node (lf 1225023080250834952) (lf 1130533264412213352) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543157) (lf 140749837828152) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348688) (lf 105562780467216)) (node (node (lf 118207768879251) (lf 1062924286098604040) (lf 118207768879251) (lf 118207768879251)) (node (lf 141300197695665) (lf 1153049061915164752) (lf 141300197695665) (lf 141300197695665)) (lf 893029) (lf 8264916051025648255006)) (node (node (lf 99517413499013) (lf 127553416003606) (lf 99517413499013) (lf 99517413499013)) (lf 936859236700815496) (lf 208914457788476) (lf 7896161332227578953792))))) (node (node (node (node (node (lf 1106053) (lf 7896161336625625464904) (lf 1106053) (lf 1106053)) (node (lf 125356406513796) (lf 1153011674626949142) (lf 125356406513796) (lf 125356406513796)) (lf 181426532737034) (lf 3187075)) (node (node (lf 900803498022609030) (lf 15838961772) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8781505959783715651726) (lf 129755660517446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1108007568553951382) (lf 3424597)) (node (node (lf 97316510998665) (lf 140754334580840) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 1062957276011003972) (lf 12416622745) (lf 12416622745)) (lf 123709958095056) (lf 116557896908816)) (node (node (lf 118208171532423) (lf 1153051256106614792) (lf 118208171532423) (lf 118208171532423)) (node (lf 1153027620231119024) (lf 140753461166168) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130307833233580) (lf 8264925058224903012382))) (node (node (node (lf 4630814725) (lf 1130512367248523272) (lf 4630814725) (lf 4630814725)) (node (lf 7046897701) (lf 91270471270436) (lf 7046897701) (lf 7046897701)) (lf 1071978771065159822) (lf 3195149)) (node (node (lf 86321394720907) (lf 137999850078246) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308920467) (lf 17181802604) (lf 16308920467) (lf 16308920467)) (lf 12691792317210304249880) (lf 3285391)) (node (node (lf 14161191059) (lf 8707538817509052563464) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 1071984266475061352) (lf 2056383) (lf 2056383)) (lf 7047258149) (lf 95667712540696)) (node (node (lf 48932092846101) (lf 8707908114877520871436) (lf 48932092846101) (lf 48932092846101)) (lf 1630279) (lf 16577880243) (lf 8265105202209998159902))) (node (node (node (lf 1543626759) (lf 138000521658388) (lf 1543626759) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 135251071254566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14295916691) (lf 3522847)) (node (node (lf 25840603750411) (lf 1130512370469748792) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 1153029267752779812) (lf 103916265447589) (lf 103916265447589)) (lf 1728667) (lf 3473789)) (node (node (lf 117108257235091) (lf 1153011673687425032) (lf 117108257235091) (lf 117108257235091)) (node (lf 499757) (lf 891820484265033796) (lf 499757) (lf 499757)) (lf 7449927751) (lf 86871887822876)) (node (node (lf 253979) (lf 936826793724870670) (lf 253979) (lf 253979)) (lf 48933703852103) (lf 7986798679) (lf 123156845821996))) (node (node (node (lf 1122313) (lf 1130538756467507222) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 12348751928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 134704470204565) (lf 3375425)) (node (node (lf 10671480967) (lf 140754334285892) (lf 10671480967) (lf 10671480967)) (node (lf 11437260579666500304918) (lf 8707800042780114944038) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 6510338079) (lf 7084261372214724771856)) (node (node (lf 7822230218758660702340) (lf 8707745983091911983112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953575583) (lf 1153035867104346182) (lf 12953575583) (lf 12953575583)) (lf 15638257865) (lf 7822320292945868685340)) (node (node (lf 10551816850382935736334) (lf 7231952420594004721684) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 114912455614661) (lf 140753999134904) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 1753174) (lf 1204359) (lf 1204359)) (node (lf 11678310534) (lf 8707691947592964833302) (lf 11678310534) (lf 11678310534)) (lf 14027415695) (lf 3260675)) (node (node (lf 13624254603) (lf 16510050422) (lf 13624254603) (lf 13624254603)) (node (lf 97318524526737) (lf 127557308317776) (lf 97318524526737) (lf 97318524526737)) (lf 48934106603593) (lf 3277145)) (node (node (lf 792713258540826760) (lf 1130538762373087342) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 516147) (lf 108863463030854) (lf 516147) (lf 516147)) (lf 942181) (lf 123154966773776)) (node (node (lf 963853893275631750) (lf 81373255860236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1459212463588810756) (lf 1153056760107286632) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16040911023) (lf 98966650126366))) (node (node (node (lf 13221568645) (lf 1130534357481406472) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 114360215797796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 6510223433) (lf 3457297)) (node (node (lf 95117487743109) (lf 1130537658029604902) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864371) (lf 17181868148) (lf 64325255864371) (lf 64325255864371)) (lf 12765570287955020955674) (lf 3178869)) (node (node (lf 1220629) (lf 11812274184) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 1153029269094957112) (lf 2056363) (lf 2056363)) (lf 6778560549) (lf 105563317338136)) (node (node (lf 10330573028832560988168) (lf 114358739402766) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12027736550504451858438) (lf 7852679221) (lf 98967589650476))) (node (node (node (lf 4765048839) (lf 1130531059751780372) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 13288996934) (lf 97318390292621) (lf 97318390292621)) (lf 1089988771796639890) (lf 3162411)) (node (node (lf 96216999387275) (lf 1130534360702631992) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 1153049058962374692) (lf 134702591025301) (lf 134702591025301)) (lf 1810525) (lf 5756068777307456864272)) (node (node (lf 86321931657349) (lf 828759097586679816) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559197) (lf 8560226106682844512324) (lf 12953559197) (lf 12953559197)) (lf 16577798375) (lf 94568469331996)) (node (node (lf 1269899) (lf 8707538824106122330132) (lf 1269899) (lf 1269899)) (lf 48933166964745) (lf 135805928259798) (lf 109962840309806))) (node (node (node (lf 79791760533807327459983364) (lf 16845684774) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403519221931) (lf 17181376568) (lf 131403519221931) (lf 131403519221931)) (lf 1098995421161226388) (lf 3506497)) (node (node (lf 1187857) (lf 1130533262130511942) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1153049059096592422) (lf 1515577) (lf 1515577)) (lf 15101321375) (lf 6641602564839673528336)) (node (node (lf 2080579607) (lf 8560181037701221892104) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047702584) (lf 8707908146763358076998) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 123155772080156)) (node (node (lf 999886538786652302) (lf 140747421188116) (lf 999886538786652302) (lf 999886538786652302)) (lf 114912455614601) (lf 2056435) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 1130485978969063432) (lf 1409359877) (lf 1409359877)) (node (lf 126455515504774) (lf 891795195497594902) (lf 126455515504774) (lf 126455515504774)) (lf 16040730767) (lf 3482023)) (node (node (lf 1155085) (lf 138000521789476) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 15838576728) (lf 97318457409680) (lf 97318457409680)) (lf 48934106505241) (lf 3375457)) (node (node (lf 936845489248256136) (lf 1152998479547695112) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1564861) (lf 1044949474571255888) (lf 1564861) (lf 1564861)) (lf 1990885) (lf 6420178589958019465240)) (node (node (lf 13745439023113) (lf 9395961868) (lf 13745439023113) (lf 13745439023113)) (lf 125908377215173) (lf 7449944145) (lf 109961766567966))) (node (node (node (lf 11074183301) (lf 138000521592844) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 17181212708) (lf 11745452171) (lf 11745452171)) (lf 15101206729) (lf 3424537)) (node (node (lf 774698310208405636) (lf 16845766744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 1153012775078117412) (lf 64325255864341) (lf 64325255864341)) (lf 2056413) (lf 3277175)) (node (node (lf 46731190542357) (lf 114358336749576) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575925) (lf 936849883469054008) (lf 4362575925) (lf 4362575925)) (lf 15638241445) (lf 7822320290746845429784)) (node (node (lf 101715094446217) (lf 738668410120208398) (lf 101715094446217) (lf 101715094446217)) (lf 15503909063) (lf 16443662517) (lf 105564659515436))) (node (node (node (lf 13355786375) (lf 140754333892628) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 15839133804) (lf 130304007577741) (lf 130304007577741)) (lf 48933972254741) (lf 3457325)) (node (node (lf 9731956871) (lf 1130512371275055172) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 96768164036646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761941) (lf 7895891089861657165840)) (node (node (lf 117108257235077) (lf 7305739390291907379208) (lf 117108257235077) (lf 117108257235077)) (node (lf 864795044384964764) (lf 1062957271447437380) (lf 864795044384964764) (lf 864795044384964764)) (lf 16040911047) (lf 7379508363183486566428)) (node (node (lf 121506572181645) (lf 107762072190996) (lf 121506572181645) (lf 121506572181645)) (lf 44535120437257) (lf 17249001705) (lf 117659421818926))) (node (node (node (lf 84122371432581) (lf 16845832248) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015240155279) (lf 127556503011396) (lf 105015240155279) (lf 105015240155279)) (lf 48934106488855) (lf 3195205)) (node (node (lf 44531361882121) (lf 138004279394392) (lf 44531361882121) (lf 44531361882121)) (node (lf 532537) (lf 101166881636408) (lf 532537) (lf 532537)) (lf 1843297) (lf 98965710602256)) (node (node (lf 5838659603) (lf 8560226073697495678984) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028280) (lf 1062963868517204048) (lf 175926223028280) (lf 175926223028280)) (lf 9224444023324234301610) (lf 6641602572536254922782)) (node (node (lf 1351717) (lf 107762206408726) (lf 1351717) (lf 1351717)) (lf 128106595131529) (lf 208914994790492) (lf 117660629778496)))) (node (node (node (node (lf 2483134469) (lf 1130494775062216712) (lf 2483134469) (lf 2483134469)) (node (lf 3825524745) (lf 1062931982679998486) (lf 3825524745) (lf 3825524745)) (lf 16040648847) (lf 3211529)) (node (node (lf 24740957921293) (lf 138000521805862) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 129757942218856) (lf 1466419) (lf 1466419)) (lf 53332287234073) (lf 3490145)) (node (node (lf 3422740499) (lf 82472499068936) (lf 3422740499) (lf 3422740499)) (node (lf 2056381) (lf 129754184122456) (lf 2056381) (lf 2056381)) (lf 133056612319460) (lf 94568200896536)) (node (node (lf 48929945346057) (lf 1153012773467504652) (lf 48929945346057) (lf 48929945346057)) (lf 116561655931012) (lf 7986913395) (lf 123155906297886))) (node (node (node (lf 1006706695) (lf 1130485979774369812) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 108862791794726) (lf 59926403964941) (lf 59926403964941)) (lf 123159329702032) (lf 3522845)) (node (node (lf 1171471) (lf 138005085290612) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 1098975077108449316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 2056415) (lf 3375485)) (node (node (lf 46732801187861) (lf 135249057988616) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 1153051259327840312) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 116558433779736)) (node (node (lf 828746454143238280) (lf 828740402667782158) (lf 828746454143238280) (lf 828746454143238280)) (lf 44535120453701) (lf 16443416757) (lf 123156845821996))) (node (node (node (lf 11208417415) (lf 137998776336406) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 2097328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 102762974726248130400632852) (lf 3359035)) (node (node (lf 96217938911371) (lf 1130533261996294212) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825524759) (lf 1153022670817132582) (lf 3825524759) (lf 3825524759)) (lf 15101304989) (lf 85771570872336)) (node (node (lf 117110136348821) (lf 7305793433487435923464) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592287) (lf 1153056757691367492) (lf 4362592287) (lf 4362592287)) (lf 15503777959) (lf 7822284264148849655836)) (node (node (lf 990895282651873420) (lf 134150351650836) (lf 990895282651873420) (lf 990895282651873420)) (lf 57730333810761) (lf 17248985273) (lf 109963242962996))) (node (node (node (lf 684626317392527492) (lf 16846028880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 17181474884) (lf 131403384938639) (lf 131403384938639)) (lf 135804116164759) (lf 3211591)) (node (node (lf 79724190736521) (lf 1130534363923857512) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 891820490170613828) (lf 3825639449) (lf 3825639449)) (lf 1585320401457315920) (lf 7822284257551779889168)) (node (node (lf 87421443301511) (lf 1107960283043397640) (lf 87421443301511) (lf 87421443301511)) (node (lf 869299194305118384) (lf 1153055658985029712) (lf 869299194305118384) (lf 869299194305118384)) (lf 892973) (lf 94568603549726)) (node (node (lf 125906229502117) (lf 129752439291926) (lf 125906229502117) (lf 125906229502117)) (lf 1044945627757707400) (lf 1711431637323710524) (lf 116561118134336))))))
set_option maxRecDepth 524288 in
private def p20977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12302c6050009184e3098004993b072464e4c938096324a622c4df188932461e78c90888b17bc2224c3f809e30fa5e1c3651785330e02f8214973307245cc412d839a04b22d5c5ef0b5507660e481d883b707240ed41e1839207822bbc5f10aed07be0e581ee83eb072c0fa41ed839607b25d6c34917592fae02f8bea9797156c5e54cc180be320a64ac05b19292f7e0318bde997f110c2414cbd82f6004a066c0cd002530260da8c0884cf102c266426184c20c6c1334693896a109a331c4af062a198c3494cab804a32aa65dc4b1197312d421146638d42198a65bc05517d532d62b78b90996701540424cb18c1219fa657c4f1090d32b62ae821099571494639412b977e0dba05ec0bd099a04ac2274ca980be313a653c545075932960718012875f11dc1d74ca38ae21332650c56f0b01327e0db8c9e883b10742664bcb80c212041dd442980720e82212c425097a10a2314c6bb0c51197e366865f06291a0e22b80250281188e311806e8ccb14c45e546238c46199434183aa88e300ac040446f88de12cc2384c9f8056021264ec4e103b5323626184bd090519de33b86bd009e323264dc4c30905326601a83a0992f19dc22b86bd0d1a129a0f8c1f118a132561398c029927151c1d64c91808a31fa647c3e90ad5323633f8c3e990332040374c8b83662fe2644c6390c85321e20f8116990b006c63b4c838aa60852640c6230cca1a0c61f4c7f8a9211d41d74c7d84ea300a63dcbdd0cfd181e303867498f314742c84c778a5611541c9448b87d630aa244c4890976122a63ac443090d31ce22b839298e3156c637c05707751ad601480ff163518ae35a862a98db002c003818898d7001c0c542dd8876168a16cc2dd06320b62634c4f10762120a633c4dd18cb13ac2834bdb80c62f6a4eac18109e6121a0d1c15309c211b20c8c19113aa06945334191834606a44ed418d8322003c0c64c6398c63194519822514d13196114822b1455318e49d8931044e24aa630c0330401066663089db14ce06644fd4c6198c227540d089cc98c3069c0cd89f498bf048c0b0458989ba141a2c2c5890a2a161262ec6c70caf1ab432b40938852108404980ec83e70c7418b84ef03e5316e070801298b3048c0c54c578a2614542c84c558c02142a629c4bf0845314604680ec988f13c42664b1b811a02da58ccb191636164c58b414b8296311a627c55d042d30361b28c0c989712c46254c4d89da141c625c4b50841143626e83a483e313d40f8450b8a1a12c42854c4989be168a32ec6b90cb9311e2708b9497c30da45f041df8392077a622c4ef0a0d310e04680b4888b11142d546b18cfe1af43584c418466004a33ec36506fd181e303867d075930fe2a583ac987b09e42c84c3b809e0eba61cc03902c530de2ac851e986b13b421142138ab201541094c3380a20242618c67d0d761872617c231050130b636286878d721a1a615c02f0745169628f85ef0b4a1332614c01f0a4e07ea5e9cbd303f5309e1ae8370984b0cec1b94c23867a17e2610c6bb0cf9307e5148a55043a28e260ec053010102f62f780bc983714941ea83908b4713b428340bd8b461332048c231012203b205cc0b9001202f2609cc1309f530660e3836102de07a2347c35d0d1d305e19e84d309ca305627e8c1386ea304634f86a10cdd303e0e581f0981b08c4146828682d7071427d845903a505960b2800b02d5302e01683898a820e1e166820681130e2418b8386810f022400380869813014c043460b80720e7a304c0050c1618225e1c28d178518de35c8636980f00045e64c058a6a0e72232c5370ad5118e23184650999300e2a98212980316fc2f44bff87da2ff62a883ba97f700e40b3468f867a0dd2308c6110d1e12925fcc123031d2fde01d801297eb14ec1ce4bf38a760e92208c40d082211f42664bf18a8600ec1d0467b8d2a19ea5f7c68d0c931af43244bed88ae1cda326c1250665185630a864c812b073c04a426d84e209b41994bcd894a2f341c946478d4e1a3a30dc64709fa186c3514be58022064a320cbe50c812fae2ae8214825304a40c44be9824606225ccc4df17312f9e1aa81dc97cb1b3434b415d82ba052c0094157828e055c00941dd89c207725f1cbd709f92f8627a81cb01d607ca5efc55f042d2f560e48bd48c6b1a9c31a4bdd8d7a19da5edc55f04292f6631c86988cab1b0c32a4bd78d821a625eac34f03bd2f4e33d86950c952f461a68bc0979f12945e6c6770d7a1a325e5c56f0b052f2632c86b90d892f1e1188282978b186436446ab812e15e45e046178c2e1aaa5dcc34517712f0e1a6837e97370c0c5cd4bc18462098a5dfc6690c731b0c31c4bbd97660dc2327c6070c9e08ba354c6a90b392eee2bf82489773136c2bf85fc976f08c41a88332976b071426d81d297671b043344bb186a605445ca4baf83be076c1a98166975b136c2fd4bab82b2070a5d4c53f07451a961b886718c3619c2288c6070d4a14425d3c12300252e960e581f29747110c23646a98d521b0636186c09743199c5cfc6cd0c812e7604b826297370d2c1bf4b9986aa077a31ec33b038a0dd404f866f03aa186630c863c972f18e4361862c83bb07240a981dc972b07240ee4501838a135419d81d289ff071c273835f03d112a628084a909fd2e4e17c837786b60dda5c8c4090841) (ReplayFast.packedGroup 6 0x63a368c1a517d91b3e36786d1026e1b72367c13f02721b3a703c3e717752f8e5f185fc9c0b0ef45f84e03860e0632700c3b307f937fe13a82109bfb00ec0f24dfb81ba04426fcc553197137de1fd80829beb17542434df38206108a6d4c0530311198e01681e584aa36a20f1c1e303ca198a6f8c67308550eb61e283ac99a304246684387870e081c6f7c2cb08d937b626d83490bf937ae5d083729bd3195c3364005800a05026f3c53b005e0fd41d0451d82721472304c02b03790e3e1f8856a82672f743048133071d323e2a88c8e9bcb14c4673856a9bc714f42c045878872046228cc5190b0d0e465e983909bc3139c1864ddf839a073c0094ddd86be0dca308c4750c2231fa6edc0630429376629d853908d10b9e1ad82e706e619743354dd78be215d42664dd5830a061c0094dd389e606040f74dd189e606046074dcf89aa17fc5ec84fc81f312a407c86318c621a8a6e6c4c3097a121a186c1eb0497190427d424784960c3412345ff868a027c0ea451d89ae16c42ff8c2d0882124422f4313928a2b341118ab4857f14742e0428986260afa142c28906460a126e5c4f102fa121a6e4c153193936ae1a98daa9b8f054c2354dc5830607026e1c4df1761370604b81d89b7f112c0964dbd86ca0a5a6ddc02b010536e63008d5a9b6f0d941a78db5861218041c14db386960c0c1c14db180b6083a6cecd9d0d8936be20580949b5b0d94148837e9b5705440ec4da98a7a08126bbc12f1aed36861b28da098f3146c63c4da789be0b726a1c22d1a85194e32f86530489369618283829b4713746ad4da185222e6a6cfc22d04910af615085b105793676343845e9b2b102c6ca46c386121b0a6cdc3430b6217ea6ccc355016207640a1814f1aaa12d403880131882360408180949b2f02bc05480129b2b034404a4d9386e236465d985fc9b1f05642364d8d89be2e645ca80310156050c00942bd86860af42fd4d8b8a7e0e826c4c559042136161aa8d849b0f086c56c46898c7e1a226c2c4df1aa9360e184837e9b0302c40ec8d8104c535fe1318d7f04b91aa626f8d6a8bef1aa42fb4d8184ba053c6bfc53d040d35f61a484db0af217f26bdc6170b35357e1a6828d1abd35e622184849aef16b416b4d75816207626b9c43b0a1535c60ac82d69adf137416e4d4f8a2e353a6b6c4df0c0235ae276850889f31b2432d84f89ad301845f44bc98afe2ee462e8244857b2f2415e4d678652097a6b2c44308d1358e191825e9ac3057c5ca4d5f86ca0e126aec6011ab1356e27585089ab313742844d578aa608426aac0b103bd354e12e82350b01354601c8bba9a9f14742c04d4d806e08026a5c5370405352626f81de894f115c2538647004a19e46394d47836231625e6c1a708ae00945e64d458a6e00b41024cc987e233220ebc03102d207240eb84cc885314d42144ba780b22e9a092c1250551337622d8cdc8997016c2654d438cbe194c1244d418066081269fc65f0d7e17e269ec541040534ee1bd8332991f14d464743a38a860e8a695c0371a5534e62798ba49a6f001c1034d35806e150416882069a6700d41cf4d318a8634be01d83a49a5b048c1658166874700ec1d14d1b8a6a0fcc64c4ba980722ea220ec5351a35106620c841c9a5714dc694c2cb040d349e29783909a4b0fcc2b54d238aa215aa66fccdf0c39348668e82150a26081c68fc2c104da083a68ec251058e080268dc3e907413466126833284ef09dc1bc829a802b00540788625807e324c618806e814b181431280a49a2f15041034d158962121a5e0c3511781344e0be812c9a2301546414d0f8a6e0812623c443188d32be2218cae9a1b12ec2834d0b836201fa684c0530105341e2a182069a0b0d341bf832304c5340e1fc856a9a0300bc1fa808299ff150c1024cfd84a6081267dc19b19f30ebc23b86118c221a02658c11d011600746584cf780a606d403f4cb199620eba67ac02d040133ce02a807e99e313c42414cef80ae0fc40414ced805e0fdc0414ceb80a201fa350c123019a3162265c27f0d410ebe02683ae89831304265842298f731ec6494ce98a623282233c4670749339e28c858099cb0d9c1c24ce3897611aa64bcc970cc1338627b860299bf308461f4c1b8042306a66ec52b0725336e01083908c1b18340644cd9805e1ada66bc057010933561b381ec99a70a8c0964cd18052020a667c05501051ade29a83a08c571adc55c460d8c561832666c4bd0a0d181e2a28606842709d41094ccb89de07ba5d4c4671751332602b8bfc998f15342124cc589ea07ba65cc5310ad532ae2ab83ba8b4317b42d085ea977714ec1d04baf8976130c21146cd814e004a361c60101111af62778ba48d77137c0ed46b9897611b235bcabd04422aca356c5a309da1a4a353c2750d43156410b40058c6a00122afc55f07751a7e2d184ed197105ae26a816a8d2b017c107469183922eba342c347177519ce2a6856a83a707140e941e7838e079a0f5c1c703d507560e281d483a307140e841e9838e07a2330c3d9195518fe339863e8c6319cc318465b8d421a7a309c6950c2518be356862e8cb31ae432c43158d860c52257c6cd095d1946366865a8c4f1a9c35b460f8d7a189a203c6bb080d181635d8604895f1a4425744078d0a101a18ac661062908be328822e800b183c002460d8c1a)) (q (ReplayFast.packedGroup 6 0xcfc11e82b5055a34fa795c1f914512ace19e85fc8cbb172c22484828c8b316c55980128b4b156c2d242e98c8a19741744315845a0cfc18a42e985420bd41744f1d89e23c7471642b38caa0c5415982449e2f2e8478b4bb594563cac5da4f458af209822d4c5a908960aa215dc2a105751a4e25886929e870fbc040444d889a16aa173c2a105e20b9a7a0c01101693cfe1d884009e7b3c9c5e28d9a8d4b3cb43524d8386ce360a79dc029016918ee2898590847f08fc32f42b18aa2147a121c2b1048506b60d6863a9e5b0d247964f3986be0dd279bc53d1e613cd60198f338a6e081a798c02d040d3cbe29b82609e5b18e43608bb5056e2eb2795c2b917593ca62dd85ec9e4f0d0426c813f03a51aae1a484db0c721b043554f258056058271cc3611c711aae18786ab0bf9341e01d8d069e47002c007807e9e4316ec28f4ec79d8e29a278fc0f5125d3c7621583b1087d092619c82489e3715c42154f19800e058a783c00d000e02da6a0cf07005a0b4a60ec1511a8236aa39dcc6d18391cce39d82fb0e653c5e1ad836e9e2b14dc29982d89e270ec4756c4f11d591e9e0b9816f0f4d3c4611b8dae9e1f10246234f0d868e15fc34285f998ba17e2783c2d31e0e08122c1c53d0b053c2e2c6858f0a3d0a06143805f0501358e04b8dae925b00c401982d8850f358c143492b927624b410e892a9e130ce41ba41ad8c6e06b26a0cf071a820b4a783c2d30a820b5a782c58514ad3c0e02c81889e030d9c5d24eff844e2b6277ec4c5096e11aa77dcebb126228ec1118a689def10fc5494b97972e03f26c3c4d91ded2af6628800718852ace0bf8cc49287250c55e8d8712a5250e4a1822304522aca77cc4d906763bde09b81d29d8f087451d420d9b5e163c009820d051507de0fb8ec69deb014402a82809ac7163c10a82808703358c1c04943928608744a44ef3874a34c401a825c9de30d440fe8eb29ddf0d9c1c14eed8ab21642775c4bd1dd302ac04a4ee78b7e0e92772cc5b19893b8e1a48bb49dc311242e585b71cc93b7e0cd891c9dbb303c02c8ba49db70d440ad80b303b13b6603f8ed70056076276bc02900fd3b5662d81ec9da72084458822b11713b46458889f043e2082048c09118a2098a767c3b11d9b13c42104ecb80520202753cea71299396e2788e5a9d930bec4984ec7825e0b4a762c051010600240764ec3889e1332760c45900093afe43788770442221275ecebd044a087c5134ebd925a08644954ebb9d76088410f893a9d772914115892c9d7304bc0df4eb795be25341128ab69d3b13d46078e9d17493ad61138a269d6700a412e4d6780be1a9a0ffc1ff1acd3ac602a821496432c8458e8593163d37066e080fc9d5f11642fd4ea988aa2cba174c16f05d136266c48ea882bf110c0af4ead975e1212755ccad17be083c02f84889d532f7c6d884249d4f251c10e89849d4b0a8c09182d29d470a8c16a4ea1867a17ea74fc5bf02b20b62719c3511c660b4a74ec17b18b508e611c85769cb7396c2424e9b882e2a4a74cc3b107f93a5e19182649d2b12cc2424e9380a201640dd4e9187621092747cbdb09113a360c183b5091107d60c081f49d172f141874e89899e2ec2743c5f1046a0cca2dec35103fe16f416a4cbd82fe32f2742c05101053a0e2bf822d04893a060ff85bd05b1316e0738c5a9a13070c68481bc9cff110c0d14e7d89b617f2652c36303d503960748ca481bf039406f4e7b83fa055416c4e7989c6133273bc14902b6004a73acbbf06e939ce5d083749ce30b6467f846e9cdf2e840f54e6d86ba0d7c3c34e6b9baa303a734c097061d1d0602f82168e770be439d47198e8205e438c40df81be004a733c1450025399615285aa9cc700dc10247bf8afe1efa3b7c4db0edd39862fe8e5f8d9619c41ba4577881215da72ec2a30025396e261842085070a0c72a82869cb32a3c517821d1481394e5ca8e5303bd395e0198d0e9cab016c10a4e53806202da728c0f71325393e71982da9c9b0ccc11a851e9c9737ac60c4d1986a20b0468c4e49812e03f2723c055041d391614c8a5e9c870b041994e1f89c2387a720c35b177938fe09785ad08dd38f61af81ea9c770a6c52f4cfd806633f26b0c3531ac138e60bc8e3789d207a271ac15908dd17fe5dc84db178a17fa719c32904c938c616282649c5f09841328231053538b627884269c570ec42444bc986922f226ccce191b31382e0118e0a8da30f6c3684c9787b2325a714c53f0739057e270815e875b01141d6451d868614726e5c44b1b95371e2218dc69a4b14d46924c73804a31ca187c349061d382602b8e089a4f009c6934d9b89ae366a642c3db190933760128cdc9a8f014c6a34d5586aa35526b0c4e11ac1389e1b386bc9c4b0d3c0ee41f589ea07d2233c53f08cd33fe01d8cfe99b30fdc66c455f80c6157a711c3671ba1388627785089c3f2e540ef808d02b93876338868e9aef0d2426d86390d82074c6bb8bac9c37135c09b834903a507d61b480eb03e9057e0af85bf08d936361aa8d8c9c3302c46d54e1789ca135427d4e1586a60772002c08b003a0012709c4e902e207a2708c0db0221383e27a8e0d81b62e926c7c5bf1b1d359e1a88d6705a90c3e26d81d485db016c62742eb85da0c3c1754e0b88b20ae40a04e0987de3342233c03908cd2fb602981230362) (q (ReplayFast.packedGroup 6 0x14d429b85db0a9e175c065811f07022c8c1ed83c1128e086475b8ddb12e5047e2eb811f019614dc2a78acb0432251208fc0cb0a6a14dc2a785d7023e2b1c10c8eb115c5047e08f857f0196075c29a85370ad214842ed85d30a9e175c1e08eb10976145455b8bcb05be281a08fc5310a6e176c2a785d71d622bc2065c1d70a6a176c2eb8b3d165e0f6c4ae81d70bae174c2ed8531167a14d459783c107a614dc2b485210e6a2cec59a8ac3167e2d0c20a8bcb1c12009c2bd857f0bea17cc4e08a110826268c1ca804701162d045ed86750c0a2b7c31484070242047c13580cb0c9e078a1c8ca2b1476086c498420b804e07ea0ebc1d70a6a14c429b85690a42176c2eb87f10722175c2a785d30bb615a429b85310a6a075c3f8852105fa2bf45978b43167e2b0c2d7857b1a4e19d461085111592082c56f4ac99caa2f6c65689c1166a09d46498b40956b135c2d88e5e87230bdc5978b3f158615fc013839092b739d428047358e6a2cf24a6c48d1c2d25167588aea8e6b3aa45a1471f977e3b8a33dc10d01050e061c089688c973c846dd46098c1225144ad8219129518263048225043e2ad2304cac104362b7228ac02704321454579864b08aa19ec1ca451583f6086415a8af289772b24572821916690e36742842a87032b1c1128b2e83af182429a85310a6e15a428a85210bb6174c2a785d7189e15fc0eb8b7f0976021c38f838d07020a344a6438d8afe1cd4381806912d2251c4ae8989004e11541c682ff17a525360438fb10da601b44b4894712ba0f0410c897317be253238fc7b91f621c7a25dc08909760a4c3dd87b9093a1c7a5bfc57f10222dfc21f8d6b0f72127c38f4b7f999e2dfc21787b91ad70a4c1c04ccf810e36d44bc8a2f044a2cea0ebc57f03ae333c21f88111b6a2dfe5178b5316fe35ac01384551f5f2f4c1ca4db5885e10d43814d6b945e2dfc15a8b3a999f15fc04482930f81075e62a84bb1f5e10ec3618d6b096612c425a84b709be3ed462a86c3052e333c1a681c3038236d4091832303ae09927dac28d1f671eec3d78f3d0e9d333e36184ed052e0d346da832306ce09942c88abd1c1210aa627c5d70a622a9a578cb3f15a2086457846098a6e15a42ed85d70c123ecc591cb3d189e2b2a304c5d70a6e176c59e8acb04322bac5918609189f08944c0460980aa313c14885690bb62fac3048cce9f67021c5658b3d04322bac59180550522313a78cc00f1e310e061a683809f633ec40d483db165d3ec64b4895d078206844b98bcb12513ebe0b18db28977137423484bb0a112b2656483c1158d39ae1b38e6a9f5b05bc1b0824a9bb313745d14ca39bb216042f88ca299133b8c64481e89f5710dc2d14d91867a15fc6c88f089b3b366c2d88d9c9f53016c6014f959f2a109269bc211041e144c69b4f118ce20dda777c34f1ddd1dbe269876e889b038c78842a7854e113211cc58d0471078e0e381e29b030d546c04cb1809632c2350c0590d412f8e2698be29f4f1db4246876a9f3b0cec7ce41ff8a6607fa64dc4f119353e964b183d512f53e8e1a281d49f4305540fe82d2807b07f401e4e9f860e3a7a7cfc00d000e02ea7cec12b03a916e60a285b892a3254410d8ad48f53139c27287a89f37134c27d4e138a7e0e92652c35f1c252e766bb830f06522e72612c35f184903160628ca4884f12fc26484269f3313c42424f6789763d9a7cbc0610775190632084fc9f2b38b41dd4f9397d6120a4a9c953073d3e4619d8c149f1f144c1dd4f8d868a074a0b1c321062e0b5205bc15103850046008800b016d049e09381629c87250c72188b91042088c44f4421897e1324210467d869619f2222c92f14aa088c51c42a5854a11127c5c3dd16993e261a8825305a207627c3c33b03a916e622585b89f0b1354268876a92a700ec4a94ec385460cb41528ec29f070cf46ee4d139952120a2dcc2a31a2514662898518888b16e42224ec79d8e28aa7c0c009000e03b2726c3511c993dfe01481149efb2a54521822114cd399e0188e669ef32d845ba83d112e9326e64d8420932b00ac7338084807b055401e4919923224547bc89949ef705e41254f7981e224da48ac0f301ea245278fc057135f00b404146418c8207a248cc9af131a03dc48c49ad935a3c7c528424b89ce092c0f44f77813e1d1a7bac35f1cdd39460168e849c870b1c7214e4f82aa051462d495386a200d401c8e4e929f2944728892e9293253c5698ad9045625224a7cf7512a608844a74f758446087c57c4f73854605140964f71830212127b7c443188e10342424f6d9cba0cca72fc33d1cbe3a824d0c9a104822aea7b5c4fd0c8207aa7b4c4b302590c36273835f06193d9e261842a9ecb036c6e94f21801e001c0b445b58b6a3c827a2c15703852f260fc822d179139f61a486390d820c3c73e80971e89383627a83671c193d8e29c82bf857e16021cbc39708d13d866308d4d03b13d7e2bf851c85d30d841744dc789c2371a7aac4e103bd1e9e7aa8f028e331e9c38c4f5d81663d6e0a781d89eb3264c49780f113593d5e016807e9eab004400780ec9ea708645174f51883e105c1fd4f4f8a7e17022d3c5a705513d361078e4700be06e27a5c33d05e2366c5d98c269ae316fc6b84f49830601440e04e6b89e639aa7a3c30b14dd36f652f8be1053534fe6de8382847b) (ReplayFast.packedGroup 6 0xe04481886117d622a410f88cb0bb2241a001c0010006209411188a3116609d42c188e10b26237a001c003109a00042f782e30036150469a82cd1dfa170200dc84d110600041d383ff00060b8c25b84c508d2006c2bc853d0b06236c47488470da206941848c9719c2230a00dc883109a00042a2800305c6006c45f88bb1042149464288c30af619d42ec85110b3e230200dc8830a8a000400d890b075a20b200dc883098a12dc234884d00020e9c1ff800305c6006c250885f1061128602484551005006e13a801b147620ba00dc59304ea24442ec801a85c73b4c41185830446235c450859304ea233a001c545109a220c1d3800107fe01241158221104a207c0018d351dfa205422b880280072094177883108aa244c40b8beb0bd1000642680011a6a302c44282e3000621241108843108e160c10988510b26214a171c84d0002302c44288c51422088445188b30426164c4704003809221344418001181622142a286610cea308400182e30ba22352171cadf11a5000e024884d110600b40008d17055622143308675184219e431a81a70d06000c6534001909a221444184c5096e11a401680490a8a268c00088e305c60ebc43284a119ee043445f44a180021282171c0490cfe2f74639885505c612864688221115e22fc2c182131216164c48642e391b60b2c484853d05be3532000c2e30002128430385d9118601242a28883075e19fc5ee84c5096e11a4086890910ad181e44180490a8a13141d384bf02da12142f785cf0aaa181c11088cf1162164c2c188cc8c0f228445184551225128617184c5096e11a4250886f044221da250c02d11060124250868b10b2013c42d810d121220fc30386608d1700b402981b519ee10e404244a190ba33dc08688b280030b8c44184c5096e11a43d1800108aa116442e884b11ea06d456e400185c61e8c25f83a71106131424184b708d200b442680490bd2219c23a88070bca000442e8ae519ed000623a804909421a343458bdd184231dc0008c7e894312fc1d384c50906012425088e490cf219c67b810d118123960168049100e2b2425244a180a6219c23a885b0942179427b837d0c051e8e25f83a7110613142418545096e11a4016884d009205b423b88e508aa33e4579816f001e3b943d148e591ca0b9445142e39106151426284b708d2213402a8cb7144e2bcc22a845911ca212c1718eb1118a144c46d4af388ee12fc1d384c5090600b40248cf9100e17a4564cafd0bc9289e25f83a71106131425b8469134632dc2418055005a2134024832f064e289c564886710ba11d422a88070bca2bcc57ec19500fe2b960868ae495e711d4603861095cb00b421e81090c060c145794ac980aa33dc082810d050e391a513ccb7109a17a2508cae511bd244e0d08cf8921f19dc66e4909805a0b2c0db88f99e46059a47ac8a30442231213ac5f104ea3bb2474c82d0b062082473c5f11bc5215e48988e71592215a46dc0371a51235e466822b105922262c18888916f0434043485f844622ba1d6cc850cea30841d6401b8092238447c8909121e006c2948c910cfe2f7463b8c73121a34d4429484d907a046e29b85f10bde046a41ec049100920e676885e311850b7e197831f05bd046e2b3851e80930124508887d10360f3c4414049942200b40248f331a0e046c4e088ec85bf04240868262823728440248d07005a3ccc08d83c31109046e4e088dc8093012402884bf142217c426485ef05be20e447685370236147a41cc04914220154452822110790b7e024805300aa20e41e6883d114e0b7c42f483d94220ef425b84c51382289c1d18c0b1bdd20e6442804900a228441de84c9097e14dc6f8411b8a9a10aa024c3bd005a020c19784c90092236c66881050129012601683bd010a06540418a11065e0c7c193832d098a004c08d88e911b633440828af30556265409681b51a820a1c1318f4d1bce22dc47a88a5107220f446b884d0092115c00248f5878222ca46dc3bd005a021450884b7098a236c6838d8f074523a650883bd021a2fc446dc8db11d223ac1df88f491d30f4c1e088e891b7235c46c83c711b52bce197831f0402081c29e826294232844702887a95e32b8c45c46af8a221aba572c583116528462f785f11422147c2ab8ae507aa0f641ee83bd15e220bc51d882095e33c7c47a810d116d284657283d907ba0e2c1de8a1115e2015c4144af195e200b44144af18a26105429e83bb10360cbc264831f1e3e3824042810d012a098c00985b904012b964428ae38a6e0ac256fc475075122f62cb88bc95bb00dc6964ac987863372158c5f10bde0ac2563c03304a6040458d4ac38b262a922c1c5f10b0528ee2f88593105a160e12a858291ef23dc1e888289423284446d83d511e9289e46483cd118d28461ec83df11b1281e2e68482938327041e183cd11b5270647583d911ad26be2f885ef0a86147a4d1c5250a46238a4aec055135d251629f8dd88e6b0d3c0ec464f88aa14ac2d94125858a0492302c92b0452088c51345f586be139c60a4407868e15fc5f141d783ae101a0b5c6690cde18e4360865b02d62eb22f9c4ef06ce303a2d7c52f1f5d008e011852d03f514561de84bb8196101e2a7856a872b3adc10f8219128d0e060cf84770949078e1298e568243152c61d411f8bae176c53740cb83ae)))) (q (q (ReplayFast.packedGroup 6 0xad644282b519b2221444a82b504ea17746888527098a12dc2348001065a0c7c16a87e48a4f214c293852d08aa234410c88ae8a5b232410c88a68a4f231410c88a2894f15fc3d742b5910a225413a8001094e208c40e8829097617744198831056a149c2a98df90ad620b429a852d1049149e000881d1046086440f44a784ea0004436822510ed109e15a888c88431da43f18f3d10110b8e6dd81bc84eb109c43a864f043a22541be82750c0613dc32782e30c2a108443788830452206c02a8387116e043442081951a02129c43d44218842229c29388f717b623aa210c3cd07b20f94210852717b6209a293c055116e04340da8d010d662702210c8a51146207c02b802f0cf50b8e2ef842084eb225430a827505c5148e0818c08884f185444242e385c622e40008897043a227a171c4bf096e0df417144218002149c291889c84eb108413a8874884321d4210842717bd1ace25f84c5196e121c2af464f800221b230ac5e3112914b62cf852d0c9e1acc30a857f041522660848eca91170d7c19d84d5111339d40ea487f886a305243ec32906360b4a433c0cb0ad5091e0fc82468d9b02b43664865801631aa430c4390805217e23d8a8290bb0a3412e485b86ca0a345e34859868a361a07cc49b01f1215e753821b04522bba368c6d1146d18ae315884f909e086477f48559a7e02221cac39514dd214e000889b1132115444e485192a228ba427cad3043a2be2426c35f1e11212e1ae8374909301f408b41d1825e025c0e845a5851a1692423c34f06fd210e17883371e2e38e241fcca51742377241ec179140520ee26a833b0be90dce6088372907316fc71a468983f22ae222fcf270d12117a41bc27b13b520be1e2893a90570d0c5de8d9a90432ecc6cd481789e63dc240ac07d0385201e5df81d28f470d9c6d246d19282086c52446b1886a13f2346ca9d14fe115c4f143919d7a0e42345c6990d82366a341c2fd06ed19de0b684fe8c830a345e8463b8b8217b2308c2cd13f5181e27584848b9f0d9c69c45af860619f22d2c365185d14a626f85088a4b12c45ca4027804e16ba250c4e706c219021c6ce8b1bd90e1e02a8c9e865f0d1c2bf84d30bf90b7e2948cda859b0b344fc847915110b3623b8475140109ee02489d708aa277a024c45908ae29ea022c46b1b1611b200dc56f0c761602000c01b10fe000468380450a8600ec7734045800201142a188db096e13142368d2e808b00046988001135e341c155804908a220f41fa83f307ce09ec41188cb119223444638523008a0b34469855d0446228213dc001107a0fcc1fa89af04f61574442822b0442207a13dc001107a0fcc197401b800226bc00d855b085a128200dc01b05be09ec2b18001065f3004683432786922ef46f6401b85be006c0008543096e1314605832685c7141c30142df9a620002166c59f18fe1ac42d9427b8036000441e83f71109046e2df82d68037006c00083871a61006e00d811b04f62bc445a427b8036046c45a8001135e155c45e401b8236006c0008dfd11de20b44668ae3045623f208dc38d074e10b42f880010bde150c16688210002341c41c827a8037046c17182df000233fc2bc832f063e0e34131842d0036149400089af1a0e00ec26484bf065a1314211858f00a203fc04680ed00fe2fdc7278583997a04b200dc01b0a4b0004288c3eb17e10b8e000842d05c626ba1c6c42d000226bc1c682e395c60b8a1c6c001085a2fc426484bf071a14446f984008a230e340008d07085a34c45f8803b063e0cb41c384011ae233cc75f44a18aaa10821c6c0011a62341c2a185f109920cc425f84b70b4a0e1c600411b80ce10b400089af17e234c41c38595071a10042ab811a871b15342a988cf043e22b21c3c0010a8600ec25b84c5070d0c9e46d846c84f7019c1978331064e390c769411b8b32165447f401b885a1082000c00100362b8c45a801b00022b8c08d842d0be2132425f858311de165413d88f08037006c1c68884884f09cc213438d8b32046a16fc5991055046e000887f003615e4288811b05be23b4250882a85bf14dc571882707f2351433982df071a23c208dc51100021494476811b0bc623ca08dc001023611944638553043e2292292cae3110a1446288852510fd15060298d0a8a4b000443e8413111514462c9801a871b00b42c584c9097e0e32250c3ad10e9006e444801a875b0fbc0868f1e8037239c45d4001803617c42f78541000214dc2a6851e800315042508001075a22e447388fd0a52012413a88a90a4a2b1c2e7883a875b150428882750002239c1d384c9097e16644558223105a0eb421145118002239c2a084a1074e012428884cb0c0e306c33a8c21187e16644554607899620dc44f803300020e9c111882100a203fc6fb45cf8cee336a250c5f10942237429b85cf0b02237a2e7c4a111ba000446c83a70be2132425f859511c222cc13dc54d0b2209ec2114541874e00042104525874e14462648c528943000446c88b30b06166446f43ad805a01440818df685c7153421042cd986e108200dc00110fd000e28985ce8003220c42683a7009217bc00083ff0006237441580450036150469a8efd109e170436881a508ae0b340df86111196240c10f8beb1151006e426800311ba000441588830092240422a8c850cea19e461086471922) (q (ReplayFast.packedGroup 6 0x344449f8cc11402010400a8a7d07ae150c00b89e1004a01bc30f8bdd19ba0f9a2a1cd11127e005c4f0819719822802296c38914d9144600a8a7d0bc22a6c6428aac87cf17845564017802e0e262f18ab0802f344449f8553002e0842162c4651469005e00b8a6c84ef0f6c54d42718bba2ac200bc88f1122089451a8a5d006e343c7998271058a2eda00ac015127e005c66c8aa0802f005c51a80150a2224fa00bc389002a24fc1fa8a910b322a946fe8a5c802b005c1f38aa1002a28d46958a6d04ee2804660841d843e291a13bc01707ce2a8454d8015146a34ac53681a900ce05b40e0821f148e320c02d827714b9005631183e715422a6c00c8cc11402067c52e8c95083a00521f3c3e7045228d21f3c01707122a6c1118a4707ce2a242a283bd0a8614b446d8d3100be29b4228891314010f9e03183e68a5b297400b8039111e08ac1148a6d11a228d21f3c38907ce2a4447386a714b90e2600b838914da14b451a8229043a24fc1c38a468a5b150c46d4389802e00e41158227044224fc51a8a4711c2150c1d18159040d010e554810d0a59005e00b8aa1008624fc1c48a8917b6088c523452d8b2e2a421c4c043127e005c5508389045629b21c4c017154215144f08a9b008624fc1f28a5d111e08a451a803b07122ab422c8cfb04462804523805f11a1010e0218a35002e2a84288ca5d043a291c1098aa90b2e164c5488de71549010e54d8a5d002e2a8402183cd07be2a241d68a9080872a6c02185111511010e52e8663154a005c55080430b322a42021c017154215142a18a5d19fa266c01789e107ea043429680831366014c6588a00802f297400b8cd9127d005e54d804313c2005c0d286d7002b26cc29a861d1a360fcc3398c8f13362aa454483cf002918764d98067152203d41f0861d191e2a2230ec03f00de18746108c3f0c4a291c63e8aa88daf278454d81a5002e010c4d9803f00ce1b5c500806100be2a2452383cf11aa03d464048d58a6a346c1f986731336005455446d793c22a6c0d280170086019c0b681bb153609dc51a841d0c47086c523441d936600fc033855300c6349454482cd01ea0f3c3114277800e019c54d89b303c6266c078841d00ca122416685530dae3494088404393c209dc003805900a2017402d8a01127e2a245238197002e23ac51a8a5d1a1e3ccc54d88e5079e010c618812084ef2a6c4788a3511e62a246418a4700762784476893f002e06941e78a5d1a1e3ccc66f80438086223c10f806f14da03bc13b88d491e700ec20e48ed91da2972478c8eb148e23be64a8a5c91d7297447588ed80a2040c67648eb843624fa474c02f00ae0fac04142739536158c1de8a7d11d22a241fd810d11d6291c1098aa904e629b41138a350cc62b0a139c21315521514476802b13c2198433a8c21192626cc1398e4691db33cc67b8195036e280467c845713c123ae2a2821d044228d4536802d0cc6302c67b8aa5155a280422a83af19f219fc0cd8bdd13c20b7c165899b04a633d2474c3ef152223a4523821d146a198c2cc8aa491d3084c473c5971551239602c805d0599238e0658f288a2b179c28a85ec8d7307bc0f684b10d7123860168cb291bb0cf473945ef9c32360218fc5ef063d1e8e1a587a28a0b1374282454180561502413c4f3104d14be26e8d64841714bc10540238572008a46cc5371e610ace19f82b2847b090411e4133804a04ca46bcbf512a50cae1958ec285cf0cdc17348d580023462469c3471d0523460008d2083ff14c40ff48cf8886208a466ce9f19fe20e21b9c37309f5232e18b8e0e91930cec1af84e710760dd40798e6e918f0cec4ad439387620e4a462c5a30302374c20a84889187123412548c186fa29220d6c135035922fe19d835f09ce05ac1ba48bd86be364245dc0db117310ec35648b78bc6297a44ec2f1067a39042fd489b913a266444d8992916b134c750412b867604ac77c48b3930228840cb89ee8a0b13ac282432d89360cb2458c4d31cbd031627380c4915f2afc56d821b12a90dc621b8c54862310f462a42498d8e1b2c32b867104920c441b848ad89be3eaa302c6051256291410d8a32915718e43608f2d176915b628682dc845f15b411748a989ba110c6fa8ba2914f13b421b8504914b0fac24148a381e22502450cf7506ed227e48f81a11271227652b889b848228a244bc05900c232ea446c57f0de122165ed885a910703ec43dc63109f902d60068007016906b60d68ee290ef37ac0f4487590722fc474f486f9aba1702436c35f1ce60312429c0db198921061b480d903d91af61b486bc83cf05b40f34833892a13ea2f9c34f09be35242f98b9490632e9476e8e1e9053139419648278896061424345f38be600c47134825867a3982411c3b11f31038e11880ab01c636ba40fc307037920765cf84fe8d7b13bc35e8ba7181d136621b850a88bf136409f845e903701ec03a801287272ebc634402180420e4a018c08d00622e9a3b4cba50d730c5c0ef46b38ade155c28f40f5952226cc07a893e8d5f0cf479c432d89a213ea002cee3000a0c3a18fc32d063e000416985c08cf713ac65f464f8d72356230ac5591bfd16ce35785b28a5b041474245278882109e26b8d9c856b00bc1cf4275856a09d4327822710ed0b561478082856b09d444a88850bba0ad4327842710ed) (ReplayFast.packedGroup 6 0x7743f58625101922663fa8d9b0fb118763d084f70c0636f230ac4f30c2a1874772889911cf0c8c76e8c4091cb0ee424448e180263a342ec88ca91b705f400948d582fa050c0de481f9db6207a468c81b07fd232e009881b1b8923262ed83fe903f05442dc8dab0156004c0c1881e916f316c0c38dd518821cda44cc7371ba9187630a861c904f223c6e981810912209c4ea805d0966004c04683128cab37441908dd303020384322852d1b7d186e273861b01890c5601588f88487267412b8a5e83db195419b835d045a090c18a40df8166004a012c36904620d54447802503da037c65e8eeb174900960bd81430049145601781c283af179c28a81d70bd9224626f888f06aa36345ca800d0a59223e1aa8f5c91170c245e1468598ba1a122c1c0ab0966160c32245af851a16ba355c6ab0d321ac242bc639173909461268251066520c60a881bc904b15fc3de47e1829e02cc39a4767825a004a2a2c4df0a891d5e0cf8a02895734cc30586ba85671b045598c2309560aca39bc40b1dd11cae34c86a31e5a3c4217cc2f91c951c5627380f48daf232444546bd8d561a62107cdb1041e017c66a42119db62ec46d58151096602ac65e8211064204b432242e985d2306235cc047018e007631c801c8d4f0d7c052c4d31b2100761a484db1dc6075408e801d0149016e1008d3d00b519f614683050cf919e63668f5a8b9717342e5851e8ceb0ee47cc466383ba0c5c6e84461985a118231ac8cb03b918962d8889c8c4702340dd8e930052004a310c1510b7236ac366818300e206ea30fc3551ae9187676d8c5a8c2b112c0c2814919a5183e35c80cd81a60332306c3671d3907b61b480df03d905760ae8c9c8bfb0d3c1b388308917015c7c7848a8adf015c65542eb84120baa2a5c275099915161aa8b9901562e5405986bc8a870e7c1ce80071f1d14b60a186448a570ec463485d7080114962598f988a4712cc411451189be141a256c07d037510762fe84d71019010e02a84e103920ec402143e780aa13c427081c90886120c6348043877209d462384090816010a1d7c49b1b36109c36484ad0cb60cb21d6c05d17f90e3e27387a4871308dc04a4387802605840b380ab1ea90e0601b8f3286270d540ef42df89ae0af617982bc851708c414542c7858e0b7c38a813f0e6d0b7e09a81390ecd0b1e3ab872b026e1f82162c56f1e3509de084802900a2310c6c6889884e7153c0658d0284e303fc76b42298a7215c428f421383b2076c18b82118962303a102c42f080d080e189820315da086c4c14203845208744a541e58bae0e4a0f1caeb1596086c4c04133922e09044c3412190ae3a9c55b8223159d03d621a84068147134c27c8d9a811710d4549406f89a62092021c5b50085018e4da88a31339016e67f803708dd015622184f1076e281a027c8b70889010e270815d1745009e5ed8f92804307f472e4017808e022c3064015802a29f400b8aa100420f6454d40258a4a303a010c021002e2a8400a8025154a009c49f827314b9009e0138a47002e2a844478891045608a452e8a6d008628d2013c0171542088c10e893f009e28d2012ca5d0042005400b8aa1004a291c1118273127d009600b8aa1004a28d4114893f0426009a012c017154200943538026804b005c550801514fa223c448800700b6015403189b3127e2a241158a6d00de094c4cd8615004a0b7a037cd1d04020814160851304da0842010c021127e22444478017154229741158a6d0446291c1148a3500862a942c986151551010e29e825503ca080c00382c71a3d009e2c98aa880432a6c0108a47002e2a840218a35044e29b41c389e114ba084c55480271512151400a8a7d0cc219d461083af1926280429189b2808700845238a5d12ba005c55082130085009e0108bdb148d00860108a35004e2a94027c66314b9009e0108a35005a005c550801514fa166452e8a91075a04345448083004e2f7416f899b04a63c1a013c04f0cfe329a010c017043a2a8200bc017148e008451a8389043229b2010c0211535009663d8aa88043009449f8041151235140138017148e005453e80a313c234ac69a806f155a11cc244852b08aa048402981230a8219fc6cb8bdd0041028e1388027002a29f40518a6d155a14ac5e6847301e9028e012893f00822a240138017148e005453e8c0b01450086010899a81eb009449f8017148e01045448027002a29f403789e104e2028e4878aac80df29b400b8a47004a24fc0208a890a96009c00a8a7d1a6a2ab422a891317da2802020c5370aa20e3a013c01514fa0ef454d83c1151215441628025127e005453e8a9b07822a241e98a911c12266c1de855119722a941208a5d021a340c677853300562ab413d89e10572009a012c52d083a005e688893f004a28d400b822514d9005e0128a350a86344449f801713c2330428885e1140219e454d8aad023a18d4705402594ba0094688893f192a078c4d980f11335009602085431a2224fc00a8a7d002e2784012855314ba32544d9803f00de187c3108bdd0c8e14445368225146a11941de83ed15362a2422b83810c4a28046b38aa880df005453e827700dd010652e801713c2005453e8d11127e2a441eb80f5008229b41128a350a86009464a81e31366266c01f808b00de187c3078133014503d647780f48083))) (q (ReplayFast.packedGroup 6 0x78400f87d103920d3405983090fc223540fd83b111c2197405582330e6e0aa40ef8735096612dc4118c69066606c42eb82ed06f611120fdc94b09321f3a059c4f103c210d400f81870fa2134c1a684f7077a059c27384fd0d2e1a745cf862f089202cc1bf8359127e07a405f816d090a0ee41d88ed9087e26b2059c34d06f60c5422a81fb01660e4222acefb1a6e318a18ac067062a3702224c4f1003e0df42ec85e31d56120c6348c1f1e3e11121dec781075e1c5a1d4c4490b523a1c28f43878b96169c74340b38bae02cc79941e1886a007c0c384d30c360ea418488d50fc203140e481e11a62345c10385170552090c52d8a5308aa2932121c001069a093469d41e1803e0c2446a87e1069a13dc755839103c2090c2eb8e59087e208c40d84b301562f52121ce2b09120ee404141e1830606c448740b3801602cc7c08c6d006e07847158556841716a42418487077204a20fdcbdf0bae154c3a08488818b0e3c27e8697173e03143d24187803e0d3427983671c46303c76e88f5030a1cd41c38037030e08c442e4187803e0d9c2798c0f11ea1cd41a68edd1c4606141c38037005617f45d281c909ee061c1be8db10721061e015834d129e10fc20a8902809b0f941ec8960803f007c3fd404b865a2f6470d401f8a1e33840268ee10c3a061c1558473037e0ef41d884f117c22a2c025867f0c92297c11d854704aa090c51b801f1852082c0fd8aa314fe148448083f31e162e422a3caa70472240455185990dc620ec376450f99c238ea0c3c61d030e151c3b841878c3a013428784f70c061dc419d84d306b616fc221895b06ea06fc0978669104611bc31c8185030e0e647c38c410026316c6b145478dae1e82287c35b0a8e0cec1ba85470cd218e428086c1047611cc27b8603037e0ef41d88a8b009619fc28788b48a8f18743b844a58ffe1f7479387628757146c28985cd0b8217920b4c1690e190ea63d2878f075e1c6a17bc39907fd0b1e0178bba809b013422184510c3a11cc67081bf077a0ec441182c7153a2a2c02586810c8e12940ca8c6d05ee317c4f1404b875630fc1d4804b1492151c4da84cb15550bde3408647094a069c7a342c78886208c1d883bd00aa11442398817030a061c54e8be11516085c5248c3f0d02191c2528f47034e06a44f18f25128106fe27b85c882d31b8c79e86fa809b18742c783b119c20b1c11d8473009a06fc0b484d30dca139c0b686fd05ee0d7c19e8876837f0b1c2c783b109e233840b484f703ea060440b8e2b037e130c225842d08461bf4070881b08020bdc08f45c99b6a3bda2c7c4f702d236d421f86eb151915262a4858f078620ba2c7ca8507ba24d22a4ca7114ee0f44499447f805e00e40dd416999c217241d882c70c3a08ec239847f009b208c715844b077a065454e8a8b140601341d5867f0d02191c2528549155e17540e081bd00f605a22a4c50f08aa278c53f803902d106fe0df8e9b1ba506fe41184c7098a12cc71583b11ece0bb447c80e100f615242ed81bf006e242a2a4c4f111a234c4090447f8b9213c467082c70c3a13dc44988950a9211fc73c817d076213c432e84090816172c480881b11b60e6c1ff4549858e172467083b115162a740c1817d09e219741de819508e631a400a854907521a0432384a5086a2a4c71d858f1ece039403d86cf0ad20fcc2e0868d0366179a367c5e51e9e0ffa2c7cf0b0b1e15a410a85eb154629240da82231281189e25087a48b9313dc21f8db519c22a4a163c61d09ee059416386ce8a1f2f743248cdd004629fc6988a36899b02d402c8053132e26c40788938858f187427b860302ca278c54e82c71406066c39e42c78c3a13dc27182c70762180c4498895153a13c432e80630a1e31b40c4844b09061334204890106162fac03f8efa8a1f187427b84e3058e0ec43018a8b112622540b289e3077a13c42398be10a1e2ac4654847f1492133461f8409081619fc2e58dd517ba14841cd8c7314fd143e2a483a90cfe1a045ee86270a1e1722031c0b500b2014c031459f914626d2287c50f0b3e31cc5578f4f14fd1b3e367860313c50b1e30e816509ee180c54e89e3058e126424f873e8d9f1b3c37086d5026a1be24aac9ab123603c44c7495391b6208a4a8c40107fa1b9e29a83a48dcb1b94373494b89ee10fc6da8a8c927f139c7b5492b8536253a487c0df03b1240e32e89030552243a468ce5b090a10fc22588d0916f22dc76a470386523932375c70709321c0a372c6eb0c4a1b92489c9131b8d245e2598d149227362c73f491188863e62194c3291c61243e7438900921b3ccc68383fe921704841ca85db0911235e71488d6921316f472648ef8b22006c4774907830e3754620809491eb02ac47a48f998b6112c20c8f988aaf12d41aa81c9087e3c7465d855718f223e42c8490397f600ac1ff49018ace15a428f48ff876e173424443af82720eba318c4a90c6203f247cc2a91d0d0ed61da83fb11ef175c24448f581663752218c4310fe123ce25a809491df08d413245ab889216aa021c44300863e6246dc18311b5037e05580de91d7060c24280570375187630e88eb11de358439e84e707ce170c17487ea91df187447584e70e7a23bc478c697173e3062477c32d1019059e1aa84b308960c4c5ca80b302cd23b602b8f4291d71fec269881f06aa) (q (ReplayFast.packedGroup 6 0x158c2eb85691d1a31a41118091088634c42bc8e99085a13f434e86170b39013e755804f077900ee00f806d1c4613cc03f8037069a0ec4073865d007609c47ab825d046a24041118513042e307a01dc0e10762388c0e5834d01da116c7cc8e2b096613142eb88f907fe00ec09340ed87620d342ec85e318d20ffc73584431a62049a03fc03701da019c00f80bf00fe388c26980c5024b10d4441407f806e03b40288067003e0dec1be80bf00da010c1a68f5700fe3e04017802b03963aac09285dd0bae15a42b382d9075231a2092c3b107f63b1c216844901f618b436081250ba211bc16c827b0e7e0bfc3f641258bd216b407ecbad0ee103b600f837d006e01b427883b10cba03f47118f4903863aac0768391039e049412140fd80da0ec400f837d006e03f475583bc81fb007c03683b109e219741bd837d006e0d340e58c0f030a3aac62d8efb0bae24046348235016607f41c840498322246c49881a7127100de01b806d003e079471183091d5603f406284d3076201244a4842d0ac6175c27e8c690d3a3d9c30b858b0b35079603683b1006e007c021834d03ca3c8c0be827f1b523d5c7cc8e2b016a3d9c2ec801b1a09079600f834d008600dc755806d02fa013c222839106fe3d642ee85d7064202d479a8e2b17d20b5a0bec5cf003d049e01a839b044501261d881e5080100de036801f0b9e012401b80fd80f601d403383b109a6031407e8f991e26112c216881b188213f434e862f1c9236ba07ec4f102fa236c620840b1b5e108c04b842d10f603f2062c4e70f4100de024801f06f60df4036834d0382070c0c18eab09e20ec432e8efb0722240401b81251bbe3a1a024c0491d56007c2e7837d00da010c1a684f1076209fc0168f5700a612247cc8d791e2617440938d31085a031413d8a670bae1122062c4d3018a1f4213fc283016a014c13f42839e463b5c0c4827f9f3223fc4778f6680933aac00f85cf06fa01b402183b109a63bec1c885dd0bae0934129848918d20e4c6d7816d18da112c2218127085a0fcc00989550c4e012426642258a26339a036c01f069a13dc03682310cfa0a341b282250a42155c13f841709e20a0c50384c7016509fe00f806d09ee08941a6828d06ca14f42908557061213c46da865d0ab209fc72a8ecd0986281a2acc28d10b621444a485371e15155e20f88848a8f146c2b5453d84623bd4041802d1d65148621f85a506ca0a34118828717b6060c7564225803e01b41b2828d0cfa08c41a68087044a0dfc2ec8be10a42013c13f8bdb1935148620a84f10296131c2414225981a16942ac8bc30bb2330c747406d803e13dc112806d1c460c247628db5087e3aac5328937043e290222dc37f06ce1e9a036c45b00d9143e691848888b7116c04385e31d56111222dc01f06fa01b21decefb0bae1e9c244406d810e13dc21f8db5129624dc53281a900da1ce2112c2251d56007c18483bc88ab20dc54c845b14e9112654a822114850ef627b843f1b6a29045328221151e175c1708014876b315c3394225810e13dc21f89ad1b6a13dc21f8087003e0df448c893714ca094c1128a2e862b073432642239aa609820efc5711c59061e2d0863a82bf0ec4278815e82df061c13182c50b01057e1c98223084a2ebc2e680ab9bae1642032c5e70bd614cc055404380ca007c02183050112077c00f80430cfa0194216815f1db6185440f84d3062a05bc24d8a5283bf13dc00f804300ca077c182834d06fe0c842de815f06463bcc76d8615103e19f46c483b5135a3a6402c8db50bae3aec53243b59db2021c02983b483bf0d341828edb0c2a207c278867d1a0a077c00d84b3096a3c743d384850772105476c894e82df0314313816f0f090c5638d861b0e4d0166628805911c9088e25983b110461e9c65d406580ca007c02183050cfa088c1298a6f146e3aac10c8a488447007c021830500ca3bbc278867d069a207c4ce81df0e6a3aac259816704461e9c2a0859e844713dc411843f1b6a021c25d897916fa088c57440ab89e217ac2418c69076e15aa032c01f00863b6c30a881f06f6057c2698305069a0c540558253077a39dc1298097003e0c1433e8eab00ca01441c84065877211240328ead00ce10b431880fd0c5e1a7427e84e7071e126c38d444980a60e421f3cd7b0d390ef62788b9505a60b642598e5d0ba20ee42414315803e0d340ef84b7096a12cc39a8edb0c2a207c2788ee10cfa072427b81670b9a0c541dc84850f4e3c7400d8c570e050c56278881f1db6185400f834d03be1cd40b385d70cfa3aac1828ed91df5059e25989171ad2120a021c043003e357c0b3418784c614f412e41678086007c1a6816706121f8446a8eab037e29bc52488cb0156077c39a84b3104606c410f894082cf13c402181c9030e059c22184e107ce328c47185cb046a375c2bb41678086061c00f834d037e29bc0b388231d56292410f894100a63b620c3c1871d5606fc176844302cd0bb61d884f1090a31a463685db19ee243409041878392007c1a684f306ce388c2fe8c0f037e23d40c28735116e0ec448140438392007c1a68187008608c41b28bc30bb20c240a5c0b309e231a41058275066502ce26285a90665010e00f80b3069a052c2708bd501be010c1f3805f00a6175c2ec8efa83f7004c06f809483c308cc39b40b389e2) (ReplayFast.packedGroup 6 0x36e218dc3b118963192182c85301b6225c140c693195632ea12fcd9f1bd2097a123c4dd08d908de2d8845e835b0c6c11b8e5282e72d3c5ba83db12ed03f63898731027e1ca2076c4030aa20ff2002c11d000901b62bf832f18ba091a02ac32f0f65012e01b880f00961fec24a84e51f361a8c3388b92809700dc4078173092a134c18280ed0d321a6c3608637065e1f04025828100aa1c2a025c4d3060a1a64360832f0f8218e434b865102e61254272877101fa012c1878ded035a025c2bc857d0af619043e9806d0b8a171c2d942f583f226420d6c2f503590c16272883285f70ce419b87b081b30da406c428186ce02c46aa82930e6a12c44238edd1916303a06cc0d905022102039c0d700e50bae3338f0885d30d6c31e42839b221f0201bc0370e7901a621a8dce80ab01a417d81ae806f00dc5f08055003e1c2c3d087150f81015601b87a109a6139c141832d09fa203421682c50886015408d83b101ba31a42c68cbb0b9616d41cb428389ce23c20adcbd7065d04a624085e481ab01542da407380e6045a067c0cf01aa004a08dc0dd050503e604b8734815705b4644406d85f60baa01bc7d309a61cf4278811b015604a438584350c361e841b38f010bfa02fc406806d006e03e404b815a8253046c00f870b0f8217fc3b8411b89a602ac70687a10e7a139c0558e0d09e20c1424f849b100a203421c83b10886233c0b7848301ae170c0948be905d21fac1a5811a860b02ac70680ec82370c1408d43ab82da0be621c8f12815702ac3fd835b0e7a1e8419e84e705f109562178796815702ac16280ab04aa10b40b743a9885e1d920fdcc4103f50e6e005867884ef09dc35a4393829e14b21c2c4eb1151087e63c821e87070c0c418432986a20ca21c0c48d10510dee00f880e86f30fac245427180a209c217fc34911550bb62788f6e84930ce4124420d86be21da0b5c34902d50396072820c85af137432742c5885e201212ac0db04a90aa61ae835f0f1102ae05582c50552134c391878309ce13f4351867106023e0a162c4d30ff602ac3d084e709fa387435142a989a60aa427384fd0d2e2e7c60c872e855302ac3c8428388723a42055c0ab04a901be446806e81571f4c3fd873d01b61a3c337865b0952127c24d8805101a10e402a80aa84ff04dc3ed425f8672309a0adc35302b6076212ac01f048733847224223974a0c8c4798768843f315c359421d8bb2122210bc5d9090d06465ef81911f3106fe36081be841700b4015887d1de1030e0618a2e83cb00bc1d241bf9afa215a00fc01f0e1506465ef8d1282fb17c478740ab87621304055416f87620192055c3b109e23a4403f8baf0155057e521821d1461030e56a821d162d030606180c10c25052e0ce8a1a824b14c479740f794823d4c53240ed8e7a3eb43d040c5888602cc0488080812b08cc04a40b3805e00ac235409180a6015c6bc406d80da203203fc3b119750196278842508463234204806480db1fac1d7873c80cb15542c8403b8ba211b201bc4f1181e061462d401f803e00dc6af803a809f2aec56b821d163900ee01b801f009e00ec044406380c617b2021c3330166169c243403b8076007c1848305006e0d34027804309e201941c2832300da0ec4048816f00fe02d46bc8c6d1e820622048cabd1f0235fa03fc4f1003e010c01b8305061200ec1a6804f070a01b41d8865d06463aac0b780b51dae02444808f35058a097a036c4f7087d00ee00f8309009e00dc021834d00ca0e14192803b02be3e046218ceb129d019600f8037069a013c672406387f6024c200404f80fe110c027803700da03b403281271046174c06585cb08123aac021811f018a0fe41f9839508de0e04091883900c60622062c043018a134c1d884f1006e108c05f8f81188603dc09241278b9a219a07bc21f15d203dc4cf407f803e00dc036804f01da049c2b38eab0ad213c41d8865d0a3e158c1a6807f00da031402781270ad213c41d8865d0ace147c20484d300ce0fe421180bf024901fe0628409046a134c1ca807f04aa10b42bb84fd0b160f9a093c06d009e03b401b84f703ae14cc2e9856b00ca0edc2a684c3087e3b32076c4f1003e0c141bc83090bc2176c10585ab003e00dc1a688931d0e24040df40eb9d8e03ac1108eb481d728cc10c8a44812700bc709404f806e013c7558a6f15460884524404f80da007c01b830506123aac027809308860bb2049c01f1d56013c1d8830906f20c140368043069a02447918da91046131c059824d186609fa048c3b107fe34c4302407f9d9e3a6400d83a51a6200d4132406d803e0d9c01b834d0706007c02784f306ce303c2e7806d088601fc2a08cf7005e11bc2ea8c6880ff13cc607818508860ec462d8c6907322322036c01f1d56013c2798367181e061476e83051c46072c01b834d00da3d5c1d8865d05523a1c48088c11546087451b406d803e0c1402784f306ce303c0c285cf006e0d3427981cb0762316c32e82a91d0e24041d583ff0736147a027c037037d00ee27b843f1b6a294201bc01f00da00dc01d83650cfa08c41a68bc30bb20c2463484c7029500ee01b80eb02f900de036801f069a00dc05f807f007613c41d8804f00ce014404884d3018a006c049842d1105013e036803700760ec403f801f00860d3426980c5157a013c1848eab1292))))) (q (q (q (ReplayFast.packedGroup 6 0x90c04c84d30f6e0e0c0b684190de5026e3e1848d0f89011e36b84d506be139c78488c70cce19a45cf863909fe07ac7d18047023a028404d8141019218a43194099815602645f0877a813302ac3a880ab013222fc3e140998156090c0ba809901561bca0bacda10f6d05ae1a486390d823abc0e9413d86be0d2427384fb061a092c34c8639027a0012055c0ab01322f8412186e91b4214b43c8411b8cd2102a055c11b09a602aa08dc09909a62f84121817502361b646d085210e89046e0ba8be10f4a2f8404c81750486123424c86ed1b4205ac08d879882d71ea43c9816b0815046e121807d1dc2046c21c83b109f23a620bac24302ea026426986e31b4222f43b141758132134c1178175055e1ffa0bac4e7038e123424c817501ba2ee415784070d7e1b2421686191f1a114c2578405101e13c421183b10fe508be04c82431b421c340bac243060e139c24684990e1216e45dc857f071a0d8404b8367089a206c38240998a2e02643a840c189ce13ec34b809d973e38e204cc4e30dae145c269853d04860c1c13487b70696139c27d86990d8218e46f68349061e35dc04e8099053e139c27d8697038e0d841258de10cbe05d4060822e8a7b138c26985170ea2139c21a84fd0d3218e43608ee3175a11643e145178e2a138a27cc4010a6a3c2a271c0ef17c20caa236c35b06e9116e7bb877a889f05e4106441b97b608542a98400883310d4250440b86b63c221f9cbdb1d621574244421187962da20fbc97f124a11ec4b641b9868a13540e9416f96b211ec50940038a2e000a00ec01d101d05661a2822d06c6071c5dc86bf0d8e1b2432f86570c320a7c46981f703a502ae273806f82b613ea00ec06f006e0c0c1f987d3081600740ac881510e9007618181b901de1dc4055816f101a201424c801c81570c0c0dc877106c6139c3e0880d0156084440241b98b7205446d580a7015a1b3446d80710371102e1f984098fa6134c063870a87e702943d043af80ee10221cdc03103810cae376874b0bfe1dfa18fc22d0d0a0cba141c4d509a21d22037c80f0fa602943fd80370f4201bc26980c707360a0c18f887485070a0c01b816f06550a0e269835d05050cae19e84d3018e139c2fa832b07510e6e00f8299111a3c12037c7a1006e0d74310801f09a6031c037416f89e20c1c2dc8ee1076210e40b7807d0736100406b8e9908ce24046cb8d31196a38ca1cdc3b1087205bc03e83fd01ae034469883bd05b10d9e35f86c9173e18640f483af1dc5031e21a861a803b13541b184e70496378427d8047018e1a64360801c86570abc159431f888613c41d8843900fa0ff41cc895308160344211401d97720072169c6050bc61b42108c499042102ae40a807d025e02ac0e0420f886a083a14bc35f11ba38e209ec4d506be139c34b8699173e18e427f81eb027a1402114c6e7080104f609e8f868423134c197842f09f10016023800503a5083e0bc84a0814b02943f5417f81ea1d32052c0a502fe07be70687fa82ff090c05287fb02fe0d9c6d98e2306060d2c0e584f703de083c30684f50012002c0aa8e7b03fa2e9474085b70b7e17442ee82d303860c7c22784e31e760cac20c8e330836158411441ef86ce0a5c5cd417f86062ec40a88dab042212c42a08f00814b02943f5417b81b613d47078853062e05ec0bf86cd0736088c32241bf8c3e35544478143096a116a069ce0f0646214c7088d9508d9029605281bf03de155c069875307e60c1c1b684f70c06383c29e8321062e161455388251aee1a644a687d48aaf012c39141ef83de00da193cbc5065d029605281bf064e090a29ec3511c1e10941908fa0864f0d447078425064205540fe830705a5090e025873c814b06fc052824301a72ec46d580ad014e034a121c1bf048602920f7c1ef02aa07bc0c080770375090e707831706421dc43478669060e35da052c35d009602920dfc327037e090c1bd86f7086a14f2121c327037e1f241ae84d31b221ec20dfc307048608442ab835b0ab21b6c19e8375037e19a22acc2110d1e19a436f81bf86a20db414d81be8aaf0cf4269837b09ca0d6c43f455589aa0cec43f424386da090a2a0c6b503850c9e02586d3009610d4193852d0e3a0dec29ec35b182d14b6269852186b63642193c35d086a00dc60b880e814b0294390423f89b60bac193823f1f3913ce1a78f60899b01dc0db876685670d7c34786670cd22e7c0f586b903d10abe1af84db1b2108f6116857f04790ab62bf822d056508f615782ad047a350a157c653055e09162fc8244898f1efc2c281f905e62b441be8ac08937013424d44c18016001c0c942e784120b9a026c4c1009a05ca260c3d307be0f844b244a993b627340cf891a893f25dc7bc83cd12d5126e7d28974891701f42c341ef9ba616e406640d3997a12cc2588c0f03de0c8406980cd1cce04b2236c077197904f608e813d002d097e19c825e882f109403b841688bf0a3c11885ee872f0d7c1cb40d9851e08c406c445b81620334307817f03f5112606b8012888b10e442444259c1e214c191817b02fe32f46cb8d94882f214c06d817b02fe365c087410b8202042c349440980e2004a1f9c875060e0f9e03e8baa80e710e403941e7817e079c0dd43bd828a055400943af82da3ae21cbc76f1b2108ce1198d94863710dc18d432d89be) (ReplayFast.packedGroup 6 0x22c008878f0eb60c24273832f040a1b2430c81b9025e2054210406380c6011c18480a302623aac08d4131808e0a44529411b802207e47be8d4b146103063a587a5027e0af2051c0110b0a129c54b406f86120702031c063101e134c060406389a6022c008878d0f361e742d88441065e01bc27286c5025e028c343845d07160502023c0630f66018c045879109ce011c07a86fc808f004403187d9008e046c3fb80b70fea054c64e809700d9046e0ad87d90fea2264050c5b10d8a196419f81f90235018e0318179014207a4023806300221ebc269813102ea18943dd41318022018c3d7817909ce011c06387b902621eea0f4c011067a05e427380630f5e068c3de417582a6371c0ba8c9d0732029c46d41798116018c3bd417582a6110c0ee8c9d037a06ec18c80a700e21332063c1530886031c64e41319b36126409886c880c7018c008808b008e1a9c269878d02ea39fc2d6889c82eb1e343cd85b106b622c20adc1531b8e327401a80a71226236c25641318cb63e6a031c6a7011600443c680470262054c64e809705e2018c19741318d4e022c00881310f390506216858504aa15fc03e8403038617845c241318f1a02dc3cd411b85e60aea05cc78f156a1e9202ac7ff1e7a1f72023c047011602e408d817901ba1e4427380bf0f9a0d8c0f586430d82015208dc75d017304c405c817509ce011c05f835f03d62e7c3338c250dae046c00882fd0ddd046e05c80470236139c05f835f03d60cec1af8e728237022c3bd808b008e00443c680dd02b502e602380bf01161d1c273835f03d62e7c333884d0e9d011e08d87b30116011c08d8141017200443c884e70dfa027c6e7898d086224543ec807b04020bd20bcc7b30f22139c03486fc82831d7408dc1790116050436b845b0ef613547c38639023505e602386f102f213dc1cb41798116011c3744141811605e43a384350e9e0ce40a04179808e1b7a0a0c4d30be9011e02387fa8277060c33a4047808e05d40bc813109ce03bc15987aa826305d41578178808f05d40a0817908a21f0426a826906be139c0778195008e213446386670cd204ec0988b9f0c7213fc0f580171f0d05e6353874e82b7056c334878305520ab20bac08b02ea1484045877a82eb13543a3414182821fd40a0801102f205d431f86cb002222620bcc1410eb905d60ba817883ab0bf434441a385e2113a0a0c1a31f0a05040f481d50f760d7c09f88c683ab068c7c2814103d20cec1af84e701de213433386691076231c5cf8639085a10bc09f813b026213fc0f581d51006025c00b807d04d207d20f4c0110f5e139c00881ef09f613f4426842f0cce1f943ef8b9f091a13fc1d587e682831d3c7c28213028207a47c284e709fa21343338fa707522e7c33b82f8842700443ac41f5852a044a0f7c35f0d4619c478441e98d46071633886828347022c0ac817b1e7a1e6a0bdc08b0e8d05e679387ac82eb06e43fa813f0fb1056e347878282b300443c6414186be139c19b82fd06e5026601a846f0bbe3d12045c08b0132388c40740998f820264045880f09a6198c0a0877105d21fea063c15309c2068c23585bb1931022e063809909ee0564712860302b6022c0ee831702a610fc27a8e9d073201ec5d2846f038610542f082f682b7056406380991b92025c379831f17c21bd20acc14109ca1dc40a8c0690f810506063870a819303d43a840c783de026431a8be1014a0bc4150835b067a1dc40e2823f0f81026604c880c8157374c0c086550016053c3118212813302ac04c8e230ff5026604c880f09ca12345f0870b014a10d405140ab80220bec063880f1ba207d41ac80ab0149031e24684e509a20d6c00882fb182502660bd880d01322f8479e80a4813302640638e230ec5031e5f080a50eea02de345838081332f840528099156902ae410837481330d743a9406f891a149a031c57f049100762608f9f17ca02ea008c4d30132018c1558011003a029412188cd00de12343d2409980c60aac00880a50ef5018e12180991d120aac121809900220c1c00e8141092612340318e15016e01f440140638282018c055824300222334155801d0fa60d8c6c8848d018e1bfa055c2430132054400887d30e6a025c18f806280df1394037409989a60aac008801d0fa6018c0ac815b091a090c0ca80c90692233404c868f177e02aa0adc3631ef505661558011003a0504246806304860c1c3e988cd069605643b941418556004400e84e509f61a64360832f00c70aac008801d0fa6090c466836308e6018a064c243119a1dca056c0f50db102ae269835f09ce0bac002881c813707a4002cb9f000a07aa008c243119a2f8400887a081330d840bc88c30ffd018e0bc809b0495004604c801100c602ac1218bb1099e22f2055c2970f79018e008836d09ee090c04c83070c423b8430180ab09a60ce403185f48157004412180990c4202861af84e709a60282031c42d0b0a36d41d882391202018a050c33d10fe1bca008c24301320c1c0a88353002236ac05380ad183a397403881c28023090c04c8be11d12139c050880f015600440ad838109fa10d437f40ab81322f8412187b70023054439a8f070022064c1c140a1814202ac1218099060e05445d8873507063c1c0e1816d0d6a00a4041807f085a1282055c6fd09ce10d40ad84fc8143)) (q (ReplayFast.packedGroup 6 0x1aa2025c4d71b2100ce01b84df003e00cc2ef804b035a0a7402d815303ba372423783171e0e00d458d828680b7016c3fd835b108602e2019c01f006e2f8402584df0ff6043c14e833700660232025c03709be007c2a2835517ce2e54097808f0ff6210c025408f915a00da046c1d50efd016e5f0801e806f00143f4801f006e0d3c1b2805b1ec20c24423808d000a131a046c0050f8d016e00f888b006f00dc00f8be1000a210c3cf403389d2068a00fc0111b861fac00f80111122137c7108033014a1f540ee81531b920c5c0f98f07011a1ad404c8e9c8067004426f801f0be6016c14c85b108a211cc456803304ea053c09a808f14b50296008801f00b6029462284df1c4222b4056880c816f15fc3dd40a59e96016c00f8011014a311426f8e210be622b43fa80ad83ba054c6e483171e0e334474e81c3006a177c23740a58022007c2d8844108a2016c23985f3115a00cc0978427091e1fca019c4df115a09d42f98299188a13bc0e486bb172a3c1c18b81f303e23a7413b840f006602f46d888ae80b7037c00f404b8f361e5c220804a803f007c02d836d014a02b45f382990f06054c35d809717ce1a3c43889d30cd207b43bf40ad800a054c1b683431cda1e1c5f38dc90efa0a6404b822d0afe3c3412f82b7108a08f2052c01f00b60aa40528ab50f09029602d80ad003f1f4c052805b016e2f9c1b6829902a61aec04b8343003e0d7c0e389d306ea19a40f686f2816f13a41a1886d004902961a1805b014a007c1af83750cd21b046cd87d0814b1c1c26b85b100b60d7c72f405b802235b43fd404b891e109a023c57f0f6500de00287f8804b0014387401f89d221b2008c811000b007c5f08131004a0044121801f0b5e001401b84e5008e1bb40a08794808f02941214025808e012c0128151027217fc3d7404b804a016c0ac8139016e1cb2012c05b0272009402540b786f6125405b405b806e13940ac801f00b60a341a684d30272009437d86ab0eb505660128139003e1bec3ad87dd0dae2f843c7415182721bda025c04b0e2105061ad85548273011c121813109aa00dc272805b003e1c2c09c87fb051a0d343554139806e139409c4131804a1dc205bc01f06f60a341a686bd1c2d0096025873d014a007c02d80250f4102960a884d3041e00de02d800506f5007e3e9804b028202941a184d3006e011c00f873d101e139405b87fb06ba21fc0a840b7828202941558047003e203c05b880d09ca0d0c269815106121dc421a84fd0d3218e436082ff1dc604c42fd4151808e1c2a01bc151006e1cf20a8c141014a011c00f880f016e20320a0c04708121e8209cc4d30e561ac201bcbe700b5007e01b801f00b5023e0a181cb09ea3b941c98655011e02f206fc13902860e4c09a800d01bd04e64478e9d06420d540ec8583172904d627a814f02860e4c62d8222821f31846a681da81fb03f413f80c9826a04e43af4063888208da023c243000b016c002829302820b1403184e7000a016c14983090192135427e8699021e18e41a6837f064239f41878d771e6e011a087c06309ce032426a800500b60a4c27e86990c720d34184837f06b224fc05f81c303a2043a0a0c30901471114051848a80c7016c0028293069a360c3d04047812e3412002c7fb008e018c02d828f01ba0d7c064833b09aa001403e84390226025c444400584d2139c06484d5032a03bc00282c509f9011e064806309ce011c07782b30fa504f679e87d48237061c2a385c0800b1a6431c85010d2e2e7c27f86c106be0cec27384d502362eb409e8459000904f61af84d5023604f2031c7a100b6050414780c900c6383c42980d31eca0d640b6842d0ff613547c884e505ce1f5a0a0c05b082e1e82098cd071c7d046e1a086990d4a1a8a069c425015e034a07cc87511ad0326064805b069a0a4c3b88d99016207643f0810f028603d6045844881b3112c4a940c98ff61dc402d80b106aa07640a18d55099e223c6cc80c9067a022c00980d7022210b42fa40c98ee2016c5f3845f1c3206fc3c68783015b3d2c3cd40a989b605aa050c00104a1011e11d8046811702a4119404b832a012a036c4b102cd01a60c2890680c70364052405b8f82011e034806309ce05443858063068a1354023830900b62054097832703a5018e03180471c4a1dc202dc01100c601b43f1804700b607e418482f3145501b608d8069811601a403685ff0dd101b602380631c4a05ea034c04700c638940458011061205043c78f2b05221d2c5e4878880c71f04031808b00d20e3c07a406380d2018c386406980d2139c03180f500da02846cd406d80221bda034c04700d202b42d88d9b0afe1b1432c8179025e03e403640ad81160562034c063015a05a40348f3d015a05a427380c880d3139c0088069026105a6008806302d102b6031808b00221e3c79e8175015905e61a381f9051209120bac4e70655056e4d08b1e8283353467a81c2826305fc36e40c18736070a051c07d07362052031c80d00c6123405180c1008e0c2440a814f028601f42c2834f1b5a00442bf880f1196029c5ea84b30962064427986088183018c40684991009028e05180c1008e0c243b98131102a04bc19381b88263202408dc4e70409028e03180a3008e0044184811b102a04bc26882bc8237126421040c181160a0c06080a3808e) (q (ReplayFast.packedGroup 6 0xc5c74b40138a7604f2002c103197615bc349400185261fec0008011021a13b42c48d8500260a3c002833d05520dd433486390ee21cf477c880c800b0004081801111720434009873d09da16240ba8d85020e019c14788531c1e07cc00d835b02da0c8c132802d00d20cf41ba866b0c6e203418081ab035e04dc248876c8003004c39e800105ba10ec285808d00420a3c00285e3076a379462581671a450016000843b09da1624010808d11ae00944024001800a0004046802100260a3c149804505960b3c301803d024232b42f2403d8c06355c01e40458c06075c2df82d11e3204d46018064800b00040468021052636140028f890596180c0eb4005811a00040458e771b0a004c1498005008a017c032c603072901160638098800b02c4000808b011a39dc6aa84b302923b6c6c280130526011430786750c06001450140458002022c0468e7701ae355425a84b1029202c476d802106a2004c147805f00c210ac02288e700360992022c605097601b4701400180b601240468351051e0a4c032800104a609340fe82c1008a044406d80f5039a0dac199404580260a3c21d804508760a4c301406580260a3c14980650876180c022c69500890196009828f00ca142c6c4804480cb0d44009828f0bbe0b6c19082a31c1e3c0c701818907720192046c013052600446c284ed08761624046402180260a4c21c80210022361427685890e7a02360b2830b009100860468fab097210e4045828f05263624047811101b6035c1b58021012d02860d489fa812f0b4c1c8402180420282047c08d1f5612e425b84390a160d44045828f052602bc12782530202042c34f8c57076614346cb8f6d08060dac2f18ea51989023621c8013051e0a4c04682531b12180c368408d8872044406d80d7011e02340638be9012e0b2c169409793ea001479f811f1c55023e04686030089016e254805b032e06944fd405b9272066c48f404593c6250454e8a49034a0824056403d85961b42009c045007a025c008803d008a004c026cfab096610f4295850a806f175c6344013802236140b580450526023c009805b0375004e1498011007a3eac6c2808f0116013421e850b02d6011426088970026048c0e185e310c20e2c40087dd0ffe1d8c01b8d9a812f0c1c09c408d97be3ea4200403d80220a4c3fd803d05ba133c21d8d85008a0d7c3b8833b06ea199c3348b9f0c72025a01ec29302a61e4416e84b9096e12cc045843b1b0a011401e808d060e070c0e08897077900f60b5879b051e1e0c0458045052604ec1b58f4b0f1a0d4446b803d0b7231047b6409786be3e1c0e98097025e079c088404d809a00420b5c095028b1374008409585ba0042022c0110206041c086807d00ee01c40ba8095075e05140ab84dd088e01120a2c1070022040c0868175012a0ebc0b581451b321fac3b88f3d1019016e097805a82d7040c008810d00e201f40838173037a01dc0ba809511b605aa0bac4b5199905ce285807d00e217640da816902d71a7c65588b882d3245c2d1416798ae3a042de81ff02160ca20a7c4df003e053a0accd970249054e008843b1eca054a0aac43b0b11054e18282dc82a318043d1414f9ab61c2204fc09f0ee1050e2bf87c0828315fc3bd413f811e0c2a09ec0390749030606081188273022c1f38439102a0ef40aa83b30452380209acaa314de08ac4a0403d815e00f2098c1271b95038e0da84cc81bf0cf46c940d587ee30aa054c1a70179008e22c802317de02a2069c3d9179e1982002c0050e31031e0028732817b001464b40ad800a1c92054c005094500ce0198ba2814b25043ab8a9c813702d4668404389be2ec4021409994ce24c44fa81c1033e1cf2047c011011b02340478bb90d9619c434187ea811f0ce43ad857f09da10ec2c4841d038a1b2a046c08d011e1fbc276843b0b123cf4409408f8f820234026808f013213b421d8589055204f42c480ef017213a415940998f620264026878e8133136c3d8833b032a03bc1af84e905661f2c14786af14a6199c33480a9173e18e404d408f851e10ec16e80dd19761ab4222811700e232aa01bc4db027e110401b408d811a01343a8408d8e8e0d7c3ac82fd105635bc3b54059859a217c00a404d8876034a021c01f101e072402184e1006639fa021c005001e1614021881109be168c21688ad09561ecc3ec87f50fe216c426b857f152e29e41ec85f680870044456801f101e031c055800f0086012e3bd835b00961e6a021c00f067a010c3d7835f06ea20843dd4043802222b4255835f09be003c2c285a3085a213433686170096200c05b8a970b3a0f6453c403382fa0352012c49b009a00940b983d716a900961f18f8a801f007c407800d065a0042006c355003e203c0e4888f004a08c400884eb09be3634284800d001e060c47082750086016447f80330b1a30f413e85d70bb2292c51c822114a9016e3ee82df0ffd01660718dcb11b62394009402581be0dac00f880f004a0d540e4801109be3634007838718ae00ce0c184f10a120ee433a85d909863d242154025803e203c413803309e2016418984b30906245c20a835503b206c45cc892b004900ce00f880f111e0d540f088db0912373448b8b95077200ca01bc5b108c100ce0a7814303f5007e002801f1b86204200fc7eb006e007c6db80370066) (ReplayFast.packedGroup 6 0x57c000801101b604f40f38c6718ca12dc06781c1023e007406481390721033e008817501b60004081810700ee01c41c488b9075e236c13c826f03d606f200ec11f0c160092002c73d03d2000400281070382057c00e40058e7a033c03e800483d726541ab8314800b004400282dc819f1cf406d8011027a07a40e0811f0982048c067843b022107a606d8be10279079e21d8010808f036c000804683c324e40bf893483bb2e0c0a98b7883a307445ad8b79032e26020e8c1d116a606244b441d1820206b44bc417b9276074449c416f94fe2a740d68940829f34cc15a8118826b03fc09a40f381e6140c0b7814e820b04140bd8a7702b22a120bdc19102f629c2082ca8114e605b454740a7820a029c0b681a1161d076e5298475149d0766035894083ab26140d08968837710540dd41d1834224ca0e3cde5013907164c0898502fe25ca0dfc93502ce24ca0ddcbdb08260a1200fc01f101d06e604e80390a2903f601783a1056a144c07e41b78bae01120a7ca77029e2a520afcda70021036e008843b18a902ce27584dd0a12110c6ec846b0a7e177c2e8811f114a02ca069c18703ed03364988a67033e27d2059c3a1175202cc08f40c389be007c6ad880e81730d2c1818854811b2d940b38b5080ab0d241a3874e80a312241f78168809f0c24006c011036a06dc02780b9001a13bc66580cd181e01447288e85062e0c8c1b4802f005204f404e808d082a09741dd85190215003605c800d005e0e7c00881b5036e0e14061880f00b2176402a400d802206dc006846f0bbe034a006c0b9009e00340db80db01e5042648b8d5a81b7177c3cd80bd84f6115205cc1b5002201ec0db815f002206dc0ca804f0172142c5518a9d13c60fd405e8a7e817306dc0da8011001a0c1c0dd880f00f6036c1ad85df0bb201641f5846f0171036e0af8790809f00440da85e30bb613b42848917199206ba006c00d01b6013c0618011036a13b415a84dd0a12203c2ec8058818700bc008805706f235bc041404f809e036c0da8cc90bb606ba027c0db001a00440da809d00ae157c1dd8513018601dc21d82dd02120014103804e818702746388015101e07140618479034227da04ec09d150a2a540b38a7682df05bc0c881a1151905be53a810d14e5053e0808a8e81b706dc008800d00d206d427580db0966245c10b85db01e72a7453f81a11545036e00681b50022053c5ed8d5b0bb2178c00a81ab13fa0b945224069805e01a204ec09d02fe0684538409d950605b453a40558baa0b5a006c00d00aa1d8c008800d00fa06e404e81b5086e0d7c40784e905de22841bb8667173e036c71b405580aa0cec008800d00fa06e404e880f09d206d41778c25041a199c5cf8e3d086e036e05f880f02ea036c00a816f1869036e2e1847900b2294c54683f1053a03cc0e289970b32036a02ac1b9101e00440da81b7037e01641f783eb0a160c1c2ef846f00a9071654a847913f906fe0dc880f036a176441e409d901e1b8c380833b06be0bbc1b7809d0ccd06e600881b5037106ee0dd84eb029e085c1f7803c837713ac285850907de3a520dcc5231f5501fe7d5843700fd05be1f785d90a15053e2758485043a12cc284412d86a2098a084c07100fa10ec16e803d1ee60ebc068828081b312d406c4105960a2c440b38b1c814f2c0c0bf8afe80bf05bc5a3400d802200340db84df172a0c6435d8109014e00f402f400d802206dc35d8029001a010c0da801f1e0e053c4078083043a0fbc62440cd89de303c1908ccb00ee0414066803d0259057e2778c0f06423eac7b48ee48187157c78f815e809f013c061810d02022c120d7c059101d06b61ed88048357159440241a387ba20120d0c3d91009066e2198804832f0f5c402419187aa20120c4c3e11009061e24b8804830b0f444024181879e20120bfc3cd100905f61e5880482f70f244024179878e20120b9c3c5100905b61e1880482cf0f044024159877e20120abc3e51009054e1f18804821b0f7c4024005821a00120a5c00102b103d62a880f481df35cc008404381de010a06ac53501a9052626f86bb00561a42080c3d3100901b6080806c827b0a54000829a8277127440241398a6e398a02cc0590c2101ae0358804818f2c640638b190b2e166459541358062012204fc09f0f81047e0e180490e79016e0dd805a81c7038c52a4101820206a40a54025804a100c402410b94ae29542cc8a50820325d40d0892281fb015c20680ab077503d61f684648163065405840458802011440240e78a922012071ca510b2e2962070c6010021036e5298257152d016e02d873c81b312f4284400d9b0a370c00640c989d600f40134069874225141cf406581921cf202fc07101c50116022806500be01a44b640d389ba338c6ac40c982ca0122063cb250b2a2c9a04fc09f0e1502c607e80c90ea902b629780391bb102ae26e8c468133026450b8b31033a25b204cc0991416067c4ab4099834206a4490409788ae034a047c33b011d02366e9808d030207040de802b01c2191406c8e4f01ce055c0558f650c95023e403884a811b06040468917118a0042046c5d90302374c0088d5b0a1612cc20a8f9880db28344ac819f166d01a603283c912f50196022805f07be0f1c4b7405f87c60f841084045893e3de41f283cf16c500f62598d0c8043)))) (q (q (ReplayFast.packedGroup 6 0xfc46f241d583ee07d406481b701e6032402781bd03ee06dc1fd84810bd2075415f40c983ee03245fa8f3f0386091e2f181748193070c0648174848b000414e424383de01c211fca7515060564546423d847a05e40808afe847b2c340b38b00847714cc06585e6827f04fc58e4011961e2c540ac8b02801f003c0084005800a0042013c027002103ce0798010816702cc008406980d20042061c0c30021014602880108213042400840fd81fa004211cc4d9002108de1b88010829305240084233848e004206cc0d9002108be6268010815b02b4008422d986a0042055c0ab002105a60b4801082a30544008422b8a22004201ec03d002108a66ad80108087010c008422389560042110c5290021087645d801084371414008421786220042109c67b0021084616b8010841f21bc008420d8a5e0042104cd5d0021081e62a8010840b370c00842019ab200420ffc6c3002107ee6c2801083f31a7c00841f798ce00420fac5a3002107ce2c4801083e313ac00841ef89da00420f6c437002105d628580108297142400841318a0e0042046c503002101f626f801080e30044038807d0002023454181e70b122a340a7815914e90236008807100fa10ec00880010b12053c03bc0771502059c539407782f204045384071802207b421d8175199201f42a880770d6e01c40988cb90ad60ebc0a580d11f2a050c04641ed802201f400081e70b12141c0a780f283d706245c0415582aa00420f2c011098a12dc25f8331099207920f4c40d191907962848fab0009075629885390bd105ce24080e680ff01fc008405f97fa017a069c8b301a63b7c49440d3834a067c4e8409988222fe202fc4890132203c0c380d302e6017a0cdc19b0e15039e1ff80e6837f229c008419d9f5600420aec001022d03365fe80070d6d00d6000802f00690026004800700520572050c067019a067405041b78a7607920d4cd3104c214ec650418d972e0c3a0c5c15b1f6505c60ab81ad16b905b60ea898082a706240bc810112bd050650c847916e500d601a8118827f04fc08081a1162d04fe580810d1609003e6e1800e827301ac0438938826f0b64049811e80ff01fc7a8831a820706040bf8167125e295466c8a4c811b040c0468057083e04dc0148139009e021209cc103011a010454b813f0282344409c414196720404596413f958a0404517413984322b9c0808ae0826f000408a408d826e02340808179169104de5bb8b5702b22daa081c13700020fe42098102826f10e42098a79153e05b454340c7883e031a095c001023104462088f96820f26f410c89b882072c1c5898167163d037e06f893914ea05cc54140df837e06b40c08a7081b7299c49881ad14c1033e0678181035a2d2a067c97302ce25a205bc17316d9018e2098b868097012c5a6896103022d12025c04b035a05cc5b0404b92d6059c4ba40058a06152a000c01109da10ec2c4804b016e018c06d8001000a057c3da87fd0ec2216431f86cb0096000403180db17721ed205bc04b00c6057c405876d06b60014180812a8163054c00e8c051701018e00882dd000216140088063000a12cc26e810701622a5c09d880c8163004421d807f18d20ec408181b680c70154008850b000216140028011087a2a7409d80b7154d01566d180108097041c03180010b0a2a5c02a80010b0a0014025817108e607a44ff8e031a8e29ac0d389dc80c700140318055009607a406d8001020e16140b88473110e02c449388630352069450789cf05960b24161813d140a09b410d8a08816306540c640638022018c21e800100aa0014025817108e606540f480b101be219470180cf07fa011429a8d0f074a16fc16c86a10221033e23981e900aa012c0028171019e037a083c0010285037e00085850286287a058c00503d202c44fd80cf832a380c0308c59009102c6008843d0a1600140ca81e900020ff40228535006a343c2ee85e3074a0b646b0814d13f63e7c0c54063800a012c0b88473032a07a40c380b103ce063403140b1802210ec05880250aa23e5c5098a1b032e2492058c1070021018e50b8a1b02fa249202ac15f0002036c002804b00aa05ac03180b10e9e1d547af875e8163036c00280b102e213a41b08c8880c70c0441f404b8096018c00281e9000200440af874f0e8615fc28e8d6f0f35012e0f480db0f22018c0f480010e963584025406380c6033c09c813705de0d6c0f4800109b6050406f4139800a0c0438f8376826f00140f48001025e04dc3cd85bf1ce1033e0f480db0f21018e0f4816b0f36001424881e90002033c77c863f0d96018c5dc8776819f00140f480db00021de47af878a809b001c1dd404781ce2eec067400d910221e40d6817a800b00446d3873d008e00140268010800b011c00280110e7a00342f18d72801b004406d813d001a10ec63380251a6637ea067c139019e05fc0c2897c819f25c40ab8b6a804f13ac5ed80270c0d011e00280110e7a011c21d80ce8273260c5c0818116dd041e6b78542819f004428581e9009e033c2f180251ade0e7a023c00500221cf421e807d0a1603240838011087a01f40008cff0a6a14ec0228bdb01b60c1c09f80470405041e0f48011087a01f428580cf0ada0322067c4c108fe03262f18024803b065c0c48b56800b004439e8005003a013603e804c803b) (q (ReplayFast.packedGroup 6 0x21a038c29d051604f200ec01d152d00fe100839c803b24f40c08a87127a00740d68a96803b06ac00e88fd11be14d4158401d80e206ac443801d081a29e40368077076e02ac01f8c0500b6044404685e480ef2fc42af80cd040500fe443806d17e2105420680ab1a66182c6028b81134e27c456689cb1716288c08e81a5007e0ae476040338382176c2f18108803b00cc038801d16a100ce03881ab110e00cc03b80ab180a2dec0c480b0806701c40d5803300ef033403b4033896a01c40d58887006601de0f58b7a80673014214803280e306ac4438967130620b429a839d074205140038bfd188e10340fa406d9c5207bc206846280b710345e580ab0097182c02d4041810e00460f7801103ce00040f9814e805700ac66c8010806300c4020897302f225e2020c18903022d9a018cb79130205f45b6402b8022079c0958095028a34ca008c1e7000201c40ba803d0022012c08b812b017207c42eb85e3090e00c408f401183ce024401580ff03ce00440ba800d00e20004020815b04c21f02015c24303ce05d40088071005600040628115008200a44db8cb30bc626ec10c89be802301c40368551002101b60f38175017e1cf409d807700e200ac2f1806d08ca28bc00880b7019e041a036c1e702ea02fc39e807701b204ac09a806c817f01c40f38001048603642f180c080ef04040c48077126502de0f3817501fe00340388001008205ac130889b0f7501c60798094805701c401580b680e300ac0388001017e119407785e31452086457b40bf817e079c2a88cc6805702fc0f38001022e01dc01580e504861cf407481a703ce036c53240e983ce2762072c07701ca079c53940e583ce01dc0d08a8e80ef0394015c02b03ce01da015c02b0486335a072c10d020229dc121873d01ca04040d389d681cb040406d8a6080e302fc03880cf01ca040451e40e583ce2902067c0d90486079c0008f7f196501c603881e7151901c60678191152a01c406dc5e301dd01c600880bf01b2057c0f38551199201c402082430002290c659856b197200a401581251e2a062a06cc1e702b9033e0008b028023079c0008010818b270c4e28159138d02de0f38001162a079c000813f03222c0a038c071043500160f8814508860012059c16d02e22e0c0d18b5a800b00140a540a1819e2d6c05b8980813310440c7401380c20262006c00d00260b1c0e340138026003411283a718de011e0138086801b003408f8d51008e37940124047801a047c6a8822504ea023406d80df008e04440e0873d0142227a023c879103206b4440400d8bc60034012809b17e900362ec80150bbe178c1128275011a011c0068d51015b05ec0568157034629d2056ca95035a29da023c57901ce011c5fa80ad101e021454a8475150902160f08157030a2a0a006c05b02223e5c00680b317e9004e0f380d9002607bc072809501e600f42eb84870171004e11280d901ca3e5c04a80f30bc614c400980dd0189004e1128001012a087c349858503de05547cb80130e7a12040308135023202147b18de50bd1036607280d90209039601a8bba81b333a4117408584160212062c5811942077a03fc1f1028a0312008c23d0021012e0258153009601fc4b1815912d902e60008cc9075a045a04dc14503e9024603b823e8107153411781ef0172023404880970a9e000406c813d053a1774007809b01ca0004117829d001e026c09e8be1009e019c112819b010602fc0748e851ca236ec73d8e2f017a0cd43cd80eb01f61c2a075c62d0c5e18e43368f390949020e5f08f6719e2203c041805881b3153411781ef0172023404880de8173025c000829d0a2615340f7814b028a0e741128001012e036421580c3045e037c000804f013639440eb8e2f06a2046a04bc54d0a26146c000820701c20c2406c80c303ae025c0f7842b041e379404d80b88107014c2608082812f0c2407081d70a9a144c28d80010612070c69a81c101c203640f7842b041e3794018809681cb08c40f78839040223642ee8de508de0084015814701c902e67288097817200846d9409199b210a40a585e3023d01fe025817d032e2d1a03ac1cf04cd01c62ee820c804f07c403a8097012205d401e802700fe0fc42eb8482804f01d404b81f100e2020c01681f100e200f4013804f033603da03ac09103e2014c02b80751f3212cc0a580d591ee027204bc091009e07c4038819501aa01ec014802d005606f4075809713d2279c4f5848102d206844f6409788e606dc530809714cd06de0db8481024e2cca0dbca6914c605a623e81b681d7013c06a802b037a00a403d802d03e201c40b4847d17b612040db80ea837303842f541b783e215440f48cb90ad608ec00280e1063a21cc717829c82d300b451681691a22086451f4169809e01ec0dc40d5812207c4038808307f201fa048c1f100e203540fb80911a01035669881f100e223a451680d503e201c4474804f14c5035606a81f100e223a41138a848193049c11d850e802707dc0648013007a07c40b4802500e206c4242805700fe36ea0b4c1750bae05a406481b103ee004c74c8de4819305d40ea85dd03ee03240db81f500fe03ca0eac1d50192013c0de81f7036e07c4038803d11d605d416c8249005a17a42408df6849307c42eb80410905075606481f102ea00f40ea85d70906) (ReplayFast.packedGroup 6 0x3e385800183ce07bc0f98017000200d45f940018022003c0f38001003204547a880e28033005c00782250b0a0964008800100e6085400e400f83de079c00b85850116353c008819d097212dc115817503e60004039800f0bba178c0158901189615cc1f8811900ca096412d80af02c63db200bc011033a12e425b81e703de08ac01e8175042e003c0f9800100e6006400d8017022e0464076886101a203742eb85dd0bc601944968e5d1cca02ec1b58908802f008c01580168047079c008819d18960fc400b401d8002307a00dc1e7002207bc0f98035074a006c1f581f9045e037462b401b83ce00d400881ef03e60e9429a8001022e031c4a84019843a2f84015801b002f079c000810a800f00440038003010d001e003803103a2005c00c801d16fa06244c2401d82ae04344bc40198062074400b81dd1301005e066821b1809001e0138007016600cc00e89811706005c5c1818516da23ec13a806d0bc9005e4c0818516da23ec0088275082a156c02d89c90e7a2fc42af83bb08262b2c5758b87003209ac00b401d800e007401181c502ae06045b84023804602cc13a805b17e2157c0904023906a055c482401d8066001c0598027007211e440781f118ea34c45fa8d33003a38a401c84790166182c01140399316055c5c740238072055c4c48947123a04cc0114039971a2b3c4d489f30482008a019c007016609d401380d3175200e40198187033e203c0e2883500b61792019c0b313022e0c0c28b6d1c0e00742c98062800f001c1d380a1006600fc407807509762e2201fc53503e200fa019c007074e009c23b8033101d001e0038033101e12ec037407980761cf2019c1270911001e0528079000e00cc5ff407980f201ec5b640178186203c05a89a501e205dc00b407b8aa2376c07a81e280f31adc0528079035a00cc013880f08f212ec4c54079804e01e4407847909762d7a03cc02712d2067c019c0330e79009e03d8a1d03da28840138a2500f62874434886b034205fc0ab8a15143203f4494402780f6287404183f919b228545108167143201e40138cc8810701ec50e81ed125221a44358a21035a060450a8a19180a03340a282ec80f710b40ba407983ce021c5108929035a055c50a8a250852034c39e407588f611d45104029801600a40a4406980c2026202ec3a31752024202cc13d0029015e78c8470806f1dc4385809f0319005601b800f002a01ec0cd4015809e005402280b700ae341c514804f001e011468483eb006e10b400a822f03f2132c4274057809e011400a80bf149602c4028cd31026d00de0228057002a00dc02781ed00a1015e01b83f514a100de0278015008a00dc02b8b15162e01440bf802f07422c342898c6e80af015c02280aa80af00540538413006e00540538c6f0abe31c400181b5044a016459081a100ad01665948ad905c22be202bcb0516122c2c2c9800d160d00de00a8045004e01a41d380a6802b00544078027074e00dc52883f9017100de007842d033605d401e8036802b33645298a4d002a11cc6648167149d00561fc8473199205d42eb81db0029014658a8b01162e2bd405489e4808b06c4001400f83ce090c04a802501460c1c68380110002045c022805d0836250a001c00300f6090c02c800f19de175c02881ae801f013c121803b00ae01f400f8205001e043c14e83f30c55015e02781bd025e00ec3b88ee3069218e4334846d0ff5000e121800300ae013c171400380b2000c2eb80748007000c03ac489035d000e04e847f073e0e84488800280b305d40f6805880df05045b6405980de01640f78201056a0274638804f0bd501660ba806f1992203c139805880df009c11483a70a4900ee10381ed00ea07fc037804f0076332403c80971a0501d6037803b009e01d404e8c71037101d60f7806f04120ad2037c1ff007601bc03a81ed04720094022837d0766070c0e08123007218340c9407580de038418481b90bda070c0e084671796039a037c06f01c20c240ff823b046e020c2b5406f80de0fb4103406f8aa200ec7cb806e807700ec11b80e1061208ec691803b01c208a42598237024e33c201dc23700ea00ec02780e10bda024c01383a7013900ee01383a703e205142218055197e24440d8803a80eb0c240e081c300ea08dc0dc860b02e501d60e08183018207c40a2844300ea3d12060c4b703ca07d205fc145033a21d2058ca530162274a05bca5313a6292c058ca5501522932042c08512762a540c08a8481470004051801080f314cc06580e10bcd00ae0f38175005601e404a873d0cca178c10b80010ff6050c1808afa812b00ac0f38001048e028a03cc02b03ce000404a8079190e02fa03ccce90056079c00083f1048601e4058827103f102c62a68261016e23640588590812b00ac0f38145018202541fb84690bba05d204ac02b03ce153467480c1018a0ff41cc8569000203bc2eb85dd0bc608cc05180cf054a053428f8575046a02546cb81e701ae08b2067c233028a07ec0b081cd054e147c0f78dd6818b051401583e908d217740df40c183ce00f204ac1e700020254130812d083e341c1fe40bf83ce00041fe8951015e06a205cca4f0206294a05bc26117823cca058c2350259026e04d8542815700440e1802f1a11025600081128123059461c834b1d45022604480778002))) (q (ReplayFast.packedGroup 4 0x9d40e4805503ee001403f8011081a175c042400983de0004007801b00320674111814b0262004c00488ed0102014c06a401383de003c0ce813100361cf4035822304ea0724003804901be24c4009889e803307bc098800f101e006c00c873c803b105400f4011802232ba002c00503ed00260048028803700ec0214017802e08dc003401783de0384100823703de000403c80e1044200ec00b801b00ae059478c805d02a22fa406484bb00bd006e0708079009200ec0444017800200ec04380e1002e02b2001c00303810066000870b032a07b40c38138802f001c6028e290bd9001e00b800700320212003c017000e006c407873d030e007200fc1cb00d2331200ec1ab1529006e0008007009e007c00b801b016a0eec2898c990159006e00d8007009e0c1c00b80ad0002341c209803b082a157c00e81bb048a01c40108e07044a013200ec03b027a250a00dc017000e006404d80248033013c0204007800e00642ec80e1002e00040468275074e011c1db8415082602b400d8cc302220c940388872803732bc025401980020e9c02380010336005c5478a8d02ae24da003c01703e2006400382011c51001e0948006803300041d380470159005e00b804f0bc6178400381b3042230140b74017801e01042f181d90e7900460a284110425) (q (ReplayFast.packedGroup 3 0xc1c0284001800a1dc400b87fb03de0004002819d0336052c0068007067a002423686690c72002c771812f023e019c01b8007000618e4771812f023e014c00a86c1175a16b400782d5005a00bc17f846f017a1f92007c00701f239a400083510462000c226826503fa342402283bd00c2037a005c00f0002001c39e806b010e3b22004c0050fa609a40ce8007002e002c097811f00b200040ce8007001604bc08f873d0332002439d400b802e1fec3b884db011d00260f780010e7a09d4098811f0332014c040800b003a01dc05c4005833a003c00d804100120014007801b0e7a203c0c3806b12710016000800f0036) (ReplayFast.packedGroup 1 0x170ff6000403e877106b60cf41ba86690c7205144068ef90e7a133c0e9812f1cbe16b479e80bd0fd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20977 : (runProg 6 (evenMask 217) (s20977,get4 s20977 0) p20977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h63 h64 h80 h84 h91 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4617 u38 38) u63 63) u102 102) u127 127)
  have u81 := (R (R (R (R Z4618 u38 38) u63 63) u102 102) u127 127)
  have u33 := (R (R (R (R Z4619 u38 38) u63 63) u102 102) u127 127)
  have u97 := (R (R (R (R Z4620 u38 38) u63 63) u102 102) u127 127)
  have u20 := (R (R (R (R (R Z5389 u38 38) u63 63) u84 84) u102 102) u127 127)
  have u27 := (R (R (R (R (R Z5679 u38 38) u63 63) u91 91) u102 102) u127 127)
  have good : Claims4 f s20977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5742 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z7305 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R Z1869 u108 108),(R u124 Z3309 124)⟩,⟨⟨Z189,(R (R (R Z6322 u16 16) u80 80) u108 108),Z189,Z189⟩,⟨Z1195,(R (R Z7453 u16 16) u80 80),Z1195,Z1195⟩,Z2235,Z3647⟩,⟨⟨Z382,Z6664,Z382,Z382⟩,⟨(R u20 Z1430 20),(R Z7644 u24 24),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R (R Z2461 u16 16) u64 64),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z545,(R (R Z6868 u64 64) u108 108),Z545,Z545⟩,⟨Z1654,(R Z7818 u108 108),Z1654,Z1654⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z5222⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5984 u24 24),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z998 20),(R (R Z7382 u64 64) u108 108),(R u20 Z998 20),(R u20 Z998 20)⟩,(R u103 Z2024 103),Z3355⟩,⟨⟨Z264,Z6408,Z264,Z264⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z7477 u16 16) u80 80),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R Z2263 u60 60),Z3763⟩,⟨⟨(R u1 Z421 1),Z6770,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1489 93),(R (R Z7669 u24 24) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2522,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z575,(R (R Z6975 u24 24) u108 108),Z575,Z575⟩,(R (R Z1761 u97 97) u102 102),(R u113 Z2921 113),(R (R (R (R Z5284 u38 38) u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6176 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R (R Z7415 u16 16) u80 80),Z1114,Z1114⟩,(R u45 Z2084 45),Z3460⟩,⟨⟨Z302,(R Z6488 u24 24),Z302,Z302⟩,⟨Z1335,Z7517,Z1335,Z1335⟩,(R u109 Z2321 109),Z3874⟩,⟨⟨Z483,(R (R (R Z6792 u16 16) u64 64) u80 80),Z483,Z483⟩,⟨(R u29 Z1506 29),(R Z7729 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2557 113),Z5042⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7127 u64 64),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1820,(R Z2997 u126 126),(R (R (R (R Z5480 u38 38) u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6272,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1144,(R (R Z7434 u16 16) u80 80),Z1144,Z1144⟩,Z2161,Z3591⟩,⟨⟨(R u103 Z341 103),Z6556,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u27 Z1369 27),Z7592,(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u109 Z2362 109),Z4761⟩,⟨⟨Z506,Z6840,Z506,Z506⟩,⟨(R u29 (R u27 Z1565 27) 29),(R Z7769 u108 108),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,Z2626,Z5142⟩,⟨⟨Z722,(R (R Z7200 u16 16) u80 80),Z722,Z722⟩,Z1836,(R u124 Z3093 124),Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5773 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 (R u20 Z941 20) 27),Z7327,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,(R u109 (R u103 Z1911 103) 109),Z3319⟩,⟨⟨(R Z193 u84 84),(R (R Z6332 u16 16) u80 80),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1199,(R (R Z7459 u16 16) u80 80),Z1199,Z1199⟩,(R Z2239 u108 108),Z3715⟩,⟨⟨Z392,Z6676,Z392,Z392⟩,⟨(R u124 Z1458 124),(R Z7648 u24 24),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R Z2484 u80 80) u108 108),(R (R Z4870 u38 38) u102 102)⟩,⟨⟨(R Z559 u91 91),(R Z6882 u64 64),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1658 u80 80),(R (R Z7832 u64 64) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6004 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u103 Z2028 103),Z3382⟩,⟨⟨Z276,Z6428,Z276,Z276⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z7484 u16 16) u80 80),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R u45 Z2297 45),Z3827⟩,⟨⟨(R u65 Z446 65),(R Z6778 u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z7676 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2528 49),Z4980⟩,⟨⟨Z585,(R Z7026 u64 64),Z585,Z585⟩,(R (R Z1786 u33 33) u39 39),(R u113 Z2939 113),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6192,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2121 109),Z3489⟩,⟨⟨(R Z323 u39 39),(R Z6508 u108 108),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1345,(R Z7538 u64 64),Z1345,Z1345⟩,(R u109 Z2325 109),Z3878⟩,⟨⟨Z491,(R Z6806 u24 24),Z491,Z491⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7736,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2589 49),Z5066⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7157 u64 64) u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1824,(R (R Z3020 u60 60) u63 63),(R (R Z5512 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z6290 u64 64),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1148,(R (R Z7438 u16 16) u80 80),Z1148,Z1148⟩,(R Z2183 u108 108),Z3615⟩,⟨⟨(R u103 Z345 103),Z6572,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u27 Z1383 27),(R Z7611 u64 64),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u45 Z2395 45),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z510,(R Z6847 u64 64),Z510,Z510⟩,⟨(R u93 Z1593 93),(R Z7776 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z2668 124),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),Z7239,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1847,(R u124 (R Z3102 u108 108) 124),(R (R Z5620 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5810 u38 38) u63 63) u102 102) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u91 91),(R Z7352 u64 64),(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (R Z984 u81 81) u84 84) u91 91)⟩,(R u103 Z2008 103),Z3324⟩,⟨⟨(R u65 Z232 65),(R (R Z6344 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z7466 u16 16) u80 80),Z1235,Z1235⟩,Z2246,Z3733⟩,⟨⟨(R Z401 u80 80),(R Z6700 u64 64),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1474 29),(R Z7654 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4908⟩,⟨⟨(R Z563 u91 91),(R (R Z6932 u16 16) u80 80),(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R Z1735 u33 33) u38 38),(R (R Z2835 u120 120) u127 127),(R (R Z5259 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6020,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2048,Z3399⟩,⟨⟨Z287,(R Z6452 u24 24),Z287,Z287⟩,⟨Z1315,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1315,Z1315⟩,(R u109 Z2313 109),Z3843⟩,⟨⟨Z465,(R (R Z6782 u16 16) u80 80),Z465,Z465⟩,⟨(R u93 Z1498 93),(R Z7698 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2549 113),Z5005⟩,⟨⟨Z593,(R (R (R Z7075 u16 16) u80 80) u108 108),Z593,Z593⟩,(R u103 Z1796 103),(R u62 Z2965 62),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6216,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,(R (R (R Z7426 u16 16) u24 24) u80 80),Z1132,Z1132⟩,Z2136,Z3524⟩,⟨⟨(R u103 Z330 103),Z6524,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,(R Z7560 u64 64),Z1353,Z1353⟩,(R u45 Z2330 45),Z4738⟩,⟨⟨Z497,(R Z6821 u24 24),Z497,Z497⟩,⟨(R u93 Z1531 93),Z7743,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2604 113),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R Z693 u16 16),(R Z7187 u64 64),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1828,(R u124 Z3079 124),(R (R Z5552 u38 38) u102 102)⟩⟩,⟨⟨⟨Z172,(R (R (R Z6301 u16 16) u24 24) u80 80),Z172,Z172⟩,⟨Z1179,(R (R Z7444 u16 16) u80 80),Z1179,Z1179⟩,(R Z2188 u108 108),Z3619⟩,⟨⟨Z354,Z6588,Z354,Z354⟩,⟨(R u27 Z1414 27),(R Z7626 u64 64),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u109 (R u103 Z2419 103) 109),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨Z519,Z6851,Z519,Z519⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7786 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2713 113),(R (R (R (R Z5164 u38 38) u63 63) u102 102) u127 127)⟩,⟨⟨(R Z773 u80 80),Z7278,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1854,(R u109 (R u93 Z3151 93) 109),(R (R Z5708 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5970 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z991 20),(R Z7369 u64 64),(R u20 Z991 20),(R u20 Z991 20)⟩,(R u103 Z2016 103),Z3337⟩,⟨⟨Z249,Z6364,Z249,Z249⟩,⟨(R Z1251 u120 120),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2253,Z3759⟩,⟨⟨(R Z405 u80 80),(R (R Z6733 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1485 93),(R Z7662 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2511 113),Z4932⟩,⟨⟨Z568,(R (R Z6941 u16 16) u80 80),Z568,Z568⟩,Z1753,(R u56 Z2852 56),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6068,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u103 Z2063 103),Z3452⟩,⟨⟨(R Z297 u102 102),(R Z6472 u24 24),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1327,(R Z7501 u24 24),Z1327,Z1327⟩,(R u109 Z2317 109),Z3861⟩,⟨⟨Z475,(R (R (R Z6786 u16 16) u80 80) u108 108),Z475,Z475⟩,⟨(R u29 Z1502 29),Z7707,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z612 u80 80),Z7099,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u103 Z1809 103),Z2982,(R (R Z5464 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6244,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1140,Z1140⟩,Z2152,Z3566⟩,⟨⟨Z334,Z6540,Z334,Z334⟩,⟨Z1357,(R Z7572 u24 24),Z1357,Z1357⟩,(R u45 Z2336 45),Z4751⟩,⟨⟨Z501,Z6831,Z501,Z501⟩,⟨Z1553,(R Z7752 u108 108),Z1553,Z1553⟩,(R u113 Z2614 113),(R (R Z5118 u38 38) u102 102)⟩,⟨⟨(R Z718 u80 80),(R (R Z7194 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1832,(R u124 Z3085 124),(R (R Z5599 u38 38) u102 102)⟩⟩,⟨⟨⟨Z180,(R (R Z6310 u16 16) u80 80),Z180,Z180⟩,⟨Z1183,(R (R Z7448 u16 16) u80 80),Z1183,Z1183⟩,Z2199,Z3637⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6640 u108 108),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1419 27),(R Z7637 u24 24),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R Z2456 u64 64),Z4831⟩,⟨⟨(R u27 Z531 27),(R Z6862 u64 64),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1637,(R (R Z7802 u64 64) u108 108),Z1637,Z1637⟩,Z2734,Z5211⟩,⟨⟨(R u20 Z894 20),(R (R Z7298 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1863,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z5720 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5754 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1870 u108 108),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1196,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1196,Z1196⟩,(R Z2236 u108 108),Z3651⟩,⟨⟨Z385,Z6668,Z385,Z385⟩,⟨Z1451,(R (R Z7645 u24 24) u108 108),Z1451,Z1451⟩,Z2475,(R (R Z4859 u38 38) u102 102)⟩,⟨⟨Z547,Z6869,Z547,Z547⟩,⟨(R Z1655 u80 80),(R (R Z7822 u64 64) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z5226 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5988,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z999 20),Z7383,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u103 Z2025 103),Z3359⟩,⟨⟨(R Z269 u38 38),Z6412,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1286 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2265 u60 60),Z3764⟩,⟨⟨(R u65 Z434 65),Z6771,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2524 49),(R (R Z4970 u38 38) u102 102)⟩,⟨⟨Z579,(R Z6991 u64 64),Z579,Z579⟩,(R Z1762 u97 97),(R u113 Z2927 113),Z5292⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6184,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u109 Z2110 109),Z3462⟩,⟨⟨Z305,(R (R Z6492 u24 24) u64 64),Z305,Z305⟩,⟨Z1336,(R Z7521 u64 64),Z1336,Z1336⟩,(R u109 Z2322 109),Z3875⟩,⟨⟨Z486,(R Z6794 u24 24),Z486,Z486⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z7731 u64 64),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2558 113),Z5060⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z7130 u108 108),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1821,Z2999,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6276,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,(R (R Z7435 u16 16) u80 80),Z1145,Z1145⟩,Z2170,Z3595⟩,⟨⟨(R u103 Z342 103),Z6560,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u27 Z1370 27),(R Z7596 u64 64),(R u27 Z1370 27),(R u27 Z1370 27)⟩,(R (R Z2381 u102 102) u126 126),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨Z507,(R Z6841 u108 108),Z507,Z507⟩,⟨(R u29 Z1567 29),Z7770,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2628,(R (R Z5147 u63 63) u127 127)⟩,⟨⟨Z741,(R (R (R Z7201 u16 16) u64 64) u80 80),Z741,Z741⟩,Z1837,(R u124 Z3096 124),(R (R Z5616 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5796 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 (R u20 Z945 20) 27),Z7344,(R u27 (R u20 Z945 20) 27),(R u27 (R u20 Z945 20) 27)⟩,(R u109 (R u103 Z1912 103) 109),Z3320⟩,⟨⟨(R u1 Z195 1),(R (R Z6336 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1200,Z1200⟩,(R Z2240 u108 108),Z3725⟩,⟨⟨Z395,Z6680,Z395,Z395⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z7651 u24 24) u64 64),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,(R (R Z2486 u80 80) u108 108),(R (R (R (R Z4875 u38 38) u63 63) u102 102) u127 127)⟩,⟨⟨Z560,(R Z6883 u64 64),Z560,Z560⟩,⟨Z1712,Z7834,Z1712,Z1712⟩,Z2787,Z5236⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6008,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),(R (R Z7400 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u103 Z2029 103),Z3385⟩,⟨⟨Z281,Z6432,Z281,Z281⟩,⟨Z1307,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1307,Z1307⟩,(R u45 Z2301 45),Z3829⟩,⟨⟨(R u65 Z447 65),(R (R Z6779 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),(R Z7678 u24 24),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),Z4981⟩,⟨⟨(R Z586 u16 16),(R (R Z7038 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1787 u33 33) u39 39),Z2942,(R (R Z5422 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2122 109),Z3495⟩,⟨⟨(R Z326 u39 39),Z6512,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1347,(R (R Z7551 u64 64) u108 108),Z1347,Z1347⟩,(R u109 Z2326 109),Z3879⟩,⟨⟨Z492,Z6813,Z492,Z492⟩,⟨(R u93 Z1527 93),(R Z7740 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2591 49),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7158,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1825,(R u124 Z3028 124),(R (R Z5520 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z6292 u64 64),Z159,Z159⟩,⟨Z1167,(R (R Z7439 u16 16) u80 80),Z1167,Z1167⟩,(R Z2184 u108 108),Z3616⟩,⟨⟨(R u103 Z346 103),(R Z6576 u108 108),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u27 Z1384 27),(R (R Z7617 u64 64) u108 108),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u109 Z2409 109),Z4777⟩,⟨⟨Z511,Z6848,Z511,Z511⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7777 u108 108),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨(R Z748 u16 16),(R Z7241 u108 108),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1848,(R u124 (R Z3103 u108 108) 124),(R (R (R (R Z5624 u38 38) u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5842 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z985 u81 81) u84 84),(R Z7355 u108 108),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u103 Z2009 103),Z3325⟩,⟨⟨(R u65 Z233 65),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1241,Z1241⟩,Z2247,Z3739⟩,⟨⟨Z402,(R Z6708 u64 64),Z402,Z402⟩,⟨(R u29 Z1477 29),(R Z7655 u24 24),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2506 113),Z4910⟩,⟨⟨(R Z564 u91 91),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1736 u33 33),(R u56 Z2841 56),Z5262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6024,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u56 Z2049 56),Z3412⟩,⟨⟨Z290,(R Z6456 u24 24),Z290,Z290⟩,⟨Z1316,(R Z7489 u24 24),Z1316,Z1316⟩,(R u109 Z2314 109),Z3849⟩,⟨⟨Z466,(R (R Z6783 u16 16) u80 80),Z466,Z466⟩,⟨(R u93 Z1499 93),Z7699,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2550 113),Z5007⟩,⟨⟨Z594,(R (R Z7080 u16 16) u80 80),Z594,Z594⟩,(R u103 Z1798 103),(R Z2970 u60 60),(R (R Z5455 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6220,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z1133,Z1133⟩,Z2140,Z3527⟩,⟨⟨Z331,Z6528,Z331,Z331⟩,⟨Z1354,(R Z7567 u24 24),Z1354,Z1354⟩,(R u62 (R u45 Z2332 45) 62),(R (R Z4742 u38 38) u102 102)⟩,⟨⟨Z498,(R Z6823 u24 24),Z498,Z498⟩,⟨(R u93 Z1532 93),(R Z7747 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2605 113),(R (R Z5114 u63 63) u127 127)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1829,(R u124 Z3080 124),(R (R (R (R Z5558 u38 38) u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z174,(R (R (R Z6302 u16 16) u24 24) u80 80),Z174,Z174⟩,⟨Z1180,(R (R Z7445 u16 16) u80 80),Z1180,Z1180⟩,Z2189,Z3620⟩,⟨⟨Z357,(R Z6600 u64 64),Z357,Z357⟩,⟨(R u27 (R u20 Z1415 20) 27),(R Z7631 u64 64),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,(R u109 Z2421 109),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u27 Z522 27),(R Z6855 u64 64),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7796 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2714 113),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨(R Z774 u80 80),(R Z7282 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1856,(R u62 Z3175 62),(R (R Z5716 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5972 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z992 20),(R Z7370 u108 108),(R u20 Z992 20),(R u20 Z992 20)⟩,(R u103 Z2019 103),Z3339⟩,⟨⟨Z255,(R Z6376 u108 108),Z255,Z255⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2255,Z3760⟩,⟨⟨Z406,(R (R Z6749 u16 16) u80 80),Z406,Z406⟩,⟨(R u93 Z1486 93),(R Z7663 u24 24),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2512 113),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z569,(R (R Z6944 u16 16) u80 80),Z569,Z569⟩,Z1754,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z5278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z7412 u16 16) u80 80),Z1095,Z1095⟩,(R u103 Z2065 103),Z3454⟩,⟨⟨(R Z298 u102 102),(R Z6476 u24 24),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1329,(R (R Z7505 u24 24) u108 108),Z1329,Z1329⟩,(R u109 Z2318 109),Z3866⟩,⟨⟨Z476,(R (R Z6787 u16 16) u80 80),Z476,Z476⟩,⟨(R u29 Z1503 29),(R Z7711 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2554 113),(R (R Z5024 u38 38) u102 102)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7100 u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R Z1815 u97 97),(R u124 Z2986 124),(R (R Z5474 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6248 u24 24),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1141,Z1141⟩,Z2156,Z3572⟩,⟨⟨(R u103 Z335 103),(R Z6544 u108 108),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1358,(R Z7575 u24 24),Z1358,Z1358⟩,(R u62 (R u45 Z2339 45) 62),Z4754⟩,⟨⟨Z502,Z6834,Z502,Z502⟩,⟨(R u29 (R u27 Z1554 27) 29),(R (R Z7753 u64 64) u108 108),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,(R u113 Z2615 113),(R (R Z5126 u63 63) u127 127)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1833,(R u124 Z3087 124),Z5601⟩⟩,⟨⟨⟨Z182,(R (R Z6312 u16 16) u80 80),Z182,Z182⟩,⟨Z1184,(R (R Z7450 u16 16) u80 80),Z1184,Z1184⟩,Z2209,Z3639⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z6650 u64 64) u108 108),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u27 (R u20 Z1421 20) 27),(R Z7638 u24 24),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z539,(R Z6863 u108 108),Z539,Z539⟩,⟨Z1641,Z7803,Z1641,Z1641⟩,(R u62 (R u56 Z2736 56) 62),(R (R Z5213 u38 38) u102 102)⟩,⟨⟨(R Z908 u17 17),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1865 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R (R Z5724 u38 38) u63 63) u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5760 u38 38) u63 63) u102 102) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z932 u81 81) u84 84),Z7315,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1871,Z3317⟩,⟨⟨(R Z191 u84 84),(R (R Z6328 u16 16) u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1197,(R (R Z7455 u16 16) u80 80),Z1197,Z1197⟩,(R Z2237 u108 108),Z3661⟩,⟨⟨Z386,(R Z6670 u64 64),Z386,Z386⟩,⟨(R u124 Z1452 124),(R Z7646 u24 24),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R Z2482 u108 108),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z551,(R Z6873 u64 64),Z551,Z551⟩,⟨(R Z1656 u80 80),(R Z7824 u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z5228⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5992,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),(R Z7387 u64 64),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u103 Z2026 103),Z3372⟩,⟨⟨(R Z270 u38 38),Z6416,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1287 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2266 u60 60),Z3765⟩,⟨⟨(R u65 Z440 65),(R Z6772 u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),(R Z7673 u24 24),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2525 49),Z4974⟩,⟨⟨Z580,(R (R Z7021 u64 64) u108 108),Z580,Z580⟩,(R (R Z1763 u97 97) u102 102),(R u113 Z2933 113),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6185 u24 24),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R (R Z7417 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2115 109),Z3463⟩,⟨⟨Z308,Z6496,Z308,Z308⟩,⟨Z1341,Z7526,Z1341,Z1341⟩,(R u109 Z2323 109),Z3876⟩,⟨⟨Z488,Z6801,Z488,Z488⟩,⟨(R u29 Z1508 29),Z7733,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2578 49),Z5062⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7138 u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1822,(R u27 Z3015 27),(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z6284,Z139,Z139⟩,⟨Z1146,(R (R Z7436 u16 16) u80 80),Z1146,Z1146⟩,Z2179,Z3613⟩,⟨⟨Z343,Z6564,Z343,Z343⟩,⟨(R u27 Z1380 27),(R Z7604 u64 64),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u45 Z2383 45),Z4771⟩,⟨⟨Z508,Z6842,Z508,Z508⟩,⟨(R u93 Z1581 93),Z7771,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u56 (R u20 Z2647 20) 56),(R (R Z5148 u38 38) u102 102)⟩,⟨⟨Z742,(R Z7230 u24 24),Z742,Z742⟩,Z1838,(R u124 (R Z3099 u108 108) 124),(R (R Z5618 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5801 u38 38) u63 63) u102 102) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,Z7345,Z981,Z981⟩,(R u103 Z2004 103),Z3321⟩,⟨⟨(R u65 Z221 65),(R (R Z6340 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1229,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1229,Z1229⟩,Z2243,Z3726⟩,⟨⟨Z398,Z6692,Z398,Z398⟩,⟨(R u29 Z1470 29),(R Z7652 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2487 u80 80) u108 108),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R Z561 u91 91),(R (R Z6886 u16 16) u80 80),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R Z1733 u33 33) u38 38),(R Z7841 u64 64),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u103 Z2829 103),(R (R Z5238 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2030,Z3393⟩,⟨⟨Z284,Z6436,Z284,Z284⟩,⟨Z1309,(R (R Z7486 u16 16) u80 80),Z1309,Z1309⟩,(R u45 Z2302 45),Z3830⟩,⟨⟨Z455,(R (R Z6780 u16 16) u80 80),Z455,Z455⟩,⟨(R u93 Z1495 93),Z7692,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2531 49),(R (R Z4982 u38 38) u102 102)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1788 u33 33) u39 39),Z2946,Z5432⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6200,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1122,Z1122⟩,(R u109 Z2128 109),Z3496⟩,⟨⟨Z328,Z6516,Z328,Z328⟩,⟨Z1348,Z7552,Z1348,Z1348⟩,(R u109 Z2328 109),Z3881⟩,⟨⟨Z495,(R Z6817 u64 64),Z495,Z495⟩,⟨(R u93 Z1528 93),(R Z7741 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2602 113),Z5089⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1826,(R u124 Z3033 124),(R (R Z5533 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z6296 u16 16) u80 80),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1175,(R (R Z7442 u16 16) u80 80),Z1175,Z1175⟩,(R Z2185 u108 108),Z3617⟩,⟨⟨Z347,Z6580,Z347,Z347⟩,⟨(R u27 Z1385 27),Z7618,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u109 (R u103 Z2410 103) 109),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z512,(R Z6849 u108 108),Z512,Z512⟩,⟨Z1606,(R (R Z7781 u64 64) u108 108),Z1606,Z1606⟩,(R u49 Z2688 49),(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R Z771 u80 80),Z7242,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1850,(R u124 (R Z3104 u108 108) 124),(R (R Z5637 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5964,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),(R Z7361 u64 64),(R (R (R Z986 u81 81) u84 84) u91 91),(R (R (R Z986 u81 81) u84 84) u91 91)⟩,(R u103 Z2010 103),Z3328⟩,⟨⟨Z244,(R (R (R Z6348 u16 16) u64 64) u80 80),Z244,Z244⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2249,Z3756⟩,⟨⟨(R Z403 u80 80),(R (R Z6716 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7660 u24 24) u108 108),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2507 113),Z4911⟩,⟨⟨Z565,(R (R Z6938 u16 16) u80 80),Z565,Z565⟩,(R (R Z1737 u33 33) u38 38),(R u56 Z2843 56),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6026 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u56 Z2050 56),Z3417⟩,⟨⟨(R Z295 u102 102),(R Z6460 u24 24),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1322,Z7496,Z1322,Z1322⟩,(R u109 Z2315 109),Z3854⟩,⟨⟨Z471,(R (R Z6784 u16 16) u80 80),Z471,Z471⟩,⟨Z1500,(R Z7704 u64 64),Z1500,Z1500⟩,(R u113 Z2551 113),(R (R Z5012 u38 38) u102 102)⟩,⟨⟨Z599,(R (R (R Z7081 u16 16) u64 64) u80 80),Z599,Z599⟩,Z1800,(R u124 Z2975 124),Z5458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6224,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1134,Z1134⟩,Z2150,Z3528⟩,⟨⟨Z332,(R Z6532 u64 64),Z332,Z332⟩,⟨Z1355,(R Z7570 u24 24),Z1355,Z1355⟩,(R u45 Z2333 45),Z4744⟩,⟨⟨Z499,(R Z6826 u24 24),Z499,Z499⟩,⟨(R u93 Z1534 93),(R Z7748 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2612 113),Z5116⟩,⟨⟨(R Z695 u16 16),(R (R Z7191 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1830,(R u124 Z3082 124),(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R (R (R Z6304 u16 16) u24 24) u80 80),Z176,Z176⟩,⟨Z1181,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1181,Z1181⟩,Z2197,Z3632⟩,⟨⟨Z360,(R Z6604 u108 108),Z360,Z360⟩,⟨(R u27 Z1416 27),(R Z7635 u24 24),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u109 (R u103 Z2423 103) 109),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u27 Z524 27),(R Z6856 u108 108),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7797 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2719 113),(R (R Z5182 u63 63) u127 127)⟩,⟨⟨Z776,(R (R Z7296 u16 16) u80 80),Z776,Z776⟩,Z1857,(R u62 Z3176 62),(R (R Z5718 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5976,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z993 20),(R Z7376 u64 64),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u103 Z2021 103),Z3351⟩,⟨⟨Z258,Z6392,Z258,Z258⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2257,Z3761⟩,⟨⟨(R u1 Z408 1),(R Z6763 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),(R (R Z7667 u24 24) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2515 113),Z4952⟩,⟨⟨Z573,(R (R (R Z6945 u16 16) u64 64) u80 80),Z573,Z573⟩,(R (R Z1759 u97 97) u102 102),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z5279 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,Z6136,Z87,Z87⟩,⟨Z1101,(R (R Z7413 u16 16) u80 80),Z1101,Z1101⟩,Z2074,Z3456⟩,⟨⟨(R Z299 u102 102),(R Z6480 u24 24),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1330,(R Z7506 u24 24),Z1330,Z1330⟩,(R u109 Z2319 109),Z3868⟩,⟨⟨Z477,(R (R Z6788 u16 16) u80 80),Z477,Z477⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7717 u64 64) u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2555 113),(R (R (R (R Z5028 u38 38) u63 63) u102 102) u127 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z7120,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1818,(R u124 Z2987 124),(R (R Z5475 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6256,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1142,Z1142⟩,Z2157,Z3575⟩,⟨⟨(R u103 Z336 103),Z6548,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1359,Z7583,Z1359,Z1359⟩,(R u109 Z2356 109),Z4755⟩,⟨⟨Z503,(R Z6838 u64 64),Z503,Z503⟩,⟨(R u29 Z1555 29),(R Z7758 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2616 113),(R (R Z5139 u38 38) u102 102)⟩,⟨⟨(R Z720 u80 80),(R (R Z7197 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1834,(R u124 Z3089 124),(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,(R (R Z6316 u16 16) u80 80),Z185,Z185⟩,⟨Z1192,(R (R Z7451 u16 16) u80 80),Z1192,Z1192⟩,Z2230,Z3642⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6656,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u20 Z1424 20),(R (R Z7642 u24 24) u64 64),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4850 u38 38) u102 102)⟩,⟨⟨Z542,(R Z6864 u108 108),Z542,Z542⟩,⟨Z1650,(R Z7807 u64 64),Z1650,Z1650⟩,(R u62 (R u56 Z2745 56) 62),Z5217⟩,⟨⟨Z926,(R (R Z7301 u16 16) u80 80),Z926,Z926⟩,(R Z1866 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z5732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5768,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R Z7319 u64 64),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R (R (R Z1894 u33 33) u38 38) u39 39),Z3318⟩,⟨⟨(R Z192 u84 84),(R (R Z6330 u16 16) u80 80),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1198,(R (R Z7456 u16 16) u80 80),Z1198,Z1198⟩,(R Z2238 u108 108),Z3710⟩,⟨⟨Z391,(R Z6672 u64 64),Z391,Z391⟩,⟨(R u124 Z1455 124),(R Z7647 u24 24),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R Z2483 u80 80) u108 108),(R (R Z4869 u38 38) u102 102)⟩,⟨⟨Z556,(R Z6877 u64 64),Z556,Z556⟩,⟨(R Z1657 u80 80),(R (R Z7829 u64 64) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2785 u102 102) u126 126),Z5230⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5996,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),(R (R Z7398 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u103 Z2027 103),Z3373⟩,⟨⟨Z275,(R Z6424 u108 108),Z275,Z275⟩,⟨(R u93 Z1299 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2268 u60 60),Z3823⟩,⟨⟨(R u65 Z441 65),Z6774,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z7674 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2526 49),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z581,Z7022,Z581,Z581⟩,Z1765,(R u113 Z2934 113),Z5298⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6188 u24 24),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),(R (R Z7421 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2116 109),Z3467⟩,⟨⟨Z314,Z6500,Z314,Z314⟩,⟨Z1344,(R Z7530 u64 64),Z1344,Z1344⟩,(R u109 Z2324 109),Z3877⟩,⟨⟨Z489,(R Z6805 u64 64),Z489,Z489⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z7734 u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2587 49),(R (R Z5064 u38 38) u102 102)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7145 u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1823,(R u27 Z3019 27),(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z6288,Z141,Z141⟩,⟨Z1147,(R (R (R Z7437 u16 16) u80 80) u108 108),Z1147,Z1147⟩,Z2182,Z3614⟩,⟨⟨(R u103 Z344 103),(R Z6568 u64 64),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u27 Z1381 27),Z7607,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u45 Z2386 45),Z4773⟩,⟨⟨Z509,Z6843,Z509,Z509⟩,⟨(R u93 Z1582 93),(R Z7775 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2662 124),Z5150⟩,⟨⟨(R Z745 u16 16),Z7238,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1845,(R u124 (R Z3101 u108 108) 124),(R (R Z5619 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5806 u38 38) u63 63) u102 102) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z7348,(R (R (R Z983 u81 81) u84 84) u91 91),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,(R u103 Z2007 103),Z3323⟩,⟨⟨(R u65 Z227 65),(R (R Z6342 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1230,(R (R Z7462 u16 16) u80 80),Z1230,Z1230⟩,Z2244,Z3729⟩,⟨⟨(R Z400 u80 80),Z6696,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z7653 u24 24) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2492 49),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R Z562 u91 91),(R (R Z6902 u16 16) u80 80),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z7842 u64 64),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,(R u103 Z2832 103),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6016,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1065 u17 17),(R (R Z7403 u16 16) u80 80),(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R u56 Z2047 56),Z3395⟩,⟨⟨Z285,Z6440,Z285,Z285⟩,⟨Z1311,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1311,Z1311⟩,(R (R u45 Z2312 45) u61 61),Z3842⟩,⟨⟨Z459,(R (R (R Z6781 u16 16) u24 24) u80 80),Z459,Z459⟩,⟨(R u93 Z1497 93),(R Z7696 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),(R (R Z5003 u38 38) u102 102)⟩,⟨⟨(R Z590 u16 16),(R (R Z7074 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1789 u33 33),(R u62 Z2953 62),(R (R Z5434 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6212,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1124,Z1124⟩,(R Z2133 u97 97),Z3517⟩,⟨⟨Z329,Z6520,Z329,Z329⟩,⟨Z1349,(R Z7556 u64 64),Z1349,Z1349⟩,Z2329,Z4733⟩,⟨⟨Z496,(R Z6818 u24 24),Z496,Z496⟩,⟨(R u93 Z1529 93),Z7742,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2603 113),(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7183,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1827,(R (R Z3051 u91 91) u127 127),(R (R Z5542 u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,(R (R Z6300 u16 16) u80 80),Z163,Z163⟩,⟨Z1178,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1178,Z1178⟩,(R Z2186 u108 108),Z3618⟩,⟨⟨Z353,Z6584,Z353,Z353⟩,⟨Z1413,(R Z7622 u64 64),Z1413,Z1413⟩,(R u109 Z2412 109),Z4800⟩,⟨⟨(R u27 Z518 27),Z6850,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7782,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2708 113),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R Z772 u80 80),(R (R Z7277 u64 64) u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1851,(R u109 (R u93 Z3150 93) 109),(R (R Z5642 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5968,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z988 u81 81) u91 91),(R Z7363 u108 108),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R u103 Z2013 103),Z3335⟩,⟨⟨Z247,(R Z6356 u24 24),Z247,Z247⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2251,Z3758⟩,⟨⟨(R Z404 u80 80),(R Z6730 u64 64),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1484 93),(R Z7661 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2508 113),Z4923⟩,⟨⟨Z567,(R (R (R Z6939 u16 16) u80 80) u108 108),Z567,Z567⟩,Z1752,(R u56 Z2846 56),(R (R Z5268 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6056 u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u103 Z2061 103),Z3434⟩,⟨⟨(R Z296 u102 102),(R (R Z6468 u24 24) u108 108),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1323,(R Z7500 u64 64),Z1323,Z1323⟩,(R u109 Z2316 109),Z3855⟩,⟨⟨Z472,(R (R Z6785 u16 16) u80 80),Z472,Z472⟩,⟨(R u29 Z1501 29),(R Z7705 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2552 113),Z5014⟩,⟨⟨Z605,(R Z7088 u108 108),Z605,Z605⟩,(R u103 Z1808 103),(R u124 Z2976 124),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6232 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1137,Z1137⟩,Z2151,Z3531⟩,⟨⟨(R u103 Z333 103),Z6536,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1356,(R (R Z7571 u24 24) u108 108),Z1356,Z1356⟩,(R u62 (R u45 Z2335 45) 62),Z4745⟩,⟨⟨Z500,Z6830,Z500,Z500⟩,⟨(R Z1552 u126 126),(R Z7749 u108 108),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2613 113),Z5117⟩,⟨⟨Z715,(R (R Z7192 u16 16) u80 80),Z715,Z715⟩,Z1831,(R u124 Z3083 124),(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,(R (R Z6308 u16 16) u80 80),Z178,Z178⟩,⟨Z1182,(R (R Z7447 u16 16) u80 80),Z1182,Z1182⟩,Z2198,Z3633⟩,⟨⟨Z366,(R Z6632 u108 108),Z366,Z366⟩,⟨(R u27 (R u20 Z1418 20) 27),(R (R Z7636 u24 24) u108 108),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,Z2435,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R u27 Z528 27),Z6857,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7798 u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2731,Z5209⟩,⟨⟨Z883,(R (R Z7297 u16 16) u80 80),Z883,Z883⟩,Z1860,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z5719 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5980,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z997 20),(R Z7378 u108 108),(R u20 Z997 20),(R u20 Z997 20)⟩,(R u103 Z2022 103),Z3352⟩,⟨⟨Z261,(R Z6404 u24 24),Z261,Z261⟩,⟨Z1254,(R (R Z7474 u16 16) u80 80),Z1254,Z1254⟩,Z2260,Z3762⟩,⟨⟨(R u1 Z420 1),(R (R Z6764 u16 16) u80 80),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),(R (R Z7668 u24 24) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4957 u38 38) u102 102)⟩,⟨⟨Z574,(R Z6970 u64 64),Z574,Z574⟩,(R (R Z1760 u97 97) u102 102),(R u49 Z2895 49),(R (R Z5280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6172,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,(R (R Z7414 u16 16) u80 80),Z1105,Z1105⟩,(R (R Z2082 u102 102) u120 120),Z3458⟩,⟨⟨Z300,(R Z6484 u24 24),Z300,Z300⟩,⟨Z1332,(R Z7509 u24 24),Z1332,Z1332⟩,(R u109 Z2320 109),Z3873⟩,⟨⟨Z478,(R (R Z6791 u16 16) u80 80),Z478,Z478⟩,⟨(R u29 Z1505 29),(R Z7726 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z615 u108 108),(R Z7121 u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1819,(R u124 Z2988 124),(R (R Z5476 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6268 u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1143,Z1143⟩,Z2159,Z3589⟩,⟨⟨Z340,Z6552,Z340,Z340⟩,⟨(R u27 Z1368 27),(R Z7587 u64 64),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u109 Z2359 109),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z504,Z6839,Z504,Z504⟩,⟨(R u29 Z1556 29),(R Z7768 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2617 113),Z5141⟩,⟨⟨(R Z721 u80 80),(R (R Z7199 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1835,(R u124 Z3091 124),(R (R Z5608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z6320 u16 16) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1193,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1193,Z1193⟩,Z2231,Z3644⟩,⟨⟨Z380,Z6660,Z380,Z380⟩,⟨(R u20 Z1427 20),(R Z7643 u24 24),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R (R Z2460 u16 16) u64 64),Z4852⟩,⟨⟨Z543,(R Z6867 u108 108),Z543,Z543⟩,⟨(R Z1653 u80 80),(R Z7816 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u62 (R u56 Z2749 56) 62),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z927,(R (R Z7302 u16 16) u80 80),Z927,Z927⟩,(R Z1868 u108 108),(R u62 (R Z3183 u61 61) 62),(R (R Z5737 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20977 ok20977)
